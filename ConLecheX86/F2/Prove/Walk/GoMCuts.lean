import ConLecheX86.F2.Prove.Walk.GoMemoLemmas
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.GoM

open_if_ns ConLecheX86.F2.Prove.Walk

/-- A stage of the walk: the store, its image, the other tables' image, a generation, the memo words. The walk keeps
the entry's generation `x.gen` (its stamps are `r13`, nothing it calls writes `S_WALK_GEN`), so the stage's cells and
facts are stated at `x.gen` and the field `gen` is not read. -/
structure St (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  gen : BitVec 32
  ws : List (BitVec 64)

/-- The stage at the entry. -/
def St.init {V : Tables2} (x : GoMArgs V) : St V := ⟨x.st, x.img, x.vi, x.gen, x.ws⟩

/-- What a stage keeps of the entry `x` (state block `S`), at the stage's store `st`, images `img` and `vi`, and memo
words `ws`. -/
structure StOKAt {V : Tables2} (x : GoMArgs V) (S : BitVec 64) (st : Store) (img : StoreImg2) (vi : V.Img)
    (ws : List (BitVec 64)) : Prop where
  ok : StoreImgOK2 st img
  vok : V.ok st img vi
  vacc : V.acc S vi
  grow : Grow2 x.img img
  wlen : ws.length = aWords
  memo : MemoInv x.q x.args x.vs.length st x.gen ws
  stamps : StampsLe x.gen ws
  ext : Ext x.st st
  args : ArgsDec st x.args x.As

/-- What a stage keeps of the entry `x` (state block `S`): `StOKAt` at its parts (the generation field is not read,
so two stages that differ only there have the same facts by unfolding). -/
abbrev StOK {V : Tables2} (x : GoMArgs V) (S : BitVec 64) (c : St V) : Prop :=
  StOKAt x S c.st c.img c.vi c.ws

/-- The arguments of a recursive call at the stage `c` on a child of value `E` (the memo holds: `mi`). -/
def kidArgs {V : Tables2} (x : GoMArgs V) (c : St V) (E : Expr) : GoMArgs V :=
  { x with st := c.st, img := c.img, vi := c.vi, ws := c.ws, E := E, mi := true }

/-- The walk's cells at a stage. -/
def cellsAt {V : Tables2} (x : GoMArgs V) (B S : BitVec 64) (c : St V) : SepProp :=
  StoreCells2 B S c.img ∗ V.cells S c.vi ∗ WalkCellsM S x.toGoArgs x.gen c.ws x.c48

/-- The key of the visit of the entry `t`. -/
abbrev keyOf {V : Tables2} (x : GoMArgs V) (t : MachineData) : BitVec 64 :=
  mkKey t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat x.k

/-- The address of the visit's slot. -/
abbrev slotAddr {V : Tables2} (x : GoMArgs V) (t : MachineData) : BitVec 64 :=
  x.wbase + BitVec.ofNat 64 (16 * slotOf (keyOf x t))

/-- The two memo words below the return cell (key, slot address), and the rest of the grant. -/
def frame2 (r0 ra key sa : BitVec 64) (dd : Nat) : SepProp :=
  (r0 ↦₆₄ ra) ∗ ((r0 - 8#64) ↦₆₄ key) ∗ ((r0 - 16#64) ↦₆₄ sa) ∗
    memRegion (r0 - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)

/-- The compound frame: the return cell, the two memo words, the three saved registers, and the rest. -/
def frame5 (r0 ra key sa bx bp r12 : BitVec 64) (dd : Nat) : SepProp :=
  (r0 ↦₆₄ ra) ∗ ((r0 - 8#64) ↦₆₄ key) ∗ ((r0 - 16#64) ↦₆₄ sa) ∗ ((r0 - 24#64) ↦₆₄ bx) ∗
    ((r0 - 32#64) ↦₆₄ bp) ∗ ((r0 - 40#64) ↦₆₄ r12) ∗ memRegion (r0 - 40#64 - BitVec.ofNat 64 (dd - 40)) (dd - 40)

/-- The app arm's frame: the return cell, the two memo words, the saved `rbx`, and the rest. -/
def frame3 (r0 ra key sa bx : BitVec 64) (dd : Nat) : SepProp :=
  (r0 ↦₆₄ ra) ∗ ((r0 - 8#64) ↦₆₄ key) ∗ ((r0 - 16#64) ↦₆₄ sa) ∗ ((r0 - 24#64) ↦₆₄ bx) ∗
    memRegion (r0 - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24)

/-- The registers every inner cut keeps. `r13` is callee-saved and the compound arms do not push it (go_m never
writes it; a callee's return restores it, `afterCall`), so the return at `out` needs it here, and the slot's stamp
written at `out` is its low half, the entry's generation. -/
def Keep (t s : MachineData) : Prop :=
  s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The two-child binders: `lam` or `forallE`. -/
def binNode (lam : Bool) (ty b : Nat) : NodeE := if lam then .lam ty b else .forallE ty b

/-- Their makers. -/
def mkB (lam : Bool) : Store → Handle → Handle → Option (Handle × Store) :=
  if lam then Store.mkLam2 else Store.mkForallE2

inductive Cut (V : Tables2)
  | entry | bvar | miss
  | appFc (f a : Nat)
  | appFv (f a : Nat)
  | appFw (f a : Nat) (c : St V) (f' : Nat)
  | appAv (a : Nat) (c : St V) (f' : Nat)
  | appA (c : St V) (f' a' : Nat)
  | appT (c : St V) (f' a' : Nat)
  | bin (lam : Bool) (ty b : Nat)
  | binT (lam : Bool) (ty b : Nat) (c : St V) (ty' : Nat)
  | binB (lam : Bool) (c : St V) (ty' b' : Nat)
  | binTv (lam : Bool) (ty b : Nat)
  | binBv (lam : Bool) (b : Nat) (c : St V) (ty' : Nat)
  | letE (ty v b : Nat)
  | letT (ty v b : Nat) (c : St V) (ty' : Nat)
  | letV (b : Nat) (c : St V) (ty' v' : Nat)
  | letB (c : St V) (ty' v' b' : Nat)
  | proj (sn i e : Nat)
  | out (c : St V) (r : Nat)
  | out3 (c : St V) (r : Nat)

variable [XHost]

/-- The model run of the visit, from the entry store to `st'`. -/
abbrev Run {V : Tables2} (x : GoMArgs V) (t : MachineData) (r : Nat) (st' : Store) : Prop :=
  instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
    { st := x.st } = some (r, { st := st' })

/-- The model run of a child `c` at the cursor `d'`, from the stage store `st` to `st'`. -/
abbrev Enter {V : Tables2} (x : GoMArgs V) (c : Nat) (d' : Nat) (st : Store) (r : Nat) (st' : Store) : Prop :=
  instRevEnterF2 memoNever x.args x.vs.length x.k c d' { st := st } = some (r, { st := st' })

/-- The registers at a cut inside the app arm (three words pushed; `rbp` and `r12` are the caller's). -/
def In3 (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ Keep t s

/-- A child past the cutoff that is a bound variable (the inline test `cmpb $1, 0(%r15,%rdi,4)`). -/
def BvKid (st : Store) (ch d : Nat) : Prop :=
  lbrCut st ch d = false ∧ (∃ i, st.viewE? ch = some (.bvar i)) ∧ (st.decodeE ch).isSome

/-- The registers at a cut inside a compound arm (five words pushed). -/
def In5 (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ Keep t s

def cuts (V : Tables2) (dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_rev_go_m" | .bvar => "inst_rev_go_m__bvar" | .miss => "inst_rev_go_m__miss"
    | .appFc .. => "inst_rev_go_m__app_fc" | .appFv .. => "inst_rev_go_m__app_fv"
    | .appFw .. => "inst_rev_go_m__app_fw" | .appAv .. => "inst_rev_go_m__app_av" | .appA .. => "inst_rev_go_m__app_a"
    | .appT .. => "inst_rev_go_m__ntab"
    | .binTv .. => "inst_rev_go_m__bin_tv" | .binBv .. => "inst_rev_go_m__bin_bv" | .out3 .. => "inst_rev_go_m__out3"
    | .bin .. => "inst_rev_go_m__bin" | .binT .. => "inst_rev_go_m__bin_t" | .binB .. => "inst_rev_go_m__bin_b"
    | .letE .. => "inst_rev_go_m__let" | .letT .. => "inst_rev_go_m__let_t" | .letV .. => "inst_rev_go_m__let_v"
    | .letB .. => "inst_rev_go_m__let_b" | .proj .. => "inst_rev_go_m__proj" | .out .. => "inst_rev_go_m__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp
    | .bvar => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        (BitVec.setWidth 64 (x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 1#8
    | .miss => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
        s.regs.rdx.toBitVec = keyOf x t ∧ s.regs.rcx.toBitVec = slotAddr x t
    | .appFc f a => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rdi.toBitVec.toNat = f ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ lbrCut x.st f t.regs.rbp.toBitVec.toNat = true
    | .appFv f a => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rdi.toBitVec.toNat = f ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ BvKid x.st f t.regs.rbp.toBitVec.toNat
    | .appFw f a c f' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rax.toBitVec.toNat = f' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        Enter x f t.regs.rbp.toBitVec.toNat x.st f' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .appAv a c f' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rdi.toBitVec.toNat = a ∧ BvKid c.st a t.regs.rbp.toBitVec.toNat ∧
        (∀ a' st2 r st3, Enter x a t.regs.rbp.toBitVec.toNat c.st a' st2 → st2.mkApp2 f' a' = some (r, st3) →
          Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appA c f' a' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rax.toBitVec.toNat = a' ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .appT c f' a' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.r9.toBitVec = pack f' a' ∧ c.st.node? (max f' a' + 3) ≠ some (.e (.app f' a')) ∧
        (∀ r st3, c.st.mkApp2 f' a' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE f').isSome ∧ (c.st.decodeE a').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .bin lam ty b => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b)
    | .binT lam ty b c ty' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.rdi.toBitVec.toNat = ty' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧
        Enter x ty t.regs.rbp.toBitVec.toNat x.st ty' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .binB lam c ty' b' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.r12.toBitVec.toNat = ty' ∧ s.regs.rdi.toBitVec.toNat = b' ∧
        (∃ ty b, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b)) ∧
        (∀ r st3, mkB lam c.st ty' b' = some (r, st3) → Run x t r st3) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE b').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .binTv lam ty b => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.rdi.toBitVec.toNat = ty ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧ BvKid x.st ty t.regs.rbp.toBitVec.toNat
    | .binBv lam b c ty' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat + 1 ∧
        t.regs.rbp.toBitVec.toNat + 1 < satLbr ∧
        s.regs.r12.toBitVec.toNat = ty' ∧ s.regs.rdi.toBitVec.toNat = b ∧
        (∃ ty, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b)) ∧
        BvKid c.st b (t.regs.rbp.toBitVec.toNat + 1) ∧
        (∀ b' st2 r st3, Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b' st2 → mkB lam st2 ty' b' = some (r, st3) →
          Run x t r st3) ∧
        (c.st.decodeE ty').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .letE ty v b => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b)
    | .letT ty v b c ty' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.rdi.toBitVec.toNat = ty' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧
        Enter x ty t.regs.rbp.toBitVec.toNat x.st ty' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .letV b c ty' v' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12.toBitVec.toNat = ty' ∧
        s.regs.rdi.toBitVec.toNat = v' ∧
        (∃ ty v, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b)) ∧
        (∀ b' st3 r st4, Enter x b (t.regs.rbp.toBitVec.toNat + 1) c.st b' st3 →
          st3.mkLetE2 ty' v' b' = some (r, st4) → Run x t r st4) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE v').isSome ∧ StOK x t.regs.r14.toBitVec c
    | .letB c ty' v' b' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.r12.toBitVec = pack ty' v' ∧ s.regs.rdi.toBitVec.toNat = b' ∧
        (∀ r st4, c.st.mkLetE2 ty' v' b' = some (r, st4) → Run x t r st4) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE v').isSome ∧ (c.st.decodeE b').isSome ∧
        StOK x t.regs.r14.toBitVec c
    | .proj sn i e => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64 ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e)
    | .out c r => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        Run x t r c.st ∧ StOK x t.regs.r14.toBitVec c
    | .out3 c r => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        Run x t r c.st ∧ StOK x t.regs.r14.toBitVec c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (St.init x) ∗ R))
    | .miss => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (St.init x) ∗ R))
    | .bvar | .bin .. | .letE .. | .proj .. => fun _ => SepProp.Satisfies (frame2 t.regs.rsp.toBitVec ra.toBitVec
        (keyOf x t) (slotAddr x t) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))
    | .appFc .. | .appFv .. => fun _ => SepProp.Satisfies (frame3 t.regs.rsp.toBitVec ra.toBitVec (keyOf x t)
        (slotAddr x t) t.regs.rbx.toBitVec dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))
    | .appFw _ _ c _ | .appAv _ c _ | .appA c .. | .appT c .. | .out c _ => fun _ => SepProp.Satisfies (frame3
        t.regs.rsp.toBitVec ra.toBitVec (keyOf x t) (slotAddr x t) t.regs.rbx.toBitVec dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
    | .binTv .. => fun _ => SepProp.Satisfies (frame5 t.regs.rsp.toBitVec ra.toBitVec (keyOf x t) (slotAddr x t)
        t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec (St.init x) ∗ R))
    | .binT _ _ _ c _ | .binB _ c .. | .binBv _ _ c _ | .letT _ _ _ c _ | .letV _ c .. | .letB c ..
      | .out3 c _ => fun _ => SepProp.Satisfies (frame5 t.regs.rsp.toBitVec ra.toBitVec (keyOf x t) (slotAddr x t)
        t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec dd ∗
        (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))
  meas
    | .entry => fun _ => 30 | .miss => fun _ => 29 | .bvar => fun _ => 28
    | .bin .. => fun _ => 27 | .letE .. => fun _ => 26 | .proj .. => fun _ => 25
    | .appFc .. => fun _ => 24 | .appFv .. => fun _ => 24 | .appFw .. => fun _ => 23 | .appAv .. => fun _ => 22
    | .appA .. => fun _ => 21 | .appT .. => fun _ => 20
    | .binTv .. => fun _ => 20 | .binT .. => fun _ => 19 | .binBv .. => fun _ => 18 | .binB .. => fun _ => 17
    | .letT .. => fun _ => 16 | .letV .. => fun _ => 15 | .letB .. => fun _ => 14
    | .out3 .. => fun _ => 2 | .out .. => fun _ => 1

/-- The contract's outcome (the post of every region). -/
abbrev Post (V : Tables2) (dm dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    MachineState → Prop :=
  (goMC V dm true dd).Outcome dd x R ra t

end ConLecheX86.F2.Prove.Walk.GoM

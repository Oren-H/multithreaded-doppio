import ConLecheX86.F2.Prove.Walk.WnGDefs
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.WnBackRuns
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.Hand.Memo.TagByte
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

namespace ConLecheX86.F2.Prove.Walk.GoN
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (BvKid In3 In5 binNode frame2 frame3 frame5 mkB)
open ConLecheX86.F2.Prove.Walk.Whole (OutcomeW MeetsW wpS_callW)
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
  ws : MemN

/-- The stage at the entry. -/
def St.init {V : Tables2} (x : GoMArgs V) : St V := ⟨x.st, x.img, x.vi, x.gen, x.ws⟩

/-- What a stage keeps of the entry `x` (state block `S`), at the stage's store `st`, images `img` and `vi`, and memo
words `ws`. -/
structure StOKAt {V : Tables2} (x : GoMArgs V) (S : BitVec 64) (st : Store) (img : StoreImg2) (vi : V.Img)
    (ws : MemN) : Prop where
  ok : StoreImgOK2 st img
  vok : V.ok st img vi
  vacc : V.acc S vi
  grow : Grow2 x.img img
  wlen : ws.length = aWords
  memo : MemoInv x.r x.q x.args x.vs.length st x.gen ws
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
  StoreCells2 B S c.img ∗ V.cells S c.vi ∗ WalkCellsM S x x.gen c.ws

inductive Cut (V : Tables2)
  | entry | bvar | miss
  | appFc (f a : Nat)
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

abbrev LeftAt {V : Tables2} (x : GoMArgs V) (t : MachineData) (stp : Store) : Prop :=
  Left x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat x.st stp

def Back {V : Tables2} (dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (s : MachineState) : Prop :=
  s.pc = Kraken.Labels.label! "wk_back" ∧ s.data.regs.r14 = t.regs.r14 ∧ s.data.regs.r15 = t.regs.r15 ∧ s.data.df = false ∧
    ∃ c : St V, StOK x t.regs.r14.toBitVec c ∧ LeftAt x t c.st ∧
      (s.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec c ∗ R))

/-- The state in front of a node's own arm: as at the entry, the key in `rdx`, the slot's address in `rcx`; nothing is pushed yet. -/
def Head {V : Tables2} (x : GoMArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.rdx.toBitVec = keyOf x t ∧ s.regs.rcx.toBitVec = slotAddr x t

def cuts (V : Tables2) (dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_rev_go_n" | .bvar => "inst_rev_go_n__bvar" | .miss => "inst_rev_go_n__miss"
    | .appFc .. => "inst_rev_go_n__app_fc"
    | .appFw .. => "inst_rev_go_n__app_fw" | .appAv .. => "inst_rev_go_n__app_av" | .appA .. => "inst_rev_go_n__app_a"
    | .appT .. => "inst_rev_go_n__ntab"
    | .binTv .. => "inst_rev_go_n__bin_tv" | .binBv .. => "inst_rev_go_n__bin_bv" | .out3 .. => "inst_rev_go_n__out3"
    | .bin .. => "inst_rev_go_n__bin" | .binT .. => "inst_rev_go_n__bin_t" | .binB .. => "inst_rev_go_n__bin_b"
    | .letE .. => "inst_rev_go_n__let" | .letT .. => "inst_rev_go_n__let_t" | .letV .. => "inst_rev_go_n__let_v"
    | .letB .. => "inst_rev_go_n__let_b" | .proj .. => "inst_rev_go_n__proj" | .out .. => "inst_rev_go_n__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧ x.pl = .own (slotN (keyOf x t))
    | .bvar => fun s => Head x t s ∧
        (BitVec.setWidth 64 (x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32)).setWidth 8 = 1#8
    | .miss => fun s => Head x t s
    | .appFc f a => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rdi.toBitVec.toNat = f ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ lbrCut x.st f t.regs.rbp.toBitVec.toNat = true
    | .appFw f a c f' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx = t.regs.rdi ∧ s.regs.rax.toBitVec.toNat = f' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        Enter x f t.regs.rbp.toBitVec.toNat x.st f' c.st ∧ StOK x t.regs.r14.toBitVec c
    | .appAv a c f' => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.rbx.toBitVec.toNat = f' ∧ s.regs.rdi.toBitVec.toNat = a ∧
        (∃ f, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a)) ∧ BvKid c.st a t.regs.rbp.toBitVec.toNat ∧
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
    | .bin lam ty b => fun s => Head x t s ∧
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
    | .letE ty v b => fun s => Head x t s ∧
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
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE v').isSome ∧
        (∀ stp, lbrCut c.st b (t.regs.rbp.toBitVec.toNat + 1) = false → Left x.args x.vs.length x.k b (t.regs.rbp.toBitVec.toNat + 1) c.st stp → LeftAt x t stp) ∧ StOK x t.regs.r14.toBitVec c
    | .letB c ty' v' b' => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
        s.regs.r12.toBitVec = pack ty' v' ∧ s.regs.rdi.toBitVec.toNat = b' ∧
        (∀ r st4, c.st.mkLetE2 ty' v' b' = some (r, st4) → Run x t r st4) ∧
        (c.st.decodeE ty').isSome ∧ (c.st.decodeE v').isSome ∧ (c.st.decodeE b').isSome ∧
        StOK x t.regs.r14.toBitVec c
    | .proj sn i e => fun s => Head x t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e)
    | .out c r => fun s => In3 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        Run x t r c.st ∧ StOK x t.regs.r14.toBitVec c
    | .out3 c r => fun s => In5 t s ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = r ∧
        Run x t r c.st ∧ StOK x t.regs.r14.toBitVec c
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (St.init x) ∗ R))
    | .miss | .bvar | .bin .. | .letE .. | .proj .. => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (cellsAt x t.regs.r15.toBitVec t.regs.r14.toBitVec
          (St.init x) ∗ R))
    | .appFc .. => fun _ => SepProp.Satisfies (frame3 t.regs.rsp.toBitVec ra.toBitVec (keyOf x t)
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
    | .appFc .. => fun _ => 24 | .appFw .. => fun _ => 23 | .appAv .. => fun _ => 22
    | .appA .. => fun _ => 21 | .appT .. => fun _ => 20
    | .binTv .. => fun _ => 20 | .binT .. => fun _ => 19 | .binBv .. => fun _ => 18 | .binB .. => fun _ => 17
    | .letT .. => fun _ => 16 | .letV .. => fun _ => 15 | .letB .. => fun _ => 14
    | .out3 .. => fun _ => 2 | .out .. => fun _ => 1

abbrev Post (V : Tables2) (dm dd : Nat) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  OutcomeW (goMC V dm true dd) (Back dd) dd x R ra t

/-- The walk at every reservation below `dd` (the induction hypothesis of the proof). -/
def GoBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (goRC V dm dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_n")

def GoQBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (goRC V dm dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_q")

def SilentQ (V : Tables2) (dm : Nat) : Prop :=
  ∀ dd, (∀ dd', dd' ≤ dd → MeetsW (goRC V dm dd') (Back dd') dd' (Kraken.Labels.label! "inst_rev_go_n")) → MeetsW (goRC V dm dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_q")

theorem SilentQ.below {V : Tables2} {dm dd : Nat} (h : SilentQ V dm) (ih : GoBelow V dm dd) : GoQBelow V dm dd :=
  fun dd' hd => h dd' fun dd'' h' => ih dd'' (Nat.lt_of_le_of_lt h' hd)

theorem meets_ownW {V : Tables2} {dd : Nat} {C : Contract (GoMArgs V)} {e : Int64} (hpre : ∀ x p t, C.pre { x with pl := p } t = C.pre x t)
    (hargs : ∀ x p t, C.args x t → C.args { x with pl := p } t) (hacc : ∀ x p t, C.acc x t → C.acc { x with pl := p } t)
    (hpost : ∀ x p t s, C.post { x with pl := p } t s = C.post x t s) (hres : ∀ x p t s, C.res { x with pl := p } t s → C.res x t s)
    (hends : ∀ x p t a s, C.ends { x with pl := p } t a s → C.ends x t a s)
    (h : MeetsW { C with args := fun x t => C.args x t ∧ x.pl = .own (slotN (keyOf x t)) } (Back dd) dd e) : MeetsW C (Back dd) dd e := by
  refine MeetsW.refine h fun x t m R ha hc _ => ?_
  obtain ⟨p, hp⟩ : ∃ p, p = Wn.Place.own (slotN (keyOf x t)) := ⟨_, rfl⟩
  refine ⟨{ x with pl := p }, SepProp.emp, ?_, ⟨hargs _ _ _ ha, hp⟩, hacc _ _ _ hc, fun s => ?_, fun _ h => hres _ _ _ _ h, fun _ _ he => hends _ _ _ _ _ he, fun ra st hb => ?_⟩
  · rw [sepConj_emp]; exact Entails.of_eq (hpre _ _ _).symm
  · rw [sepConj_emp]; exact Entails.of_eq (hpost _ _ _ _)
  · obtain ⟨h1, h2, h3, h4, c, hc', hl, hm⟩ := hb
    rw [emp_sepConj] at hm
    exact ⟨h1, h2, h3, h4, c, ⟨hc'.ok, hc'.vok, hc'.vacc, hc'.grow, hc'.wlen, hc'.memo, hc'.stamps, hc'.ext, hc'.args⟩, hl, hm⟩

end ConLecheX86.F2.Prove.Walk.GoN

import ConLecheX86.F2.Prove.Walk.Shut0
import ConLecheX86.F2.Prove.Walk.GoPLemmas
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.ClassRoom
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Walk.GoPBase
import X86WP.Loop.Tactic
import X86WP.Mech.CallRoom

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

/-! ## The contract -/

structure GoPArgs (V : Tables2) extends GoMArgs V where
  sv : BitVec 64
  kv : BitVec 64

def PlainCells {V : Tables2} (s14 : BitVec 64) (x : GoPArgs V) (gen : BitVec 32) (ws : List (BitVec 64)) (c : BitVec 64) : SepProp :=
  ((((s14 + 56#64) ↦₆₄ x.lim) ∗ ((s14 + 448#64) ↦₆₄ x.sv) ∗ ((s14 + 456#64) ↦₆₄ x.kv) ∗ ((s14 + 532#64) ↦₃₂ gen) ∗ ((s14 + 928#64) ↦₆₄ x.wbase)) ∗
    (x.wbase ↦₆₄* ws) ∗ ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs) ∗ ((s14 + 3840#64) ↦₆₄ c)

def goPC [XHost] (V : Tables2) (dm dd : Nat) : Contract (GoPArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ PlainCells t.regs.r14.toBitVec x x.gen x.ws x.c48
  args x t := (goMC V dm false dd).args x.toGoMArgs t ∧
    (∃ b, b ≤ x.k ∧ x.E.looseBVarsBounded (t.regs.rbp.toBitVec.toNat + b) = true ∧ Wn.Shut0 x.st x.args x.vs.length b) ∧
    ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat ∧ t.regs.r12.toBitVec = x.top + t.regs.rbp.toBitVec * 4#64
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
    ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ (x.mi = true → MemoInv x.q x.args x.vs.length st' gen' ws') ∧ StampsLe gen' ws' ∧
      c' = x.c48 ∧ (false = true → gen' = x.gen) ∧ (false = false → Shut x.st x.args → gen' = x.gen ∧ ws' = x.ws)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ PlainCells t.regs.r14.toBitVec x gen' ws' c')
  res x := (goMC V dm false dd).res x.toGoMArgs
  ends x := (goMC V dm false dd).ends x.toGoMArgs
  acc x := (goMC V dm false dd).acc x.toGoMArgs

/-- The walk at every reservation below `dd`: the induction hypothesis of its proof. -/
def GoBelowP [XHost] (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (goPC V dm dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p")

/-- **The value `E` fits a visit at the depth `d`** over the values of `x`: no variable from `d + b` on, and the first `b` values are cut at depth 0. -/
def Fit {V : Tables2} (x : GoPArgs V) (d : Nat) (E : Expr) : Prop :=
  ∃ b, b ≤ x.k ∧ E.looseBVarsBounded (d + b) = true ∧ Wn.Shut0 x.st x.args x.vs.length b

/-- A child at its parent's own depth fits as the parent does. -/
theorem Fit.kidS {V : Tables2} {x : GoPArgs V} {d h c : Nat} {v : NodeE} {E Ec : Expr} (hf : Fit x d E) (hd : x.st.decodeE h = some E)
    (hv : x.st.viewE? h = some v) (hk : GoN.KidS v c) (hc : x.st.decodeE c = some Ec) : Fit x d Ec := by
  obtain ⟨b, hb, hE, hs⟩ := hf
  exact ⟨b, hb, GoN.kid_boundS hd hv hk hc hE, hs⟩

/-- A child one deeper, a binder's body, fits there. -/
theorem Fit.kid {V : Tables2} {x : GoPArgs V} {d h c : Nat} {v : NodeE} {E Ec : Expr} (hf : Fit x d E) (hd : x.st.decodeE h = some E)
    (hv : x.st.viewE? h = some v) (hk : GoM.Kid v c) (hc : x.st.decodeE c = some Ec) : Fit x (d + 1) Ec := by
  obtain ⟨b, hb, hE, hs⟩ := hf
  exact ⟨b, hb, by rw [show d + 1 + b = d + b + 1 by lia]; exact GoN.kid_bound hd hv hk hc hE, hs⟩

/-! ## The state between children -/

/-- The ghost state after some children walked: store, image, other tables, generation, T14 area, the cell 3840. -/
structure Mid (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  gen : BitVec 32
  ws : List (BitVec 64)
  c48 : BitVec 64

/-- The state at the entry. -/
def Mid.of {V : Tables2} (x : GoPArgs V) : Mid V := ⟨x.st, x.img, x.vi, x.gen, x.ws, x.c48⟩

/-- What holds of a state between children (with the state block `S`). -/
structure MidOK {V : Tables2} (x : GoPArgs V) (S : BitVec 64) (y : Mid V) : Prop where
  ok : StoreImgOK2 y.st y.img
  vok : V.ok y.st y.img y.vi
  vacc : V.acc S y.vi
  grow : Grow2 x.img y.img
  wl : y.ws.length = aWords
  mi : x.mi = true → MemoInv x.q x.args x.vs.length y.st y.gen y.ws
  sl : StampsLe y.gen y.ws
  ext : Ext x.st y.st
  ad : ArgsDec y.st x.args x.As
  c48 : y.c48 = x.c48
  /-- the arguments at the entry -/
  ad0 : ArgsDec x.st x.args x.As
  /-- no argument is entered, so no generation is opened and the memo is as it was -/
  still : Shut x.st x.args → y.gen = x.gen ∧ y.ws = x.ws

/-- The walk's cells at a state between children. -/
def MidCells {V : Tables2} (B S : BitVec 64) (x : GoPArgs V) (y : Mid V) : SepProp :=
  StoreCells2 B S y.img ∗ V.cells S y.vi ∗ PlainCells S x y.gen y.ws y.c48

/-- The ghost of a child's walk (the same arguments, the current state, the child's value). -/
def child {V : Tables2} (x : GoPArgs V) (y : Mid V) (E : Expr) : GoPArgs V :=
  { st := y.st, img := y.img, vi := y.vi, As := x.As, vs := x.vs, top := x.top, k := x.k, E := E, ws := y.ws,
    wbase := x.wbase, gen := y.gen, lim := x.lim, mi := x.mi, c48 := y.c48, q := x.q, sv := x.sv, kv := x.kv }

/-- A child's run in the model: `enter` from the store `st` to `st'`, the answer `r`. -/
abbrev Run {V : Tables2} (x : GoPArgs V) (c dc : Nat) (st st' : Store) (r : Nat) : Prop :=
  instRevEnterF2 memoNever x.args x.vs.length x.k c dc { st := st } = some (r, { st := st' })

/-! ## The cut table -/

inductive Cut (V : Tables2)
  | entry
  | app_g (f a : Nat)
  | app_gc (f a : Nat)
  | app_e (f a w : Nat)
  | app_en (f a w : Nat)
  | app_et (f a w : Nat)
  | app_fw (f a : Nat) (y : Mid V)
  | app_av (f a f' : Nat) (y : Mid V)
  | app_a (f a f' : Nat) (y : Mid V)
  | app_t (f a f' w : Nat) (y : Mid V)
  | bvar
  | bin (lam : Bool)
  | bin_tv (lam : Bool) (ty b : Nat)
  | bin_t (lam : Bool) (ty b : Nat) (y : Mid V)
  | bin_bv (lam : Bool) (ty b ty' : Nat) (y : Mid V)
  | bin_b (lam : Bool) (ty b ty' : Nat) (y : Mid V)
  | lett
  | let_t (ty v b : Nat) (y : Mid V)
  | let_v (ty v b ty' : Nat) (y : Mid V)
  | let_b (ty v b ty' v' : Nat) (y : Mid V)
  | proj
  | proj_xv (sn i e : Nat)
  | proj_x (sn i e : Nat) (y : Mid V)

/-- The depth of the call (`rbp` at the entry). -/
abbrev dep (t : MachineData) : Nat := t.regs.rbp.toBitVec.toNat

/-- The registers at the entry and at an arm head: as at the entry, `rax` and the flags aside. -/
abbrev EntryRegs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi

/-- The registers at the head of the application arm, nothing pushed: as at the entry, the scratch registers and
the flags aside. -/
abbrev HeadRegs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

abbrev FrameRegs (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rbx = t.regs.rdi ∧ s.regs.rbp = t.regs.rbp ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

abbrev FrameRegs1 (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rbx = t.regs.rdi ∧
    s.regs.rbp.toBitVec = t.regs.rbp.toBitVec + 1#64 ∧
    s.regs.r12.toBitVec = t.regs.r12.toBitVec + 4#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The registers in the application frame (`rsp = t.rsp - 8`, `rbx` pushed): `rbp`, `r12`, `r13`-`r15` as at the
entry (the arm writes none of them); `rbx` is named by each cut. -/
abbrev AppRegs (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

variable [XHost]

/-- The memory at the entry and at an arm head. -/
def EntryMem (V : Tables2) (dm dd : Nat) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) :
    SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
    ((goPC V dm dd).pre x t.noMem ∗ R)

def Asked (img : StoreImg2) (f w : Nat) (W : BitVec 64) (s : MachineData) : Prop :=
  s.regs.r9.toBitVec = pack f w ∧ s.regs.r8.toBitVec = img.tapp.base ∧ s.regs.rdx.toBitVec.toNat = ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0 ∧ W.toNat < 2 ^ 32 ∧
    W.toNat = img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0) ∧
    ConLecheX86.F2.Prove.Store.MkApp.NotApp img.us (img.tapp.slot (ConLecheX86.Hand.Prove.Store.HotSeq.slotSeq img.tapp (pack f w) 0)) f w

/-- The memory in a compound frame (`rsp = t.rsp - 24`). -/
def FrameMem {V : Tables2} (dd : Nat) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (y : Mid V) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8 - 8 - 8)) (dd - 8 - 8 - 8) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ (MidCells s.regs.r15.toBitVec s.regs.r14.toBitVec x y ∗ R)

/-- The memory in the application frame (`rsp = t.rsp - 8`): the caller's `rbx` pushed, the room below it. -/
def AppMem {V : Tables2} (dd : Nat) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t s : MachineData)
    (y : Mid V) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗
    memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ (MidCells s.regs.r15.toBitVec s.regs.r14.toBitVec x y ∗ R)

/-- The cut table of `inst_rev_go_p` for the entry `t`, the frame `R`, the return address `ra`. -/
def cuts (V : Tables2) (dm dd : Nat) (x : GoPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut V) where
  lab
    | .entry => "inst_rev_go_p" | .app_g .. => "inst_rev_go_p__app_g" | .app_gc .. => "inst_rev_go_p__app_gc"
    | .app_e .. => "inst_rev_go_p__app_e"
    | .app_en .. => "inst_rev_go_p__etn"
    | .app_et .. => "inst_rev_go_p__etab"
    | .app_fw .. => "inst_rev_go_p__app_fw" | .app_av .. => "inst_rev_go_p__app_av"
    | .app_a .. => "inst_rev_go_p__app_a"
    | .app_t .. => "inst_rev_go_p__ntab"
    | .bvar => "inst_rev_go_p__bvar" | .bin _ => "inst_rev_go_p__bin"
    | .bin_tv .. => "inst_rev_go_p__bin_tv" | .bin_t .. => "inst_rev_go_p__bin_t"
    | .bin_bv .. => "inst_rev_go_p__bin_bv" | .bin_b .. => "inst_rev_go_p__bin_b" | .lett => "inst_rev_go_p__let"
    | .let_t .. => "inst_rev_go_p__let_t" | .let_v .. => "inst_rev_go_p__let_v" | .let_b .. => "inst_rev_go_p__let_b"
    | .proj => "inst_rev_go_p__proj" | .proj_xv .. => "inst_rev_go_p__proj_xv"
    | .proj_x .. => "inst_rev_go_p__proj_x"
  pre
    | .entry => fun s => s = t
    | .app_g f a => fun s => EntryRegs t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        s.regs.rsi.toBitVec.toNat = f ∧ lbrCut x.st f (dep t) = false
    | .app_gc f a => fun s => HeadRegs t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        s.regs.rsi.toBitVec.toNat = f ∧ lbrCut x.st f (dep t) = true ∧ s.regs.rdi.toBitVec.toNat = a
    | .app_e f a w => fun s => HeadRegs t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        s.regs.rsi.toBitVec.toNat = f ∧ s.regs.rax.toBitVec.toNat = w ∧ w < 2 ^ 32 ∧
        Run x f (dep t) x.st x.st f ∧ Run x a (dep t) x.st x.st w
    | .app_en f a w => fun s => HeadRegs t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        s.regs.rsi.toBitVec.toNat = f ∧ (s.regs.rcx.toBitVec >>> 30).toNat = w ∧ w < 2 ^ 32 ∧
        Run x f (dep t) x.st x.st f ∧ Run x a (dep t) x.st x.st w ∧ Asked x.img f w s.regs.rax.toBitVec s
    | .app_et f a w => fun s => HeadRegs t s ∧ x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧
        x.st.node? (max f w + 3) ≠ some (.e (.app f w)) ∧ w < 2 ^ 32 ∧
        Run x f (dep t) x.st x.st f ∧ Run x a (dep t) x.st x.st w ∧ Asked x.img f w s.regs.r11.toBitVec s
    | .app_fw f a y => fun s => AppRegs t s ∧ s.regs.rbx = t.regs.rdi ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ MidOK x t.regs.r14.toBitVec y ∧
        Run x f (dep t) x.st y.st s.regs.rax.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat < 2 ^ 32
    | .app_av f a f' y => fun s => AppRegs t s ∧ s.regs.rbx.toBitVec.toNat = f' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ MidOK x t.regs.r14.toBitVec y ∧
        Run x f (dep t) x.st y.st f' ∧ f' < 2 ^ 32 ∧ (y.st.decodeE f').isSome ∧
        s.regs.rdi.toBitVec.toNat = a ∧ lbrCut x.st a (dep t) = false ∧ ∃ i, x.st.viewE? a = some (.bvar i)
    | .app_a f a f' y => fun s => AppRegs t s ∧ s.regs.rbx.toBitVec.toNat = f' ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ MidOK x t.regs.r14.toBitVec y ∧
        (∃ st1, Run x f (dep t) x.st st1 f' ∧ Run x a (dep t) st1 y.st s.regs.rax.toBitVec.toNat) ∧
        f' < 2 ^ 32 ∧ s.regs.rax.toBitVec.toNat < 2 ^ 32 ∧ (y.st.decodeE f').isSome
    | .app_t f a f' w y => fun s => AppRegs t s ∧ s.regs.r9.toBitVec = pack f' w ∧
        y.st.node? (max f' w + 3) ≠ some (.e (.app f' w)) ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.app f a) ∧ MidOK x t.regs.r14.toBitVec y ∧
        (∃ st1, Run x f (dep t) x.st st1 f' ∧ Run x a (dep t) st1 y.st w) ∧
        f' < 2 ^ 32 ∧ w < 2 ^ 32 ∧ (y.st.decodeE f').isSome
    | .bvar => fun s => EntryRegs t s ∧ ∃ i, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.bvar i)
    | .bin lam => fun s => EntryRegs t s ∧
        ∃ ty b, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b)
    | .bin_tv lam ty b => fun s => FrameRegs t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧ s.regs.rdi.toBitVec.toNat = ty ∧
        lbrCut x.st ty (dep t) = false ∧ ∃ i, x.st.viewE? ty = some (.bvar i)
    | .bin_t lam ty b y => fun s => FrameRegs t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧ MidOK x t.regs.r14.toBitVec y ∧
        Run x ty (dep t) x.st y.st s.regs.rdi.toBitVec.toNat ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32
    | .bin_bv lam ty b ty' y => fun s => FrameRegs1 t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧ MidOK x t.regs.r14.toBitVec y ∧
        Run x ty (dep t) x.st y.st ty' ∧ s.regs.r13.toBitVec.toNat = ty' ∧ ty' < 2 ^ 32 ∧
        (y.st.decodeE ty').isSome ∧ dep t + 1 < satLbr ∧ s.regs.rdi.toBitVec.toNat = b ∧
        lbrCut x.st b (dep t + 1) = false ∧ ∃ i, x.st.viewE? b = some (.bvar i)
    | .bin_b lam ty b ty' y => fun s => FrameRegs1 t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (binNode lam ty b) ∧ MidOK x t.regs.r14.toBitVec y ∧
        (∃ st1, Run x ty (dep t) x.st st1 ty' ∧ Run x b (dep t + 1) st1 y.st s.regs.rdi.toBitVec.toNat) ∧
        s.regs.r13.toBitVec.toNat = ty' ∧ ty' < 2 ^ 32 ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        (y.st.decodeE ty').isSome ∧ dep t + 1 < satLbr
    | .lett => fun s => EntryRegs t s ∧
        ∃ ty v b, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b)
    | .let_t ty v b y => fun s => FrameRegs t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧ MidOK x t.regs.r14.toBitVec y ∧
        Run x ty (dep t) x.st y.st s.regs.rdi.toBitVec.toNat ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32
    | .let_v ty v b ty' y => fun s => FrameRegs t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧ MidOK x t.regs.r14.toBitVec y ∧
        (∃ st1, Run x ty (dep t) x.st st1 ty' ∧ Run x v (dep t) st1 y.st s.regs.rdi.toBitVec.toNat) ∧
        s.regs.r13.toBitVec.toNat = ty' ∧ ty' < 2 ^ 32 ∧ s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
        (y.st.decodeE ty').isSome
    | .let_b ty v b ty' v' y => fun s => FrameRegs1 t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.letE ty v b) ∧ MidOK x t.regs.r14.toBitVec y ∧
        (∃ st1 st2, Run x ty (dep t) x.st st1 ty' ∧
          Run x v (dep t) st1 st2 v' ∧
          Run x b (dep t + 1) st2 y.st s.regs.rdi.toBitVec.toNat) ∧
        s.regs.r13.toBitVec.toNat = ty' + v' * 2 ^ 32 ∧ ty' < 2 ^ 32 ∧ v' < 2 ^ 32 ∧
        s.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (y.st.decodeE ty').isSome ∧ (y.st.decodeE v').isSome ∧
        dep t + 1 < satLbr
    | .proj => fun s => EntryRegs t s ∧
        ∃ sn i e, x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e)
    | .proj_xv sn i e => fun s => FrameRegs t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e) ∧ s.regs.rdi.toBitVec.toNat = e ∧
        lbrCut x.st e (dep t) = false ∧ ∃ j, x.st.viewE? e = some (.bvar j)
    | .proj_x sn i e y => fun s => FrameRegs t s ∧
        x.st.viewE? t.regs.rdi.toBitVec.toNat = some (.proj sn i e) ∧ MidOK x t.regs.r14.toBitVec y ∧
        Run x e (dep t) x.st y.st s.regs.rax.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat < 2 ^ 32
  mem
    | .entry => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .bvar => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .bin _ => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .lett => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .proj => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .app_g .. => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .app_gc .. => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .app_e .. => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .app_en .. => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .app_et .. => fun s => Satisfies (EntryMem V dm dd x R ra t s)
    | .app_fw _ _ y => fun s => Satisfies (AppMem dd x R ra t s y)
    | .app_av _ _ _ y => fun s => Satisfies (AppMem dd x R ra t s y)
    | .app_a _ _ _ y => fun s => Satisfies (AppMem dd x R ra t s y)
    | .app_t _ _ _ _ y => fun s => Satisfies (AppMem dd x R ra t s y)
    | .bin_tv .. => fun s => Satisfies (FrameMem dd x R ra t s (Mid.of x))
    | .bin_bv _ _ _ _ y => fun s => Satisfies (FrameMem dd x R ra t s y)
    | .proj_xv .. => fun s => Satisfies (FrameMem dd x R ra t s (Mid.of x))
    | .proj_x _ _ _ y => fun s => Satisfies (FrameMem dd x R ra t s y)
    | .bin_t _ _ _ y => fun s => Satisfies (FrameMem dd x R ra t s y)
    | .bin_b _ _ _ _ y => fun s => Satisfies (FrameMem dd x R ra t s y)
    | .let_t _ _ _ y => fun s => Satisfies (FrameMem dd x R ra t s y)
    | .let_v _ _ _ _ y => fun s => Satisfies (FrameMem dd x R ra t s y)
    | .let_b _ _ _ _ _ y => fun s => Satisfies (FrameMem dd x R ra t s y)
  meas
    | .entry => fun _ => 21
    | .app_g .. => fun _ => 20 | .app_gc .. => fun _ => 19 | .app_e .. => fun _ => 18 | .app_en .. => fun _ => 17 | .app_et .. => fun _ => 16 | .app_fw .. => fun _ => 18
    | .app_av .. => fun _ => 17 | .app_a .. => fun _ => 16 | .app_t .. => fun _ => 15
    | .bvar => fun _ => 19
    | .bin _ => fun _ => 19 | .bin_tv .. => fun _ => 18 | .bin_t .. => fun _ => 17 | .bin_bv .. => fun _ => 16
    | .bin_b .. => fun _ => 15
    | .lett => fun _ => 19 | .let_t .. => fun _ => 18 | .let_v .. => fun _ => 17 | .let_b .. => fun _ => 16
    | .proj => fun _ => 19 | .proj_xv .. => fun _ => 18 | .proj_x .. => fun _ => 17

/-! ## The contract's fields in rewriting form -/

theorem goPC_pre (V : Tables2) (dm dd : Nat) (x : GoPArgs V) (t : MachineData) :
    (goPC V dm dd).pre x t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ PlainCells t.regs.r14.toBitVec x x.gen x.ws x.c48 := rfl

theorem goPC_post (V : Tables2) (dm dd : Nat) (x : GoPArgs V) (t s : MachineData) :
    (goPC V dm dd).post x t s = (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64), ∃∗ c' : BitVec 64,
    ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ (x.mi = true → MemoInv x.q x.args x.vs.length st' gen' ws') ∧ StampsLe gen' ws' ∧
      c' = x.c48 ∧ (false = true → gen' = x.gen) ∧ (false = false → Shut x.st x.args → gen' = x.gen ∧ ws' = x.ws)⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      PlainCells t.regs.r14.toBitVec x gen' ws' c')) := rfl

omit [XHost] in
theorem sat_open6 {α β γ δ ε ζ : Type} {A F : SepProp} {φ : α → β → γ → δ → ε → ζ → Prop}
    {C : α → β → γ → δ → ε → ζ → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ∃∗ f, ⌜φ a b c d e f⌝ ∗ C a b c d e f) ∗ F)) :
    ∃ a b c d e f, φ a b c d e f ∧ m ⊨ A ∗ (C a b c d e f ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, d, e, f, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c d e f⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, d, e, f, hh.1, h, hh.2, hk⟩

/-- Opening `goPC`'s post (six witnesses) under `wpS`. -/
theorem wpS_open6 {α β γ δ ε ζ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {φ : α → β → γ → δ → ε → ζ → Prop}
    {C : α → β → γ → δ → ε → ζ → SepProp}
    (h : ∀ a b c d e f, φ a b c d e f → wpS p Q E s (Satisfies (A ∗ (C a b c d e f ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ∃∗ e, ∃∗ f, ⌜φ a b c d e f⌝ ∗ C a b c d e f) ∗ F))) :=
  fun m hm => let ⟨a, b, c, d, e, f, hφ, hm'⟩ := sat_open6 hm; h a b c d e f hφ m hm'

/-! ## Ends and returns -/

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem exh_out {V : Tables2} {dm dd : Nat} {x : GoPArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) :
    (goPC V dm dd).Outcome dd x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨rfl, h14, h15, hdf, hkept⟩, hm⟩

theorem ret_out {V : Tables2} {dm dd : Nat} (hdd : dd < 2 ^ 64) {x : GoPArgs V} {R : SepProp} {ra : Int64}
    {t st : MachineData} (y : Mid V)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (st.regs.rax.toBitVec.toNat, { st := y.st }))
    (hy : MidOK x t.regs.r14.toBitVec y)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (MidCells t.regs.r15.toBitVec t.regs.r14.toBitVec x y ∗ R)) :
    (goPC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right
    (sepConj_mono_left ?_))) hm
  rw [goPC_post]
  exact Entails.sepExists_right y.st (Entails.sepExists_right y.img (Entails.sepExists_right y.vi
    (Entails.sepExists_right y.gen (Entails.sepExists_right y.ws (Entails.sepExists_right y.c48
      (SepProp.pure_intro ⟨hrun, hy.ok, hy.vok, hy.vacc, hy.grow, hy.wl, hy.mi, hy.sl, hy.c48,
        fun h => absurd h (by decide), fun _ => hy.still⟩))))))

/-! ## The facts of the ghost that the walk does not change; a child's call -/

structure XOK {V : Tables2} (dm : Nat) (x : GoPArgs V) : Prop where
  kn : x.k ≤ x.vs.length
  top : 4 * x.vs.length ≤ x.top.toNat
  wb : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64
  lim : 48 + dm ≤ x.lim.toNat
  q : x.q = Rest.none

theorem XOK.of_args {V : Tables2} {dm : Nat} {dd : Nat} {x : GoPArgs V} {t : MachineData}
    (h : (goPC V dm dd).args x t) : XOK dm x := by
  obtain ⟨⟨-, -, -, hkn, -, -, htop, -, -, -, -, -, hwb, -, -, -, hlim, -, -, hr⟩, -⟩ := h
  exact ⟨hkn, htop, hwb, hlim, hr.1 rfl⟩

theorem MidOK.init {V : Tables2} {dm dd : Nat} {x : GoPArgs V} {t : MachineData}
    (h : (goPC V dm dd).args x t) (ha : (goPC V dm dd).acc x t) :
    MidOK x t.regs.r14.toBitVec (Mid.of x) := by
  obtain ⟨⟨hok, hvok, hAD, -, -, -, -, -, -, -, -, hwl, -, -, hmi, hsl, -, -, -⟩, -⟩ := h
  exact ⟨hok, hvok, ha.2.1, Grow2.refl _, hwl, hmi, hsl, Ext.refl _, hAD, rfl, hAD, fun _ => ⟨rfl, rfl⟩⟩

/-- The arguments of a child's walk (same `mi`), at the call's entry `u` (depth in `u.rbp`); the child fits there (`hf`) and has its
room (`hcl`). -/
theorem child_args {V : Tables2} {dm dd' : Nat} {x : GoPArgs V} (hx : XOK dm x) {S : BitVec 64} {y : Mid V}
    (hy : MidOK x S y) {Ec : Expr} {u : MachineData}
    (hdi : u.regs.rdi.toBitVec.toNat < 2 ^ 32) (hdec : y.st.decodeE u.regs.rdi.toBitVec.toNat = some Ec)
    (hbp : u.regs.rbp.toBitVec.toNat < satLbr)
    (hcut : lbrCut y.st u.regs.rdi.toBitVec.toNat u.regs.rbp.toBitVec.toNat = false)
    (hst : x.lim.toNat ≤ u.regs.rsp.toBitVec.toNat → u.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd' + x.lim.toNat)
    (hf : Fit x u.regs.rbp.toBitVec.toNat Ec)
    (hcl : ClassRoom dm dd' u.regs.rsp.toBitVec.toNat y.img.us u.regs.rdi.toBitVec.toNat) (h12 : u.regs.r12.toBitVec = x.top + u.regs.rbp.toBitVec * 4#64) :
    (goPC V dm dd').args (child x y Ec) u := by
  obtain ⟨b, hb, hE, hs⟩ := hf
  dsimp only [goPC, goMC, child]
  exact ⟨⟨hy.ok, hy.vok, hy.ad, hx.kn, fun h => absurd h (by decide), fun h => absurd h (by decide), hx.top, hdi,
    hdec, hbp, hcut, hy.wl, hx.wb, fun h => absurd h (by decide), hy.mi, hy.sl, hx.lim, hst,
    fun h => absurd h (by decide), RestOK.of_none hx.q _ _ _ _⟩, ⟨b, hb, hE, hs.ext hy.ad0 hy.ext⟩, hcl, h12⟩

/-- The access facts of a child's walk. -/
theorem child_acc {V : Tables2} {dm dd' : Nat} {x : GoPArgs V} {y : Mid V} {u : MachineData} {Ec : Expr}
    (hy : MidOK x u.regs.r14.toBitVec y) (hsa : StoreAcc2 u.regs.r15.toBitVec u.regs.r14.toBitVec x.img)
    (hwT : WrOK x.wbase (8 * aWords)) (hrA : RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length)) :
    (goPC V dm dd').acc (child x y Ec) u := by
  dsimp only [goPC, goMC, child]
  exact ⟨hsa.of_grow hy.grow, hy.vacc, hwT, hrA⟩

/-- **After a child's walk**: the state after it is a state between children, the child's run is the model's
`enter`, its answer is a handle that decodes; the cell 3840 is the entry's value. -/
theorem child_post {V : Tables2} {x : GoPArgs V} (hkn : x.k ≤ x.vs.length) {S : BitVec 64} {y : Mid V}
    (hy : MidOK x S y) {c d : Nat} {Ec : Expr} (hdec : y.st.decodeE c = some Ec) (hdl : d < satLbr)
    (hcut : lbrCut y.st c d = false) {st' : Store} {img' : StoreImg2} {vi' : V.Img} {gen' : BitVec 32}
    {ws' : List (BitVec 64)} {c' : BitVec 64} {r : Nat} {P : Prop}
    (hφ : instRevGoF2 memoNever x.args x.vs.length x.k c d { st := y.st } = some (r, { st := st' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow2 y.img img' ∧ ws'.length = aWords ∧
      (x.mi = true → MemoInv x.q x.args x.vs.length st' gen' ws') ∧ StampsLe gen' ws' ∧
      c' = y.c48 ∧ P ∧ (True → Shut y.st x.args → gen' = y.gen ∧ ws' = y.ws)) :
    MidOK x S ⟨st', img', vi', gen', ws', c'⟩ ∧ Run x c d y.st st' r ∧ r < 2 ^ 32 ∧ (st'.decodeE r).isSome ∧
      Ext y.st st' := by
  obtain ⟨hrun, hok, hvok, hva, hgr, hwl, hmi, hsl, hc, -, hst⟩ := hφ
  obtain ⟨hwf, hx, had, hd⟩ := run_spec (by rw [args_size]; exact Nat.le_refl _) hkn hdl hcut hy.ok.wf hy.ad hdec hrun
  have hc' : c' = x.c48 := hc.trans hy.c48
  have hst' : Shut x.st x.args → gen' = x.gen ∧ ws' = x.ws := fun h =>
    have h1 := hst trivial (h.grow hy.ad0 hy.ext)
    have h2 := hy.still h
    ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  refine ⟨⟨hok, hvok, hva, Grow2.trans hy.grow hgr, hwl, hmi, hsl, hy.ext.trans hx, had, hc', hy.ad0, hst'⟩, ?_,
    handle_lt32 hwf hd, by rw [hd]; rfl, hx⟩
  show instRevEnterF2 memoNever x.args x.vs.length x.k c d { st := y.st } = some (r, { st := st' })
  rw [enter_go hcut]; exact hrun

/-- A child's run when the child is cut: its own handle, the store unchanged. -/
theorem child_cut {V : Tables2} {x : GoPArgs V} {c d : Nat} {st : Store} (hcut : lbrCut st c d = true) :
    Run x c d st st c := enter_cut hcut

/-- A maker's step on the state between children: the store and image move, the rest stays. -/
theorem MidOK.step {V : Tables2} {x : GoPArgs V} {S : BitVec 64} {y : Mid V} (hy : MidOK x S y)
    {st' : Store} {img' : StoreImg2} {vi' : V.Img} (hok' : StoreImgOK2 st' img') (hvok : V.ok st' img' vi')
    (hva : V.acc S vi') (hgr : Grow2 y.img img') (_hwf' : st'.WF) (hxt : Ext y.st st') :
    MidOK x S ⟨st', img', vi', y.gen, y.ws, y.c48⟩ :=
  ⟨hok', hvok, hva, Grow2.trans hy.grow hgr, hy.wl,
    fun h => memo_ext (by rw [args_size]; exact Nat.le_refl _) hy.ok.wf2 hok'.wf2 hy.ad hxt (hy.mi h), hy.sl,
    hy.ext.trans hxt, ArgsDec.ext hy.ad hxt, hy.c48, hy.ad0, hy.still⟩

/-- **A return through a compound frame** (`popq %r13; popq %rbp; popq %rbx; retq`): the three pushed words and
the room below them give back the entry's room. -/
theorem ret_frame {V : Tables2} {dm dd : Nat} (hdd : dd < 2 ^ 64) (h24 : 24 ≤ dd) {x : GoPArgs V} {R : SepProp}
    {ra : Int64} {t st : MachineData} (y : Mid V) {r : BitVec 64} (hr : t.regs.rsp.toBitVec = r + 24#64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (st.regs.rax.toBitVec.toNat, { st := y.st }))
    (hy : MidOK x t.regs.r14.toBitVec y)
    (hm : st.dmem ⊨ (r ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - BitVec.ofNat 64 (dd - 8 - 8 - 8)) (dd - 8 - 8 - 8) ∗
      ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗
      (MidCells t.regs.r15.toBitVec t.regs.r14.toBitVec x y ∗ R)) :
    (goPC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine ret_out hdd y hrsp hdf hsaved hkept hrun hy ?_
  rw [hr]
  refine Satisfies.mono ?_ hm
  refine entails_trans (Entails.of_eq (Q := ((r ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (r - BitVec.ofNat 64 (dd - 8 - 8 - 8)) (dd - 8 - 8 - 8) ∗
      ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec)) ∗
      (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ (MidCells t.regs.r15.toBitVec t.regs.r14.toBitVec x y ∗ R)))) ?_
  refine entails_trans (sepConj_mono_left (frame_fold' h24 hdd _ _ _)) ?_
  exact Entails.of_eq

/-- **A return through the application frame** (`popq %rbx; retq`): the pushed word and the room below it give
back the entry's room. -/
theorem ret_app {V : Tables2} {dm dd : Nat} (hdd : dd < 2 ^ 64) (h8 : 8 ≤ dd) {x : GoPArgs V} {R : SepProp}
    {ra : Int64} {t st : MachineData} (y : Mid V) {r c : BitVec 64} (hr : t.regs.rsp.toBitVec = r + 8#64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hrun : instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (st.regs.rax.toBitVec.toNat, { st := y.st }))
    (hy : MidOK x t.regs.r14.toBitVec y)
    (hm : st.dmem ⊨ (r ↦₆₄ c) ∗ memRegion (r - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗ ((r + 8#64) ↦₆₄ ra.toBitVec) ∗
      (MidCells t.regs.r15.toBitVec t.regs.r14.toBitVec x y ∗ R)) :
    (goPC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine ret_out hdd y hrsp hdf hsaved hkept hrun hy ?_
  rw [hr]
  refine Satisfies.mono ?_ hm
  refine entails_trans (Entails.of_eq (Q := ((r ↦₆₄ c) ∗ memRegion (r - BitVec.ofNat 64 (dd - 8)) (dd - 8)) ∗
    (((r + 8#64) ↦₆₄ ra.toBitVec) ∗ (MidCells t.regs.r15.toBitVec t.regs.r14.toBitVec x y ∗ R)))) ?_
  refine entails_trans (sepConj_mono_left (re_fold h8 hdd c)) ?_
  exact Entails.of_eq

end ConLecheX86.F2.Prove.Walk.GoP

import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.CallSet
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Run
import ConLecheX86.Hand.Prove.Lpu.Call
import ConLecheX86.Hand.Prove.Lpu.Cuts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tWords uidx)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

/-- The ghost of a call: the resolve walk's, and the masks' region. -/
structure NArgs where
  r : RArgs
  R : BitVec 64
  U : Handle → Option (List Handle)
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)

/-- What a run changes. -/
structure NSt where
  vis : HSet
  us : List (BitVec 32)
  D : List Handle
  dw : List (BitVec 32)
  ws : List (BitVec 64)

/-- What a call finds. -/
def NArgs.st0 (x : NArgs) : NSt := ⟨x.r.vis, x.r.us, x.D, x.dw, x.ws⟩

/-- The ghost of a call for the handle `c` from the state `v`. -/
def NArgs.at (x : NArgs) (v : NSt) (c : Handle) : NArgs := { x with r := { x.r with h := c, vis := v.vis, us := v.us }, D := v.D, dw := v.dw, ws := v.ws }

/-- The mask walk's ghost of a call for `c` from the state `v`, with the machine's `S` and `B`. -/
def NArgs.lp (x : NArgs) (S B : BitVec 64) (v : NSt) (c : Handle) : UArgs :=
  ⟨S, B, { x.r.st with res := v.vis }, v.us, x.R, x.U, v.D, v.dw, v.ws, x.r.lo, x.r.lim, c⟩

/-- **The state `v` is one of the walk's**: the arena stands for the store with the marks `v.vis`, only F_NRES bits were cleared,
the dictionary grew, and the kept masks say what they say. -/
structure Good (x : NArgs) (v : NSt) : Prop where
  ar : ArenaOK2 { x.r.st with res := v.vis } v.us
  fr : FreshW x.r.st x.r.us v.us
  grow : x.D <+: v.D
  dict : DictOK v.D v.dw
  len : v.ws.length = tWords
  inv : LpInvU x.r.st x.U v.D v.ws

/-- The cells of a call at the state `v`, with the stack area below `p`. -/
def NCells (B S : BitVec 64) (x : NArgs) (v : NSt) (p : BitVec 64) : SepProp :=
  rwCells B S x.r v.us p ∗ RCells x.R v.D v.dw v.ws

variable [XHost]

/-- The facts of the ghost and of the registers `r14`, `r15`, `rbx` that no call changes. -/
structure Fix (x : NArgs) (S B : BitVec 64) : Prop where
  wf : x.r.st.WF2
  name : NameOK x.r.st x.r.V x.r.us
  l0 : x.r.lit.getLsbD 0 = x.r.lN
  l1 : (x.r.lit.getLsbD 1, x.r.lit.getLsbD 2) = x.r.lS
  used : UsedSpec x.r.st x.U
  lim : x.r.lo.toNat + 80 ≤ x.r.lim.toNat
  rtop : x.R.toNat + tOff.toNat + 8 * tWords ≤ 2 ^ 64
  wrB : RdOK B (4 * x.r.us.length)
  rdS : RdOK S 4096
  wrR : WrOK x.R 260
  wrT : WrOK (x.R + tOff) (8 * tWords)
  kw : ConLecheX86.Prove.Store.KeptWr B x.r.st

/-- **What the walk has done** where a constant is missing: the return cell holds its value. -/
def NGot (x : NArgs) (b : Bool) (R : SepProp) (ra : Int64) (t s : MachineData) (v : NSt) : Prop :=
  RwRes x.r b v.vis ∧ Good x v ∧ s.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R)

/-- The run stands where a constant was found missing: `rsp` will be `p`. -/
def AtMissing (p : BitVec 64) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "res_walk_set__no" ∧ st.data.regs.rdx.toBitVec = p) ∨ (st.pc = Kraken.Labels.label! "names_consts_go__missing" ∧ st.data.regs.r13.toBitVec = p)

/-- **Where a run of `names_consts_go` or `names_consts_child` stops.** -/
def NOut (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧ Kraken.X64.SysV.SavedRegs t st.data ∧ st.data.df = false ∧
      ∃ v, Claim v.D (x.U x.r.h) st.data.regs.rax.toBitVec ∧ RwRes x.r true v.vis ∧ Good x v ∧
        st.data.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R)) ∨
  (AtMissing t.regs.r13.toBitVec st ∧ Kraken.X64.SysV.SavedRegs t st.data ∧ st.data.df = false ∧ ∃ v, NGot x false R ra t st.data v) ∨
  (GiveUpAt t.noMem st.pc st.data.noMem ∧ st.pc = Kraken.Labels.label! "cl_exhausted" ∧ st.data.dmem ⊨ anyHeap ∗ R)

/-- What a call is given. -/
structure NPre (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Prop where
  fix : Fix x t.regs.r14.toBitVec t.regs.r15.toBitVec
  good : Good x x.st0
  rbx : t.regs.rbx.toBitVec = x.R
  rdi : t.regs.rdi.toBitVec.toNat = x.r.h
  dec : (x.r.st.decodeE x.r.h).isSome = true
  area : StackArea x.r.lo t.regs.rsp.toBitVec
  room : x.r.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  df : t.df = false
  mem : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.st0 t.regs.rsp.toBitVec ∗ R)

/-- **Every call of `names_consts_go` on a handle below `n`.** -/
def GoRuns (n : Nat) : Prop :=
  ∀ (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData), x.r.h < n → NPre x R ra t → x.r.st.hasLP x.r.h = true → x.r.vis.contains x.r.h = false →
    Runs (Kraken.Labels.label! "names_consts_go") t (NOut x R ra t)

/-- **Every call of `names_consts_child` on a handle below `n`.** -/
def ChildRuns (n : Nat) : Prop :=
  ∀ (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData), x.r.h < n → NPre x R ra t →
    Runs (Kraken.Labels.label! "names_consts_child") t (NOut x R ra t)

/-! ## The states -/

omit [XHost] in
theorem Good.trans {x : NArgs} {v w : NSt} {c : Handle} (h1 : Good x v) (h2 : Good (x.at v c) w) : Good x w :=
  ⟨h2.ar, h1.fr.trans h2.fr, h1.grow.trans h2.grow, h2.dict, h2.len, h2.inv⟩

omit [XHost] in
/-- A state is a call's own beginning. -/
theorem Good.at {x : NArgs} {v : NSt} (h : Good x v) (c : Handle) : Good (x.at v c) (x.at v c).st0 :=
  ⟨h.ar, FreshW.refl _ _, List.prefix_rfl, h.dict, h.len, h.inv⟩

omit [XHost] in
theorem Good.nodup {x : NArgs} {v : NSt} (h : Good x v) : v.D.Nodup := h.inv.2.1

theorem Fix.at {x : NArgs} {S B : BitVec 64} {v : NSt} (h : Fix x S B) (hv : Good x v) (c : Handle) : Fix (x.at v c) S B :=
  { h with name := NameOK.fresh h.name hv.fr h.wf, wrB := by show RdOK B (4 * v.us.length); rw [hv.fr.1]; exact h.wrB }

omit [XHost] in
theorem ac5 (A L T M C : SepProp) : ((A ∗ (L ∗ (T ∗ M))) ∗ C) = ((A ∗ (L ∗ (C ∗ M))) ∗ T) := by
  ac_rfl

omit [XHost] in
/-- The cells of the mask walk are these without the literals' word. -/
theorem ncells_lp {x : NArgs} {B S : BitVec 64} {v : NSt} {c : Handle} {p : BitVec 64} {D : List Handle} {dw : List (BitVec 32)} {ws : List (BitVec 64)} :
    NCells B S x { v with D := D, dw := dw, ws := ws } p = UCells (x.lp S B v c) D dw ws p ∗ ((S + 704#64) ↦₆₄ x.r.lit) := by
  unfold NCells rwCells UCells NArgs.lp
  exact ac5 _ _ _ _ _

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

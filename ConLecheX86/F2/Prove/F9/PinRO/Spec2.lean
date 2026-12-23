import ConLecheX86.F2.Prove.F9.PinEqSpec2
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (tagL tagL_of_view tagE tagE_of_view decodeL_succ_view decodeL_two_view
  decodeL_param_view decodeLList_getElem decodeE_fvar_view decodeE_sort_view decodeE_const_view decodeE_two_view
  exitS_tail)
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open SepProp

namespace ConLecheX86.F2.Prove.F9.PinEq.RO
open_if_ns ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

/-- The handles `hs` as read-only u32 cells at `L` (the cells' list existential; `RdOK` is the contract's). -/
def LrRO (L : BitVec 64) (hs : List Handle) : SepProp :=
  ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = hs⌝ ∗ (L ↦₃₂ᵣ* vs)

theorem map_toNat_inj : ∀ {ws vs : List (BitVec 32)}, ws.map BitVec.toNat = vs.map BitVec.toNat → ws = vs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, map_toNat_inj h.2]

/-- The cell `j` of the list, zero-extended, is the handle `hs[j]`. -/
theorem getD_of_map {vs : List (BitVec 32)} {hs : List Handle} (hv : vs.map BitVec.toNat = hs) {j : Nat}
    (hj : j < hs.length) : (BitVec.setWidth 64 (vs.getD j 0#32)).toNat = hs[j] := by
  subst hv
  have hj' : j < vs.length := by simpa using hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some, List.getElem_map,
    BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le vs[j].isLt (by decide))

/-- With the cells' list `vs` in hand, `LrRO L hs` IS the list `vs` at `L`. -/
theorem lrRO_eq {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)} (hv : vs.map BitVec.toNat = hs) :
    LrRO L hs = (L ↦₃₂ᵣ* vs) := by
  apply SepProp.Entails.antisymm
  · unfold LrRO
    refine sepExists_elim fun ws => ?_
    refine pure_elim fun hw => ?_
    have e : ws = vs := map_toNat_inj (hw.trans hv.symm)
    subst e
    exact entails_refl _
  · unfold LrRO
    exact entails_trans (pure_intro (P := L ↦₃₂ᵣ* vs) hv)
      (sepExists_intro (P := fun ws : List (BitVec 32) => ⌜ws.map BitVec.toNat = hs⌝ ∗ (L ↦₃₂ᵣ* ws)) vs)

/-! ## The map block's lists -/

structure MapOK (st : Store) (hs : List (BitVec 32)) (_lw : List (BitVec 64)) (aP _oR : Nat)
    (lp lr : List Handle) (np nr : List Name) : Prop where
  lpv : ∀ j (hj : j < lp.length), (hs.getD (aP + j) 0#32).toNat = lp[j]
  lp_in : aP + lp.length ≤ hs.length
  hs_lt : hs.length < 2 ^ 60
  len : lr.length = lp.length
  npv : lp.mapM st.decodeN = some np
  nrv : lr.mapM st.decodeN = some nr

/-! ## The contract -/

def PCells {α : Type} (x : PArgs α) (rsp : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 8192#64) ↦₃₂* x.hs) ∗ LrRO (x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) x.lr ∗
    ((x.S + 56#64) ↦₆₄ x.lim) ∗
    (x.M ↦₆₄ BitVec.ofNat 64 x.lp.length) ∗
    ((x.M + 8#64) ↦₆₄ (x.S + 8192#64 + BitVec.ofNat 64 (4 * x.aP))) ∗
    ((x.M + 16#64) ↦₆₄ (x.lb + BitVec.ofNat 64 (8 * x.oR + 4))) ∗
    memRegion x.lo (rsp.toNat - x.lo.toNat)

variable [XHost]

/-- **Opening `LrRO` in a WP goal**: the cells `vs` and the handles they stand for. -/
theorem wpS_lrRO {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {L : BitVec 64} {hs : List Handle} (hP : P ⊢ LrRO L hs ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.map BitVec.toNat = hs →
      X86WP.wpS p Q E s (SepProp.Satisfies ((L ↦₃₂ᵣ* vs) ∗ F))) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono hP hm
  unfold LrRO at hm'
  rw [sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨vs, hvs⟩, hk⟩ := hm'
  dsimp only at hvs
  rw [sepConj_assoc, pure_sepConj] at hvs
  exact h vs hvs.1 m ⟨hh, hvs.2, hk⟩

def pinC {α : Type} (dec : Store → Handle → Option α) (f : Store → Handle → α → Bool)
    (sub : List Name → List Name → α → α) : Contract (PArgs α) where
  pre x t := PCells x t.regs.rsp.toBitVec
  args x t :=
    t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rdx.toBitVec = x.M ∧
    t.regs.rdi.toBitVec.toNat = x.r ∧ t.regs.rsi.toBitVec.toNat = x.p ∧
    x.st.WF2 ∧ ArenaOK2 x.st x.us ∧ MapOK x.st x.hs x.lw x.aP x.oR x.lp x.lr x.np x.nr ∧
    dec x.st x.r = some x.er ∧ dec x.st x.p = some x.ep ∧ x.lo.toNat + 48 ≤ x.lim.toNat
  post x t _ := PCells x t.regs.rsp.toBitVec
  res x t s := s.regs.rax.toBitVec = (if f x.st x.r (sub x.np x.nr x.ep) then 1#64 else 0#64) ∧ Untouched t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := X86WP.RdOK x.B (4 * x.us.length) ∧ X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
    X86WP.RdOK (x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) (4 * x.lr.length) ∧ X86WP.RdOK (x.S + 56#64) 8 ∧
    X86WP.RdOK x.M 24 ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for pin handles below `n` (the induction on the pin term). -/
def pinBelow {α : Type} (dec : Store → Handle → Option α) (f : Store → Handle → α → Bool)
    (sub : List Name → List Name → α → α) (n : Nat) : Contract (PArgs α) :=
  { pinC dec f sub with args := fun x t => (pinC dec f sub).args x t ∧ x.p < n }

abbrev eqlC : Contract (PArgs Level) := pinC Store.decodeL Store.pinEqL subL
abbrev eqllC : Contract (PArgs (List Level)) := pinC Store.decodeLs Store.pinEqLs subLs
abbrev eqeC : Contract (PArgs Expr) := pinC Store.decodeE Store.pinEqE subE

omit [XHost] in
theorem pcells_def {α : Type} (x : PArgs α) (rsp : BitVec 64) : PCells x rsp =
    (X86WP.Heap.pointsToWords32 x.B x.us ∗ ((x.S + 8192#64) ↦₃₂* x.hs) ∗ LrRO (x.lb + BitVec.ofNat 64 (8 * x.oR + 4)) x.lr ∗
      ((x.S + 56#64) ↦₆₄ x.lim) ∗
      (x.M ↦₆₄ BitVec.ofNat 64 x.lp.length) ∗
      ((x.M + 8#64) ↦₆₄ (x.S + 8192#64 + BitVec.ofNat 64 (4 * x.aP))) ∗
      ((x.M + 16#64) ↦₆₄ (x.lb + BitVec.ofNat 64 (8 * x.oR + 4))) ∗
      memRegion x.lo (rsp.toNat - x.lo.toNat)) := rfl

theorem pinC_pre {α : Type} (dec : Store → Handle → Option α) (f : Store → Handle → α → Bool)
    (sub : List Name → List Name → α → α) (x : PArgs α) (t : MachineData) :
    (pinC dec f sub).pre x t = PCells x t.regs.rsp.toBitVec := rfl

omit [XHost] in
theorem pcells_re {α β : Type} (x : PArgs α) (r p : Handle) (er ep : β) :
    PCells (x.re r p er ep) = PCells x := rfl

/-! ## The ends of the regions: a return, a give-up, a tail jump over a contract -/

section helper
variable {α : Type} {dec : Store → Handle → Option α} {f : Store → Handle → α → Bool}
  {sub : List Name → List Name → α → α}

end helper

end ConLecheX86.F2.Prove.F9.PinEq.RO

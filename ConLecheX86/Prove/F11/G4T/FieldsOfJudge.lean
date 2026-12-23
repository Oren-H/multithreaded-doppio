import ConLecheX86.Prove.F11.G4T.FieldsOf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T.FieldsOf.Judge

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T.FieldsOf
open ConLecheX86.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)

/-! ## The model: an ordinary field -/

section Model

variable {I : IndCtx RState}

/-- The prefix after an ordinary field (`classFieldsOf`'s first arm, `cf_ord`). -/
theorem prefix_ord {p : BlockShape} {ihs : List (Nat × Nat)} {fvs : List Handle} {σ0 σ σ' : RState} {i : Nat}
    {ks : List ClassField} {w : Handle} (hP : @Prefix I p ihs fvs σ0 i ks σ) (hi : i < fvs.length)
    (hw : @fvarTypeD RState I (fvs.getD i 0) σ = .ok (w, σ))
    (ho : @nestOcc RState I p.memberNames 0 0 w σ = .ok (false, σ'))
    (hh : (ihs.filter (·.1 == i)).length = 0) :
    @Prefix I p ihs fvs σ0 (i + 1) (ks ++ [.ordinary]) σ' := by
  refine prefix_step .ordinary hi hP ?_
  intro rest σ'' hr
  have hw' : @fvarTypeD RState I fvs[i] σ = .ok (w, σ) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hw; exact hw
  exact cf_ord hw' ho hh hr

end Model

/-- One more kind, ordinary. -/
theorem kindsOK_ord {ks : List ClassField} (h : KindsOK ks) : KindsOK (ks ++ [.ordinary]) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · rw [List.mem_singleton.1 hc]; exact True.intro

theorem occ_of_ne {r : BitVec 64} {o : Bool} (h : r.toNat = o.toNat) (hne : BitVec.setWidth 32 r ≠ 0#32) :
    o = true := by
  cases o with
  | true => rfl
  | false =>
    exfalso; apply hne
    have : r = 0#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    rw [this]; decide

theorem occ_of_eq {r : BitVec 64} {o : Bool} (h : r.toNat = o.toNat) (he : BitVec.setWidth 32 r = 0#32) :
    o = false := by
  cases o with
  | false => rfl
  | true =>
    exfalso
    have : r = 1#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
    rw [this] at he; exact absurd he (by decide)

/-- The KIND cell of field `i` (two u32 halves) and the rest of the KIND room. -/
theorem kind_cell_split (rt : BitVec 64) (i m : Nat) (hi : i < m) (hm : rt.toNat + 8 * m < 2 ^ 64) :
    memRegion (rt + BitVec.ofNat 64 (8 * i)) (8 * (m - i)) =
      memRegion (rt + BitVec.ofNat 64 (8 * i)) 4 ∗ memRegion (rt + BitVec.ofNat 64 (8 * i) + 4#64) 4 ∗
        memRegion (rt + BitVec.ofNat 64 (8 * (i + 1))) (8 * (m - (i + 1))) := by
  rw [split4' (a := rt + BitVec.ofNat 64 (8 * i)) (n := 8 * (m - i)) (by omega) (by omega),
    split4' (a := rt + BitVec.ofNat 64 (8 * i) + 4#64) (n := 8 * (m - i) - 4) (by omega) (by omega)]
  have e : rt + BitVec.ofNat 64 (8 * i) + 4#64 + 4#64 = rt + BitVec.ofNat 64 (8 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have := rt.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, show 8 * (m - i) - 4 - 4 = 8 * (m - (i + 1)) by omega]

/-- The KIND words after an ordinary field: the two zero halves at `rt + 8 |ks|`. -/
theorem kinds_ord (rt : BitVec 64) (ks : List ClassField) :
    X86WP.Heap.pointsToWords32 rt (Env.Halves.halves ((ks ++ [ClassField.ordinary]).map kindWord)) =
      X86WP.Heap.pointsToWords32 rt (Env.Halves.halves (ks.map kindWord)) ∗
        ((rt + BitVec.ofNat 64 (8 * ks.length)) ↦₃₂ 0#32) ∗
        ((rt + BitVec.ofNat 64 (8 * ks.length) + 4#64) ↦₃₂ 0#32) := by
  rw [kinds_snoc, kind_ord_lo, kind_ord_hi]

/-! ## The loop's facts after an ordinary field -/

section Loop

variable [XHost] (T : TierI)

end Loop

/-! ## The region `judge` -/

section Region

variable [XHost] (T : TierI)

end Region

end ConLecheX86.Prove.F11.G4T.FieldsOf.Judge

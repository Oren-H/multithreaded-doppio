import ConLecheX86.Prove.F11.G4T.FormerTy

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.FSpec ConLecheX86.Prove.F11.G4T.FCallees ConLecheX86.Prove.F11.G4T.CtorAt
open ConLecheX86.Prove.F11.Leaf (EnvLink instLPXK ilpSig ILA KsLoc famTeleXK ftSig FTA IbFrom IbFromAcc
  EnvListAt)
open ConLecheX86.Prove.Env (envFindC FindArgs EnvImg EnvCells CRecAt CRecOK)

namespace ConLecheX86.Prove.F11.G4T.FormerTy


variable [XHost] (T : TierI)

/-! ## The IND CREC `env_find` hands back, its word list in front -/

section Crec

open ConLecheX86.Prove.Env (EnvRep EnvAcc ListAt KindAt)

omit [XHost] in
/-- Kind byte 4: an IND record. -/
theorem kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : KindAt ws lim o c)
    (h4 : ConLecheX86.Prove.Store.fld (ws.getD o 0) 0 8 = 4) : ∃ cv caps, c = .indInfo cv caps := by
  cases c with
  | indInfo cv caps => exact ⟨cv, caps, rfl⟩
  | axiomInfo _ => simp only [KindAt] at h; omega
  | thmInfo _ => simp only [KindAt] at h; omega
  | defnInfo _ _ _ => simp only [KindAt] at h; have := h.1; omega
  | ctorInfo _ _ _ _ => simp only [KindAt] at h; have := h.1; omega
  | recInfo _ _ _ _ _ => simp only [KindAt] at h; have := h.1; omega

omit [XHost] in
theorem fld0_8 (w : BitVec 64) : ConLecheX86.Prove.Store.fld w 0 8 = (w.setWidth 8).toNat := by
  simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one, BitVec.toNat_setWidth]

end Crec

omit [XHost] in
theorem ibFrom_of_room [XHost] {S rb rt rl : BitVec 64} (h : IbRoomOK rb rt rl) :
    IbRoom S rb rt rl ⊢ IbFrom S rb rl rt := by
  unfold IbFrom
  refine Entails.sepExists_right rt (Entails.pure_right ⟨h, Nat.le_refl _⟩ ?_)
  rw [Nat.sub_self, memRegion_zero, sepConj_emp]
  exact Entails.refl _

/-- `ib_family_telescope`'s room handed back (`IbFrom`), opened: some top `top ≥ fl`. -/
theorem wpS_openIb {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {K W MF : SepProp} {S rb rl fl : BitVec 64}
    (h : ∀ top, IbRoomOK rb top rl ∧ fl.toNat ≤ top.toNat →
      wpS p Q E s (Satisfies (K ∗ W ∗ (IbRoom S rb top rl ∗ memRegion fl (top.toNat - fl.toNat)) ∗ MF))) :
    wpS p Q E s (Satisfies (K ∗ W ∗ IbFrom S rb rl fl ∗ MF)) := fun m hm => by
  obtain ⟨hh0, hh, hk⟩ := hm
  simp only [IbFrom, sepExists_sepConj_left, sepExists_sepConj_right] at hh
  obtain ⟨top, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact h top hh.1 m ⟨hh0, hh.2, hk⟩

omit [XHost] in
theorem addr_A (B I : BitVec 64) (n : Nat) (hI : I.toNat = n) :
    B + I * 8#64 + 4#64 = B + BitVec.ofNat 64 (8 * n) + 4#64 := by
  congr 1; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hI]
  have := I.isLt; omega

end ConLecheX86.Prove.F11.G4T.FormerTy

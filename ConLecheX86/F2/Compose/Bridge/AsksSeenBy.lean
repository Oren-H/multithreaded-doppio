import ConLecheX86.F2.Compose.Bridge.AsksSeen
import ConLecheX86.F2.Compose.Bridge.KeptSeenBy
import ConLecheX86.F2.Prove.F7.AsksSeenBy

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Hand.Model.SeenBy (markOf markStays seenByAns seenByPut xSeenByH xSeenByH_run askSeenByH)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

theorem seenByAns_raised (b : Bool) (σ : RState) (h i : Nat) : seenByAns (raised b σ) h i = seenByAns σ h i := by cases b <;> rfl

theorem seenByPut_raised (b : Bool) (σ : RState) (h i : Nat) : seenByPut (raised b σ) h i = raised b (seenByPut σ h i) := by
  cases b
  · rfl
  · show (if σ.store.resBit h = true ∧ markStays σ h = false then σ.asked.xPut h _ else σ.asked) = RState.asked (if σ.store.resBit h = true ∧ markStays σ h = false then σ.xPut h _ else σ)
    by_cases hb : σ.store.resBit h = true ∧ markStays σ h = false
    · rw [ite_eq_left hb, ite_eq_left hb, xPut_asked]
    · rw [ite_eq_right hb, ite_eq_right hb]

theorem askSeenByH_run (h i : Nat) (σ : RState) :
    askSeenByH h i σ = .ok (seenByAns σ h i, seenByPut (raised (decide (seenByAns σ h i = 0)) σ) h i) := by
  rw [seenByPut_raised]
  show (if seenByAns σ h i = 0 then asks (pure (seenByAns σ h i)) else pure (seenByAns σ h i) : RM Nat) (seenByPut σ h i) = _
  by_cases h0 : seenByAns σ h i = 0
  · rw [ite_eq_left h0, decide_eq_true h0]; rfl
  · rw [ite_eq_right h0, decide_eq_false h0]; rfl

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {L2 : ConLecheX86.Model.Lim2} (hs : W.Stk)

include hs in
theorem asksSeenByK_of_meets {K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K} {A : AskEnv K F} (U : AskUp hs K F A)
    {ns : Nat} (hns : 72 ≤ ns) (h : ConLecheX86.F2.Prove.F7.AsksSeenBy.asC.Meets 72 (Kraken.Labels.label! "asks_seen_by")) :
    (ConLecheX86.F2.Prove.F7.rmC (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      { regs := fun σ (a : Handle × Nat) t => ConLecheX86.Prove.F7.Whnf.eRegs σ a.1 t ∧ t.regs.rsi.toBitVec.toNat = a.2,
        res := fun a _ s => s.regs.rax.toBitVec.toNat = a ∧ a ≤ 2, need := ns }
      (fun a _ _ => askSeenByH a.1 a.2) fuelTop).Meets 0 (Kraken.Labels.label! "asks_seen_by") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨⟨hdi, hlive⟩, hsi2⟩, hrep, -, -, -, hneed⟩ := hargs
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, -, hcap, hlt, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, hB, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, hrb, -, -, -, -⟩ := K.acc hka
  have hneed' : y.lo.toNat + ns ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨(⟨seenByArgs K y.x y.a.1 y.a.2, A.cnt y.x.kept⟩, y.lo),
    askFrame K F A y.S y.B y.x y.lim y.φ y.e emp, ?_,
    ⟨⟨hdi, hsi2, hlt, hcap, (K.krel hkept).x.ok⟩, show y.lo.toNat + 72 ≤ _ by lia⟩,
    ⟨⟨by rw [h15]; exact hB, by rw [h14]; exact hS, hm, hrb.1⟩, hstk⟩, ?_, fun _ _ => trivial,
    fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (((X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec (seenByArgs K y.x y.a.1 y.a.2).us ∗
        XCells t.noMem.regs.r14.toBitVec (seenByArgs K y.x y.a.1 y.a.2).t) ∗ ((t.noMem.regs.r14.toBitVec + 3768#64) ↦₆₄ A.cnt y.x.kept)) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, h15, pre_seen K y.S y.B y.x y.lim y.φ y.e, seenFrame_area, show y.x = raise hs false y.x from rfl, frame_raise hs U false]
    exact Entails.of_eq (by show _ ∗ (_ ∗ (((y.S + 3768#64) ↦₆₄ A.cnt y.x.kept) ∗ _)) = _; ac_rfl)
  · intro s
    let b := decide (seenByAns y.σ y.a.1 y.a.2 = 0)
    have hst : (raised b y.σ).store = y.σ.store := by cases b <;> rfl
    have ha0 : seenByArgs K (raise hs b y.x) y.a.1 y.a.2 = seenByArgs K y.x y.a.1 y.a.2 := by unfold seenByArgs; rw [raise_img, xi_raise hs U]
    obtain ⟨x', hrep', hgeo, hans, hpad, hcells⟩ := seenBy_next K (x := raise hs b y.x) (σ := raised b y.σ) y.a.1 y.a.2 (krep_raise hs b hrep)
      (by show ((raised b y.σ).store.viewE? y.a.1).isSome; rw [hst]; exact hlive)
    rw [ha0, seenByAns_raised] at hans
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Hand.Prove.Kept.XSeenBy.ans (seenByArgs K y.x y.a.1 y.a.2)⌝ ∗
        ((X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec (seenByArgs K y.x y.a.1 y.a.2).us ∗
          XCells t.noMem.regs.r14.toBitVec (ConLecheX86.Hand.Prove.Kept.XSeenBy.after (seenByArgs K y.x y.a.1 y.a.2))) ∗
          ((t.noMem.regs.r14.toBitVec + 3768#64) ↦₆₄ ConLecheX86.F2.Prove.F7.AsksSeenBy.cntA (ConLecheX86.Hand.Prove.Kept.XSeenBy.ans (seenByArgs K y.x y.a.1 y.a.2)) (A.cnt y.x.kept)))) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ askFrame K F A y.S y.B y.x y.lim y.φ y.e emp ⊢ _
    rw [h14, h15, sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    have hc : ConLecheX86.F2.Prove.F7.AsksSeenBy.cntA (ConLecheX86.Hand.Prove.Kept.XSeenBy.ans (seenByArgs K y.x y.a.1 y.a.2)) (A.cnt y.x.kept) =
        (if b then A.cnt y.x.kept + 1#64 else A.cnt y.x.kept) := by
      unfold ConLecheX86.F2.Prove.F7.AsksSeenBy.cntA
      rw [hans]
      by_cases h0 : seenByAns y.σ y.a.1 y.a.2 = 0
      · rw [ite_eq_left h0, show b = true from decide_eq_true h0]; rfl
      · rw [ite_eq_right h0, show b = false from decide_eq_false h0]; rfl
    refine Entails.sepExists_right (seenByAns y.σ y.a.1 y.a.2) (Entails.sepExists_right (seenByPut (raised b y.σ) y.a.1 y.a.2)
      (Entails.sepExists_right x' (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨askSeenByH_run y.a.1 y.a.2 y.σ, ⟨hr.trans hans, by rw [← hans]; exact seenBy_ans_le _⟩, hrep', kgeom_raise hs b hgeo,
      by rw [seenByPut_store, hst]; exact ext_refl _, Nat.le_refl _, by rw [hst, raise_img] at hpad; exact hpad⟩ ?_
    rw [hcells y.S y.B y.lim y.φ y.e, ha0, raise_img, frame_raise hs U b, hc]
    refine Entails.of_eq ?_
    unfold askFrame
    ac_rfl

end ConLecheX86.F2.Compose.Bridge.Kept

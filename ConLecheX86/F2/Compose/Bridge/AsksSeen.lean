import ConLecheX86.F2.Compose.Bridge.AskUp
import ConLecheX86.Hand.Prove.Kept.AsksSeenC
import ConLecheX86.Hand.Prove.F7.AsksC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Hand.Model.ProjLazy (seenAns seenPut xSeenH xSeenH_run askSeenH markMoves)
open ConLecheX86.Hand.Prove.Kept.AsksSeen (moved count asC)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

theorem seenAns_raised (b : Bool) (σ : RState) (h : Handle) : seenAns (raised b σ) h = seenAns σ h := by cases b <;> rfl

theorem xPut_asked (σ : RState) (h : Handle) (f : XRec → XRec) : σ.asked.xPut h f = (σ.xPut h f).asked := by
  unfold RState.xPut
  show (match σ.xrec[h]? with | some _ => _ | none => _) = RState.asked (match σ.xrec[h]? with | some _ => _ | none => _)
  cases σ.xrec[h]? with
  | some x => rfl
  | none =>
    show (if σ.xrec.size < 2 ^ σ.xLog / 2 ∧ σ.xrec.size + 1 < σ.xRecLim then _ else _) = RState.asked (if σ.xrec.size < 2 ^ σ.xLog / 2 ∧ σ.xrec.size + 1 < σ.xRecLim then _ else _)
    by_cases hc : σ.xrec.size < 2 ^ σ.xLog / 2 ∧ σ.xrec.size + 1 < σ.xRecLim
    · rw [ite_eq_left hc, ite_eq_left hc]; rfl
    · rw [ite_eq_right hc, ite_eq_right hc]

theorem seenPut_raised (b : Bool) (σ : RState) (h : Handle) : seenPut (raised b σ) h = raised b (seenPut σ h) := by
  cases b
  · rfl
  · show (if σ.store.resBit h then σ.asked.xPut h _ else σ.asked) = RState.asked (if σ.store.resBit h then σ.xPut h _ else σ)
    by_cases hb : σ.store.resBit h
    · rw [ite_eq_left hb, ite_eq_left hb, xPut_asked]
    · rw [ite_eq_right hb, ite_eq_right hb]

theorem askSeenH_run (h : Handle) (σ : RState) : askSeenH h σ = .ok (seenAns σ h, seenPut (raised (markMoves σ h) σ) h) := by
  rw [seenPut_raised]
  show (if markMoves σ h then asks (pure (seenAns σ h)) else pure (seenAns σ h) : RM Nat) (seenPut σ h) = _
  cases markMoves σ h <;> rfl

theorem moved_eq {s : RState} {t : ConLecheX86.Prove.Kept.XImg} (hr : ConLecheX86.Prove.Kept.XRel s t) {us : List (BitVec 32)} {h : Nat} (hh : h < 2 ^ 32)
    (hn : ConLecheX86.F2.Prove.Kept.nres us h = !s.store.resBit h) : moved ⟨us, t, h⟩ = markMoves s h := by
  unfold moved markMoves
  dsimp only
  rw [hn]
  cases hb : s.store.resBit h with
  | false => rfl
  | true =>
    have hok := hr.ok
    have hinv := hr.inv
    show (if t.slot (t.stop h) ≠ 0#64 then _ else _) = (match s.xrec[h]? with | some x => decide (x.seen ≠ 1) | none => _)
    by_cases hz : t.slot (t.stop h) = 0#64
    · have hsh : s.xrec[h]? = none := by rw [hr.map h hh, XImg.find_none_of_stop hz]; rfl
      have htop := hr.top
      have hiff : (t.count < t.limit ∧ t.top < t.rlim) ↔ (s.xrec.size < 2 ^ s.xLog / 2 ∧ s.xrec.size + 1 < s.xRecLim) := by
        rw [hr.size, ← hr.limit, ← hr.rlim]; lia
      rw [ite_eq_right (not_not_intro hz), hsh]
      exact decide_eq_decide.mpr hiff
    · have hsh : s.xrec[h]? = some (t.recOf (ConLecheX86.Prove.Kept.hi32 (t.slot (t.stop h)))) := by rw [hr.map h hh, hinv.find_of_stop hok hz]; rfl
      rw [ite_eq_left hz, hsh]; rfl

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {L2 : ConLecheX86.Model.Lim2} (hs : W.Stk)

include hs in
theorem asksSeenK_of_meets {K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K} {A : AskEnv K F} (U : AskUp hs K F A)
    {ns : Nat} (hns : 72 ≤ ns) (h : asC.Meets 72 (Kraken.Labels.label! "asks_seen")) :
    (ConLecheX86.Hand.Prove.F7.AsksC.asksSeenK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "asks_seen") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, -, -, -, hneed⟩ := hargs
  obtain ⟨hsi, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hne, -, hcap, hlt, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, hB, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, hrb, -, -, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hn : ConLecheX86.F2.Prove.Kept.nres y.x.img.us y.a = !y.σ.store.resBit y.a :=
    ConLecheX86.F2.Prove.Kept.nres_eq_res hsi
      (ConLecheX86.Link.decodeE_isSome_of_view hsi.wf2.toWF (Option.get_mem hlive))
  have hneed' : y.lo.toNat + ns ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨(⟨seenArgs K y.x y.a, A.cnt y.x.kept⟩, y.lo),
    askFrame K F A y.S y.B y.x y.lim y.φ y.e emp, ?_,
    ⟨⟨hdi, hlt, hcap, hkr.x.ok⟩, show y.lo.toNat + 72 ≤ _ by lia⟩,
    ⟨⟨by rw [h15]; exact hB, by rw [h14]; exact hS, hm, hrb.1⟩, hstk⟩, ?_, fun _ _ => trivial,
    fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (((X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec (seenArgs K y.x y.a).us ∗
        XCells t.noMem.regs.r14.toBitVec (seenArgs K y.x y.a).t) ∗ ((t.noMem.regs.r14.toBitVec + 3768#64) ↦₆₄ A.cnt y.x.kept)) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, h15, pre_seen K y.S y.B y.x y.lim y.φ y.e, seenFrame_area, show y.x = raise hs false y.x from rfl, frame_raise hs U false]
    exact Entails.of_eq (by show _ ∗ (_ ∗ (((y.S + 3768#64) ↦₆₄ A.cnt y.x.kept) ∗ _)) = _; ac_rfl)
  · intro s
    let b := markMoves y.σ y.a
    let y0 : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle := { y with x := raise hs b y.x, σ := raised b y.σ }
    have hst : (raised b y.σ).store = y.σ.store := by cases b <;> rfl
    have ha0 : seenArgs K (raise hs b y.x) y.a = seenArgs K y.x y.a := by unfold seenArgs; rw [raise_img, xi_raise hs U]
    have hp := seen_post K (ns := ns) y0 t.noMem h14 h15 (by show ((raised b y.σ).store.viewE? y.a).isSome; rw [hst]; exact hlive) (krep_raise hs b hrep) s
    refine entails_trans ?_ (entails_trans hp ?_)
    · show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Hand.Prove.Kept.XSeen.ans (seenArgs K y.x y.a)⌝ ∗
        ((X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec (seenArgs K y.x y.a).us ∗ XCells t.noMem.regs.r14.toBitVec (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K y.x y.a))) ∗
          ((t.noMem.regs.r14.toBitVec + 3768#64) ↦₆₄ count (moved (seenArgs K y.x y.a)) (A.cnt y.x.kept)))) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ askFrame K F A y.S y.B y.x y.lim y.φ y.e emp ⊢
        ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Hand.Prove.Kept.XSeen.ans (seenArgs K (raise hs b y.x) y.a)⌝ ∗
          (X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec (seenArgs K (raise hs b y.x) y.a).us ∗
            XCells t.noMem.regs.r14.toBitVec (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K (raise hs b y.x) y.a)))) ∗
          memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ seenFrame K y.S y.B (raise hs b y.x) y.lim y.φ y.e emp
      rw [ha0, frame_raise hs U b, h14]
      have hc : count (moved (seenArgs K y.x y.a)) (A.cnt y.x.kept) = (if b then A.cnt y.x.kept + 1#64 else A.cnt y.x.kept) := by
        rw [show moved (seenArgs K y.x y.a) = markMoves y.σ y.a from moved_eq hkr.x hh32 hn]; rfl
      rw [hc]
      exact Entails.of_eq (by ac_rfl)
    · refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun φ' => pure_elim fun h => ?_
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
      have e1 : (seenAns (raised b y.σ) y.a, seenPut (raised b y.σ) y.a) = (v, σ') := Except.ok.inj ((xSeenH_run y.a (raised b y.σ)).symm.trans g1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      refine Entails.sepExists_right _ (Entails.sepExists_right _ (Entails.sepExists_right x' (Entails.sepExists_right φ' (Entails.pure_right ⟨?_, g2, g3, kgeom_raise hs b g4, ?_, g6, ?_⟩ ?_))))
      · show askSeenH y.a y.σ = _
        rw [askSeenH_run, seenAns_raised]
      · show y.σ.store.Ext _; rw [← hst]; exact g5
      · have g7' : ConLecheX86.F2.Prove.F7.KPadsKept (raised b y.σ).store _ (raise hs b y.x).img _ := g7
        rw [hst, raise_img] at g7'; exact g7'
      · exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.Kept

import ConLecheX86.F2.Compose.Bridge.KeptWant

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2} [XHost]

/-- **`kr_x_get` at the memo of the kept forms changes nothing**, and its answer is the model's. -/
theorem wantQC_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng)
    (h : ConLecheX86.Prove.Kept.XGet.xGetNC.Meets 72 (Kraken.Labels.label! "kr_x_get")) :
    (ConLecheX86.F2.Prove.Head.wantQC V ng).Meets 0 (Kraken.Labels.label! "kr_x_get") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hsi', hlive⟩, hrep, -, -, -, hneed⟩, -⟩ := hargs
  have hneed' : y.lo.toNat + ng ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hovl := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, -, -, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, ⟨hrb, hb2⟩, -, -, hwl, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hans : ConLecheX86.Prove.Kept.XGet.ansN (xArgs K F y.x y.e 4 y.a) = (if y.e || !y.fe.ovl.isEmpty then none else y.σ.getW y.a).getD 0 := by
    cases he : y.e with
    | true =>
      rw [ConLecheX86.Prove.Kept.XGet.ansN_eq (fun h => by cases h.1)]
      rfl
    | false =>
      rw [ConLecheX86.Prove.Kept.XGet.ansN_want rfl rfl]
      show (if (F.ovl y.x.tv y.x.env).toNat = 0 then _ else 0) = _
      by_cases hz : (F.ovl y.x.tv y.x.env).toNat = 0
      · rw [ite_eq_left hz, hovl.mp hz]
        show _ = (y.σ.getW y.a).getD 0
        rw [XRel.getW hkr.x hh32]
        exact (dec32_getD _).symm
      · have h1 : y.fe.ovl.isEmpty = false := by
          cases h2 : y.fe.ovl.isEmpty with
          | false => rfl
          | true => exact absurd (hovl.mpr h2) hz
        rw [ite_eq_right hz, h1]; rfl
  have hlt : (if y.e || !y.fe.ovl.isEmpty then none else y.σ.getW y.a).getD 0 < 2 ^ 32 := by
    rw [← hans]
    cases he : y.e with
    | true => rw [ConLecheX86.Prove.Kept.XGet.ansN_eq (fun h => by cases h.1)]; exact (by decide : 0 < 2 ^ 32)
    | false =>
      rw [ConLecheX86.Prove.Kept.XGet.ansN_want rfl rfl]
      split
      · exact both_lt _ _ (by decide) _
      · decide
  refine ⟨(xArgs K F y.x y.e 4 y.a, y.lo), xFrame K F y.S y.B y.x y.lim y.φ emp, ?_,
    ⟨⟨hkr.x.ok, hlr.ok, hdi, hh32, by rw [hsi'], (ovl_len K F hrep).1⟩, show y.lo.toNat + 72 ≤ _ by lia⟩,
    ⟨⟨by rw [h14]; exact RdOK.of_wr hS, RdOK.of_wr hm, RdOK.of_wr hrb, RdOK.of_wr hwl, RdOK.of_wr hb2⟩, hstk⟩, ?_, fun _ h => h, fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e 4 y.a) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, pre_x K F y.S y.B y.x y.lim y.φ y.e 4 y.a _ (ovl_len K F hrep).2, getQ_area, sepConj_assoc _ (memRegion _ _)]
    exact SepProp.entails_refl _
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Kept.XGet.ansN (xArgs K F y.x y.e 4 y.a)⌝ ∗
      ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e 4 y.a)) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        xFrame K F y.S y.B y.x y.lim y.φ emp ⊢ _
    rw [sepConj_assoc _ (memRegion _ _), ← getQ_area]
    rw [h14, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right (if y.e || !y.fe.ovl.isEmpty then none else y.σ.getW y.a) (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨⟨rfl, ⟨hr.trans hans, hlt⟩, hrep, kgeom_refl _, ext_refl _, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩, rfl, rfl, rfl⟩ ?_
    rw [pre_x K F y.S y.B y.x y.lim y.φ y.e 4 y.a _ (ovl_len K F hrep).2]
    exact SepProp.entails_refl _

/-- **A form kept at an application is a lambda without open variables.** -/
theorem headLamOK_of {W : ConLecheX86.F2.Prove.F7.KView} (K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : ConLecheX86.F2.Prove.Head.HeadLamOK W :=
  fun hr hp hq => ((K.live hr.2.2.2.2).2.read hq hp).2

/-- **What the hit and the chain ask of `kr_x_get`**, at the text's placement. -/
theorem chainGet_meets {W : ConLecheX86.F2.Prove.F7.KView} {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version29.fn.kr_x_get k)
    (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hmore : ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more"))
    (K : KeptKRel L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (F : FreshEnv L2 (ConLecheX86.F2.Prove.F7.KView.withEnv W) K) : ConLecheX86.F2.Prove.Head.ChainGet W :=
  ⟨wantQC_of_meets K F (Nat.le_refl 72) (ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_N hk hfar hmore), headLamOK_of K⟩

end ConLecheX86.F2.Compose.Bridge.Kept

import ConLecheX86Text.Version37
import ConLecheX86.F2.Compose.Bridge.Kept
import ConLecheX86.F2.Compose.F7Edges.F7Edges10
import ConLecheX86.F2.Prove.Head.AskGet

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

variable {V : ConLecheX86.F2.Prove.F7.KView} {L2 : Lim2} [XHost]

/-- The stack area beside the rest. -/
theorem getQ_area (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64) (φ : Nat) (M : SepProp) :
    xFrame K F S B x lim φ M = (M ∗ xFrame K F S B x lim φ emp) := by
  unfold xFrame
  rw [sepConj_emp]
  ac_rfl

/-- **`kr_x_get` at the memo of weak head normal forms changes nothing.** -/
theorem getQC_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng)
    (h : ConLecheX86.Prove.Kept.XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get")) :
    (ConLecheX86.F2.Prove.Head.getQC V (fun fe e => probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hdi, hsi', hlive⟩, hrep, -, -, -, hneed⟩, -⟩ := hargs
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, -, -, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, ⟨hrb, hb2⟩, -, -, hwl, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  obtain ⟨v, hrun, hdv, hlv⟩ := xget_valJ K F hrep y.e 0 hh32
  rw [ConLecheX86.Compose.Bridge.Kept.xprobe_zero] at hrun
  have hneed' : y.lo.toNat + ng ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨(xArgs K F y.x y.e (0 % 2 ^ 32) y.a, y.lo),
    xFrame K F y.S y.B y.x y.lim y.φ emp, ?_,
    ⟨⟨hkr.x.ok, hlr.ok, hdi, hh32, by rw [hsi'], (ovl_len K F hrep).1, fun h => absurd h.2 (by show ¬ (0 % 2 ^ 32 = 4); decide)⟩, show y.lo.toNat + 72 ≤ _ by lia⟩,
    ⟨⟨by rw [h14]; exact RdOK.of_wr hS, RdOK.of_wr hm, RdOK.of_wr hrb, RdOK.of_wr hwl, RdOK.of_wr hb2⟩, hstk⟩, ?_, fun _ h => h,
    fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e (0 % 2 ^ 32) y.a) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, pre_x K F y.S y.B y.x y.lim y.φ y.e (0 % 2 ^ 32) y.a _ (ovl_len K F hrep).2, getQ_area, sepConj_assoc _ (memRegion _ _)]
    exact SepProp.entails_refl _
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Kept.XGet.ans (xArgs K F y.x y.e (0 % 2 ^ 32) y.a)⌝ ∗
      ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e (0 % 2 ^ 32) y.a)) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
        xFrame K F y.S y.B y.x y.lim y.φ emp ⊢ _
    rw [sepConj_assoc _ (memRegion _ _), ← getQ_area]
    rw [h14, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨⟨hrun, resOH_of_opt hlv hdv hr, hrep, kgeom_refl _, ext_refl _, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩, rfl, rfl, rfl⟩ ?_
    rw [pre_x K F y.S y.B y.x y.lim y.φ y.e (0 % 2 ^ 32) y.a _ (ovl_len K F hrep).2]
    exact SepProp.entails_refl _

/-- **At the text's placement.** -/
theorem getQC_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.kr_x_get k)
    (hfar : ConLecheX86.F2.Prove.Kept.KrFarX.farXC.Meets 56 (Kraken.Labels.label! "kr_far_x"))
    (hmore : ConLecheX86.Prove.Kept.XGet.xMoreC.Meets 72 (Kraken.Labels.label! "kr_x_get_more")) (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng) :
    (ConLecheX86.F2.Prove.Head.getQC V (fun fe e => probeU fe e .whnf) ng).Meets 0 (Kraken.Labels.label! "kr_x_get") :=
  getQC_of_meets K F hng (ConLecheX86.F2.Prove.Kept.XGet.kr_x_get_meets_f2 hk hfar hmore)

end ConLecheX86.F2.Compose.Bridge.Kept

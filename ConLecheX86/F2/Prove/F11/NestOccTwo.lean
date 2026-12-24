import ConLecheX86.F2.Prove.F11.NestOccTop
import ConLecheX86.F2.Prove.F11.NestOccB.Top
import ConLecheX86.F2.Prove.Walk.TwoWays
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk (NoFlags testP two_ways)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again meets_again)
open ConLecheX86.F2.Prove.F11.NestOccTop (NestDoor)
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)

namespace ConLecheX86.F2.Prove.F11.NestOccTwo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

def LaterT (x : NestOccArgs) (t : MachineData) (y : NestOccArgs) (s : MachineData) : Prop :=
  (∃ c : NumSt, NumOK c ∧ y = { x with w := { x.w with w := { x.w.w with c := c } } }) ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8

theorem nestOcc_of_door {e : Int64} (h : MeetsW nestOccNK NestDoor 0 e) : MeetsW nestOccK (Again nestOccK 0 LaterT (Kraken.Labels.label! "ib_nest_occ_b")) 0 e := by
  refine h.refine ?_
  intro x t _ R hargs hacc _
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨h7, h8, h9, h10⟩, h11⟩ := hargs
  refine ⟨⟨x.w.w, x.nA, x.names⟩, T14Cells t.noMem.regs.r14.toBitVec x.w.gen x.w.wbase x.w.mws, ?_, ⟨h1, h2, h3, h4, h5, h6, h7, h11⟩, hacc.1, fun s => ?_, fun _ hr => hr, fun _ _ he => he, fun ra st hw => ?_⟩
  · refine Entails.of_eq ?_
    simp only [nestOccK, nestOccNK, TWalkCells]
    ac_rfl
  · simp only [nestOccK, nestOccNK]
    rw [sepExists_sepConj]
    refine sepExists_elim fun c' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    refine Entails.sepExists_right (c', x.w.gen, x.w.mws) (entails_trans ?_ (SepProp.pure_intro ⟨hP, h8, h9⟩))
    refine Entails.of_eq ?_
    simp only [TWalkCells]
    ac_rfl
  · refine hw.refine fun y s hup _ hsv ha hac => ?_
    obtain ⟨⟨c, hc, rfl⟩, hdi⟩ := hup
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g11⟩ := ha
    refine ⟨{ x with w := { x.w with w := { x.w.w with c := c } } }, ⟨⟨c, hc, rfl⟩, hdi⟩, ?_, ⟨g1, g2, g3, g4, g5, g6, ⟨g7, h8, h9, h10⟩, g11⟩, hac, hacc.2⟩
    rw [show t.noMem.regs.r14.toBitVec = s.noMem.regs.r14.toBitVec by show t.regs.r14.toBitVec = s.regs.r14.toBitVec; rw [hsv.2.2.2.2.1]]
    refine Entails.of_eq ?_
    simp only [nestOccK, nestOccNK, TWalkCells]
    ac_rfl

theorem nestOcc_of_old {e : Int64} (h : ConLecheX86.F2.Prove.F11.NestOccB.nestOccK.Meets 0 e) : nestOccK.Meets 0 e := by
  refine meets_refine_res h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨⟨h7, h7'⟩, h8, h9, h10⟩, h11⟩ := hargs
  refine ⟨⟨x.w.old, x.nA, x.names⟩, NumCells t.noMem.regs.r14.toBitVec x.w.w.c ∗ memRegion (t.noMem.regs.r14.toBitVec + 3920#64) 8, ?_, ⟨h1, h2, h3, h4, h5, h6, h8, h9, h7', ?_, h10⟩, hacc.old, fun s _ => ?_, fun _ hr => hr, fun _ _ he => he⟩
  · refine Entails.of_eq ?_
    simp only [nestOccK, ConLecheX86.F2.Prove.F11.NestOccB.nestOccK, tcells_old, TWalk.old]
    ac_rfl
  · show x.w.w.lo.toNat + 48 ≤ _
    lia
  · simp only [nestOccK, ConLecheX86.F2.Prove.F11.NestOccB.nestOccK]
    rw [sepExists_sepConj]
    refine sepExists_elim fun gm => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    refine Entails.sepExists_right (x.w.w.c, gm.1, gm.2) (entails_trans ?_ (SepProp.pure_intro ⟨h7, hP.1, hP.2.1⟩))
    refine Entails.of_eq ?_
    simp only [tcells_old, TWalk.old]
    ac_rfl

theorem nestOcc_closed {e : Int64} (hA : MeetsW nestOccNK NestDoor 0 e) (hB : ConLecheX86.F2.Prove.F11.NestOccB.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ_b")) : nestOccK.Meets 0 e := by
  refine meets_again (nestOcc_of_door hA) (nestOcc_of_old hB) (fun x y t t' s hup hsp hsv _ _ => ?_) (fun x y t t' s hup _ _ _ _ hr => ?_) (fun x y t t' a s _ hsv he => ?_)
  · obtain ⟨⟨c, -, rfl⟩, -⟩ := hup
    obtain ⟨-, -, -, -, h14, h15⟩ := hsv
    simp only [nestOccK, MachineData.noMem]
    rw [hsp, h14, h15]
    exact entails_refl _
  · obtain ⟨⟨c, -, rfl⟩, hdx, hcx, h8⟩ := hup
    have hr' := hr
    simp only [nestOccK, MachineData.noMem] at hr' ⊢
    rw [hdx, hcx, h8] at hr'
    exact hr'
  · exact GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro

theorem nestOcc_two {k : Nat} (hk : XInfixAt (testP "ib_nest_occ" "ib_nest_occ_b" "ib_nest_occ__door") k) (hA : MeetsW nestOccNK NestDoor 0 (Kraken.Labels.label! "ib_nest_occ__door"))
    (hB : ConLecheX86.F2.Prove.F11.NestOccB.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ_b")) : nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  refine two_ways hk ⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun x t _ => ?_) (fun x t _ hc => ?_)
    (nestOcc_closed hA hB) (nestOcc_of_old hB)
  · obtain ⟨F, hF⟩ := mark_of_cells t.regs.r14.toBitVec x.w.w.lim x.w.w.c x.w.gen x.w.wbase x.w.mws
    refine ⟨x.w.w.c.wk.mark, (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.w.ws) ∗ HsRO x.nA x.names ∗ F ∗ memRegion x.w.w.lo (t.regs.rsp.toBitVec.toNat - x.w.w.lo.toNat),
      entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hF))) (Entails.of_eq ?_)⟩
    ac_rfl
  · exact RdOK.of_wr (hc.1.2.1.sub 96 8 (by decide))

theorem places {k : Nat} (hk : XInfixAt NestOccCode.codeAll k) : XInfixAt (testP "ib_nest_occ" "ib_nest_occ_b" "ib_nest_occ__door") k ∧ XInfixAt NestOccCode.code (k + NestOccCode.bT.length) := by
  have h : XInfixAt (NestOccCode.bT ++ NestOccCode.code) k := hk
  have h2 : XInfixAt (testP "ib_nest_occ" "ib_nest_occ_b" "ib_nest_occ__door" ++ NestOccCode.code.drop 1) k := h
  exact ⟨h2.append_left, h.append_right⟩

theorem nestOcc_all {k kl : Nat} (hk : XInfixAt NestOccCode.codeAll k) (hleaf : XInfixAt ConLecheX86.F2.Prove.Walk.Whole.leafCode kl) (hgo : NestOccGo.Met (2 ^ 32))
    (hclr : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hold : ConLecheX86.F2.Prove.F11.NestOccB.nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ_b")) : nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  obtain ⟨h1, h2⟩ := places hk
  exact nestOcc_two h1 (NestOccTop.nestOcc_met h2 hleaf hgo hclr) hold

end ConLecheX86.F2.Prove.F11.NestOccTwo

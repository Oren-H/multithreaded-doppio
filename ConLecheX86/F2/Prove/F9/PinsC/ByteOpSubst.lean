import ConLecheX86.F2.Prove.F9.PinsC.ByteOpCuts
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Heap.Words
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)
open ConLecheX86.F2.Gen.HideBV
open ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify (FvLiftQ)

namespace ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.NatOpCertify

variable [XHost]

section Regions

variable {A : ArmsIR} {F : Wk → EnvV → CInfoH → WM A.C.CS Unit} {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hK : ∀ wk V ci, F wk V ci = ByteOps.byteOpArmHF2 A.C V ci ci.cv.name)
  (hP : PinsCIR A T) (hB : ByteFacts) (hL : CoreLaws A.C) (hFL : ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.FvLiftQ A)
  (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
  (hD : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgsR A (RecK × Nat)) (cv : CValH) (v : Handle) (N : Name)
  (L : List (Expr × Expr)) (hLd : L = byteOpEquations 0 N) (hh : ReducibilityHint)
  (hrec : x.a.1.r = .defnDecl cv v hh)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (byteOpCR A F).args x t) (hacc : (byteOpCR A F).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

set_option maxHeartbeats 8000000 in
include hk hP hB hL hS hLd hrec hargs hacc hal in
/-- The substitution loop. -/
theorem r_subst (σ : DS A.C) (g : A.G) (ps : List (Handle × Handle))
    (fw : List (BitVec 64)) :
    (cuts A F x cv v N L R ra t).Region ((byteOpCR A F).Outcome 0 x R ra t) (.subst σ g ps fw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx, h12⟩, hkp, hbp, h13, hle, hsub, hlive, hfw, hvE⟩ := hpre
  obtain ⟨h14t, h15t, ⟨-, hk32, ⟨hkn, hshape, hrecat, hreclive⟩, -⟩, hlo0, hneed⟩ := hargs
  obtain ⟨⟨hA, hdacc⟩, hsa⟩ := hacc
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15B : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hrt := t.regs.rsp.toBitVec.isLt
  have hrsp8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 112 := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hroom : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by rw [hrsp8]; exact hsa.below hroom
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; lia)
  have hfl := hfw.1
  rw [hrec] at hrecat hreclive
  obtain ⟨-, ⟨hnm, -, -⟩, hvv, -⟩ := hrecat
  have hnl : A.LiveH σ cv.name := A.live_grows hkp.grows hreclive.1.1.1
  have hvl : A.LiveH σ v := A.live_grows hkp.grows hreclive.2.1
  have hn32 := A.live_lt hnl
  have hv32 := A.live_lt hvl
  have hdw : 4 * x.a.1.k + 4 ≤ x.d.dw.length := by obtain ⟨h1, h2, h3⟩ := hshape; lia
  have hwin := words64_window x.d.db x.d.dw (4 * x.a.1.k) 4 hdw s.regs.rbx.toBitVec (by
    rw [hbx, show 8 * (4 * x.a.1.k) = 32 * x.a.1.k by lia])
  have hH : VHeldR A x.S x.B σ g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨x1, F1, hV1, hS1, hB1, hst1, hfv1, hlo1, hrep1, hacc1, hchk1, hmk1⟩ :=
    hP.split x.S x.B σ g x.lo hkp.lo hH
  have hpins := hrep1.pins
  have hea := hB.area hpins hrep1.closed hkp.o3
  rw [← hkp.nN, ← hLd] at hea
  obtain ⟨hn7, hcount, hdecs⟩ := hea
  have hhl : x1.hs.length = 4096 := hpins.1
  have ho3 := hkp.o3
  have hr12 : x1.S + 8192#64 + BitVec.ofNat 64 (4 * eqnBase (7 + x.a.2)) = s.regs.r12.toBitVec := by
    rw [h12, hS1, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [eqnBase, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hwinH := words32_window (x1.S + 8192#64) x1.hs (eqnBase (7 + x.a.2)) 8 (by simp only [eqnBase]; lia)
    s.regs.r12.toBitVec hr12
  have hrb : X86WP.RdOK s.regs.rbx.toBitVec 32 := by
    rw [hbx]; exact (hdacc.2.1.sub (32 * x.a.1.k) 32 (by lia))
  have hQA := hacc1 hA
  have hrH : X86WP.RdOK s.regs.r12.toBitVec 64 := by
    rw [← hr12]; exact hQA.2.2.2.1.sub (4 * eqnBase (7 + x.a.2)) 64 (by rw [hhl]; simp only [eqnBase]; lia)
  have hsw : X86WP.WrOK s.regs.rsp.toBitVec 112 := by
    have h := (hsa.guard (slack := 112) hroom).2
    refine h.within ?_
    rw [show s.regs.rsp.toBitVec - (t.regs.rsp.toBitVec - BitVec.ofNat 64 112) = 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    decide
  have he9 : ps.length < 2 ^ 32 := by lia
  have hbpn : s.regs.rbp.toBitVec.toNat = ps.length := by rw [hbp, BitVec.toNat_ofNat]; lia
  simp only [Nat.reduceMul] at hwinH hwin
  have hwl : (List.take 4 (List.drop (4 * x.a.1.k) x.d.dw)).length = 4 := by
    rw [List.length_take_of_le (by rw [List.length_drop]; lia)]
  have hpl : (pack (List.take 16 (List.drop (eqnBase (7 + x.a.2)) x1.hs))).length = 8 := by
    rw [pack_length, List.length_take_of_le (by rw [List.length_drop]; simp only [eqnBase]; lia)]
  rw [show ACellsR A x.S x.B x.d σ g = DeclCells x.S x.d ∗ A.V x.S x.B σ g from rfl]
  simp only [DeclCells]
  rw [hwin]
  refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (sepConj_mono_right hV1)))))))))) hm) ?_
  simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [hwinH]
  xrunH hk
  · rename_i hlt
    have hlt' : ps.length < L.length := by
      rw [h13, hbp] at hlt
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt
      lia
    xrunH hk
    have hw1 : (List.take 4 (List.drop (4 * x.a.1.k) x.d.dw)).getD 1 0#64 = x.d.dw.getD (4 * x.a.1.k + 1) 0#64 :=
      getD_take_drop _ _ _ _ _ (by decide) hdw
    have hw2 : (List.take 4 (List.drop (4 * x.a.1.k) x.d.dw)).getD 2 0#64 = x.d.dw.getD (4 * x.a.1.k + 2) 0#64 :=
      getD_take_drop _ _ _ _ _ (by decide) hdw
    have hus : (List.take 16 (List.drop (eqnBase (7 + x.a.2)) x1.hs)).length = 16 :=
      List.length_take_of_le (by rw [List.length_drop]; simp only [eqnBase]; lia)
    have hpw : ∀ m, m < 8 → ((pack (List.take 16 (List.drop (eqnBase (7 + x.a.2)) x1.hs))).getD m 0#64).toNat =
        (x1.hs.getD (eqnBase (7 + x.a.2) + 2 * m) 0#32).toNat + (x1.hs.getD (eqnBase (7 + x.a.2) + (2 * m + 1)) 0#32).toNat * 2 ^ 32 := by
      intro m hm
      rw [pack_getD _ _ (by rw [hus]; lia), getD_take_drop _ _ _ _ _ (by lia) (by simp only [eqnBase]; lia),
        getD_take_drop _ _ _ _ _ (by lia) (by simp only [eqnBase]; lia)]
    have hlhs : ((pack (List.take 16 (List.drop (eqnBase (7 + x.a.2)) x1.hs))).getD ps.length 0#64).toNat / 2 ^ 32 =
        hslot x1.hs (eqnBase (7 + x.a.2) + 1 + 2 * ps.length) := by
      rw [hpw _ (by lia)]; unfold hslot
      have := (x1.hs.getD (eqnBase (7 + x.a.2) + 2 * ps.length) 0#32).isLt
      rw [show eqnBase (7 + x.a.2) + 1 + 2 * ps.length = eqnBase (7 + x.a.2) + (2 * ps.length + 1) by lia]
      lia
    have hrhs : ((pack (List.take 16 (List.drop (eqnBase (7 + x.a.2)) x1.hs))).getD (ps.length + 1) 0#64).toNat % 2 ^ 32 =
        hslot x1.hs (eqnBase (7 + x.a.2) + 2 + 2 * ps.length) := by
      rw [hpw _ (by lia)]; unfold hslot
      have := (x1.hs.getD (eqnBase (7 + x.a.2) + 2 * (ps.length + 1)) 0#32).isLt
      rw [show eqnBase (7 + x.a.2) + 2 + 2 * ps.length = eqnBase (7 + x.a.2) + 2 * (ps.length + 1) by lia]
      lia
    obtain ⟨hdl, hdr⟩ := hdecs ps.length hlt'
    obtain ⟨entl, hentl⟩ := node_of_decodeE hdl
    obtain ⟨entr, hentr⟩ := node_of_decodeE hdr
    have hvE1 : ∃ w, x1.st.node? v = some (.e w) := by rw [hst1]; exact hvE
    xcallHe hS with (⟨x1, ⟨cv.name, v, hslot x1.hs (eqnBase (7 + x.a.2) + 1 + 2 * ps.length)⟩⟩ : QArgs T SC0Args)
      (frame := Fr)
    case hd => decide
    case hmem =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [hwinH, hlo1]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [← hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [h14S, hS1], by rw [h15B, hB1], ⟨?_, ?_, ?_, hn32, hv32, ⟨entl, hentl⟩, hvE1⟩, hrep1,
        by rw [Nat.add_zero, hlo1]; exact hsa8.1⟩
      · rw [hw1, lo_half]; exact hnm
      · rw [hw2, hi_half]; exact hvv
      · rw [hi_half, hbpn]; exact hlhs
    case hacc =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hQA, trivial, by rw [hlo1]; exact hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s2 _
    simp only [substConst0C, sC]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1' hp => ?_)
    obtain ⟨hmk, hrep1', hm1⟩ := hp
    have hmk0 := hmk
    obtain ⟨hS1', hB1', hstep1, hV1', henv1, he1, hhs1, hf1, hlim1, hwb1, hlo1', hTacc1⟩ := hmk0
    simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
    rw [hS1', hhs1, hwinH]
    xrunH hk
    obtain ⟨g1, hcl1, hgr1, hfvg1, hlog1⟩ := hmk1 x1' hmk hrep1'
    refine wpS_held_ent (W := QCells x1' ∗ F1) (Rest := ?restH2) ?entH2 hcl1 (fun hH2 => ?_)
    case entH2 =>
      simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [hS1', hhs1, hwinH]
      xnormt
      xent
    obtain ⟨x2, F2, hV2, hS2, hB2, hst2, hfv2, hlo2, hrep2, hacc2, -, hmk2⟩ :=
      hP.split x.S x.B (withStR A σ x1'.st) g1 x.lo hlog1 hH2
    have hst2' : x2.st = x1'.st := by rw [hst2]; exact hL.sw _ _
    have hidx1 : (s.regs.rbp.toBitVec * 8#64 + 8#64).toNat / 8 = ps.length + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hbpn]; simp only [BitVec.toNat_ofNat]; lia
    have hvE2 : ∃ w, x2.st.node? v = some (.e w) := by
      obtain ⟨w, hw⟩ := hvE1; exact ⟨w, by rw [hst2']; exact node?_ext hstep1.1 hw⟩
    xcallHe hS with (⟨x2, ⟨cv.name, v, hslot x1.hs (eqnBase (7 + x.a.2) + 2 + 2 * ps.length)⟩⟩ : QArgs T SC0Args)
      (frame := Fr')
    case hd => decide
    case hmem =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [hlo2]
      refine entails_trans (Q := (QCells x1' ∗ F1) ∗ ?oFr) ?oH1 ?oH2
      case oH1 =>
        simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [hS1', hhs1, hwinH]
        xnormt
        xent
      case oH2 =>
        refine entails_trans (sepConj_mono_left (entails_trans hcl1 hV2)) ?_
        try simp only [hlo1]
        xnormt
        xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [← hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [h14S, hS2], by rw [h15B, hB2], ⟨?_, ?_, ?_, hn32, hv32,
        ⟨entr, by rw [hst2']; exact hstep1.1.nodes _ _ hentr⟩, hvE2⟩, hrep2, by rw [Nat.add_zero, hlo2]; exact hsa8.1⟩
      · rw [hw1, lo_half]; exact hnm
      · rw [hw2, hi_half]; exact hvv
      · rw [hidx1, lo_half]; exact hrhs
    case hacc =>
      simp only [substConst0C, sC, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hacc2 hA, trivial, by rw [hlo2]; exact hsa8⟩
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 _
    simp only [substConst0C, sC]
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x2' hp => ?_)
    obtain ⟨hmk', hrep2', hm2⟩ := hp
    xrunH hk
    obtain ⟨g2, hcl2, hgr2, hfvg2, hlog2⟩ := hmk2 x2' hmk' hrep2'
    have h1 : NatPins.substConst0HF2 cv.name v x1.st (hslot x1.hs (eqnBase (7 + x.a.2) + 1 + 2 * ps.length)) =
        some (s2.regs.rax.toBitVec.toNat, x1'.st) := hm1
    have h2 : NatPins.substConst0HF2 cv.name v x1'.st (hslot x1.hs (eqnBase (7 + x.a.2) + 2 + 2 * ps.length)) =
        some (s3.regs.rax.toBitVec.toNat, x2'.st) := by rw [← hst2']; exact hm2
    have hwf1' := hrep1'.img.wf
    have hwf2' := hrep2'.img.wf
    have hstA : stOR A (withStR A σ x1'.st) = x1'.st := hL.sw _ _
    have hstB : stOR A (withStR A (withStR A σ x1'.st) x2'.st) = x2'.st := hL.sw _ _
    have hgr12 := A.grows_trans hgr1 hgr2
    have hla : A.LiveH (withStR A (withStR A σ x1'.st) x2'.st) s2.regs.rax.toBitVec.toNat := by
      rcases ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.substConst0H_node h1 hwf1' with h | h | ⟨ent, he⟩
      · rw [h]; exact A.live_grows hgr12 hvl
      · rw [h]; exact A.live_grows hgr12 (hP.live_mpr σ _ (by rw [← hst1]; exact hrep1.img.wf2) ⟨entl, by rw [← hst1]; exact hentl⟩)
      · exact A.live_grows hgr2 (hP.live_mpr _ _ (by rw [hstA]; exact hrep1'.img.wf2) ⟨ent, by rw [hstA]; exact he⟩)
    have hlb : A.LiveH (withStR A (withStR A σ x1'.st) x2'.st) s3.regs.rax.toBitVec.toNat := by
      rcases ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.substConst0H_node h2 hwf2' with h | h | ⟨ent, he⟩
      · rw [h]; exact A.live_grows hgr12 hvl
      · rw [h]; exact A.live_grows hgr12 (hP.live_mpr σ _ (by rw [← hst1]; exact hrep1.img.wf2) ⟨entr, by rw [← hst1]; exact hentr⟩)
      · exact hP.live_mpr _ _ (by rw [hstB]; exact hrep2'.img.wf2) ⟨ent, by rw [hstB]; exact he⟩
    have hvdσ : ((A.C.store σ.core).decodeE v).isSome := A.dec_grows hkp.grows hreclive.2.2
    have hdlσ : ((A.C.store σ.core).decodeE (hslot x1.hs (eqnBase (7 + x.a.2) + 1 + 2 * ps.length))).isSome := by
      show ((stOR A σ).decodeE _).isSome
      rw [← hst1]; exact Option.isSome_iff_exists.2 ⟨_, hdl⟩
    have hdrσ : ((A.C.store σ.core).decodeE (hslot x1.hs (eqnBase (7 + x.a.2) + 2 + 2 * ps.length))).isSome := by
      show ((stOR A σ).decodeE _).isSome
      rw [← hst1]; exact Option.isSome_iff_exists.2 ⟨_, hdr⟩
    have hda : ((A.C.store (withStR A (withStR A σ x1'.st) x2'.st).core).decodeE
        s2.regs.rax.toBitVec.toNat).isSome := by
      rcases ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.substConst0H_node_e h1 hwf1' with h | h | ⟨w, hw⟩
      · rw [h]; exact A.dec_grows hgr12 hvdσ
      · rw [h]; exact A.dec_grows hgr12 hdlσ
      · refine A.dec_grows hgr2 ?_
        show ((stOR A (withStR A σ x1'.st)).decodeE _).isSome
        rw [hstA]
        exact ConLecheX86.Link.decodeE_isSome_of_view hwf1' (ConLecheX86.Link.viewE_of_node hw)
    have hdb : ((A.C.store (withStR A (withStR A σ x1'.st) x2'.st).core).decodeE
        s3.regs.rax.toBitVec.toNat).isSome := by
      rcases ConLecheX86.F2.Prove.F9.PinsC.NatOpCertify.substConst0H_node_e h2 hwf2' with h | h | ⟨w, hw⟩
      · rw [h]; exact A.dec_grows hgr12 hvdσ
      · rw [h]; exact A.dec_grows hgr12 hdrσ
      · show ((stOR A (withStR A (withStR A σ x1'.st) x2'.st)).decodeE _).isSome
        rw [hstB]
        exact ConLecheX86.Link.decodeE_isSome_of_view hwf2' (ConLecheX86.Link.viewE_of_node hw)
    have hsub' : SubInvL A.C L cv.name v x.σ.core
        (ps ++ [(s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat)]).length
        (ps ++ [(s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat)])
        (withStR A (withStR A σ x1'.st) x2'.st).core := by
      rw [List.length_append, List.length_singleton]
      have hwf : (A.C.store σ.core).WF := by have := hrep1.img.wf; rw [hst1] at this; exact this
      have hdl' : (A.C.store σ.core).decodeE (hslot x1.hs (eqnBase (7 + x.a.2) + 1 + 2 * ps.length)) =
          some (L.getD ps.length (default, default)).1 := by
        have := hdl; rw [hst1] at this; exact this
      have hdr' : (A.C.store σ.core).decodeE (hslot x1.hs (eqnBase (7 + x.a.2) + 2 + 2 * ps.length)) =
          some (L.getD ps.length (default, default)).2 := by
        have := hdr; rw [hst1] at this; exact this
      have h1' : NatPins.substConst0HF2 cv.name v (A.C.store σ.core) (hslot x1.hs (eqnBase (7 + x.a.2) + 1 + 2 * ps.length)) =
          some (s2.regs.rax.toBitVec.toNat, x1'.st) := by
        have := h1; rw [hst1] at this; exact this
      exact subInvL_step hL hsub hlt' hwf hdl' hdr' h1' h2
    have hfw' := frameOK_snoc hfw (by lia) (BitVec.setWidth 32 s2.regs.rax.toBitVec)
      (BitVec.setWidth 32 s3.regs.rax.toBitVec) s2.regs.rax.toBitVec.toNat s3.regs.rax.toBitVec.toNat
      (by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (A.live_lt hla))
      (by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (A.live_lt hlb))
    have hvE' : ∃ w, (stOR A (withStR A (withStR A σ x1'.st) x2'.st)).node? v = some (.e w) := by
      obtain ⟨w, hw⟩ := hvE2; exact ⟨w, by rw [hstB]; exact node?_ext hmk'.2.2.1.1 hw⟩
    xcut (.subst (withStR A (withStR A σ x1'.st) x2'.st) g2
      (ps ++ [(s2.regs.rax.toBitVec.toNat, s3.regs.rax.toBitVec.toNat)])
      (fw.set ps.length (putW (putW (fw.getD ps.length 0#64) 0 .W32 (BitVec.setWidth 32 s2.regs.rax.toBitVec)) 4
        .W32 (BitVec.setWidth 32 s3.regs.rax.toBitVec))))
    · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx, h12⟩, ⟨hkp.o3, hkp.nN, hkp.wf, hkp.dN, hkp.envs, hkp.lps, hkp.ty,
        core_trans (core_trans hkp.core rfl) rfl, A.grows_trans hkp.grows hgr12, hlog2, ?_⟩, ?_, h13, ?_, hsub',
        ?_, hfw', hvE'⟩
      · rw [hfvg2, hfvg1, hkp.fv]
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32) = _
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, hbpn, List.length_append,
          List.length_singleton]
        lia
      · rw [List.length_append, List.length_singleton]; lia
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact ⟨⟨A.live_grows hgr12 (hlive p hp).1.1, A.dec_grows hgr12 (hlive p hp).1.2⟩,
            ⟨A.live_grows hgr12 (hlive p hp).2.1, A.dec_grows hgr12 (hlive p hp).2.2⟩⟩
        · rw [List.mem_singleton] at hp; subst hp; exact ⟨⟨hla, hda⟩, ⟨hlb, hdb⟩⟩
    · rw [hbpn, hlo2] at hm
      try simp only [sigSC0] at hm
      refine Satisfies.mono (entails_trans (Q := (QCells x2' ∗ F2) ∗ ?mFr) ?mA ?mB) hm
      case mA => xnormt; xent
      case mB =>
        refine entails_trans (sepConj_mono_left hcl2) ?_
        rw [show ACellsR A x.S x.B x.d (withStR A (withStR A σ x1'.st) x2'.st) g2 =
          DeclCells x.S x.d ∗ A.V x.S x.B (withStR A (withStR A σ x1'.st) x2'.st) g2 from rfl]
        simp only [DeclCells]
        rw [hwin]
        xnormt
        xent
    · simp only [List.length_append, List.length_singleton]; lia
  ·
    rename_i hge _
    have hge' : L.length ≤ ps.length := by
      rw [h13, hbp] at hge
      simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hge
      lia
    have hpl' : ps.length = L.length := by lia
    obtain ⟨g', hcl, hgr, hfvg, hlog⟩ :=
      hchk1 x1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩ hrep1
    xcut (.cert σ σ g' ps 0 fw)
    · refine ⟨⟨hsp, h14, h15, hdf, hkept, hbx, h12⟩, ⟨hkp.o3, hkp.nN, hkp.wf, hkp.dN, hkp.envs, hkp.lps, hkp.ty, hkp.core,
        A.grows_trans hkp.grows hgr, hlog, by rw [hfvg, hkp.fv]⟩, ?_, h13.trans (by rw [hpl']), Nat.zero_le _,
        by lia, subInvL_stop hsub hge', certInvD_start _ _ _ _,
        fun q hq => ⟨⟨A.live_grows hgr (hlive q hq).1.1, A.dec_grows hgr (hlive q hq).1.2⟩,
          ⟨A.live_grows hgr (hlive q hq).2.1, A.dec_grows hgr (hlive q hq).2.2⟩⟩, hfw⟩
      first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (apply BitVec.eq_of_toNat_eq; simp)
    · refine Satisfies.mono (entails_trans (Q := (QCells x1 ∗ F1) ∗ ?cFr) ?cA ?cB) hm
      case cA =>
        simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
        rw [hwinH]
        xnormt
        xent
      case cB =>
        refine entails_trans (sepConj_mono_left hcl) ?_
        rw [show ACellsR A x.S x.B x.d σ g' = DeclCells x.S x.d ∗ A.V x.S x.B σ g' from rfl]
        simp only [DeclCells]
        rw [hwin]
        xnormt
        xent
    · lia

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ByteOpCertify

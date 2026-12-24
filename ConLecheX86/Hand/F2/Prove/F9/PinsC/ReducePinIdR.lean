import ConLecheX86.F2.Prove.F9.PinsC.ReducePinId
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinCutsR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt)
namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin
variable [XHost] (A : ArmsIR)
section Regions
variable {A} {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPHR A T)
  (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H
set_option maxHeartbeats 4000000 in
/-- **The region `reduce_pin__id`**, both cases at once. -/
theorem kr_id_pfR (hNH : NameHitF2) (hEH : ExprHitF2) : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp) (x2 : QX T)
    (vx : Handle), (kcutsR A x R ra t).Region (KPostR x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx) := by
  intro q cN σ1 g1 x1 F1 x2 vx
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hchkel, htg, hdq0, hgr1, hlo1,
    hfv1, hSp1, hmk, hrep2, happ, hrdi, hrsi⟩ := hpre
  have hKC' := hKC
  have hSp1' := hSp1
  have hSp' := hSp
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hqacc0, hclose0, hmake0, hv0⟩ := hSp'
  obtain ⟨hS1, hB1, hst1, hV1, hlo1', hrep1, hqacc1, hclose1, hmake1, -⟩ := hSp1
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨g2, hent2, hgr2, hfv2, hlo2⟩ := hmake1 x2 hmk hrep2
  have hstore2 : stOR A (withStR A σ1 x2.st) = x2.st := by
    show A.C.store (A.C.withStore σ1.core x2.st) = x2.st
    exact H.hL.sw σ1.core x2.st
  have hvxlive : A.LiveH (withStR A σ1 x2.st) vx := by
    refine H.hP.live_mpr _ _ (by rw [hstore2]; exact hrep2.img.wf2) ?_
    rw [hstore2]
    have hn := rpid_intern_node (v := .e (.app q.v (hslot x1.hs (sCv q.b)))) hrep1.img.wf happ
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
    exact ⟨ent, hent⟩
  have hd2 : x2.st.decodeE (hslot x1.hs (sCv q.b)) = some (reduceCertVar (opName q.b)) :=
    ConLecheX86.Link.decodeE_ext hmk.2.2.1.1 (slots_cv hrep1.pins hrep1.closed q.b)
  have hcvlive : A.LiveH (withStR A σ1 x2.st) (hslot x1.hs (sCv q.b)) := by
    refine H.hP.live_mpr _ _ (by rw [hstore2]; exact hrep2.img.wf2) ?_
    rw [hstore2]
    exact ConLecheX86.Prove.F9.PinsC.ReducePin.rpid_node_of_decodeE hd2
  have hvxdec : ((A.C.store (withStR A σ1 x2.st).core).decodeE vx).isSome := by
    show ((stOR A (withStR A σ1 x2.st)).decodeE vx).isSome
    rw [hstore2]
    exact ConLecheX86.Link.decodeE_isSome_of_view hrep2.img.wf (ConLecheX86.Link.viewE_of_node
      (rpid_intern_node (v := .e (.app q.v (hslot x1.hs (sCv q.b)))) hrep1.img.wf happ))
  have hcvdec : ((A.C.store (withStR A σ1 x2.st).core).decodeE (hslot x1.hs (sCv q.b))).isSome := by
    show ((stOR A (withStR A σ1 x2.st)).decodeE _).isSome
    rw [hstore2, hd2]; rfl
  simp only [KMemR, KStackR]
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia)]
  refine wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hent2))) ?_
  have hdacc2 := hdacc
  obtain ⟨hwS, hwD, hwB⟩ := hdacc2
  have hr8 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hr8]; exact hsa.below (n := 32) (by lia)
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) := hsa8.guard (by have := hsa8.1; lia)
  have hst8 : StackAt 8 s.regs.rsp.toBitVec := by
    have hb := hsa.below (n := 24) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec by rw [hrsp]] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  obtain ⟨hrd8, hwr8⟩ := hst8
  xrun hk
  xcallHe H.hD with ((⟨x.S, x.B, x.d, withStR A σ1 x2.st, g2, x.lo,
      ⟨1, vx, hslot x1.hs (sCv q.b)⟩⟩ : AArgsR A DArgs)) (frame := F)
  case hd => decide
  case hmem =>
    simp only [defeqDCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]; xnormt; xentU
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hbslot := (x1.hs[sCv q.b]?.getD (0#32)).isLt
    exact ⟨h14, h15, ⟨hrdi, by rw [hrsi]; simp [hslot, sCv, ConLecheX86.Prove.F9.PinsC.ReducePin.sCv] at hbslot ⊢; lia, by decide, ⟨hvxlive, hvxdec⟩, ⟨hcvlive, hcvdec⟩⟩, hlo2,
      by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
  case hacc =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hA, hdacc⟩, hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s'' _
  simp only [defeqDCR, amCR]
  refine wpS_open2 (fun bb p' hp => ?_)
  obtain ⟨hm2, hres2, hg2⟩ := hp
  simp only [resZ] at hres2
  obtain ⟨hrdF, -⟩ : StackAt 32 t.regs.rsp.toBitVec := hsa.guard (by lia)
  have hq0 : RdOK s.regs.rsp.toBitVec 8 := hrdF.within (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := hrdF.within (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := hrdF.within (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hq24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := hrdF.within (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' rfl hkept, by xdrop hm⟩
  xend
  have hbt : bb = true :=
    hres2.mp (ConLecheX86.Prove.F9.PinsC.ReducePin.rpid_ne_of_beq_false (a := BitVec.setWidth 32 s''.regs.rax.toBitVec) ‹_›)
  subst hbt
  obtain ⟨hd1, hc1⟩ := liftC_ok hdq0
  obtain ⟨hd2, hc2⟩ := liftC_ok hm2
  simp only [fvxR] at hd2
  rw [hfv2, hfv1, ← hV0] at hd2
  rw [← hV0] at hd1
  have hR0 : q.x0.V.ovl = [] → ConLecheX86.Link.ResOK q.x0.env q.x0.st := by
    intro hov
    rw [hst0]
    refine H.hP.res x.S x.B x.σ x.g hv0 q.x0.env ?_ ?_
    · rw [← hst0, ← hV0]; exact hrep0.okv
    · rw [← hV0]; exact hov
  have hstA : A.C.store σ1.core = x1.st := hst1.symm
  have hwf1 : (A.C.store σ1.core).WF2 := by rw [hstA]; exact hrep1.img.wf2
  have hpins1 : PinsOK (A.C.store σ1.core) x1.hs := by rw [hstA]; exact hrep1.pins
  have happ1 : (A.C.store σ1.core).mkApp2 q.v (hslot x1.hs (sCv q.b)) = some (vx, x2.st) := by
    rw [hstA]; exact happ
  have hcheck := checkReducePinH_of H.hL hNH hEH q.x0 hst0.symm hrep0.img.wf2 hrep0.pins hrep0.okv hR0
    hchkel.1 hchkel.2.1 hchkel.2.2.1 hchkel.2.2.2 htg hd1 hwf1 hpins1 (by rw [hstA]; exact hrep1.closed) happ1 hd2
  have hlift := ConLecheX86.Prove.F9.PinsC.ReducePin.rpid_liftC (σ := x.σ) hcheck
  have hσ' : p'.1 = { x.σ with core := p'.1.core } := ConLecheX86.Prove.F9.PinsC.ReducePin.rpid_core_trans (ConLecheX86.Prove.F9.PinsC.ReducePin.rpid_core_trans hc1 rfl) hc2
  rw [← hσ'] at hlift
  unfold KPostR reducePinCR
  refine amC_retR A (v := ()) (σ' := p'.1) (g' := p'.2) ?_ rfl ?_ ?_ ?_ trivial ?_ ?_
  · rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
  · exact hkept
  · simp only [hr, fvxR, ← hV0, H.hK, CInfoH.cv]
    exact hlift
  · exact A.grows_trans hgr1 (A.grows_trans hgr2 hg2)
  have hn32 : x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec + 24#64).toNat := by rw [← hsp']; lia
  rw [hsp', ConLecheX86.Prove.F9.PinsC.ReducePin.rpid_area x.lo s.regs.rsp.toBitVec hn32]
  have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (pointsTo64_memRegion _ _))))))) hm
  simp only [ACellsR] at hm' ⊢
  xnormt
  xsep hm'
/-- **`id`, Bool**: the view closed, `defeq(vx, BI_CERTVAR_BOOL, 1)`, the pops, the return. -/
theorem kr_id_bool_pfR (hNH : NameHitF2) (hEH : ExprHitF2) : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp)
    (x2 : QX T) (vx : Handle), q.b = false →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx) :=
  fun q cN σ1 g1 x1 F1 x2 vx _ => kr_id_pfR hk H x R ra t hNH hEH q cN σ1 g1 x1 F1 x2 vx
/-- **`id`, Nat**: the view closed, `defeq(vx, BI_CERTVAR_NAT, 1)`, the pops, the return. -/
theorem kr_id_nat_pfR (hNH : NameHitF2) (hEH : ExprHitF2) : ∀ (q : KG T) (cN : CInfoH) (σ1 : DS A.C) (g1 : A.G) (x1 : QX T) (F1 : SepProp)
    (x2 : QX T) (vx : Handle), q.b = true →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.id q cN σ1 g1 x1 F1 x2 vx) :=
  fun q cN σ1 g1 x1 F1 x2 vx _ => kr_id_pfR hk H x R ra t hNH hEH q cN σ1 g1 x1 F1 x2 vx
end Regions
end ConLecheX86.F2.Prove.F9.PinsC.ReducePin

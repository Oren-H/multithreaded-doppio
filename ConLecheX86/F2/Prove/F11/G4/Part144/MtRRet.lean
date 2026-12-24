import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-- **The return region**: the frame given back, the saved registers restored, the answer in `rax`. -/
theorem r_ret {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GH T) (v : Option Handle) :
    (cuts2 T nd a R ra t).Region ((mtC T (nd + 64)).Outcome 0 a R ra t) (.ret g v) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, ⟨s0, hs0, hargs, hacc⟩, hres, hmodel, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
    hroom⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsp' : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
      rw [← hsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec by
    rw [← hsp]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt; lia] at hsr hsw
  unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots at hmem ⊢
  xnorm_at hmem
  xnormt
  xrun hk
  xend
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
    rw [← hsp]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt; lia
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T v g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmodel, hres, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
  · show s.regs.rsp.toBitVec + 144#64 = t.regs.rsp.toBitVec + 8#64
    rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [← hsp, frame17s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [hsp]; lia)]
  have hm' := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)))))) hm
  have hx : (mtSig (nd + 64)).xcells a.a = (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) := rfl
  have ho : ∀ nm, (mtSig (nd + 64)).out a.a v nm a.rt g.rt =
      memRegion a.rt (g.rt.toNat - a.rt.toNat) := fun _ => rfl
  rw [hx, ho]
  xsep hm'

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy

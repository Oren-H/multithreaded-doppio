import ConLecheX86.F2.Prove.F11.G4.P3Seeds
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.G2.ConsCtors
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P3SeedsMajor

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.F2.Prove.F11.G4.P3.ClassSeeds
open ConLecheX86.Prove.F11.G4.P3.ClassSeeds (NctxRO Args TmajSeedRO msSeedRO cells regs KeyMade SeedsMade seedsEnd SeedsGaps out sig)
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof (wpS_exP wpS_callA am_bind_ok allLive_ext ro_HsRO tm8 mr8 frame9)

variable [XHost] (T : TierI)

set_option maxHeartbeats 8000000 in
theorem r_major {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts2 T nd a R ra t).Region ((seedsEqC T nd).Outcome 0 a R ra t) (.major g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hrbp, hi, h12, hdone, hvl, hdal,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrtA, hroom, hnc, hvsl, hdas, henv⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, hnms, hlv, hlive⟩, -, hφt, hlim, hneed, -⟩ := id hargs.1
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  xrun hk
  case ht =>
    have hz' : s.regs.rbp.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.ms.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    have hneed' : a.lo.toNat + (nd + 112) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
    rw [hts] at hsr hsw
    simp only [MajMem, Frame]
    xrun hk
    xend
    have hd' : Done T.I a.a.ctx a.a.holes a.a.ms a.σ a.a.ms.length g.σ g.vs := hiN ▸ hdone
    have hrtle : a.rt.toNat ≤ g.rt.toNat := by lia
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.vs g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.F2.Prove.F11.G2.IdxSorts.Done.last hd', hvsl, hrep, hgeo, hka, hext, hφ, hext_pk, hrtle, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · simp only [fvWords, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd,
        sepConj_assoc] at hm
      have c := pointsTo64_memRegion
      have hm2 := Satisfies.mono (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono (c _ _)
        (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono (c _ _)
        (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono (c _ _)
        (sepConj_mono (c _ _) (sepConj_mono (c _ _) (sepConj_mono (c _ _) (Entails.refl _))))))))))))))) hm
      rw [hiN, List.take_length, List.drop_length, h12,
        show msSeedRO s.regs.rbx.toBitVec ([] : List TargetMajor) = emp from rfl, emp_sepConj] at hm2
      have hnc' := hnc
      have e1 : ((a.a.cA ↦₆₄ᵣ* a.a.cw) ∗ HsRO (a.a.cw.getD 1 0#64) a.a.ctx.names ∗
          HsRO (a.a.cw.getD 4 0#64) a.a.ctx.params) ⊢ NctxRO a.a.cA a.a.cw a.a.ctx := pure_intro hnc'
      have e2 : ∀ st : MachineData, st.regs.rax.toBitVec = a.rt →
          ((a.rt ↦₆₄ BitVec.ofNat 64 g.vs.length) ∗ SeedsMade (a.rt + 8#64) g.vs g.dAs ∗
          memRegion (a.rt + 8#64 + BitVec.ofNat 64 (24 * g.vs.length)) (24 * (a.a.ms.length - g.vs.length)) ∗
          SeedsGaps (seedsEnd a.rt a.a.ms.length) g.vs g.dAs g.rt ⊢ ClassSeeds.out a.a g.vs st a.rt g.rt) :=
        fun st hst => SepProp.entails_trans (Entails.sepExists_right g.dAs
          (pure_intro ⟨hdal, by lia, by lia, hdas⟩)) (pure_intro hst)
      simp only [sig]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono (sepConj_mono_left e1) (sepConj_mono_left (e2 _ rfl)))))))) ?_
      have hX : a.lo.toNat + 104 ≤ (s.regs.rsp.toBitVec + 104#64).toNat := by rw [← htsp]; lia
      rw [htsp, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.frame13 hX]
      have f0 : s.regs.rsp.toBitVec + 104#64 - 104#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f1 : s.regs.rsp.toBitVec + 104#64 - 96#64 = s.regs.rsp.toBitVec + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f2 : s.regs.rsp.toBitVec + 104#64 - 88#64 = s.regs.rsp.toBitVec + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f3 : s.regs.rsp.toBitVec + 104#64 - 80#64 = s.regs.rsp.toBitVec + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f4 : s.regs.rsp.toBitVec + 104#64 - 72#64 = s.regs.rsp.toBitVec + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f5 : s.regs.rsp.toBitVec + 104#64 - 64#64 = s.regs.rsp.toBitVec + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f6 : s.regs.rsp.toBitVec + 104#64 - 56#64 = s.regs.rsp.toBitVec + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f7 : s.regs.rsp.toBitVec + 104#64 - 48#64 = s.regs.rsp.toBitVec + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f8 : s.regs.rsp.toBitVec + 104#64 - 40#64 = s.regs.rsp.toBitVec + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f9 : s.regs.rsp.toBitVec + 104#64 - 32#64 = s.regs.rsp.toBitVec + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f10 : s.regs.rsp.toBitVec + 104#64 - 24#64 = s.regs.rsp.toBitVec + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f11 : s.regs.rsp.toBitVec + 104#64 - 16#64 = s.regs.rsp.toBitVec + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have f12 : s.regs.rsp.toBitVec + 104#64 - 8#64 = s.regs.rsp.toBitVec + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12]
      xsep hm2
  case h.hf =>
    have hnz : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hnz
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : g.i < a.a.ms.length := by lia
    have hcs : a.a.ms.drop g.i = a.a.ms[g.i] :: a.a.ms.drop (g.i + 1) := List.drop_eq_getElem_cons hlt
    have hneed' : a.lo.toNat + (nd + 112) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
    rw [hts] at hsr hsw
    simp only [MajMem, Frame]
    rw [hcs, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.msSeedRO_cons]
    refine ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.wpS_tseed (A := s.regs.rbx.toBitVec) (M := a.a.ms[g.i]) (F := ?F1) (by xent) (fun tm hok hrd => ?_)
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := tm8 hok
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
    have hr4 : RdOK (s.regs.rbx.toBitVec + 4#64) 4 := hrd.sub 4 4 (by lia)
    xrun hk
    case ht.h.h =>
      have hne : (BitVec.setWidth 32 w2 == 4294967295#32) = false := by assumption
      obtain ⟨j0, hj0⟩ : ∃ j, (a.a.ms[g.i]).member = some j := by
        have hm0 := hok.member
        cases hmm : (a.a.ms[g.i]).member with
        | none =>
          exfalso
          simp only [TmMember, hmm, lo32, List.getD_cons_succ, List.getD_cons_zero] at hm0
          rw [hm0] at hne
          exact absurd hne (by decide)
        | some j => exact ⟨j, rfl⟩
      xcut (.major ⟨g.i + 1, g.σ, g.x, g.φ, g.rt, g.vs, g.dAs⟩)
      · refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ?_, ?_, show g.i + 1 ≤ _ by lia, h12,
          Done.skip hlt hj0 hdone, show g.vs.length ≤ g.i + 1 by lia, hdal, hrep, hgeo, hka, hext, hφ, hext_pk, hrtA, hroom, hnc,
          hvsl, hdas, henv⟩
        · first | rfl | exact hdf
        · show s.regs.rbx.toBitVec + 64#64 = _
          rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        · show (s.regs.rbp.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rbp.toBitVec.isLt
          lia
      · have hcl := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.tseed_close (A := s.regs.rbx.toBitVec) hok hrd
        have hcl2 := hcl
        simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc,
          BitVec.reduceAdd] at hcl
        simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp] at hcl2
        have ht : a.a.ms.take (g.i + 1) = a.a.ms.take g.i ++ [a.a.ms[g.i]] := List.take_succ_eq_append_getElem hlt
        have hlt' : (a.a.ms.take g.i).length = g.i := by rw [List.length_take]; lia
        have e9 : msSeedRO s.regs.rbx.toBitVec [a.a.ms[g.i]] = TmajSeedRO s.regs.rbx.toBitVec a.a.ms[g.i] := by
          rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.msSeedRO_cons]; exact sepConj_emp _
        show m ⊨ _
        simp only [MajMem, Frame]
        rw [ht, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.msSeedRO_append, hlt', ← hrbx, e9]
        first
          | (have hm'' := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.sat_close (by xent) hcl hm; xsep hm'')
          | (have hm'' := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.sat_close (by xent) hcl2 hm; xsep hm'')
      · show (2 ^ 32 + 1) * (a.a.ms.length - (g.i + 1)) < (2 ^ 32 + 1) * (a.a.ms.length - g.i); lia
    case h.h.hf.h.h.h =>
      have heq : BitVec.setWidth 32 w2 = 4294967295#32 := by assumption
      have hMn : (a.a.ms[g.i]).member = none := by
        have hm0 := hok.member
        cases hmm : (a.a.ms[g.i]).member with
        | none => rfl
        | some j =>
          exfalso
          simp only [TmMember, hmm, lo32, List.getD_cons_succ, List.getD_cons_zero] at hm0
          exact hm0.1 heq
      rw [ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.tsRest_none _ hMn]
      have hvi : g.vs.length < a.a.ms.length := by lia
      have hslot := ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.slot_split s.regs.r12.toBitVec (a.a.ms.length - g.vs.length - 1) (by lia)
      rw [show a.a.ms.length - g.vs.length - 1 + 1 = a.a.ms.length - g.vs.length by lia] at hslot
      rw [hslot]
      have hle2 := hroom.le2
      have hrl := a.rl.isLt
      have hw := hra.2.2.2.sub (8 + 24 * g.vs.length) 24 (by lia)
      rw [show a.rt + BitVec.ofNat 64 (8 + 24 * g.vs.length) = s.regs.r12.toBitVec by
        rw [h12, BitVec.add_assoc, BitVec.ofNat_add_ofNat]] at hw
      xrun hk
      have hsr' : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
        have := congrArg BitVec.toNat hts
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
        have := t.regs.rsp.toBitVec.isLt
        lia
      have e8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
      have hsplit : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
          memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
            memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
        rw [memRegion_split_below (n := 8) (by lia), e8]
      rw [hsplit]
      have hnpc : (BitVec.setWidth 32 w1).toNat = (a.a.ms[g.i]).nPc := hok.npc
      have hnpcl : (a.a.ms[g.i]).nPc < 2 ^ 32 := hnpc ▸ BitVec.isLt _
      have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 w1) <<< 2).toNat = 4 * (a.a.ms[g.i]).nPc := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, hnpc, Nat.shiftLeft_eq]
        simp only [Nat.reducePow]
        lia
      have hrtle : a.rt.toNat ≤ g.rt.toNat := by lia
      refine wpS_callA (F := ?F) (by xtgt) hal0 ⟨a.rb, g.rt, a.rl⟩ a.S ?hmem ?h14 hroom
        (hra.mono hrtle hroom.le2) ?hal ?hdf ?hstk ?hret ?hend
      case hmem => xent
      case h14 => rw [h14]; exact hS
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        have h1 := harea.below (n := 112) (by lia)
        rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
        exact StackArea.guard (slack := 0) h1 (by rw [e8]; lia)
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.end_R (by xent) hm'
      case hret =>
        intro s1 hax hle
        dsimp only at hax hle ⊢
        rw [hrdi] at hle ⊢
        have hR8 : round8 (4 * (a.a.ms[g.i]).nPc) ≤ a.rl.toNat - g.rt.toNat := by
          have := hroom.al_top; have := hroom.al_lim; unfold round8; lia
        have hR8' : 4 * (a.a.ms[g.i]).nPc ≤ round8 (4 * (a.a.ms[g.i]).nPc) := by unfold round8; lia
        have hrt' : (g.rt + BitVec.ofNat 64 (round8 (4 * (a.a.ms[g.i]).nPc))).toNat =
            g.rt.toNat + round8 (4 * (a.a.ms[g.i]).nPc) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by lia),
            Nat.mod_eq_of_lt (by lia)]
        have hj' : (g.rt + BitVec.ofNat 64 (4 * (a.a.ms[g.i]).nPc)).toNat = g.rt.toNat + 4 * (a.a.ms[g.i]).nPc := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by lia),
            Nat.mod_eq_of_lt (by lia)]
        have hsplitA : memRegion g.rt (round8 (4 * (a.a.ms[g.i]).nPc)) = memRegion g.rt (4 * (a.a.ms[g.i]).nPc) ∗
            memRegion (g.rt + BitVec.ofNat 64 (4 * (a.a.ms[g.i]).nPc))
              (round8 (4 * (a.a.ms[g.i]).nPc) - 4 * (a.a.ms[g.i]).nPc) := by
          have e := memRegion_split g.rt (4 * (a.a.ms[g.i]).nPc)
            (round8 (4 * (a.a.ms[g.i]).nPc) - 4 * (a.a.ms[g.i]).nPc) (by lia)
          rw [show 4 * (a.a.ms[g.i]).nPc + (round8 (4 * (a.a.ms[g.i]).nPc) - 4 * (a.a.ms[g.i]).nPc) =
            round8 (4 * (a.a.ms[g.i]).nPc) by lia] at e
          exact e
        rw [hsplitA]
        xrun hk
        have hi0 : (BitVec.setWidth 32 w0).toNat = (a.a.ms[g.i]).ind := hok.ind
        have hi1 : (BitVec.setWidth 32 (w0 >>> 32)).toNat = (a.a.ms[g.i]).lvls := hok.lvls
        have hv0 : BitVec.setWidth 32 w0 = BitVec.ofNat 32 (a.a.ms[g.i]).ind := by
          apply BitVec.eq_of_toNat_eq
          rw [hi0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hi0 ▸ BitVec.isLt _)]
        have hv1 : BitVec.setWidth 32 (w0 >>> 32) = BitVec.ofNat 32 (a.a.ms[g.i]).lvls := by
          apply BitVec.eq_of_toNat_eq
          rw [hi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hi1 ▸ BitVec.isLt _)]
        have hv2 : BitVec.setWidth 32 w1 = BitVec.ofNat 32 (a.a.ms[g.i]).nPc := by
          apply BitVec.eq_of_toNat_eq
          rw [hnpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnpcl]
        xcut (.ds ⟨g, a.a.ms[g.i], [w0, w1, w2, w3, w4, w5, w6, w7], g.rt, 0, g.σ, g.x, g.φ,
          g.rt + BitVec.ofNat 64 (round8 (4 * (a.a.ms[g.i]).nPc)), []⟩)
        · refine ⟨⟨htsp, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hrbx, hrbp,
            List.getElem?_eq_getElem hlt, hMn, hok, hrd, h12, rfl, Nat.zero_le _, rfl, hdone, hvl, hdal,
            DoneD.zero _ _ _ _ _, hrep, hgeo, hka, hext, hφ, hext_pk, hrtA, ?_, ?_, hnc, hvsl, (by intro _ h; cases h),
            ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.DasOK.mono hdas (show g.rt.toNat ≤ (g.rt + BitVec.ofNat 64 (round8 (4 * (a.a.ms[g.i]).nPc))).toNat by
              rw [hrt']; lia), henv⟩
          · first | rfl | exact hdf
          · show g.rt.toNat + 4 * (a.a.ms[g.i]).nPc ≤ _
            rw [hrt']; lia
          · exact ⟨by rw [hrt']; have := hroom.le1; lia, by rw [hrt']; lia,
              by rw [hrt']; have := hroom.al_top; unfold round8; lia, hroom.al_lim⟩
        · show m ⊨ _
          simp only [DsMem, Frame, ConLecheX86.Prove.F11.G4.P3.ClassSeedsProof.KeyPart, jA, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
            Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
          rw [hrt', hj', show g.rt.toNat + round8 (4 * (a.a.ms[g.i]).nPc) - (g.rt.toNat + 4 * (a.a.ms[g.i]).nPc) =
            round8 (4 * (a.a.ms[g.i]).nPc) - 4 * (a.a.ms[g.i]).nPc by lia, ← hv0, ← hv1, ← hv2,
            show IbList g.rt ([] : List (BitVec 32)) = emp from rfl, emp_sepConj, hsplit]
          rw [hax] at hm
          xsep hm
        · show (2 ^ 32 + 1) * (a.a.ms.length - g.i - 1) + ((a.a.ms[g.i]).nPc - 0) + 1 <
            (2 ^ 32 + 1) * (a.a.ms.length - g.i)
          lia

end ConLecheX86.F2.Prove.F11.G4.P3.ClassSeedsProof

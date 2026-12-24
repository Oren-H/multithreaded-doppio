import ConLecheX86.F2.Prove.F11.NestN.NctxPre
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxJoin
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.F11.NestN.NctxModel
import ConLecheX86.F2.Prove.F11.NestN.NctxRegion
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive ShapeHdr MsIn AlA FlA shMembers shCtors)
open ConLecheX86.F2.Prove.F11.G2 (allocIC flagsAtG)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)
open ConLecheX86.F2.Prove.F11.NestN.NctxCode (code b0 b1 b2)

variable [XHost]

set_option maxRecDepth 20000

section Regions

variable (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The entry: the prologue, the two give-ups, `ib_alloc`, the three array pointers; ends at the loop
head. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop)
    (n0 n1 n2 n3 n4 : Nat)
    (hal : (allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T NcA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T FA (max n0 (max n1 (max n2 (max n3 n4)))) a R ra t).Region
      ((ctxC T FA (max n0 (max n1 (max n2 (max n3 n4))))).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hal16, hargs, hacc, hret8⟩ := hpre
  obtain ⟨h14, h15, ⟨hrdi, hshape, hFA, hlive, hsum⟩, hrep, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hracc, hroacc, harea⟩ := id hacc
  obtain ⟨hdr, hhdr, hshdr⟩ := id hshape
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hwstk : WrOK a.lo (s.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) := harea.2.2
  have hhdrl : hdr.length = 9 := hshdr.1
  have hpa : s.regs.rdi.toBitVec = a.a.pa := hrdi
  have hrdhdr : RdOK s.regs.rdi.toBitVec 72 := by
    rw [hpa]; have h := ConLecheX86.F2.Prove.F11.NestN.Nctx.InRO.rd hroacc hhdr; rw [hhdrl] at h; exact h
  have hneed' : a.lo.toNat + (48 + max n0 (max n1 (max n2 (max n3 n4)))) ≤
      s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  simp only [ctxC, ibC, ctxSig, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj] at hmem ⊢
  rw [← hspb, frame5 h40, ro_eq1 hhdr, ← hpa]
  xrunH hk
  ·
    xend
    simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, give_mem hm⟩
  ·
    xend
    simp only [← SepProp.sepConj_assoc] at hm
    exact Or.inr ⟨⟨GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, give_mem hm⟩
  ·
    have hne : (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0) == 0#32) = false := by assumption
    have hul : (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)).ult 16777216#32 = true := by assumption
    have hkval : (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)).toNat = a.a.p.members.length := by
      rw [shiftRight_zero64]; exact hshdr.2.1
    have hk0 : 0 < a.a.p.members.length := by
      rw [← hkval]
      rcases Nat.eq_zero_or_pos (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)).toNat with hc | hc
      · rw [show BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0) = 0#32 from
          BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; lia)] at hne
        simp at hne
      · exact hc
    have hlt24 : a.a.p.members.length < 2 ^ 24 := by
      rw [← hkval]
      have h : (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)).toNat < 16777216 := by
        simpa [BitVec.ult] using hul
      lia
    have hK : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat =
        a.a.p.members.length := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hkval
    have hrsp40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hal16' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hspb]; exact hal16
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have h := harea.below (n := 48) (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo,
        a.lim, a.rb, a.rt, a.rl, ⟨128 + 12 * a.a.p.members.length⟩⟩ : IArgs T AlA)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
      ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hxargs => trivial
    case hmem => delta IAt; dsimp only [allocIC]; xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      show ((BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) +
        BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 2#64) <<< 2 + 128#64).toNat = _
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, hK]
      lia
    case hrep => exact hrep
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + n0 + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hracc
    case hxacc => exact trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
      · first | exact hsaved.2.2.2.2.1 | (rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1)
      · first | exact hsaved.2.2.2.2.2 | (rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2)
      · xabs hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hmod _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 _
      dsimp only at hmod hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hσ : σ1 = a.σ := by
        injection hmod with hmod'
        exact (congrArg Prod.snd hmod').symm
      delta IAt
      dsimp only
      simp only [SepProp.emp_sepConj]
      rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
        sepConj_pure_left_comm]
      refine wpS_pure ?_
      rintro ⟨hrax, hrtn⟩
      refine wpS_ent (SepProp.pure_elim fun _ => SepProp.entails_refl _) ?_
      refine wpS_ent (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
          (room_split_front a.rt a.a.p.members.length (by lia)))))) ?_
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_ex ?_
      intro cw
      refine wpS_ex ?_
      intro nm
      refine wpS_ex ?_
      intro nx
      refine wpS_ex ?_
      intro fm
      rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
        sepConj_pure_left_comm]
      refine wpS_pure ?_
      rintro ⟨hcwl, hnml, hnxl, hfml⟩
      refine wpS_ent (SepProp.pure_elim fun _ => SepProp.entails_refl _) ?_
      have hr8 : 128 + 12 * a.a.p.members.length ≤ round8 (128 + 12 * a.a.p.members.length) := by
        unfold round8; lia
      have hwrX : WrOK a.rt (128 + 12 * a.a.p.members.length) := by
        have h := hracc.2.2.2
        have h2 := hroom1.le2
        exact fun j hj => h j (by lia)
      have hrdX : RdOK a.rt (128 + 12 * a.a.p.members.length) := RdOK.of_wr hwrX
      have hwr128 : WrOK a.rt 128 := fun j hj => hwrX j (by lia)
      have hrd128 : RdOK a.rt 128 := RdOK.of_wr hwr128
      have hrax' : s1.regs.rax.toBitVec = a.rt := hrax
      rw [← hrax'] at hwrX hrdX hwr128 hrd128 ⊢
      xrunH hk
      xcut (Cut.lists (⟨0, x1, φ1, rt1, s1.regs.rax.toBitVec, hdr.getD 6 0#64,
        ((cw.set 1 (s1.regs.rax.toBitVec + 128#64)).set 5
            (s1.regs.rax.toBitVec + 128#64 +
              BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64)).set 6
          (s1.regs.rax.toBitVec + 128#64 +
              BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64 +
            BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64),
        nm, nx, fm⟩ : GL T))
      case pre =>
        have hmul : BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64 =
            BitVec.ofNat 64 (4 * a.a.p.members.length) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hK]
          lia
        have h1 : (((cw.set 1 (s1.regs.rax.toBitVec + 128#64)).set 5
              (s1.regs.rax.toBitVec + 128#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64)).set 6
            (s1.regs.rax.toBitVec + 128#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64 +
              BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64)).getD 1 0#64 =
            aNm s1.regs.rax.toBitVec := by
          rw [getD_set_other _ 6 1 _ _ (by lia), getD_set_other _ 5 1 _ _ (by lia),
            getD_set_self2 cw 1 _ _ (by lia)]
        have h5 : (((cw.set 1 (s1.regs.rax.toBitVec + 128#64)).set 5
              (s1.regs.rax.toBitVec + 128#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64)).set 6
            (s1.regs.rax.toBitVec + 128#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64 +
              BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64)).getD 5 0#64 =
            aIx s1.regs.rax.toBitVec a.a.p.members.length := by
          rw [getD_set_other _ 6 5 _ _ (by lia),
            getD_set_self2 (cw.set 1 (s1.regs.rax.toBitVec + 128#64)) 5 _ _
              (by rw [List.length_set]; lia), hmul]
        have h6 : (((cw.set 1 (s1.regs.rax.toBitVec + 128#64)).set 5
              (s1.regs.rax.toBitVec + 128#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64)).set 6
            (s1.regs.rax.toBitVec + 128#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64 +
              BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) * 4#64)).getD 6 0#64 =
            aFm s1.regs.rax.toBitVec a.a.p.members.length := by
          rw [getD_set_self2 _ 6 _ _ (by rw [List.length_set, List.length_set]; lia), hmul]
        refine ⟨⟨?_, hpa, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept, ?_, ?_,
            ⟨s, hsp, hargs, hacc⟩, hal16⟩,
          ⟨hσ ▸ hrep1, hgeo1, hka1, hφ1, (by subst hσ; exact hext1_pk), hrt1, hroom1⟩,
          ⟨show a.rt.toNat = s1.regs.rax.toBitVec.toNat from by rw [hrax'],
            show s1.regs.rax.toBitVec.toNat + round8 (128 + 12 * a.a.p.members.length) = rt1.toNat from
              by rw [hrax']; lia,
            hk0, hlt24, hwrX⟩,
          ⟨hdr, hhdr, hshdr, rfl⟩,
          ⟨by rw [List.length_set, List.length_set, List.length_set]; exact hcwl,
            hnml, hnxl, hfml, h1, h5, h6, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
          rfl, hK, (by first | exact trivial | rfl), Nat.zero_le _, ?_, h1, h5, h6⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
          rw [← hspb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · rw [← hsaved.2.2.2.2.1]; exact h14
        · rw [← hsaved.2.2.2.2.2]; exact h15
        ·
          rfl
      case mem =>
        show _ ⊨ _
        unfold CM Made
        dsimp only
        have e40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        have e8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e40, e32, e24, e16, e8, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1,
          ro_eq1 hhdr, ← hpa]
        xsep hm
      case meas => lia

end Regions

end ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf

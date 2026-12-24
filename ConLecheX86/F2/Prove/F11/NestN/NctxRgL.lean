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
/-- The copy loop. -/
theorem r_lists {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop)
    (n0 n1 n2 n3 n4 : Nat)
    (a : IArgs T NcA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T) :
    (cuts2 T FA (max n0 (max n1 (max n2 (max n3 n4)))) a R ra t).Region
      ((ctxC T FA (max n0 (max n1 (max n2 (max n3 n4))))).Outcome 0 a R ra t) (.lists g) := by
  xenter hk
  obtain ⟨hfr, himg, hroom, hshape, hfill, hbp, h12, hcx, hile, h13, hdx, hsi, hdi⟩ := hpre
  obtain ⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩ := hfr
  obtain ⟨hrep, hgeo, hka, hφ, hφ_pk, hrtle, hrok⟩ := himg
  obtain ⟨hXge, hXtop, hpos, hlt24, hwr⟩ := hroom
  obtain ⟨hdr, hhdr, hshdr, hM⟩ := hshape
  obtain ⟨hcwl, hnml, hnxl, hfml, hc1, hc5, hc6, hpref⟩ := hfill
  unfold CM Made at hmem ⊢
  rcases Nat.lt_or_ge g.i a.a.p.members.length with hiN | hiN
  ·
    obtain ⟨e, hEin, hElen, hEnm, hEty, hEdc, hEix, hEnc, hElps, hEcs⟩ := hshdr.2.2.2.2.2.2 g.i hiN
    rw [hM] at hEin
    have hroacc : ROAcc a.a.R := hacc.2.2.1
    have hrdE : RdOK s.regs.r13.toBitVec 40 := by
      rw [h13]; have h := ConLecheX86.F2.Prove.F11.NestN.Nctx.InRO.rd hroacc hEin; rw [hElen] at h; exact h
    have hw1 : WrOK (aNm g.X) (12 * a.a.p.members.length) := hwr.sub 128 _ (by lia)
    have hw2 : WrOK (aIx g.X a.a.p.members.length) (8 * a.a.p.members.length) :=
      hw1.sub (4 * a.a.p.members.length) _ (by lia)
    have hw3 : WrOK (aFm g.X a.a.p.members.length) (4 * a.a.p.members.length) :=
      hw2.sub (4 * a.a.p.members.length) _ (by lia)
    rw [← hdx] at hw1
    rw [← hsi] at hw2
    rw [← hdi] at hw3
    rw [ro_eq1 hEin, ← h13, ← hdx, ← hsi, ← hdi]
    xrunH hk
    ·
      exfalso
      have hult : BitVec.ult s.regs.rcx.toBitVec s.regs.r12.toBitVec = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hult
      lia
    ·
      xrunH hk
      xcut (Cut.lists (⟨g.i + 1, g.x, g.φ, g.rt, g.X, g.M, g.cw,
        g.nm.set g.i (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0)),
        g.nx.set g.i (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)),
        g.fm.set g.i (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))⟩ : GL T))
      case pre =>
        refine ⟨⟨htsp, hbx, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal16⟩,
          ⟨hrep, hgeo, hka, hφ, hφ_pk, hrtle, hrok⟩, ⟨hXge, hXtop, hpos, hlt24, hwr⟩,
          ⟨hdr, hhdr, hshdr, hM⟩, ⟨?_, ?_, ?_, ?_, hc1, hc5, hc6, ?_⟩, hbp, h12, ?_, ?_, ?_, hdx, hsi, hdi⟩
        · exact hcwl
        · rw [List.length_set]; exact hnml
        · rw [List.length_set]; exact hnxl
        · rw [List.length_set]; exact hfml
        ·
          intro j hj
          replace hj : j < g.i + 1 := hj
          rcases Nat.lt_or_ge j g.i with hjl | hjg
          · rw [getD_set_other _ _ _ _ _ (Nat.ne_of_lt hjl),
              getD_set_other _ _ _ _ _ (Nat.ne_of_lt hjl),
              getD_set_other _ _ _ _ _ (Nat.ne_of_lt hjl)]
            exact hpref j hjl
          · have hje : j = g.i := by lia
            subst hje
            rw [getD_set_self2 g.nm g.i _ _ (by lia), getD_set_self2 g.nx g.i _ _ (by lia),
              getD_set_self2 g.fm g.i _ _ (by lia)]
            refine ⟨?_, ?_, ?_⟩
            · rw [BlockShape.memberNames, getD_map_at _ _ _ _ hiN, ← hEnm, shiftRight_zero64]
            · rw [BlockShape.nIdxs, getD_map_at _ _ _ _ hiN, ← hEix]
            · rw [BlockShape.formers, List.map_map, getD_map_at _ _ _ _ hiN]
              simp only [Function.comp_apply]
              rw [← hEty]
        ·
          show (s.regs.rcx.toBitVec + 1#64).toNat = g.i + 1
          have hb : s.regs.rcx.toBitVec.toNat < 2 ^ 24 := by lia
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          lia
        · lia
        ·
          show s.regs.r13.toBitVec + 40#64 = g.M + BitVec.ofNat 64 (40 * (g.i + 1))
          rw [h13]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case mem =>
        show _ ⊨ _
        rw [hcx] at hm
        unfold CM Made
        rw [ro_eq1 hEin, ← h13, ← hdx, ← hsi, ← hdi]
        xsep hm
      case meas => lia
  ·
    xrunH hk
    ·
      xcut (Cut.listed g)
      case pre =>
        exact ⟨⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩,
          ⟨hrep, hgeo, hka, hφ, hφ_pk, hrtle, hrok⟩, ⟨hXge, hXtop, hpos, hlt24, hwr⟩,
          ⟨hdr, hhdr, hshdr, hM⟩, ⟨hcwl, hnml, hnxl, hfml, hc1, hc5, hc6, hpref⟩, hbp, h12,
          Nat.le_antisymm hile hiN⟩
      case mem => show _ ⊨ _; unfold CM Made; xsep hm
      case meas => lia
    ·
      exfalso
      have hult : BitVec.ult s.regs.rcx.toBitVec s.regs.r12.toBitVec = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq] at hult
      lia

end Regions

end ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf

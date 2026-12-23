import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsEntry
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsFilt

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code code_eq_text)
open ConLecheX86.WordArrays (wordsRO_splitB pointsToWords64_append)

/-! ## The filter's addresses, one entry at a time -/

/-! ## Opening the memory assertion inside a block -/

variable [XHost]

omit [XHost] in
/-- A pure atom keeps its fact. -/
theorem cc_pure_keep {φ : Prop} : (⌜φ⌝ : SepProp) ⊢ ⌜φ⌝ ∗ ⌜φ⌝ := by
  intro h hp
  rw [pure_sepConj]; exact ⟨hp.2, hp⟩

variable (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **The filter region.** -/
theorem filt_region {k : Nat} (hk : XInfixAt code k) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : FiltRegion T L nd := by
  intro a R ra t G J Fl
  xenter hk
  obtain ⟨hbase, hcf, hcm, hff, hi, hrsi, hrcx, hr8, hrax, hrdx, hew, hrt⟩ := hpre
  simp only [FiltMem] at hmem ⊢
  have hsp64 := s.regs.rsp.toBitVec.isLt
  xrun hk
  case ht =>
    rename_i hz
    have hz' : s.regs.rcx.toBitVec = 0#64 := by assumption
    have hin : Fl.i = J.M.nfs.length := by
      have := congrArg BitVec.toNat hz'; rw [hrcx] at this; simp at this; omega
    xcut (.filtd G J Fl)
    · refine ⟨hbase, hcf, hcm, hff, hin, hr8, hrax, ?_, hrt⟩
      have hasl' := hff.2.2.2.1
      rw [hew, hin, List.take_of_length_le (by omega), List.take_of_length_le (Nat.le_refl _)]
    · exact hm
    · show measFiltd T a G J < measIn T a G J + 2 * (J.M.nfs.length - Fl.i) + 2
      unfold measFiltd; omega
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.rcx.toBitVec == 0#64) = false := by assumption
    have hlt : Fl.i < J.M.nfs.length := by
      have h1 : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hne
      rcases Nat.lt_or_ge Fl.i J.M.nfs.length with h2 | h2
      · exact h2
      · exfalso; apply h1; apply BitVec.eq_of_toNat_eq; rw [hrcx]; simp; omega
    obtain ⟨hjl, hjct, htmok, hasl, hLE, hEt⟩ := hff
    simp only [CcCellsOpen]
    refine cc_fact (X := ⌜Fl.as.length = J.M.nfs.length ∧ RdOK (tmNfs Fl.tm) (8 * Fl.as.length)⌝) (by xent)
      cc_pure_keep (fun hfa => ?_)
    obtain ⟨-, hrdn⟩ := hfa
    refine cc_fact (X := CsRO (tmCtors Fl.tm) J.M.ctors (LocOf a.a.E J.M)) (by xent) cc_csRO_keep (fun hfc => ?_)
    obtain ⟨cw, hcsr⟩ := hfc
    have hname : Fl.ct.1.name < 2 ^ 32 := by
      have hj := (hcsr.2 J.ys.length hjl).1
      have hct : J.M.ctors[J.ys.length] = Fl.ct := by
        rw [List.getElem?_eq_getElem hjl] at hjct; exact Option.some.inj hjct
      rw [hct] at hj; rw [← hj]; exact BitVec.isLt _
    have hia : Fl.i < Fl.as.length := by omega
    have haddr : tmNfs Fl.tm + BitVec.ofNat 64 Fl.i * 8#64 = s.regs.rsi.toBitVec := by
      rw [hrsi]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hrd8 : RdOK s.regs.rsi.toBitVec 8 := by rw [hrsi]; exact hrdn.sub (8 * Fl.i) 8 (by omega)
    rw [ConLecheX86.WordArrays.wordsRO_split (tmNfs Fl.tm) Fl.as Fl.i hia, haddr, cc_nfsCells_split Fl.as J.M.nfs Fl.i hlt hasl]
    refine cc_open_nfs (c := Fl.as.getD Fl.i 0#64) (e := J.M.nfs[Fl.i]) (by xent) (fun nw hok hrd => ?_)
    have hewl : Fl.ew.length ≤ Fl.i := by
      rw [hew]; exact Nat.le_trans (esAddrs_length_le _ _ _) (by simp only [List.length_take]; exact Nat.min_le_left _ _)
    have hsz : 8 + 8 * J.M.nfs.length - 8 * Fl.ew.length = 8 + (8 * J.M.nfs.length - 8 * Fl.ew.length) := by omega
    have hcell : Fl.E + BitVec.ofNat 64 (8 * Fl.ew.length) = s.regs.rax.toBitVec + s.regs.r8.toBitVec * 8#64 := by
      rw [hrax]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr8]; omega
    have hnwl : nw.length = 5 := hok.len
    simp only [EsList]
    rw [hsz, memRegion_split _ 8 _ (by omega), hcell]
    obtain ⟨-, -, -, -, -, -, -, ⟨s0, -, -, hacc0⟩, -⟩ := id hbase
    have hwr0 : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hacc0.2.1.2.2.2
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, hgrt, hgok, -⟩, hrtL, -⟩ := id hcf
    have hrl := a.rl.isLt
    have hE := Fl.E.isLt
    have hwr : WrOK (s.regs.rax.toBitVec + s.regs.r8.toBitVec * 8#64) 8 := by
      have := hwr0.sub (Fl.E.toNat + 8 * Fl.ew.length - a.rt.toNat) 8 (by have := hgok.le2; omega)
      rw [← hcell]
      have hgt := G.g.rt.isLt
      have e : a.rt + BitVec.ofNat 64 (Fl.E.toNat + 8 * Fl.ew.length - a.rt.toNat) =
          Fl.E + BitVec.ofNat 64 (8 * Fl.ew.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [← e]; exact this
    have hctor : (BitVec.setWidth 32 (nw.getD 1 0#64 >>> 0)).toNat = J.M.nfs[Fl.i].ctor := by
      have := hok.ctor; simp only [lo32] at this; rw [BitVec.ushiftRight_zero]; exact this
    have hdx32 : (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = Fl.ct.1.name := by
      rw [BitVec.toNat_setWidth, hrdx, Nat.mod_eq_of_lt hname]
    have hgt := G.g.rt.isLt
    have hrsi' : s.regs.rsi.toBitVec + 8#64 = tmNfs Fl.tm + BitVec.ofNat 64 (8 * (Fl.i + 1)) := by
      rw [hrsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hrcx' : (s.regs.rcx.toBitVec - 1#64).toNat = J.M.nfs.length - (Fl.i + 1) := by
      have h1 : 1 ≤ s.regs.rcx.toBitVec.toNat := by omega
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hcell8 : s.regs.rax.toBitVec + s.regs.r8.toBitVec * 8#64 + 8#64 =
        Fl.E + BitVec.ofNat 64 (8 * (Fl.ew.length + 1)) := by
      rw [← hcell, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hcl : ∀ (F : SepProp) (m : DataMem), m ⊨ ((Fl.as.getD Fl.i 0#64 ↦₆₄ᵣ* nw) ∗
        HsRO (nw.getD 2 0#64) J.M.nfs[Fl.i].ds) ∗ F → m ⊨ NfsRO (Fl.as.getD Fl.i 0#64) J.M.nfs[Fl.i] ∗ F :=
      fun F m h => SepProp.Satisfies.mono (sepConj_mono_left
        (by unfold NfsRO; refine entails_trans ?_ (sepExists_intro nw); rw [pure_sepConj_of_true ⟨hok, hrd⟩]
            exact entails_refl _)) h
    xrun hk
    case ht.h.h =>
      rename_i hneq
      have hne' : (J.M.nfs[Fl.i].ctor == Fl.ct.1.name) = false := by
        rw [beq_eq_false_iff_ne]; intro hc
        have : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.setWidth 32 (nw.getD 1 0#64 >>> 0) :=
          BitVec.eq_of_toNat_eq (by rw [hdx32, hctor, hc])
        simp [this] at hneq
      xcut (.filt G J { Fl with i := Fl.i + 1 })
      · refine ⟨hbase, hcf, hcm, ⟨hjl, hjct, htmok, hasl, hLE, hEt⟩, by dsimp only; omega, hrsi', hrcx', hr8, hrax,
          hrdx, ?_, hrt⟩
        show Fl.ew = esAddrs (Fl.as.take (Fl.i + 1)) (J.M.nfs.take (Fl.i + 1)) Fl.ct.1.name
        rw [esAddrs_take_succ hlt hasl, ← hew, hne']; simp
      · have hm2 := hcl _ _ hm
        simp only [FiltMem, CcCellsOpen, EsList]
        rw [ConLecheX86.WordArrays.wordsRO_split (tmNfs Fl.tm) Fl.as Fl.i hia, haddr,
          cc_nfsCells_split Fl.as J.M.nfs Fl.i hlt hasl, hsz,
          memRegion_split (Fl.E + BitVec.ofNat 64 (8 * Fl.ew.length)) 8 _ (by omega), hcell]
        xsep hm2
      · show measIn T a G J + 2 * (J.M.nfs.length - (Fl.i + 1)) + 2 < measIn T a G J + 2 * (J.M.nfs.length - Fl.i) + 2
        omega
    case h.h.hf.h.h.h.h =>
      rename_i heq
      have heq' : (J.M.nfs[Fl.i].ctor == Fl.ct.1.name) = true := by
        rw [beq_iff_eq, ← hctor, ← hdx32, heq]
      xcut (.filt G J { Fl with i := Fl.i + 1, ew := Fl.ew ++ [Fl.as.getD Fl.i 0#64] })
      · refine ⟨hbase, hcf, hcm, ⟨hjl, hjct, htmok, hasl, hLE, hEt⟩, by dsimp only; omega, hrsi', hrcx', ?_, hrax,
          hrdx, ?_, hrt⟩
        · show (s.regs.r8.toBitVec + 1#64).toNat = (Fl.ew ++ [Fl.as.getD Fl.i 0#64]).length
          rw [BitVec.toNat_add, hr8]; simp only [List.length_append, List.length_singleton, BitVec.toNat_ofNat]
          omega
        · show Fl.ew ++ [Fl.as.getD Fl.i 0#64] =
            esAddrs (Fl.as.take (Fl.i + 1)) (J.M.nfs.take (Fl.i + 1)) Fl.ct.1.name
          rw [esAddrs_take_succ hlt hasl, ← hew, heq']; simp
      · rw [sepConj_left_comm] at hm
        have hm2 := hcl _ _ hm
        simp only [FiltMem, CcCellsOpen, EsList]
        rw [ConLecheX86.WordArrays.wordsRO_split (tmNfs Fl.tm) Fl.as Fl.i hia, haddr,
          cc_nfsCells_split Fl.as J.M.nfs Fl.i hlt hasl, pointsToWords64_append, pointsToWords64_cons,
          pointsToWords64_nil, sepConj_emp]
        have hl1 : (Fl.ew ++ [Fl.as.getD Fl.i 0#64]).length = Fl.ew.length + 1 := by simp
        rw [hl1, show 8 + 8 * J.M.nfs.length - 8 * (Fl.ew.length + 1) = 8 * J.M.nfs.length - 8 * Fl.ew.length by omega,
          ← hcell8, hcell]
        xsep hm2
      · show measIn T a G J + 2 * (J.M.nfs.length - (Fl.i + 1)) + 2 < measIn T a G J + 2 * (J.M.nfs.length - Fl.i) + 2
        omega

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors

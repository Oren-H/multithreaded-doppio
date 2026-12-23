import ConLecheX86.Prove.F11.G4.P0bREccLib
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bREcc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P0bREcc

open ConLecheX86.Prove.F11.G4.P0b hiding closeLamsC genRuleC
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding CCut CDone CFrame CG CallsRegs Cp1Regs Cp2Regs DomRegs GCut GDone GFrame GG GHit GState HitRegs LamsRegs PvRegs RofRegs callsMeas callsRm ccuts clCode clCode_of clM clMem clR closeLamsGo_eq cpRm domRest domRest_done domRest_step domRest_step' domRest_zero domsGo domsGo_length gMem gSlots gcuts grFromCalls grFromPV grM grTail lamsFold lamsFold_snoc lamsFold_take_succ nF pvF pvRm rP rofRm
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code code_eq_text)

variable [XHost] (T : TierI)

theorem gr_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) .entry := by
  have hg := gCode_of hk
  xenter hg
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hr8c, hr9, hlen, hdec, hglive, hcct, hnames⟩, hrep, hφ, hlim, hneed,
    hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 224) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h152 : a.lo.toNat + 152 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) h152
  have hf : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
      RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := by
    simp only [genRuleC] at hmem
    delta ibC at hmem
    simp only [genRuleSig, GRO, GROw] at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  have hgwl : a.a.q.gw.length = 8 := hf.1.len
  generalize hO : (genRuleC T nd).Outcome 0 a R ra t = O
  simp only [genRuleC, genRuleSig, GRO, GROw]
  delta ibC MachineData.noMem
  dsimp only
  have hlw := region_lw (s.regs.rsp.toBitVec - 144#64) 14 (by decide)
  simp only [Nat.reduceMul] at hlw
  rw [pure_sepConj_of_true hf, cctRO_sub, ← hsp, frameG h152, hlw]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_ex (entails_refl _) fun ⟨lw14, hl14⟩ => wpS_sat_ex (entails_refl _) fun ⟨cw, hcw⟩ => ?_
  dsimp only
  have hrdG : RdOK s.regs.rdi.toBitVec 64 := hdi ▸ hf.2.1
  have hrdX : RdOK s.regs.r9.toBitVec 24 := hr9 ▸ hcw.2.1
  have hcwl : cw.length = 3 := hcw.1.len
  have hrdD : RdOK (gRD a.a.q.gw) 24 := hf.2.2.2.2.1
  rw [← hdi, ← hr9]
  simp only [G4T.MinorSlot.RdRO, G4T.MinorSlot.RdCellsRO]
  xrun hg
  have hsl32 : a.a.g.slots.length < 2 ^ 32 := hf.2.2.1 ▸ hf.2.2.2.1.2.1
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.hit 0 (s.regs.rcx.toBitVec :: lw14))
  case pre =>
    refine ⟨⟨?_, hdi, hr9, hsi, hdx, h14', h15', hdf, hkept, by rw [← h14']; exact h14, by rw [← h15']; exact h15,
      ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, by simp [hl14], hcx⟩, rfl, Nat.zero_le _, by simp, ?_, ?_,
      hr8c, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 152#64 + 152#64
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 a.a.q.rd.slots.length)).toNat = a.a.g.slots.length
      rw [hf.2.2.1, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0)))).toNat =
        a.a.x.cv.name
      rw [← hcw.1.name]
      simp [BitVec.toNat_setWidth]
  case mem =>
    rw [hbx, hbp, h12, h13] at hm
    simp only [gMem, gFrameMem, genRuleSig, GRO, GROw, G4T.MinorSlot.RdRO, G4T.MinorSlot.RdCellsRO]
    rw [pure_sepConj_of_true hf, cctRO_sub, roomHas_sub]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sat_ex.2 ⟨⟨emp, by rw [Nat.sub_self, memRegion_zero, emp_sepConj]; exact entails_refl _⟩,
      sat_ex.2 ⟨⟨cw, hcw⟩, ?_⟩⟩
    dsimp only
    have a1 : s.regs.rsp.toBitVec - 152#64 + 152#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    have a2 : s.regs.rsp.toBitVec - 152#64 + 144#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have a3 : s.regs.rsp.toBitVec - 152#64 + 136#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have a4 : s.regs.rsp.toBitVec - 152#64 + 128#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have a5 : s.regs.rsp.toBitVec - 152#64 + 120#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    have a6 : s.regs.rsp.toBitVec - 152#64 + 8#64 = s.regs.rsp.toBitVec - 144#64 := by bv_omega
    rw [a1, a2, a3, a4, a5, pointsToWords64_cons, a6, ← hdi, ← hr9, emp_sepConj]
    xsep hm
  case meas =>
    show 2 ^ 101 + a.a.g.slots.length - 0 < 2 ^ 102
    omega

theorem gr_cp1 {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.cp1 g) := by
  have hg := gCode_of hk
  xenter hg
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlw15, hlw0⟩,
    hst, hhit, hrcx, hiP, hrax, hr8, hw32l, hinA, hpre, hbody, hlive, hdone⟩ := hpre
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  rw [hs0] at harea hneed
  have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by omega)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  rw [hts] at hsr hsw
  obtain ⟨hrep, hgeo, hkag, hext, hφ, hext_pk, hrt, hroom⟩ := id hst
  have hf : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) := by
    simp only [gMem, genRuleSig, GRO, GROw] at hmem
    simp only [sepConj_assoc, sepConj_pure_left_comm] at hmem
    exact (sat_pure_sepConj.1 hmem).1
  simp only [gMem, gFrameMem, cpRm, genRuleSig, GRO, GROw]
  rw [pure_sepConj_of_true hf, hsRO_sub (gPre a.a.q.gw) a.a.g.pre, roomHas_sub]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_ex (entails_refl _) fun ⟨J, hJ⟩ => wpS_sat_ex (entails_refl _) fun ⟨vs, hvs, hrdP⟩ => ?_
  dsimp only
  have hrdG : RdOK s.regs.rbx.toBitVec 64 := hrbx ▸ hf.2.1
  have hrdP' : RdOK s.regs.r8.toBitVec (4 * vs.length) := hr8 ▸ hrdP
  have hvl : vs.length = rP T a := by show vs.length = a.a.g.pre.length; rw [← hvs, List.length_map]
  have hAlo := hinA.1
  have hAhi := hinA.2
  have hwrA : WrOK s.regs.rax.toBitVec (4 * (rP T a + nF T a)) := by
    rw [hrax]
    refine hra.2.2.2.within ?_
    have := hroom.le2
    have := (g.lw.getD 9 0#64).isLt
    simp only [BitVec.toNat_sub]
    omega
  have hgwl : a.a.q.gw.length = 8 := hf.1.len
  rw [← hrbx, ← hr8, ← hrax]
  have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a := by
    have h1 := hf.1.npre
    have h32 := (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)).isLt
    simp only [hi32] at h1
    rw [h1] at h32
    show _ = a.a.g.pre.length
    rw [BitVec.toNat_setWidth, h1]; omega
  have hrP32 : rP T a < 2 ^ 32 := by
    have h1 := hf.1.npre
    have h32 := (hi32 a.a.q.gw 6).isLt
    rw [h1] at h32; exact h32
  have hnF32 : nF T a < 2 ^ 32 := by
    have h := hmem
    simp only [gMem, genRuleSig, CctRO] at h
    simp only [sepExists_sepConj_left, sepExists_sepConj_right] at h
    obtain ⟨cw, h⟩ := sat_ex.1 h
    simp only [sepConj_assoc, sepConj_pure_left_comm] at h
    have hok := (sat_pure_sepConj.1 h).1
    have h32 := (hi32 cw 0).isLt
    rw [hok.1.nf] at h32; exact h32
  xrun hg
  case h.h.hf =>
    rename_i hne
    have hne' : s.regs.rcx.toBitVec ≠ BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)) := by
      simpa using hne
    have hlt : g.i < rP T a := by
      rcases Nat.lt_or_ge g.i (rP T a) with h | h
      · exact h
      · exfalso; apply hne'; apply BitVec.eq_of_toNat_eq; omega
    have hj : s.regs.rcx.toBitVec.toNat < vs.length := by omega
    have hjA : s.regs.rcx.toBitVec.toNat < g.w32.length := by omega
    rw [ConLecheX86.Prove.F9.words32RO_splitB _ _ vs hj, words32_splitB _ _ g.w32 hjA]
    xrun hg
    xcut (.cp1 { g with i := g.i + 1, w32 := g.w32.set g.i (vs.getD g.i 0#32) })
    case pre =>
      have hi64 : g.i + 1 < 2 ^ 64 := by omega
      refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlw15, hlw0⟩,
        hst, hhit, ?_, by show g.i + 1 ≤ rP T a; omega, hrax, hr8, by simp only [List.length_set]; exact hw32l, hinA, ?_, hbody, hlive,
        hdone⟩
      · show (s.regs.rcx.toBitVec + 1#64).toNat = g.i + 1
        rw [BitVec.toNat_add, hrcx]; simp only [BitVec.toNat_ofNat]; omega
      · intro j hj'
        have hj'' : j < g.i + 1 := hj'
        show ((g.w32.set g.i (vs.getD g.i 0#32)).getD j 0#32).toNat = a.a.g.pre.getD j 0
        rcases Nat.lt_or_ge j g.i with h | h
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hpre j h
        · have hji : j = g.i := by omega
          subst hji
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, ← hvs]
          have hv : g.i < vs.length := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
    case mem =>
      have hJ' := w32_room_swap (vs' := g.w32.set g.i (vs.getD g.i 0#32)) (by rw [List.length_set]) hJ
      simp only [gMem, gFrameMem, cpRm, genRuleSig, GRO, GROw]
      rw [pure_sepConj_of_true hf, hsRO_sub (gPre a.a.q.gw) a.a.g.pre, roomHas_sub]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sat_ex.2 ⟨⟨J, hJ'⟩, sat_ex.2 ⟨⟨vs, hvs, hrdP⟩, ?_⟩⟩
      dsimp only
      have e1 := words32_setB s.regs.rax.toBitVec s.regs.rcx.toBitVec g.w32 hjA (vs.getD g.i 0#32)
      have e2 := ConLecheX86.Prove.F9.words32RO_splitB s.regs.r8.toBitVec s.regs.rcx.toBitVec vs hj
      rw [hrcx] at e1 e2 hm
      rw [← hrbx, ← hr8, ← hrax, ← e1, e2]
      xsep hm
    case meas => omega
  case ht.h =>
    rename_i heq hb
    have hgi : g.i = rP T a := by rw [← hrcx, heq, hnp]
    xrun hg
    xcut (.cp2 { g with i := 0 })
    case pre =>
      refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlw15, hlw0⟩,
        hst, hhit, rfl, Nat.zero_le _, ?_, rfl, hw32l, hinA, fun j hj => hpre j (by omega),
        fun j hj => absurd hj (Nat.not_lt_zero _), hbody, hlive, hdone⟩
      show s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64 = g.lw.getD 9 0#64 + BitVec.ofNat 64 (4 * rP T a)
      rw [hrax]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hrcx, hgi, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    case mem =>
      simp only [gMem, gFrameMem, cpRm, genRuleSig, GRO, GROw]
      rw [pure_sepConj_of_true hf, hsRO_sub (gPre a.a.q.gw) a.a.g.pre, roomHas_sub]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sat_ex.2 ⟨⟨J, hJ⟩, sat_ex.2 ⟨⟨vs, hvs, hrdP⟩, ?_⟩⟩
      dsimp only
      rw [← hrbx, ← hr8, ← hrax]
      xsep hm
    case meas =>
      show nF T a - 0 < 2 ^ 33 + rP T a - g.i
      omega

end ConLecheX86.F2.Prove.F11.G4.P0bREcc

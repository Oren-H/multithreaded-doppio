import ConLecheX86.F2.Prove.F11.G4.P6PB
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Read
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P6.Ty
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P6

open ConLecheX86.F2.Prove.F11.G4.P6.PB
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.P6.PrefixBinders (code code_eq_text)
open ConLecheX86.Prove.F11.G4T.MajorNfs (wpS_sat_ex wpS_sat_pure)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdCellsRO RdFits)
open ConLecheX86.Prove.F11.Dread (fvarTyP)

variable [XHost] (T : TierI)

/-! ## The answer's cells grow by one at the end -/

omit [XHost] in
/-- One more u32 cell at the end of the written answer. -/
theorem u32s_append_one (rt : BitVec 64) (l : List Handle) (ty : Handle) :
    X86WP.Heap.pointsToWords32 rt (u32s (l ++ [ty])) =
      X86WP.Heap.pointsToWords32 rt (u32s l) ∗
        ((rt + BitVec.ofNat 64 (4 * l.length)) ↦₃₂ BitVec.ofNat 32 ty) := by
  rw [u32s, List.map_append, X86WP.Heap.WordList.words32_append]
  simp only [List.length_map, List.map_cons, List.map_nil, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_nil, sepConj_emp]

set_option maxHeartbeats 2000000 in
theorem r_ty {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T PbA) (R : SepProp) (ra : Int64) (t : MachineData) (y : GT T) :
    (cuts T nd a R ra t).Region ((pbC T nd).Outcome 0 a R ra t) (.ty y) := by
  xenter hk
  obtain ⟨hC, hbp, h13, hslt, hlen, hlt, hliv, hsd, ⟨sl, hsle, hty⟩, hres, hrep', hgeo, hka', hext, hφ', hext_pk,
    htop', hroom'⟩ := hpre
  obtain ⟨hsp, hbx, h12, h14, h15, hdf, hkept, h14t, h15t, ⟨s0, hs0, hargs, hacc⟩, hal, hrl, hroom1, htop1,
    hpn⟩ := id hC
  obtain ⟨h14a, h15a, ⟨hdi, hlive, hctl, hsz⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hx : a.a.g.slots[y.g.s]'hslt = sl := by
    rw [List.getElem?_eq_getElem hslt] at hsle; exact Option.some.inj hsle
  have hty' : (@slotTy RState T.I a.a.g y.g.s a.a.g.slots[y.g.s]).run y.σn = .ok (y.v, y.g.σ) := by
    rw [hx]; exact hty
  rcases hv : y.v with _ | ty
  ·
    rw [hv] at hres hty'
    have hrax : s.regs.rax.toBitVec.toNat = 0 := hres
    xrunH hk
    ·
      xcut (.none y.g)
      · exact ⟨hC, Nat.le_of_lt hslt, hlen, pb_model_none T a hlive hslt hsd hty', hrep', hgeo, hka', hext,
          hφ', hext_pk, htop', hroom'⟩
      · first
        | exact hm
        | xsep hm
        | (simp only [loopMem, frameMem]; xsep hm)
      · show 0 < (a.a.g.slots.length - y.g.s - 1) * Wt + 1
        omega
    ·
      have hne : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false := by assumption
      have he : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hrax, BitVec.toNat_ofNat]
      exact absurd he (beq_eq_false_iff_ne.1 hne)
  ·
    rw [hv] at hres hty'
    have hres2 : s.regs.rax.toBitVec.toNat = ty ∧ LiveE y.g.σ.store ty := hres
    obtain ⟨hrax, hlty⟩ := hres2
    have hty32 : ty < 2 ^ 32 := (live_factsU hrep'.1 hlty).2.2.2.2
    have hty0 : ty ≠ 0 := (live_factsU hrep'.1 hlty).1
    refine wpS_sat_pure (by
      conv =>
        lhs
        simp only [loopMem, frameMem, GRO, GROw, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hG => ?_)
    obtain ⟨hgok, hGrd, hsl2, hfits, hRDa, hSAa⟩ := hG
    have hGrd0 := hGrd
    rw [← hbx] at hGrd
    rw [words8 _ _ hgok.len, ← hbx]
    have hnp0 : (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).toNat = a.a.g.nP := hgok.np
    have hnp32 : a.a.g.nP < 2 ^ 32 := hnp0 ▸ (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64)).isLt
    have hns : a.a.g.slots.length < 2 ^ 32 := hsl2 ▸ hfits.2.1
    have hr8 : 4 * (a.a.g.nP + y.g.s) + 4 ≤ round8 (4 * nN T a) := by
      unfold round8; simp only [nN]; omega
    have hwr : WrOK (a.rt + BitVec.ofNat 64 (4 * (a.a.g.nP + y.g.s))) 4 := hra.2.2.2.sub _ _ (by omega)
    have hlenpb : (pbs T a ++ y.g.acc).length = a.a.g.nP + y.g.s := by
      rw [List.length_append, pbs_length T a hpn, hlen]
    have hval : BitVec.ofNat 32 ty = BitVec.setWidth 32 s.regs.rax.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hrax]
    xrunH hk
    ·
      have he : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32 := by assumption
      have h0 : ty % 2 ^ 32 = 0 := by
        have hc := congrArg BitVec.toNat he
        rwa [BitVec.toNat_setWidth, hrax, BitVec.toNat_ofNat, Nat.zero_mod] at hc
      have hz : ty = 0 := by rw [← Nat.mod_eq_of_lt hty32]; exact h0
      exact absurd hz hty0
    ·
      have hcx : (s.regs.rbp.toBitVec +
          BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))).toNat = a.a.g.nP + y.g.s := by
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, hnp0, hbp]
        omega
      have hc4 : (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))) * 4#64 =
          BitVec.ofNat 64 (4 * (a.a.g.nP + y.g.s)) := by
        rw [← ConLecheX86.Prove.F9.ofNat_mul4, ← hcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hrt4 : a.rt + BitVec.ofNat 64 (4 * (a.a.g.nP + y.g.s)) = s.regs.r12.toBitVec +
          (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))) * 4#64 := by
        rw [h12, hc4]
      have hrt5 : a.rt + BitVec.ofNat 64 (4 * (a.a.g.nP + (y.g.s + 1))) = s.regs.r12.toBitVec +
          (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))) * 4#64 +
          4#64 := by
        rw [← hrt4]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hwr' : WrOK (s.regs.r12.toBitVec +
          (s.regs.rbp.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64))) * 4#64) 4 := by
        rw [← hrt4]; exact hwr
      rw [hrt4]
      xrunH hk
      xcut (.loop ⟨y.g.s + 1, y.g.σ, y.g.x, y.g.φ, y.g.rt, y.g.acc ++ [ty]⟩)
      · refine ⟨⟨hsp, hbx, h12, h14, h15, by first | rfl | exact hdf, hkept, h14t, h15t,
          ⟨s0, hs0, hargs, hacc⟩, hal, hrl, hroom1, htop1, hpn⟩, ?_, h13, hslt, ?_, ?_, ?_,
          @ConLecheX86.F2.Prove.F11.G4.P6.SDone.step RState T.I a.a.g a.σ y.σn y.g.σ y.g.s y.g.acc ty hslt hsd hty', hrep', hgeo, hka',
          hext, hφ', hext_pk, htop', hroom'⟩
        · show (s.regs.rbp.toBitVec + 1#64).toNat = y.g.s + 1
          rw [BitVec.toNat_add, hbp]; simp only [BitVec.toNat_ofNat]; omega
        · show (y.g.acc ++ [ty]).length = y.g.s + 1
          rw [List.length_append, hlen]; rfl
        · intro h hh
          rcases List.mem_append.1 hh with h1 | h1
          · exact hlt h h1
          · have he : h = ty := by simpa using h1
            rw [he]; exact hty32
        · intro h hh
          rcases List.mem_append.1 hh with h1 | h1
          · exact hliv h h1
          · have he : h = ty := by simpa using h1
            rw [he]; exact hlty
      · simp only [loopMem, frameMem, GRO, GROw]
        rw [pure_sepConj_of_true ⟨hgok, hGrd0, hsl2, hfits, hRDa, hSAa⟩, words8 _ _ hgok.len, ← hbx,
          ← List.append_assoc, u32s_append_one, hlenpb, hval, hrt5, hrt4,
          show round8 (4 * nN T a) - 4 * (a.a.g.nP + (y.g.s + 1)) =
            round8 (4 * nN T a) - 4 * (a.a.g.nP + y.g.s) - 0 - 4 by omega]
        xsep hm
      · show (a.a.g.slots.length - (y.g.s + 1)) * Wt < (a.a.g.slots.length - y.g.s - 1) * Wt + 1
        rw [Nat.sub_sub]
        exact Nat.lt_succ_self _

end ConLecheX86.F2.Prove.F11.G4.P6.Ty

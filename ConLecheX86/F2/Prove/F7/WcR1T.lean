import ConLecheX86.F2.Prove.F7.WcR1Aux
import ConLecheX86.F2.Prove.F7.WhnfBase2
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open R1Aux
open_if_ns ConLecheX86.Prove.F7.WhnfCore.R1Aux

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

theorem r_finish {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (P : List Handle) (r : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.finish σ x φ P r) := by
  apply R1Aux.reg_of_S
  xenter hk
  refine wpS_sepExists (fun l => ?_)
  obtain ⟨f, ⟨h14, h15, hal, harea, hlo, hlim, htop, hsp, hbp, h12, hs14, hs15, hdf, hkept, hal0, hlim2, hpk,
    hP120, rfl, hφn, hφ, hext_pk, hmod, hrep, hgeo, hext, hacc, hpl, hcheap⟩, h13, hr⟩ := hpre
  obtain ⟨-, -, -, -, hr32⟩ := Whnf.live_facts hrep.1 hr
  have ht120 : 120 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hfb := fb_toNat ht120
  have hlofb : y.lo.toNat ≤ (fb t).toNat := by unfold cStackSlack at hlo; lia
  cases P with
  | cons p P' =>
    xrun hk
    · xcut (.store σ x φ (p :: P') r)
      · exact ⟨f, ⟨h14, h15, hal, harea, hlo, hlim, htop, hsp, hbp, h12, hs14, hs15, hdf, hkept, hal0, hlim2, hpk,
          hP120, rfl, hφn, hφ, hext_pk, hmod, hrep, hgeo, hext, hacc, hpl, hcheap⟩, h13, hr, List.cons_ne_nil _ _,
          by cases hf : y.a.f <;> simp_all⟩
      · exact sat_sepExists.2 ⟨l, hm⟩
      · show φ * 2 ^ 66 + (p :: P').length < φ * 2 ^ 66 + 2 ^ 64
        have := hP120; simp at this; lia
    · rename_i hz
      exfalso
      rw [hz] at h12; simp at h12
  | nil =>
    simp only [Fr, saved_rel, pk_nil, PendAt] at *
    obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard (by unfold cStackSlack at hlo; lia)
    change RdOK (fb t) (120 + 8) at hsr
    change WrOK (fb t) (120 + 8) at hsw
    rw [← hsp] at hsr hsw
    rw [← hsp]
    xrun hk
    · rename_i hz
      exfalso
      have : s.regs.r12.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h12)
      rw [this] at hz; simp at hz
    · xend
      rw [finH_nil] at hmod
      have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 120#64 := by rw [hsp]; exact rsp_of_fb t
      have hs120 : s.regs.rsp.toBitVec.toNat + 120 < 2 ^ 64 := by
        have := harea.2.1; rw [ht] at this hP120
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this hP120; lia
      refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) r σ x φ ?_ hdf ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept
        ⟨hmod, ⟨Whnf.zext32 h13 hr32, hr⟩, hrep, hgeo, hext, by lia, hext_pk⟩ ?_
      · show s.regs.rsp.toBitVec + 128#64 = t.regs.rsp.toBitVec + 8#64
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, area_frame (by rw [hsp]; lia) hs120]
        refine SepProp.Satisfies.mono ?_ hm
        simp only [LocCells]
        refine Entails.trans (Q := CntC L.r y.a.f s.regs.rsp.toBitVec ∗ ?F) ?h1 (Entails.trans (sepConj_mono_left (cnt_region _ _ _)) ?h2)
        case h1 => xent
        case h2 => xent

theorem r_store {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) (P : List Handle) (r : Handle) (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.store σ x φ P r) := by
  apply R1Aux.reg_of_S
  xenter hk
  refine wpS_sepExists (fun l => ?_)
  obtain ⟨f, ⟨h14, h15, hal, harea, hlo, hlim, htop, hsp, hbp, h12, hs14, hs15, hdf, hkept, hal0, hlim2, hpk,
    hP120, rfl, hφn, hφ, hext_pk, hmod, hrep, hgeo, hext, hacc, hpl, hcheap⟩, h13, hr, hP, hf⟩ := hpre
  obtain ⟨p, P', rfl⟩ : ∃ p P', P = p :: P' := by
    cases P with
    | nil => exact absurd rfl hP
    | cons p P' => exact ⟨p, P', rfl⟩
  obtain ⟨-, -, -, -, hr32⟩ := Whnf.live_facts hrep.1 hr
  obtain ⟨-, -, -, -, hp32⟩ := Whnf.live_facts hrep.1 (hpl p (List.mem_cons_self ..)).live
  have hS : y.S = s.regs.r14.toBitVec := by rw [hs14, h14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [hs15, h15]
  have hpkN := ConLecheX86.Prove.F7.WhnfCore.R1Aux.pk_toNat (P := p :: P') hP120
  have hd : y.lo.toNat + (120 + 16 * (p :: P').length) ≤ t.regs.rsp.toBitVec.toNat := by
    unfold cStackSlack at hlo; lia
  obtain ⟨hsr, hsw⟩ : StackAt (120 + 16 * (p :: P').length) t.regs.rsp.toBitVec := harea.guard hd
  rw [← pk_eq_sub, ← hsp] at hsr hsw
  simp only [Fr, pend_pop]
  rw [← hsp]
  xrun hk
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * (p :: P').length := by
    rw [hsp]; exact hpkN
  wcallK2 H.put with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨p, r⟩⟩ : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HV)
    (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨⟨?_, Whnf.zext32 h13 hr32, (hpl p (List.mem_cons_self ..)).live, hr⟩, (hpl p (List.mem_cons_self ..)).nv⟩
    show (BitVec.setWidth 64 (BitVec.ofNat 32 p)).toNat = p
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; lia
  case htop => show φ ≤ fuelTop; lia
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + N.np + 8 ≤ s.regs.rsp.toBitVec.toNat
    have := H.hnp; unfold cStackSlack at hlo this; lia
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 128 + 16 * (p :: P').length) (by unfold cStackSlack at hlo; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (128 + 16 * (p :: P').length) = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp, pk_eq_sub, BitVec.sub_sub]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at this
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal0
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hs14 hs15 hkept (Whnf.end_any hm' (by xent))))
  case hret =>
    intro s1 u σ1 x1 φ1 hm1 _ hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    cases u
    have hmod' : (K y.fe (f + 1) y.e).whnfCore y.a.f y.a.d y.a.i y.σ = finH L y.fe y.e y.a.f P' r σ1 := by
      rw [hmod, hf, finH_cons]; exact run_seq hm1
    have hφ1' : φ1 ≤ φ := hφ1
    have hlen : (p :: P').length = P'.length + 1 := rfl
    have hpk' : pk t P' = s.regs.rsp.toBitVec + 16#64 := by rw [hsp, pk_cons]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hpkN' := ConLecheX86.Prove.F7.WhnfCore.R1Aux.pk_toNat (t := t) (P := P') (by have := hP120; simp only [List.length_cons] at this; lia)
    have hlos : y.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; unfold cStackSlack at hlo; lia
    have hs16 : s.regs.rsp.toBitVec.toNat + 16 < 2 ^ 64 := by
      have := harea.2.1; rw [hspN]; simp only [List.length_cons]; lia
    xrun hk
    ·
      rename_i hz
      have hP' : P' ≠ [] := by
        rintro rfl
        have : s.regs.r12.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h12)
        rw [this] at hz; simp at hz
      xcut (.store σ1 x1 φ1 P' r)
      · refine ⟨f, ⟨h14, h15, hal, harea, hlo, hlim, htop, ?_, hbp, ?_, hs14, hs15, by first | rfl | exact hdf, hkept,
          ?_, ?_, Nat.le_refl _, by have := hP120; simp only [List.length_cons] at this; lia, rfl, hφn, by lia,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hmod', hrep1, hgeo.trans hgeo1,
          hext.trans hext1, hacc.of_geom hgeo1, fun q hq => (hpl q (List.mem_cons_of_mem _ hq)).ext hext1,
          fun h => absurd h (by simp [hf])⟩, h13, hr.ext hext1, hP', hf⟩
        · show s.regs.rsp.toBitVec + 16#64 = pk t P'
          rw [hpk']
        · show (s.regs.r12.toBitVec - 1#64).toNat = P'.length
          simp only [List.length_cons] at h12
          rw [BitVec.toNat_sub, h12]; simp; lia
        · rw [hpkN']; lia
        · rw [hpkN']; lia
      · refine sat_sepExists.2 ⟨l, ?_⟩
        refine SepProp.Satisfies.mono ?_ hm
        simp only [Fr]
        rw [hpk', area16 hlos hs16]
        xent
      · show φ1 * 2 ^ 66 + P'.length < φ * 2 ^ 66 + (p :: P').length
        simp
        have : φ1 * 2 ^ 66 ≤ φ * 2 ^ 66 := Nat.mul_le_mul_right _ hφ1'
        lia
    ·
      rename_i hz
      obtain rfl : P' = [] := by
        cases P' with
        | nil => rfl
        | cons q Q => rw [hz] at h12; simp at h12
      have hfb16 : fb t = s.regs.rsp.toBitVec + 16#64 := (pk_nil t).symm.trans hpk'
      rw [saved_rel, hfb16]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      xrun hk
      xend
      rw [finH_nil] at hmod'
      have ht : t.regs.rsp.toBitVec = (s.regs.rsp.toBitVec + 16#64) + 120#64 := by
        rw [← hfb16]; exact rsp_of_fb t
      have hb120 : (s.regs.rsp.toBitVec + 16#64).toNat + 120 < 2 ^ 64 := by
        have := harea.2.1; rw [ht] at this
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢; lia
      have hlo16 : y.lo.toNat ≤ (s.regs.rsp.toBitVec + 16#64).toNat := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      refine ConLecheX86.F2.Prove.F7.rmC.out_ret (ConLecheX86.F2.Prove.F7.KView.withEnv W) r σ1 x1 φ1 ?_ (by first | rfl | exact hdf)
        ⟨rfl, rfl, rfl, rfl, hs14, hs15⟩ hkept
        ⟨hmod', ⟨Whnf.zext32 h13 hr32, hr.ext hext1⟩, hrep1, hgeo.trans hgeo1, hext.trans hext1, by lia,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk⟩ ?_
      · show s.regs.rsp.toBitVec + 144#64 = t.regs.rsp.toBitVec + 8#64
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [ht, area_frame hlo16 hb120, area16 hlos hs16]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine SepProp.Satisfies.mono ?_ hm
        simp only [LocCells, PendAt, BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (Q := CntC L.r y.a.f (s.regs.rsp.toBitVec + 16#64) ∗ ?F) ?h1 (Entails.trans (sepConj_mono_left (cnt_region _ _ _)) ?h2)
        case h1 => xent
        case h2 => simp only [BitVec.add_assoc, BitVec.reduceAdd]; xent

end ConLecheX86.F2.Prove.F7.WhnfCore

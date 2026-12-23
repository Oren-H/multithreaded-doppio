import ConLecheX86.F2.Prove.F11.Nest.GrowGroup
import ConLecheX86.F2.Prove.F11.Nest.GroupCtors
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestGroup
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.GroupCtorsLemmas
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupLemmas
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

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.GrowGroupK
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.GrowGroup
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.Code.IbNestGroup (code_ib_nest_grow_group)

variable [XHost] (T : TierI)

/-- `GrowGroup.cuts` with the env fact at the loop head. -/
def cutsK (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T GG) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_nest_grow_group" | .loop _ => "ib_nest_grow_group__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (growGroupC T mode nd).args a s ∧ (growGroupC T mode nd).acc a s
    | .loop g => fun s => LoopRegs T mode nd a t s g ∧ g.x.env = a.x.env
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((growGroupC T mode nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (loopMem T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.mates.length - g.i

theorem r_entryK {k : Nat} (hk : XInfixAt code_ib_nest_grow_group k) (mode : ConLeche.CheckMode) (nd dI : Nat)
    (hnd : 112 + dI ≤ nd) (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T GG) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T mode nd a R ra t).Region ((growGroupKC T mode nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hhi, hdx, hcx, h8, hn29, h9, hc0, hcn, hnames, hlvls, hlive, -, hcty⟩, hrep, hφ,
    hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h104 : a.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) h104
  refine wpS_sat_ex (by
    conv =>
      lhs
      simp only [growGroupC, ggSig, KeyRO]
      delta ibC MachineData.noMem
      dsimp only
      simp only [sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun kw => ?_)
  refine wpS_sat_pure (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hkw => ?_)
  obtain ⟨k0, k1, k2, rfl⟩ : ∃ k0 k1 k2, kw = [k0, k1, k2] := by
    match kw, hkw.1 with | [k0, k1, k2], _ => exact ⟨k0, k1, k2, rfl⟩
  have hkw' := hkw
  obtain ⟨-, hk0, hk1, hk2, hrdK⟩ := hkw
  rw [keyWords_split]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  refine wpS_sat_mono (P' := HsRO k1 a.a.key.ds ∗ ?Rest) (by xent) ?_
  refine wpS_sat_mono (sepConj_mono_left (hsRO_dup k1 a.a.key.ds)) ?_
  rw [← hsp, frame13 h104, ← hdx]
  rw [← hdx] at hrdK
  xrun hk
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hnm8 : ((s.regs.r8.toBitVec + 1#64) <<< 3 + 8#64).toNat = 8 * (a.a.mates.length + 2) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  have hr8 : round8 (8 * (a.a.mates.length + 2)) = 8 * (a.a.mates.length + 2) := by unfold round8; omega
  have hr104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hlo' : s.regs.rsp.toBitVec - 104#64 - BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 104#64).toNat - a.lo.toNat) =
      a.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr104]; omega
  xcallRe hal0 with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 104#64).toNat - a.lo.toNat
  case hroom => rw [hr104]; omega
  case hD => omega
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14]
    xent
  case hal => show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0; rw [hr104]; omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14', h14]; exact hra
  case hstk =>
    have := (harea.below (n := 112) (by omega)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 104#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 112 by bv_omega]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = a.rt := hrax
    refine wpS_sat_pure (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hnm8, hr8] at hal1 ⊢
    rw [hlo', h14]
    obtain ⟨hal1a, -⟩ := hal1
    have hG16 : 8 * (a.a.mates.length + 2) ≤ 2 ^ 64 := by omega
    rw [region_peel a.rt (a.rt + 8#64) 8 (8 * (a.a.mates.length + 1)) (8 * (a.a.mates.length + 2)) (by omega) rfl
        hG16,
      region_peel (a.rt + 8#64) (a.rt + 12#64) 4 (8 * a.a.mates.length + 4) (8 * (a.a.mates.length + 1)) (by omega)
        (by rw [BitVec.add_assoc]; rfl) (by omega),
      region_peel (a.rt + 12#64) (a.rt + 16#64) 4 (8 * a.a.mates.length) (8 * a.a.mates.length + 4) (by omega)
        (by rw [BitVec.add_assoc]; rfl) (by omega)]
    have hwG : WrOK s'.regs.rax.toBitVec (a.rl.toNat - a.rt.toNat) := by rw [hrax']; exact hra.2.2.2
    rw [← hrax']
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    obtain ⟨hroom8, ht8⟩ := roomOK_alloc hroom hal1a (by omega)
    have hr8v : s.regs.r8.toBitVec = BitVec.ofNat 64 a.a.mates.length := by
      apply BitVec.eq_of_toNat_eq; rw [h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsiv : s.regs.rsi.toBitVec = BitVec.ofNat 64 a.a.hi := by
      apply BitVec.eq_of_toNat_eq; rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    xcut (.loop ⟨0, a.σ, a.x, a.φ, gTop T a, [(a.a.key.cname, a.a.cty0)],
      [join32 (k0.extractLsb' 0 32) (s.regs.r9.toBitVec.setWidth 32)]⟩)
    · refine ⟨?_, rfl⟩
      unfold LoopRegs
      refine ⟨?_, by rfl, Nat.zero_le _, ?_, h14', h15', by rfl, hkept, by rw [← h14']; exact h14,
        by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, Done.zero _ _ _, hrep,
        ConLecheX86.F2.Prove.F11.Nest.GroupCtorsP.IGeom.refl' T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, ht8, Nat.le_refl _, hroom8, ?_,
        rfl, fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hcty⟩
      · show t.regs.rsp.toBitVec = (s.regs.rsp.toBitVec - 104#64) + 104#64
        rw [← hsp, BitVec.sub_add_cancel]
      · show s'.regs.rax.toBitVec + 16#64 = a.rt + 16#64
        rw [hrax']
      · refine ⟨rfl, fun i hi => ?_⟩
        obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
        simp only [lo32, hi32, List.getD_cons_zero, join32_setWidth, join32_shr, List.getElem_cons_zero]
        simp only [lo32, List.getD_cons_zero] at hk0
        refine ⟨?_, ?_⟩
        · rw [ex_lo]; exact hk0
        · rw [BitVec.toNat_setWidth, h9, Nat.mod_eq_of_lt hc0]
    · simp only [loopMem]
      xnormt
      rw [Nat.sub_zero, Nat.sub_self, memRegion_zero]
      rw [hrax', hdx, hdi, hcx, hr8v, hsiv, hbx, hbp, h12, h13] at hm
      simp only [hi32, lo32, List.getD_cons_zero, List.getD_cons_succ] at hk1 hk2
      have hrdA : RdOK (s.regs.rsp.toBitVec - 56#64) 24 := by xacc
      have hm2 := SepProp.Satisfies.mono (SepProp.entails_trans (by xent)
        (sepConj_mono (keySt_entry_at (a56_4 _) (a56_8 _) (a56_16 _) (a56_20 _) (BitVec.extractLsb' 32 32 k0)
            (BitVec.extractLsb' 0 32 k2) (BitVec.extractLsb' 32 32 k2) k1 a.a.key
            (by rw [ex_hi]; exact hk1) (by rw [ex_lo]; exact hk2) hrdA)
          (sepConj_mono (keyRO_close a.a.K k0 k1 k2 a.a.key hkw')
            (sepConj_mono_left (grp_entry0 (a8_4 a.rt) (BitVec.extractLsb' 0 32 k0)
              (BitVec.setWidth 32 s.regs.r9.toBitVec)))))) hm
      xsep hm2
    · show a.a.mates.length - 0 < 2 ^ 64
      omega

theorem r_loopK {k : Nat} (hk : XInfixAt code_ib_nest_grow_group k) (mode : ConLeche.CheckMode) (nd dI : Nat)
    (hnd : 112 + dI ≤ nd) (hit : (instTypeKC T mode dI).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type"))
    (a : IArgs T GG) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsK T mode nd a R ra t).Region ((growGroupKC T mode nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, h12, hi, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hdone, hrep, hgeo,
    hka, hext, hφ, hext_pk, hgt, hgtle, hroom, hgok, hglen, hglive⟩, henv⟩ := hpre
  obtain ⟨-, -, ⟨-, hsi, hhi, -, -, -, hn29, -, -, hcn, hnames, hlvls, hlive, hsort, -⟩, -, hφt, hlim, hneed,
    hroom0⟩ :=
    id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by omega)
  rw [hts] at hsr hsw
  have hwG : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hrl := hroom.le2
  simp only [loopMem]
  xrun hk
  case ht.h.h.h.h.h.h.h.h.h.h =>
    rename_i hge
    have hiN : g.i = a.a.mates.length := by
      have h1 : ¬ s.regs.r12.toBitVec.toNat < (BitVec.ofNat 64 a.a.mates.length).toNat := by
        simpa [BitVec.ult] using hge
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      omega
    have hb1 : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by have := harea.1; omega
    have hb2 : s.regs.rsp.toBitVec.toNat + 104 < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; omega
    xend
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T g.grp g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨Done.last (by rw [← hiN]; exact hdone), hglive, hrep, hgeo, hka, hext, hφ, hext_pk, by omega, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 112#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; exact (addc _ 104 8 112 rfl).symm
    · rw [htsp, frame13s hb1 hb2]
      rw [hiN] at hm
      have hm2 := SepProp.Satisfies.mono (SepProp.entails_trans (by xent)
        (sepConj_mono (keySt_free_at (addc _ 48 4 52 rfl) (addc _ 48 8 56 rfl) (addc _ 48 16 64 rfl)
            (addc _ 48 20 68 rfl) a.a.key)
          (sepConj_mono_left (grpOut_done hgok (by rw [hglen, hiN]) rfl hgt hgtle)))) hm
      have hm3 := sat_drop_mid hm2
      simp only [ggSig, MachineData.noMem]
      xsep hm3
  case h.hf.h =>
    rename_i hlt0
    have hlt : g.i < a.a.mates.length := by
      have h1 : s.regs.r12.toBitVec.toNat < (BitVec.ofNat 64 a.a.mates.length).toNat := by
        simpa [BitVec.ult] using hlt0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      omega
    have hr12E : s.regs.r12 = { toBitVec := BitVec.ofNat 64 g.i } := by
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hr13E : s.regs.r13 = { toBitVec := a.rt + 16#64 } := UInt64.toBitVec_inj.mp h13
    rw [hr12E, hr13E]
    refine wpS_sat_ex (by
      conv => lhs; simp only [HsRO, sepExists_sepConj, sepConj_sepExists]
      exact SepProp.entails_refl _) (fun vs => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
      exact SepProp.entails_refl _) (fun hvs => ?_)
    refine wpS_sat_ex (by
      conv => lhs; simp only [KeySt, KeyIn, sepExists_sepConj, sepConj_sepExists]
      exact SepProp.entails_refl _) (fun c => ?_)
    refine wpS_sat_ex (by
      conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
      exact SepProp.entails_refl _) (fun _np => ?_)
    refine wpS_sat_ex (by
      conv => lhs; simp only [sepExists_sepConj, sepConj_sepExists]
      exact SepProp.entails_refl _) (fun kw => ?_)
    refine wpS_sat_pure (by
      conv => lhs; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_assoc, sepConj_pure_left_comm]
      exact SepProp.entails_refl _) (fun hkw => ?_)
    obtain ⟨w0, w1, w2, rfl⟩ : ∃ w0 w1 w2, kw = [w0, w1, w2] := by
      match kw, hkw.1.1 with | [w0, w1, w2], _ => exact ⟨w0, w1, w2, rfl⟩
    rw [stackKey_split]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have hvl : vs.length = a.a.mates.length := by rw [← hvs.1, List.length_map]
    rw [ConLecheX86.Prove.F9.words32RO_split a.a.M vs g.i (by omega)]
    have hrdM : RdOK a.a.M (4 * vs.length) := hvs.2
    rw [slot_split a.rt g.i a.a.mates.length hlt hn29]
    xrun hk
    have hc : (vs.getD g.i 0#32).toNat = a.a.mates[g.i] := by
      have h1 : (vs.map BitVec.toNat)[g.i]? = a.a.mates[g.i]? := by rw [hvs.1]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : g.i < vs.length),
        List.getElem?_eq_getElem hlt] at h1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : g.i < vs.length), Option.getD_some]
      simpa using h1
    simp only [hi32, lo32, List.getD_cons_zero, List.getD_cons_succ] at hkw
    obtain ⟨⟨-, -, hkl, hkn, hkrd⟩, -⟩ := hkw
    refine wpS_sat_mono (P' := KeyIn false (s.regs.rsp.toBitVec + 48#64)
        ⟨a.a.mates[g.i], a.a.key.lvls, a.a.key.ds⟩ (BitVec.setWidth 32 (w2 >>> 32)).toNat ∗ ?Rest)
      (SepProp.entails_trans (by xent) (sepConj_mono_left (keyIn_mk_at (addc _ 48 4 52 rfl) (addc _ 48 8 56 rfl)
        (addc _ 48 16 64 rfl) (vs.getD g.i 0#32) (BitVec.extractLsb' 32 32 w0) w1 w2
        ⟨a.a.mates[g.i], a.a.key.lvls, a.a.key.ds⟩ hc (by rw [ex_hi]; exact hkl) hkn hkrd))) ?_
    have hrtle : a.rt.toNat ≤ g.rt.toNat := by rw [hgt] at hgtle; omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 112) (by omega)
      rwa [htsp, sub112] at this
    xcallIE hit with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨a.a.C, a.a.ctx, a.a.holes, a.a.hi, s.regs.rsp.toBitVec + 48#64,
          ⟨a.a.mates[g.i], a.a.key.lvls, a.a.key.ds⟩, false, (BitVec.setWidth 32 (w2 >>> 32)).toNat⟩⟩ : IArgs T IT)
        (frame := F1)
    case hmem =>
      delta IAt itSig
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, ?_, (by first | exact hhi | exact Nat.lt_trans hhi (by decide : (2:Nat) ^ 32 < 2 ^ 64)), rfl, (hnames _ (List.getElem_mem hlt)).ext hext, lsLen_ext hext hlvls,
        fun d hd => (hlive d hd).ext hext, hsort.ext hext⟩
      show (BitVec.ofNat 64 a.a.hi).toNat = a.a.hi
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + dI + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact ConLecheX86.F2.Prove.F11.Nest.GroupCtorsP.IbRoomAcc.mono' (rt' := g.rt) hra hrtle hrl
    case hxacc => trivial
    case hxargs => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any' hm' (by xent)
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
      obtain ⟨nI, cty⟩ := v
      delta IAt itSig
      dsimp only
      xrun hk
      have hlen1 : g.ws.length = g.i + 1 := by rw [hgok.1, hglen]
      xcut (.loop ⟨g.i + 1, σ1, x1, φ1, rt1, g.grp ++ [(a.a.mates[g.i], cty)],
        g.ws ++ [join32 (vs.getD g.i 0#32) (BitVec.setWidth 32 s1.regs.rdx.toBitVec)]⟩)
      · refine ⟨?_, (hx1 : x1.env = g.x.env).trans henv⟩
        unfold LoopRegs
        refine ⟨htsp, ?_, show g.i + 1 ≤ _ by omega, rfl, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
          Done.step hlt hdone hM1, hrep1, ConLecheX86.F2.Prove.F11.Nest.GroupCtorsP.IGeom.trans' T hgeo hgeo1, hka1,
          ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
            hext1.cap.trans hext.cap⟩, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, hgt, Nat.le_trans hgtle hrt1, hroom1,
          hgok.snoc _ _ _ _ hc hres.2.2.1, by simp only [List.length_append, List.length_singleton, hglen],
          fun q hq => by
            rcases List.mem_append.1 hq with hq | hq
            · exact (hglive q hq).ext hext1
            · rw [List.mem_singleton] at hq; subst hq; exact hres.2.2.2⟩
        · show (BitVec.ofNat 64 g.i + 1#64).toNat = g.i + 1
          rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        · first | rfl | exact hdf
      · simp only [loopMem]
        xnormt
        have hm2 := SepProp.Satisfies.mono (SepProp.entails_trans (by xent)
          (sepConj_mono (keySt_of (s.regs.rsp.toBitVec + 48#64) a.a.key a.a.mates[g.i]
              (BitVec.setWidth 32 (w2 >>> 32)).toNat)
            (sepConj_mono (grp_snoc_at (rt := a.rt) (ws := g.ws) (by rw [hlen1]; exact slot_addr a.rt g.i)
                (vs.getD g.i 0#32) (BitVec.setWidth 32 s1.regs.rdx.toBitVec))
              (sepConj_mono (hsRO_close a.a.M vs a.a.mates g.i (by omega) hvs)
                (sepConj_mono_left (junk_join_ent (gTop T a) g.rt rt1 hgtle hrt1)))))) hm
        xsep hm2
      · show a.a.mates.length - (g.i + 1) < a.a.mates.length - g.i
        omega

theorem gg_meets_codeK {k : Nat} (hk : XInfixAt code_ib_nest_grow_group k) (mode : ConLeche.CheckMode)
    (nd dI : Nat) (hnd : 112 + dI ≤ nd) (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hit : (instTypeKC T mode dI).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type")) :
    (growGroupKC T mode nd).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsK T mode nd x R ra t).runs_label
    (fun | .entry => r_entryK T hk mode nd dI hnd hal0 x R ra t
         | .loop g => r_loopK T hk mode nd dI hnd hit x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.Nest.GrowGroupK

namespace ConLecheX86.F2.Prove.F11.Nest.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof

open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-- **`ib_nest_grow_group` meets `growGroupKC T mode nd`, given `ib_alloc` and `ib_nest_inst_type` keeping the env
image** (`instTypeKC`). The code of the file `ib_nest_group.s` placed anywhere in a host program
(`XInfixAt Code.IbNestGroup.code k`); its third function is `code_ib_nest_grow_group`. -/
theorem ib_nest_grow_group_meetsK [XHost] {k : Nat} (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_group k) (T : TierI)
    (mode : ConLeche.CheckMode) (nd dI : Nat) (_hnd : 112 + dI ≤ nd)
    (_hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (_hit : (instTypeKC T mode dI).Meets 0 (Kraken.Labels.label! "ib_nest_inst_type")) :
    (growGroupKC T mode nd).Meets 0 (Kraken.Labels.label! "ib_nest_grow_group") :=
  have _hk : XInfixAt ConLecheX86.Prove.F11.Nest.Code.IbNestGroup.code k :=
    ConLecheX86.F2.Prove.F11.Nest.Code.IbNestGroup.code_eq_text ▸ _hk
  GrowGroupK.gg_meets_codeK T
    (X86WP.infix_append_right (a := Code.IbNestGroup.code_ib_nest_group_ctors ++
      Code.IbNestGroup.code_ib_nest_frame_mates) (b := Code.IbNestGroup.code_ib_nest_grow_group) _hk)
    mode nd dI _hnd _hal _hit

end ConLecheX86.F2.Prove.F11.Nest.Proof

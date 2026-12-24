import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersBase
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
import ConLecheX86.F2.Prove.F11.Drv.ReduceMembersSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ReduceMembers
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.ReduceMembers

open ConLecheX86.F2.Prove.F11.Drv.ReduceMembersCode
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section Machine

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd na nc nw ns np nq : Nat)
    (hle : na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((rmIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp0, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hIh, hSH, hIm, hml, hlive, hbtop⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hl9, hK, hNP, -, -, -, hMS⟩ := id hSH
  obtain ⟨F0, hmR⟩ : ∃ F0, m ⊨ ROCells a.a.R ∗ F0 := ⟨_, Satisfies.mono (by xent) hmem⟩
  have hMsW : MsW a.a.p a.a.b a.a.mw := by
    intro i hi
    obtain ⟨e, hIe, hl5, hname, htype, -, hnidx, -, hlps, -⟩ := hMS i hi
    have hae : G2.shMembers a.a.hdr + BitVec.ofNat 64 (40 * i) =
        G2.shMembers a.a.hdr + BitVec.ofNat 64 (8 * (5 * i)) := by rw [show 8 * (5 * i) = 40 * i by lia]
    rw [hae] at hIe
    have hik : i < a.a.p.k := hi
    have he := ro_agree hmR hIm hIe (by rw [hl5, hml]; lia) (by rw [hl5]; decide)
    rw [hl5] at he
    subst he
    have g0 : ((a.a.mw.drop (5 * i)).take 5).getD 0 0#64 = a.a.mw.getD (5 * i) 0#64 := getD_take_drop _ _ _ _ (by decide)
    have g1 : ((a.a.mw.drop (5 * i)).take 5).getD 1 0#64 = a.a.mw.getD (5 * i + 1) 0#64 := getD_take_drop _ _ _ _ (by decide)
    have g3 : ((a.a.mw.drop (5 * i)).take 5).getD 3 0#64 = a.a.mw.getD (5 * i + 3) 0#64 := getD_take_drop _ _ _ _ (by decide)
    simp only [lo32, hi32, g0, g1, g3] at hname htype hnidx hlps
    exact ⟨hname, htype, hnidx, hlps⟩
  rw [← hdi] at hIh
  have hT : ROCells a.a.R ⊢ ROCells a.a.R ∗ ((s.regs.rdi.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗
      (a.a.hdr.getD 6 0#64 ↦₆₄ᵣ* a.a.mw)) :=
    SepProp.entails_trans (ro_take hIh) (SepProp.entails_trans (sepConj_mono_left (ro_take hIm)) (by xent))
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  refine wpS_ent' (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells T.V a.S a.B a.x ∗
    KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ a.a.b.cells ∗
    (s.regs.rdi.toBitVec ↦₆₄ᵣ* a.a.hdr) ∗ (a.a.hdr.getD 6 0#64 ↦₆₄ᵣ* a.a.mw) ∗
    memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame7 h56]
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left hT))))))) ?_
    xent
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hl8 : 8 < a.a.hdr.length := by rw [hl9]; decide
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  xrun hk
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨72⟩⟩ : IArgs T G2.AlA)

    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => rfl
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + na + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · xdrop hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    dsimp only at hM1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    delta IAt
    dsimp only
    simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_pure_l (fun ⟨hrax, hrt1'⟩ => ?_)
    have hrax' : s1.regs.rax.toBitVec = a.rt := hrax
    have hr72 : round8 72 = 72 := rfl
    rw [hr72] at hrt1' ⊢
    have hrl := a.rl.isLt
    have hrtl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom1.le2; lia
    obtain ⟨-, rfl⟩ := am_pure_ok hM1
    have hrt1e : rt1 = a.rt + 72#64 := by
      apply BitVec.eq_of_toNat_eq; rw [hrt1', BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    subst hrt1e
    xrun hk
    xcut (.sh ⟨0, x1, φ1⟩)
    · refine ⟨⟨?_, hdi, ?_, ?_, rfl, hkept, ?_, ?_, ⟨s, hsp0, hargs, hacc⟩, by rw [← hsp0]; exact hal16, hMsW⟩,
        hrax', rfl, Nat.zero_lt_succ _, hrep1, hgeo1, hka1, hφ1, hext1_pk, hrtl, hroom1⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
        rw [hsp0]; exact (BitVec.sub_add_cancel _ _).symm
      · exact h14'
      · exact h15'
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
    · simp only [List.take_zero, pointsToWords64RO_nil, pointsToWords64_nil, emp_sepConj]
      rw [hrax', hbx, hbp, h12, h13, hdi] at hm
      delta Frame
      xnormt
      xsep hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_sh {k : Nat} (hk : XInfixAt code k) (nd na nc nw ns np nq : Nat)
    (hle : na ≤ nd ∧ nc ≤ nd ∧ nw ≤ nd ∧ nq ≤ nd ∧ ns ≤ nd ∧ np ≤ nd)
    (hal : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T RMA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GC T) :
    (cuts T nd a R ra t).Region ((rmIC T nd).Outcome 0 a R ra t) (.sh g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrax, hrcx, hj, hrep,
    hgeo, hka, hφ, hφ_pk, hrtl, hroom⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hIh, hSH, hIm, hml, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, hK, hNP, -, -, -, hMS⟩ := id hSH
  rw [← hdi] at hIh
  have hrd : RdOK a.a.pa 72 := by
    have h := roAcc_rd hRacc hIh; rw [hl9, hdi] at h; exact h
  have hwr : WrOK a.rt 72 :=
    hra.2.2.2.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; lia)
  have hj9 : g.j < a.a.hdr.length := by rw [hl9]; exact hj
  rw [ro_next _ _ _ hj9, region_next _ _ _ (by lia) (by decide)]
  have hA : a.a.pa + BitVec.ofNat 64 (8 * g.j) = s.regs.rbx.toBitVec + s.regs.rcx.toBitVec := by rw [hrbx, hrcx]
  have hW : a.rt + BitVec.ofNat 64 (8 * g.j) = s.regs.rax.toBitVec + s.regs.rcx.toBitVec := by rw [hrax, hrcx]
  rw [hA, hW]
  have hrbxN : s.regs.rbx.toBitVec.toNat = a.a.pa.toNat := by rw [hrbx]
  have hraxN : s.regs.rax.toBitVec.toNat = a.rt.toNat := by rw [hrax]
  have hrcxN : s.regs.rcx.toBitVec.toNat = 8 * g.j := by rw [hrcx, BitVec.toNat_ofNat]; lia
  xrun hk
  ·
    rename_i hbr
    have hne : s.regs.rcx.toBitVec + 8#64 ≠ 72#64 := by simpa using hbr
    have hj1 : g.j + 1 < 9 := by
      refine Nat.lt_of_le_of_ne (by lia) (fun hc => hne ?_)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hrcxN]; simp only [BitVec.toNat_ofNat]; lia
    xcut (.sh ⟨g.j + 1, g.x, g.φ⟩)
    · refine ⟨⟨htsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrax, ?_, hj1, hrep,
        hgeo, hka, hφ, hφ_pk, hrtl, hroom⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hrcxN]; simp only [BitVec.toNat_ofNat]; lia
    · rw [← hA, ← hW] at hm
      rw [← ro_take_succ _ _ _ hj9, ← w_take_succ _ _ _ hj9]
      xsep hm
    · lia
  ·
    rename_i hbr
    have heq : s.regs.rcx.toBitVec + 8#64 = 72#64 := by simpa using hbr
    have hj8 : g.j = 8 := by
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, hrcxN] at this; simp only [BitVec.toNat_ofNat] at this; lia
    rw [← hA, ro_whole _ _ _ hj9, ← hrbx, ← hW]
    refine wpS_merge (by xent) (w_take_succ _ _ _ hj9) ?_
    rw [List.take_of_length_le (by lia), show 72 - 8 * (g.j + 1) = 0 by lia, memRegion_zero]
    delta Frame
    xnormt
    xrun hk
    have hK' : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := hK
    have hk32 := (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).isLt
    have hk40 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) * 40#64).toNat =
        40 * a.a.p.k := by
      rw [BitVec.ushiftRight_zero, BitVec.toNat_mul, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans hk32 (by decide)), hK', BitVec.toNat_ofNat]
      lia
    have hr40 : round8 (40 * a.a.p.k) = 40 * a.a.p.k := by unfold round8; lia
    have hneed' : a.lo.toNat + (64 + nd) ≤ s0.regs.rsp.toBitVec.toNat := hneed
    have hs0t : s0.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hs0, htsp]
    have hsN : s0.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 56 := by
      have h1 := congrArg BitVec.toNat hs0t
      rw [BitVec.toNat_add] at h1; simp only [BitVec.toNat_ofNat] at h1; lia
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by lia)
      rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [← hs0] at hal16; lia
    have hrl := a.rl.isLt
    have hrt72 : (a.rt + 72#64).toNat = a.rt.toNat + 72 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (show a.lo.toNat + 56 ≤ s0.regs.rsp.toBitVec.toNat by lia)
    rw [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [hs0t]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hsr hsw
    refine F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) hal (⟨a.S, a.B, a.fe, g.x, a.σ, g.φ, a.lo, a.lim, a.rb, a.rt + 72#64, a.rl, ⟨40 * a.a.p.k⟩⟩ :
        IArgs T G2.AlA)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
      ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => exact hk40
    case hxargs => trivial
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + na + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono (show a.rt.toNat ≤ (a.rt + 72#64).toNat by lia) hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdrop hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hkeep
      dsimp only at hM2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      obtain ⟨-, rfl⟩ := am_pure_ok hM2
      delta IAt
      dsimp only
      simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
      refine wpS_pure_l (fun ⟨hrax2, hrt2'⟩ => ?_)
      rw [hr40] at hrt2' ⊢
      have hrax2' : s2.regs.rax.toBitVec = a.rt + 72#64 := hrax2
      have hle2 := hroom2.le2
      have hrt2e : rt2 = a.rt + 72#64 + BitVec.ofNat 64 (40 * a.a.p.k) := by
        apply BitVec.eq_of_toNat_eq
        rw [hrt2', BitVec.toNat_add (a.rt + 72#64), hrt72, BitVec.toNat_ofNat]; lia
      subst hrt2e
      xrun hk
      xcut (.cp ⟨0, x2, φ2⟩)
      · refine ⟨⟨htsp, hrbx, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hMsW⟩, hrax2', rfl, hk40,
          rfl, Nat.zero_le _, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo2, hka2, Nat.le_trans hφ2 hφ,
          fun u hu hp => (hext2_pk u hu hp).trans (hφ_pk u hu hp), ?_, hroom2⟩
        rw [hrt2', hrt72] at hle2; exact hle2
      · simp only [List.take_zero, pointsToWords64RO_nil, pointsToWords64_nil, emp_sepConj, Nat.sub_zero]
        rw [hrax2', hrbx] at hm
        delta Frame hdrN
        xnormt
        xsep hm
      · lia

end Machine

end ConLecheX86.F2.Prove.F11.Drv.ReduceMembers

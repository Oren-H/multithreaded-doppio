import ConLecheX86.F2.Prove.F11.Tbl.BtTab
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Tbl.BlockTablesCode (code)

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl

theorem out_mono {A K N I X O O' E R : SepProp} {m : Mem 64} (h : O ⊢ O')
    (hm : m ⊨ A ∗ ((K ∗ N ∗ I ∗ X ∗ O ∗ E) ∗ R)) : m ⊨ A ∗ ((K ∗ N ∗ I ∗ X ∗ O' ∗ E) ∗ R) :=
  Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h))))))) hm

/-- The frame's five pushed cells given back as bytes. -/
theorem frame_regions {r v1 v2 v3 v4 v5 : BitVec 64} {Q : SepProp} {m : Mem 64}
    (hm : m ⊨ ((r + 40#64) ↦₆₄ v1) ∗ ((r + 32#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 16#64) ↦₆₄ v4) ∗
      ((r + 8#64) ↦₆₄ v5) ∗ Q) :
    m ⊨ memRegion (r + 40#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 16#64) 8 ∗
      memRegion (r + 8#64) 8 ∗ Q :=
  Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm

theorem getD_set_self2 {ws : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : j < ws.length) :
    (ws.set j v).getD j 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

theorem fm_none (es : List (Option ProjTableH)) : (es ++ [none]).filterMap id = es.filterMap id := by
  simp [List.filterMap_append]

theorem r12_succ {r : BitVec 64} {i : Nat} (h : r.toNat = i) (hi : i < 2 ^ 32) : (r + 1#64).toNat = i + 1 := by
  rw [BitVec.toNat_add, h]; simp only [BitVec.toNat_ofNat]; lia

theorem nat_and_m2 (n : Nat) (h : n < 2 ^ 64) : n &&& 18446744073709551614 = n / 2 * 2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  have e1 : (18446744073709551614 : Nat) = (2 ^ 63 - 1) <<< 1 := by decide
  have e2 : n / 2 * 2 = (n >>> 1) <<< 1 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [e1, e2, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj : 1 ≤ j
  · have e3 : 1 + (j - 1) = j := by lia
    rw [e3]
    by_cases hj2 : j - 1 < 63
    · simp [hj, hj2]
    · have h3 : n.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by lia)))
      simp [hj, hj2, h3]
  · simp [hj]

theorem bv_and_m2 (x : BitVec 64) : (x &&& 18446744073709551614#64).toNat = x.toNat / 2 * 2 := by
  rw [BitVec.toNat_and]
  exact nat_and_m2 _ x.isLt

theorem rdi_tab (w : BitVec 64) :
    ((BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 0)) + 1#64 &&& 18446744073709551614#64) * 4#64 +
      16#64).toNat = 8 * (2 + ((BitVec.setWidth 32 w).toNat + 1) / 2) := by
  rw [BitVec.ushiftRight_zero]
  have h1 := (BitVec.setWidth 32 w).isLt
  have h2 : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))]
  have h3 := bv_and_m2 (BitVec.setWidth 64 (BitVec.setWidth 32 w) + 1#64)
  rw [BitVec.toNat_add, h2] at h3
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h3]
  lia

variable [XHost] (T : TierI)

theorem ra_mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfl : (flagsProjG T FA nd).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts2 T FA nd a R ra t).Region ((blockTablesKW T FA (64 + nd)).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hesl, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH,
    hdone, hlvb, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, henv⟩, hik⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, hFA, hNA⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hRacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + (64 + nd)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  unfold ShK BlockShape.k at hK
  have hK' : (BitVec.setWidth 32 (g.hdr.getD 0 0#64)).toNat = a.a.p.members.length := hK
  have hk32 : a.a.p.members.length < 2 ^ 32 := by have := (lo32 g.hdr 0).isLt; lia
  have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hin
  have hrh : RdOK s.regs.rbx.toBitVec (8 * g.hdr.length) := ro_acc hRacc hin'
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  have hrbpN : s.regs.rbp.toBitVec.toNat = a.rt.toNat := by rw [hrbp]
  have hwq : WrOK s.regs.rbp.toBitVec (a.rl.toNat - a.rt.toNat) := by rw [hrbp]; exact hra.2.2.2
  have hrl := hroom.le2
  refine wpS_ex_pure (fun ws ⟨hTQ, hwl⟩ => ?_)
  have hwsl : a.a.p.members.length + 1 ≤ ws.length := hTQ.2.1
  have hq : a.rt.toNat + 8 * ws.length ≤ a.rl.toNat := by lia
  delta LCells
  refine wpS_conseq (fun m hm => take_sat hin' (Satisfies.mono (Q := ROCells a.a.R ∗ _) (by xent) hm)) ?_
  xstep 4
  focus xrun hk
  rotate_left 1
  case ht =>
    rename_i hz
    have hz' : s.regs.r12.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0)) := by
      assumption
    have hiN : g.i = a.a.p.members.length := by
      have := congrArg BitVec.toNat hz'
      rw [BitVec.ushiftRight_zero, u32_toNat, hK', hr12] at this; exact this
    xend
    have hd' := ConLecheX86.F2.Prove.F11.InstPis.Done.last hdone (by lia : a.a.p.members.length ≤ g.i)
    refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T (some (g.es.filterMap id)) g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨⟨hd', ?_, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv⟩ ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · delta btSig
      dsimp only
      exact ⟨fun h => by simp at h, fun ts hts => Option.some.inj hts ▸ hlvb⟩
    · have hu : (s.regs.rsp.toBitVec + 40#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
      rw [htsp, frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by lia)]
      refine out_mono (O := a.rt ↦₆₄* ws) (Entails.sepExists_right ws (Entails.pure_right
        ⟨hTQ.done (by lia) (by lia), hwl, hrbp⟩ (entails_refl _))) ?_
      rw [hrbp] at hm
      have hm2 := give_sat hin' (Satisfies.mono (Q := (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗ (ROCells a.a.R ∗ _))
        (by xent) hm)
      have hm3 := frame_regions (Satisfies.mono (Q := ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ _) (by xent) hm2)
      simp only [btSig]
      xsep hm3
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.r12.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))) = false := by
      assumption
    have hlt : g.i < a.a.p.members.length := by
      have h0 := beq_eq_false_iff_ne.1 hne
      have h1 : s.regs.r12.toBitVec.toNat ≠
          (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))).toNat :=
        fun h => h0 (BitVec.eq_of_toNat_eq h)
      rw [BitVec.ushiftRight_zero, u32_toNat, hK', hr12] at h1
      lia
    clear hne hnz
    xrun hk
    have hjQ : (s.regs.r12.toBitVec * 8#64 + 8#64).toNat / 8 = 1 + g.es.length := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      lia
    rw [hjQ]
    have harea' : StackArea a.lo (t.regs.rsp.toBitVec - 48#64) := harea.below (n := 48) (by lia)
    rw [show t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at harea'
    xcallK hfl with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.R, a.a.pa, a.a.p, g.i⟩⟩ :
        ConLecheX86.F2.Prove.F7.KArgs T.V ConLecheX86.Prove.F11.G2.FlA) (frame := F1)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => exact ⟨hrbx, hr12, hFA, show g.i < 2 ^ 32 by lia⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => exact hRacc
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
    case hret =>
      intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hσ⟩ := pure_ok (show (pure ((a.a.p.flagsAt g.i).hasProjections) : RM Bool) g.σ = .ok (v, σ1)
        from hM1)
      subst hv hσ
      have hb : s1.regs.rax.toBitVec.getLsbD 11 = (a.a.p.flagsAt g.i).hasProjections := hres1
      have hgeo1' : IGeom T a.x x1 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)
      have hka1 : KAcc T.V a.S a.B x1 := hka.of_geom hgeo1
      have henv1 : x1.env = a.x.env := by
        obtain ⟨-, -, he, -, -⟩ := id hgeo1
        exact he.trans henv
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xstep 4
      focus xrun hk
      rotate_left 1
      case ht =>
        rename_i hz
        have hz' : BitVec.setWidth 32 s1.regs.rax.toBitVec &&& 2048#32 = 0#32 := by assumption
        have hpa : a.a.p.projAllowed g.i = false := by
          have h1 : (BitVec.setWidth 32 s1.regs.rax.toBitVec &&& 2048#32 == 0#32) = true := by rw [hz']; rfl
          rw [and2048_eq_zero, getLsbD_setWidth32, hb] at h1
          unfold BlockShape.projAllowed; simpa using h1
        xcut (.loop ⟨g.i + 1, g.es ++ [none], g.σ, x1, φ1, g.rt, g.hdr⟩)
        · refine ⟨⟨htsp, hrbx, hrbp, r12_succ hr12 (by lia), by simp [hesl], h14, h15, ?_, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, ?_, ?_, hrep1, hgeo1', hka1, hext, Nat.le_trans hφ1 hφ,
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom, henv1⟩,
            hlt⟩
          · first | rfl | exact hdf
          · show Done T.I a.a.p a.σ ((g.es ++ [none]).filterMap id) (g.i + 1) g.σ
            rw [fm_none]; exact Done.skip hdone (skip_noproj _ _ _ hlt hpa)
          · show ∀ tb ∈ (g.es ++ [none]).filterMap id, _
            rw [fm_none]; exact hlvb
        · have hm2 := give_sat hin' (Satisfies.mono (Q := (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗ (ROCells a.a.R ∗ _))
            (by xent) hm)
          refine sat_ex_pure (ws.set (1 + g.es.length) 0#64) ⟨TQPart.push_none (hTQ.set (by lia) 0#64) (by lia)
            (getD_set_self2 (by lia)), by rw [List.length_set]; exact hwl⟩ ?_
          delta LCells
          dsimp only
          xsep hm2
        · show 2 * (a.a.p.members.length - (g.i + 1)) + 2 < 2 * (a.a.p.members.length - g.i) + 2
          lia
      case h.hf =>
        rename_i hnz
        have hnz' : (BitVec.setWidth 32 s1.regs.rax.toBitVec &&& 2048#32 == 0#32) = false := by assumption
        have hpa : a.a.p.projAllowed g.i = true := by
          rw [and2048_eq_zero, getLsbD_setWidth32, hb] at hnz'
          unfold BlockShape.projAllowed; simpa using hnz'
        clear hnz hnz'
        obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlps, hcs⟩ := hMs g.i hlt
        have hr13 : g.hdr.getD 6 0#64 + s.regs.r12.toBitVec * 40#64 = MsAddr g.hdr g.i := by
          unfold MsAddr G2.shMembers; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr12]; lia
        have heIn' : InRO a.a.R (g.hdr.getD 6 0#64 + s.regs.r12.toBitVec * 40#64) e := by
          rw [hr13]; exact heIn
        have hrd : RdOK (g.hdr.getD 6 0#64 + s.regs.r12.toBitVec * 40#64) (8 * e.length) := ro_acc hRacc heIn'
        have hel4 : 4 < e.length := by rw [hel]; decide
        refine wpS_conseq (fun m hm => take_sat heIn' (Satisfies.mono (Q := ROCells a.a.R ∗ _) (by xent) hm)) ?_
        generalize hX : g.hdr.getD 6 0#64 + s.regs.r12.toBitVec * 40#64 = X at heIn' hrd ⊢
        have hmsl : (a.a.p.members.getD g.i default) = a.a.p.members[g.i] := getD_of_lt hlt
        xstep 2
        case ht =>
          rename_i hc1
          have hc1' : (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32) == 1#32) = false := by assumption
          have hlen : (a.a.p.members[g.i]).ctors.length ≠ 1 := by
            have h0 := beq_eq_false_iff_ne.1 hc1'
            intro h; apply h0; apply BitVec.eq_of_toNat_eq
            have : (hi32 e 2).toNat = 1 := by rw [hnct, h]
            exact this
          xrun hk
          xcut (.loop ⟨g.i + 1, g.es ++ [none], g.σ, x1, φ1, g.rt, g.hdr⟩)
          · refine ⟨⟨htsp, hrbx, hrbp, r12_succ hr12 (by lia), by simp [hesl], h14, h15, ?_, hkept, hS, hB,
              ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, ?_, ?_, hrep1, hgeo1', hka1, hext, Nat.le_trans hφ1 hφ,
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt,
              hroom, henv1⟩, hlt⟩
            · first | rfl | exact hdf
            · show Done T.I a.a.p a.σ ((g.es ++ [none]).filterMap id) (g.i + 1) g.σ
              rw [fm_none]
              exact Done.skip hdone (skip_nostruct _ _ _ hlt hpa (structCtor_none_len _ hlen))
            · show ∀ tb ∈ (g.es ++ [none]).filterMap id, _
              rw [fm_none]; exact hlvb
          · have hm1 := give_sat heIn' (Satisfies.mono (Q := (X ↦₆₄ᵣ* e) ∗ (ROCells a.a.R ∗ _)) (by xent) hm)
            have hm2 := give_sat hin' (Satisfies.mono (Q := (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗ (ROCells a.a.R ∗ _))
              (by xent) hm1)
            refine sat_ex_pure (ws.set (1 + g.es.length) 0#64) ⟨TQPart.push_none (hTQ.set (by lia) 0#64)
              (by lia) (getD_set_self2 (by lia)), by rw [List.length_set]; exact hwl⟩ ?_
            delta LCells
            dsimp only
            xsep hm2
          · show 2 * (a.a.p.members.length - (g.i + 1)) + 2 < 2 * (a.a.p.members.length - g.i) + 2
            lia
        case h.hf =>
          rename_i hc1
          have hc1' : BitVec.setWidth 32 (e.getD 2 0#64 >>> 32) = 1#32 := by assumption
          have hlen : (a.a.p.members[g.i]).ctors.length = 1 := by
            rw [← hnct]; show (BitVec.setWidth 32 (e.getD 2 0#64 >>> 32)).toNat = 1; rw [hc1']; rfl
          clear hc1 hc1'
          xstep 2
          case ht =>
            rename_i hc2
            have hc2' : (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32) == 0#32) = false := by assumption
            have hidx : (a.a.p.members[g.i]).nIdx ≠ 0 := by
              have h0 := beq_eq_false_iff_ne.1 hc2'
              intro h; apply h0; apply BitVec.eq_of_toNat_eq
              have : (hi32 e 1).toNat = 0 := by rw [hnidx, h]
              exact this
            xrun hk
            xcut (.loop ⟨g.i + 1, g.es ++ [none], g.σ, x1, φ1, g.rt, g.hdr⟩)
            · refine ⟨⟨htsp, hrbx, hrbp, r12_succ hr12 (by lia), by simp [hesl], h14, h15, ?_, hkept, hS, hB,
                ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, ?_, ?_, hrep1, hgeo1', hka1, hext, Nat.le_trans hφ1 hφ,
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt,
                hroom, henv1⟩, hlt⟩
              · first | rfl | exact hdf
              · show Done T.I a.a.p a.σ ((g.es ++ [none]).filterMap id) (g.i + 1) g.σ
                rw [fm_none]
                exact Done.skip hdone (skip_nostruct _ _ _ hlt hpa (structCtor_none_idx _ hidx))
              · show ∀ tb ∈ (g.es ++ [none]).filterMap id, _
                rw [fm_none]; exact hlvb
            · have hm1 := give_sat heIn' (Satisfies.mono (Q := (X ↦₆₄ᵣ* e) ∗ (ROCells a.a.R ∗ _)) (by xent) hm)
              have hm2 := give_sat hin' (Satisfies.mono (Q := (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.hdr) ∗
                (ROCells a.a.R ∗ _)) (by xent) hm1)
              refine sat_ex_pure (ws.set (1 + g.es.length) 0#64) ⟨TQPart.push_none (hTQ.set (by lia) 0#64)
                (by lia) (getD_set_self2 (by lia)), by rw [List.length_set]; exact hwl⟩ ?_
              delta LCells
              dsimp only
              xsep hm2
            · show 2 * (a.a.p.members.length - (g.i + 1)) + 2 < 2 * (a.a.p.members.length - g.i) + 2
              lia
          case h.hf =>
            rename_i hc2
            have hc2' : BitVec.setWidth 32 (e.getD 1 0#64 >>> 32) = 0#32 := by assumption
            have hidx : (a.a.p.members[g.i]).nIdx = 0 := by
              rw [← hnidx]; show (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)).toNat = 0; rw [hc2']; rfl
            clear hc2 hc2'
            xstep 4
            obtain ⟨cw, hcwIn, hcwl, hc0, hc0t, hc1, -⟩ := hcs 0 (by lia)
            have hY : g.hdr.getD 7 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) * 24#64 =
                CsAddr g.hdr e 0 := by
              unfold CsAddr G2.shCtors lo32
              rw [BitVec.ushiftRight_zero, BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, u32_toNat]
              have := (BitVec.setWidth 32 (e.getD 2 0#64)).isLt
              lia
            have hcwIn' : InRO a.a.R (g.hdr.getD 7 0#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) * 24#64) cw := by
              rw [hY]; exact hcwIn
            have hrc : RdOK (g.hdr.getD 7 0#64 +
                BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) * 24#64) (8 * cw.length) :=
              ro_acc hRacc hcwIn'
            have hcwl2 : 2 < cw.length := by rw [hcwl]; decide
            refine wpS_conseq (fun m hm => take_sat hcwIn' (Satisfies.mono (Q := ROCells a.a.R ∗ _) (by xent) hm)) ?_
            generalize hY' : g.hdr.getD 7 0#64 + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 2 0#64 >>> 0)) *
              24#64 = Y at hcwIn' hrc hY ⊢
            have hcOf : cOf a.a.p g.i = a.a.p.members[g.i].ctors[0] := by
              unfold cOf; rw [hmsl]; exact getD_of_lt (by lia)
            have hnF : (lo32 cw 1).toNat = (cOf a.a.p g.i).2 := by rw [hcOf]; exact hc1
            xstep 4
            refine F2.Prove.F11.wpS_callIE _ (F := ?F2) (by xtgt) halloc (⟨a.S, a.B, a.fe, x1, g.σ, φ1, a.lo, a.lim, a.rb, g.rt, a.rl,
                ⟨8 * tabWords (cOf a.a.p g.i).2⟩⟩ : IArgs T AlA)
              ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
              ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
            case hmem =>
              delta IAt
              dsimp only
              xent
            case h14 => rw [h14]; exact hS
            case h15 => rw [h15]; exact hB
            case hregs =>
              show ((BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 1 0#64 >>> 0)) + 1#64 &&&
                18446744073709551614#64) * 4#64 + 16#64).toNat = 8 * tabWords (cOf a.a.p g.i).2
              rw [rdi_tab, ← hnF]; rfl
            case hxargs => trivial
            case hrep => exact hrep1
            case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
            case hlo => exact hlim
            case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
            case hroom => exact hroom
            case hacc => exact hka1
            case hracc => exact ra_mono hra hrt hrl
            case hxacc => trivial
            case harea => exact harea'
            case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
              · rw [F7.callEntry_r14]; exact h14
              · rw [F7.callEntry_r15]; exact h15
              · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
            case hret =>
              intro s2 v σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 hkeep
              cases v
              delta IAt
              dsimp only
              refine wpS_pull4 (fun ⟨hrax2, hrt2'⟩ => ?_)
              have hrax2' : s2.regs.rax.toBitVec = g.rt := hrax2
              have hσ2 : σ2 = g.σ := (pure_ok hM2).2
              have hr8 : round8 (8 * tabWords (cOf a.a.p g.i).2) = 8 * tabWords (cOf a.a.p g.i).2 := by
                unfold round8; lia
              rw [show memRegion g.rt (round8 (8 * tabWords (cOf a.a.p g.i).2)) =
                memRegion s2.regs.rax.toBitVec (8 * tabWords (cOf a.a.p g.i).2) by rw [hrax2', hr8]]
              have hrl2 : rt2.toNat ≤ a.rl.toNat := hroom2.le2
              rw [hr8] at hrt2'
              have hwt : WrOK s2.regs.rax.toBitVec (8 * tabWords (cOf a.a.p g.i).2) := by
                refine hra.2.2.2.within ?_
                rw [hrax2', BitVec.toNat_sub]
                have := g.rt.isLt; have := a.rt.isLt
                lia
              subst hσ2
              refine r_tab T hk FA nd a R ra t ⟨⟨g.i, g.es, g.σ, x2, φ2, rt2, g.hdr⟩, e, cw, g.rt⟩ _ X Y
                (ws.set (1 + g.es.length) 0#64) _ ?_ hlt hpa ?_ heIn hel ?_ hcwIn' hY hcwl ?_ ?_ hnF
                (hX.symm.trans hr13) rfl hrax2' hrt2' hrt hroom.al_top
                ⟨hTQ.set (by lia) 0#64, by rw [List.length_set]; exact hwl⟩ hwt ?_
              · refine ⟨htsp, hrbx, hrbp, hr12, hesl, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin,
                  hH, hdone, hlvb, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1' hgeo2, hka2, hext,
                  Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ),
                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2
                    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk), show a.rt.toNat ≤ rt2.toNat by lia, hroom2,
                  hkeep.trans henv1⟩
                first | rfl | exact hdf
              · exact structCtor_some _ (by rw [hmsl]; exact hlen) (by rw [hmsl]; exact hidx)
              · rw [hmsl]; exact hname
              · rw [hcOf]; exact hc0
              · rw [hcOf]; exact hc0t
              · dsimp only [afterCall]
                xent

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables

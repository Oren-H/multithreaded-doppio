import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideCuts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Blk.CGModel
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf ConLecheX86.Prove.F11.G4T.IbTargetMajorOf.Out

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code)

theorem mc_room_acc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

theorem mc_round8_le (n : Nat) : n ≤ round8 n := by unfold round8; lia

theorem mc_round8_lt (n : Nat) : round8 n < n + 8 := by unfold round8; lia

/-- An allocation of `n ≤ lim - top` bytes keeps the room's invariant at the new top. -/
theorem mc_room_ok_alloc {base top lim : BitVec 64} {n : Nat} (h : IbRoomOK base top lim)
    (hn : n ≤ lim.toNat - top.toNat) :
    IbRoomOK base (top + BitVec.ofNat 64 (round8 n)) lim ∧
      (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := lim.isLt
  have hr : top.toNat + round8 n ≤ lim.toNat := by unfold round8; lia
  have e : (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : round8 n < 2 ^ 64 := by lia
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨by rw [e]; lia, by rw [e]; lia, ?_, h4⟩, e⟩
  rw [e]; unfold round8; lia

/-- A call's pure answer, taken out of the memory `wpS_callHe` hands to the continuation. -/
theorem mc_takePure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C D : SepProp} {φ : Prop} (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C ∗ D)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ D))) := by
  have e : (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ D)) = ⌜φ⌝ ∗ (A ∗ B ∗ (C ∗ D)) := by
    rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm]
  intro m ⟨hh, hp, hk⟩
  rw [e, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- Owned bytes made into a W_IB list of u32 cells inside a `wpS` memory. -/
theorem mc_wpS_ibl [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {X F : SepProp} {a : BitVec 64} {n : Nat} (hb : 4 * n ≤ 2 ^ 64)
    (hX : X ⊢ memRegion a (4 * n) ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.length = n → wpS p Q E s (SepProp.Satisfies (IbList a vs ∗ F))) :
    wpS p Q E s (SepProp.Satisfies X) := by
  intro m hm
  have h1 := SepProp.Satisfies.mono (SepProp.entails_trans hX (sepConj_mono_left (region_ibl a n hb))) hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, ⟨vs, hv⟩, hk⟩ := h1
  dsimp only at hv
  rw [sepConj_assoc, pure_sepConj] at hv
  exact h vs hv.1 m ⟨hh, hv.2, hk⟩

theorem mc_igeom_trans (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- The u32 cell `i` of the list `A` read zero-extended is the argument (the arguments are below `2^32`). -/
theorem mc_arg_word {l : List Handle} {i : Nat} (hi : i < l.length) (h32 : ∀ x ∈ l, x < 2 ^ 32) :
    (BitVec.setWidth 64 ((l.map (BitVec.ofNat 32)).getD i 0#32)).toNat = l[i] := by
  have hm : l[i] ∈ l := List.getElem_mem hi
  rw [BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 _ hm),
    Nat.mod_eq_of_lt (Nat.lt_trans (h32 _ hm) (by decide))]

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 8000000 in
theorem seg_closed {k : Nat} (hk : XInfixAt code k) (nd nH nF : Nat) (hnH : 112 + nH ≤ nd) (hnF : 112 + nF ≤ nd)
    (hhl : (hlbInK T nH).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in"))
    (hfr : (fvarRangeK T nF).Meets 0 (Kraken.Labels.label! "ib_fvar_range"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) : SegClosed T L nd := by
  intro a R ra t g c kk
  xenter hk
  obtain ⟨⟨hsp104, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩, hfix, hnc, hkok, hcr⟩ := hpre
  obtain ⟨⟨-, -, ⟨hdi, hsi, hdx, hcx0, hr8, hr9, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, -⟩, hrep0, hφ, hlim,
    hneed, hroom⟩, hxE⟩ := id hargs
  obtain ⟨hka0, hra, hrhm, harea⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13le, hall⟩ := hcr
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  have hb104 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := by rw [hsp104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp104, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 104) (by lia)
  rw [← hb104, show 104 + 8 = 112 from rfl] at hsr hsw
  have hareaC : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea'.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hwf0 : a.σ.store.WF := hrep0.1.wf
  have hsl := spine_live hrep0.1.wf2 hlive hfix.2.1.2.2.1
  have hn32 : c.n < 2 ^ 32 := hnc.2.2.2.1
  have hnl : c.n ≤ g.args.length := hnc.2.2.1
  have hroomA : IbRoomOK a.rb (topA a.rt g.args.length) a.rl := hfix.2.2.1
  have htopA : (topA a.rt g.args.length).toNat = a.rt.toNat + 64 + round8 (4 * g.args.length) := hfix.2.2.2.1
  have hrdA : RdOK (a.rt + 64#64) (4 * g.args.length) := by
    have hle2 := hroomA.le2
    have hr8le := mc_round8_le (4 * g.args.length)
    refine RdOK.within (RdOK.of_wr hra.2.2.2) ?_
    rw [bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    lia
  simp only [CMem, Slots, Recs, IbTargetMajorOf.cells, IbList]
  rw [← hbx, ← h12]
  by_cases hlt : s.regs.r13.toBitVec.toNat < c.n
  ·
    have hia : s.regs.r13.toBitVec.toNat < g.args.length := by lia
    have hm4 : (s.regs.r13.toBitVec * 4#64).toNat = 4 * s.regs.r13.toBitVec.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
    have hia' : s.regs.r13.toBitVec.toNat < (g.args.map (BitVec.ofNat 32)).length := by
      rw [List.length_map]; exact hia
    have hrdA' : RdOK s.regs.r12.toBitVec (4 * (g.args.map (BitVec.ofNat 32)).length) := by
      rw [h12, List.length_map]; exact hrdA
    have hxm : g.args[s.regs.r13.toBitVec.toNat] ∈ g.args := List.getElem_mem hia
    have hliveK : LiveE kk.σ.store g.args[s.regs.r13.toBitVec.toNat] := ((hsl _ hxm).1).ext hkok.2.2.2.1
    have hargs32 : ∀ x ∈ g.args, x < 2 ^ 32 := fun x hx => (hsl x hx).2
    xrun hk
    rotate_left
    ·
      have heq : s.regs.r13.toBitVec = BitVec.ofNat 64 c.n := by assumption
      exfalso
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
      lia
    xcallK hhl with (⟨a.S, a.B, a.fe, kk.x, kk.σ, kk.φ, false, a.lo, a.lim,
        ⟨0, 4294967295, g.args[s.regs.r13.toBitVec.toNat]⟩⟩ : KArgs T.V HlbArgs) (frame := F1)
    case hmem =>
      simp only [F7.KAt]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨rfl, rfl, ?_, hliveK⟩
      exact mc_arg_word hia hargs32
    case hrep => exact hkok.1
    case hn => exact Nat.le_trans hkok.2.2.2.2.1 hφ
    case htop => exact Nat.le_trans hkok.2.2.2.2.1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nH + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hkok.2.2.1
    case hxacc => trivial
    case harea => exact hareaC
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (any_rest (by xent) hm')))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [F7.KAt]
      xrun hk
      ·
        xend
        exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩,
          any_rest (by xent) hm⟩
      have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
      have hv1 : v1 = false := by
        have h1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
        have h2 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, h1] at h2
        cases v1
        · rfl
        · simp at h2
      subst hv1
      xcallK hfr with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨g.args[s.regs.r13.toBitVec.toNat]⟩⟩ :
          KArgs T.V ConLecheX86.Prove.F11.E1) (frame := F2)
      case hmem =>
        simp only [F7.KAt]
        xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs => exact ⟨mc_arg_word hia hargs32, hliveK.ext hext1⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 (Nat.le_trans hkok.2.2.2.2.1 hφ)
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hkok.2.2.2.2.1 hφ)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nF + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hkok.2.2.1.of_geom hgeo1
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (any_rest (by xent) hm')))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [F7.KAt]
        have hrh' : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := by rw [hbx]; exact hrhm.1
        have hhdr : 8 < a.a.hdr.length := by rw [hshp.1]; decide
        xrun hk
        ·
          xend
          exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩,
            any_rest (by xent) hm⟩
        have hja : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32))).ult
            s2.regs.rax.toBitVec = false := by assumption
        have hnpv : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64 >>> 32))).toNat = a.a.p.nP := by
          have := hshp.2.2.1
          simp only [ShNP, hi32] at this
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), this]
        have hv2 : s2.regs.rax.toBitVec.toNat = v2 := hres2
        have hr : v2 ≤ a.a.p.nP := by
          have h1 := hja
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1
          rw [← hnpv, ← hv2]
          exact h1
        have hwfk : kk.σ.store.WF := hkok.1.1.wf
        have hm1' : hasLooseBVarInH 0 4294967295 g.args[s.regs.r13.toBitVec.toNat] kk.σ = .ok (false, σ1) := hm1
        have hm2' : @fvarB RState T.I coreWalkFuel g.args[s.regs.r13.toBitVec.toNat] σ1 = .ok (v2, σ2) := hm2
        obtain ⟨-, hcs⟩ := closed_step T hkok.1.1.wf2 hliveK hm1' hm2' hr
        have hil : s.regs.r13.toBitVec.toNat < (g.args.take c.n).length := by rw [List.length_take]; lia
        have hcs' : @closedF RState T.I a.a.p.nP (g.args.take c.n)[s.regs.r13.toBitVec.toNat] kk.σ =
            .ok (true, σ2) := by rw [List.getElem_take]; exact hcs
        have hall' := allM_take_succ hil hall hcs'
        have hr131 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
        have hgeo12 : KGeom T.V kk.x x2 := ConLecheX86.F2.Prove.F7.KGeom.trans hgeo1 hgeo2
        have hext12 : kk.σ.store.Ext σ2.store := Store.Ext.trans hext1 hext2
        have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hφ12 : φ2 ≤ kk.φ := Nat.le_trans hφ2 hφ1
        xcut (.closed c ⟨x2, σ2, φ2⟩)
        · refine ⟨⟨hsp104, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩, hfix,
            hnc, ⟨hrep2', ⟨mc_igeom_trans T hkok.2.1.1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo12), hgeo12.2.2.1.trans hkok.2.1.2⟩,
            hkok.2.2.1.of_geom hgeo12,
            Store.Ext.trans hkok.2.2.2.1 hext12, Nat.le_trans hφ12 hkok.2.2.2.2.1,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hkok.2.2.2.1 hext12 hkok.2.2.2.2.2 hext12_pk⟩, hbx, hbp, h12, ?_, ?_⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat ≤ c.n
            rw [hr131]; lia
          · show ((g.args.take c.n).take (s.regs.r13.toBitVec + 1#64).toNat).allM (@closedF RState T.I a.a.p.nP)
              c.σ1 = .ok (true, σ2)
            rw [hr131]; exact hall'
        · simp only [CMem, Slots, Recs, IbTargetMajorOf.cells, IbList]
          rw [← hbx, ← h12]
          xsep hm
        · show 2 ^ 68 + (c.n - (s.regs.r13.toBitVec + 1#64).toNat) < 2 ^ 68 + (c.n - s.regs.r13.toBitVec.toNat)
          rw [hr131]; lia
  ·
    have hr13n : s.regs.r13.toBitVec.toNat = c.n := by lia
    have hrh' : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := by rw [hbx]; exact hrhm.1
    have hhdr : 8 < a.a.hdr.length := by rw [hshp.1]; decide
    have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
    have hsub8 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hsplit8 : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
        memRegion (s.regs.rsp.toBitVec - 8) 8 ∗ memRegion a.lo ((s.regs.rsp.toBitVec - 8).toNat - a.lo.toNat) := by
      rw [memRegion_split_below (lo := a.lo) (r := s.regs.rsp.toBitVec) (n := 8) hlo8, hsub8]
      try rfl
    have hroomC : IbRoomOK a.rb c.rt1 a.rl := hnc.2.2.2.2.1
    have hrtle : a.rt.toNat ≤ c.rt1.toNat := by have := hnc.2.2.2.2.2.1; lia
    xrun hk
    ·
      have hne : (s.regs.r13.toBitVec == BitVec.ofNat 64 c.n) = false := by assumption
      exfalso
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      exact hne (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; exact hr13n))
    xcallHe hal with (⟨a.rb, c.rt1, a.rl⟩ : AllocArgs) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
      rw [hS', hsplit8]
      xent
    case hal => exact hal0
    case hdf => exact hdf
    case hargs => exact hroomC
    case hacc =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hS']; exact mc_room_acc_mono hra hrtle hroomC.le2
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact StackArea.guard (slack := 0) hareaC (by have := hareaC.1; lia)
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (any_rest (by xent) hm')))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s1 hres1
      refine mc_takePure fun hφ1 => ?_
      simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero, emp_sepConj] at hres1 hφ1 ⊢
      have hk32 : a.a.p.k < 2 ^ 32 := by
        have := hshp.2.1
        simp only [ShK, lo32] at this
        rw [← this]; exact BitVec.isLt _
      have hk0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k := by
        have h1 := hshp.2.1
        simp only [ShK, lo32] at h1
        rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by lia)]
      have hX : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0)) <<< 2).toNat = 4 * a.a.p.k := by
        rw [BitVec.toNat_shiftLeft, hk0, Nat.shiftLeft_eq]
        simp only [Nat.reducePow]
        lia
      rw [hX] at hφ1
      rw [hX, hS']
      obtain ⟨hroomN, htopN⟩ := mc_room_ok_alloc (n := 4 * a.a.p.k) hroomC hφ1.1
      have hr8k := mc_round8_le (4 * a.a.p.k)
      have hr8k' := mc_round8_lt (4 * a.a.p.k)
      rw [region_cut c.rt1 (c.rt1 + BitVec.ofNat 64 (4 * a.a.p.k)) (4 * a.a.p.k) (round8 (4 * a.a.p.k) - 4 * a.a.p.k)
        (round8 (4 * a.a.p.k)) rfl (by lia) (by lia)]
      refine mc_wpS_ibl (a := c.rt1) (n := a.a.p.k) (by lia) (by xent) (fun old hold => ?_)
      xrun hk
      have hsplit8' : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) =
          memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
            memRegion a.lo ((s.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := hsplit8
      have hall' : (g.args.take c.n).allM (@closedF RState T.I a.a.p.nP) c.σ1 = .ok (true, kk.σ) := by
        rw [hr13n, List.take_take, Nat.min_self] at hall; exact hall
      xcut (.names c kk old)
      · refine ⟨⟨hsp104, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩, hfix,
          hnc, hkok, hbx, hbp, h12, hres1.1, hk0, ?_, ?_, hold, hroomN, htopN, hall'⟩
        · show (0#64).toNat ≤ a.a.p.k
          exact Nat.zero_le _
        · show a.a.hdr.getD 6 0#64 = shMembers a.a.hdr + BitVec.ofNat 64 (40 * (0#64).toNat)
          simp
      · simp only [NMem, Slots, Recs, IbTargetMajorOf.cells, IbList, topN, List.take_zero, List.nil_append]
        rw [← hbx, ← h12, hsplit8']
        rw [hres1.1] at hm
        xsep hm
      · lia

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out

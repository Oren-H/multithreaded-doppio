import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideCuts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Prove.F11.G4T.MajorOfOutsideOkCut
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
import ConLecheX86.F2.Prove.F5.Spine2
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
import ConLecheX86.F2.Store.Views2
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

/-! ## Helpers -/

theorem ma_round8_le (n : Nat) : n ≤ round8 n := by unfold round8; lia

theorem ma_igeom_trans (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-- The u32 cell `i` of the list `A` read zero-extended is the argument (the arguments are below `2^32`). -/
theorem ma_arg_word {l : List Handle} {i : Nat} (hi : i < l.length) (h32 : ∀ x ∈ l, x < 2 ^ 32) :
    (BitVec.setWidth 64 ((l.map (BitVec.ofNat 32)).getD i 0#32)).toNat = l[i] := by
  have hm : l[i] ∈ l := List.getElem_mem hi
  rw [BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 _ hm),
    Nat.mod_eq_of_lt (Nat.lt_trans (h32 _ hm) (by decide))]

/-- The names list the text wrote stands for the members' names (`MsNames`). -/
theorem ma_nmw_hs (T : TierI) (a : IArgs T Args) (hms : MsNames a.a.p a.a.mw) :
    IbList.hs (nmw T a) = a.a.p.memberNames := by
  have hlen : a.a.p.memberNames.length = a.a.p.k := by
    simp only [BlockShape.memberNames, List.length_map]; rfl
  apply List.ext_getElem
  · simp only [IbList.hs, nmw, List.length_map, List.length_range, hlen]
  · intro i h1 h2
    simp only [IbList.hs, nmw, List.length_map, List.length_range] at h1
    simp only [IbList.hs, nmw, List.getElem_map, List.getElem_range]
    rw [hms.2 i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem ma_addr4_succ (a : BitVec 64) (k : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * k) = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]; congr 1; lia

/-- A W_IB list of u32 cells, cut in two (a copy of `Store.pointsToWords32_append` for the heap layer's cells). -/
theorem ma_words32_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 a (xs ++ ys) = X86WP.Heap.pointsToWords32 a xs ∗
      X86WP.Heap.pointsToWords32 (a + BitVec.ofNat 64 (4 * xs.length)) ys := by
  induction xs generalizing a with
  | nil => simp [X86WP.Heap.pointsToWords32_nil, emp_sepConj]
  | cons v xs ih =>
    simp only [List.cons_append, X86WP.Heap.pointsToWords32_cons, List.length_cons, ih (a + 4#64), sepConj_assoc]
    rw [ma_addr4_succ]

theorem ma_words32_split (p : BitVec 64) (l : List (BitVec 32)) (n : Nat) (hn : n ≤ l.length) :
    X86WP.Heap.pointsToWords32 p l = X86WP.Heap.pointsToWords32 p (l.take n) ∗
      X86WP.Heap.pointsToWords32 (p + BitVec.ofNat 64 (4 * n)) (l.drop n) := by
  conv => lhs; rw [← List.take_append_drop n l]
  rw [ma_words32_append, List.length_take, Nat.min_eq_left hn]

/-- The arguments read back from their u32 cells (each below `2^32`). -/
theorem ma_map_toNat : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 32) → (l.map (BitVec.ofNat 32)).map BitVec.toNat = l
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, BitVec.toNat_ofNat, List.cons.injEq]
    exact ⟨Nat.mod_eq_of_lt (h x (by simp)), ma_map_toNat l (fun y hy => h y (by simp [hy]))⟩

theorem ma_room_acc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

/-- The room given back from a list of `k` u32 at `p` (`S_IB_TOP = p`): the list's cells, its pad and the free
bytes above its rounded end are the free bytes above `p`. -/
theorem ma_room_free (S rb p rl : BitVec 64) (k : Nat) (vs : List (BitVec 32)) (hlen : vs.length = k)
    (htop : (p + BitVec.ofNat 64 (round8 (4 * k))).toNat = p.toNat + round8 (4 * k))
    (hle : (p + BitVec.ofNat 64 (round8 (4 * k))).toNat ≤ rl.toNat) :
    (((S + 936#64) ↦₆₄ rb) ∗ ((S + 944#64) ↦₆₄ p) ∗ ((S + 952#64) ↦₆₄ rl) ∗
      memRegion (p + BitVec.ofNat 64 (round8 (4 * k)))
        (rl.toNat - (p + BitVec.ofNat 64 (round8 (4 * k))).toNat) ∗
      X86WP.Heap.pointsToWords32 p vs ∗ memRegion (p + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k)) ⊢
      IbRoom S rb p rl := by
  unfold IbRoom
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))
  have hr8 := ma_round8_le (4 * k)
  have hl := rl.isLt
  have e1 : memRegion p (rl.toNat - p.toNat) =
      memRegion p (4 * k) ∗ memRegion (p + BitVec.ofNat 64 (4 * k))
        ((round8 (4 * k) - 4 * k) + (rl.toNat - (p + BitVec.ofNat 64 (round8 (4 * k))).toNat)) :=
    region_cut _ _ (4 * k) _ _ rfl (by lia) (by lia)
  have e2 : memRegion (p + BitVec.ofNat 64 (4 * k))
        ((round8 (4 * k) - 4 * k) + (rl.toNat - (p + BitVec.ofNat 64 (round8 (4 * k))).toNat)) =
      memRegion (p + BitVec.ofNat 64 (4 * k)) (round8 (4 * k) - 4 * k) ∗
        memRegion (p + BitVec.ofNat 64 (round8 (4 * k)))
          (rl.toNat - (p + BitVec.ofNat 64 (round8 (4 * k))).toNat) :=
    region_cut _ _ _ _ _ (by rw [addr_step, Nat.add_sub_cancel' hr8]) rfl (by lia)
  rw [e1, e2]
  have hb : 4 * vs.length ≤ 2 ^ 64 := by rw [hlen]; lia
  have hv := ibl_region p vs hb
  rw [hlen] at hv
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hv)) ?_
  exact Entails.of_eq (by ac_rfl)

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem seg_any {k : Nat} (hk : XInfixAt code k) (nd nO nF nI nP nL : Nat) (hnO : 112 + nO ≤ nd)
    (hnF : 112 + (64 + max nF (max nI (nP + 48))) ≤ nd) (hnL : 112 + nL ≤ nd)
    (hno : (nestOccRK T nO).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (hoi : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.outsideInstC T mode nF nI nP).Meets 0 (Kraken.Labels.label! "ib_target_outside_inst"))
    (hle : (lvlEquivK T nL).Meets 0 (Kraken.Labels.label! "lvl_equiv")) (hok : SegOutok T L nd) :
    SegAny T L nd := by
  intro a R ra t g c kk σ2
  xenter hk
  obtain ⟨⟨hsp104, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩, hfix, hnc, hkok, har⟩ := hpre
  obtain ⟨⟨-, -, ⟨hdi, hsi, hdx, hcx0, hr8, hr9, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, -⟩, hrep0, hφ, hlim,
    hneed, hroom⟩, hxE⟩ := id hargs
  obtain ⟨hka0, hra, hrhm, harea⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13le, hroomN, htopN, hall, hany, hext2⟩ := har
  have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  have hb104 : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 := by rw [hsp104]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp104, BitVec.toNat_add]; rfl
    have := harea'.2.1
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
  have hargs32 : ∀ x ∈ g.args, x < 2 ^ 32 := fun x hx => (hsl x hx).2
  have hn32 : c.n < 2 ^ 32 := hnc.2.2.2.1
  have hnl : c.n ≤ g.args.length := hnc.2.2.1
  have hroomA : IbRoomOK a.rb (topA a.rt g.args.length) a.rl := hfix.2.2.1
  have htopA : (topA a.rt g.args.length).toNat = a.rt.toNat + 64 + round8 (4 * g.args.length) := hfix.2.2.2.1
  have hroom1 : IbRoomOK a.rb c.rt1 a.rl := hnc.2.2.2.2.1
  have htop1 : (topA a.rt g.args.length).toNat ≤ c.rt1.toNat := hnc.2.2.2.2.2.1
  have hk32 : a.a.p.k < 2 ^ 32 := by
    have := hshp.2.1
    simp only [ShK, lo32] at this
    rw [← this]; exact BitVec.isLt _
  have hrdA : RdOK (a.rt + 64#64) (4 * g.args.length) := by
    have hle2 := hroomA.le2
    have hr8le := ma_round8_le (4 * g.args.length)
    refine RdOK.within (RdOK.of_wr hra.2.2.2) ?_
    rw [bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    lia
  have hrdN : RdOK c.rt1 (4 * (nmw T a).length) := by
    have hle2 := hroomN.le2
    have hr8le := ma_round8_le (4 * a.a.p.k)
    have hnl' : (nmw T a).length = a.a.p.k := by simp [nmw]
    refine RdOK.within (RdOK.of_wr hra.2.2.2) ?_
    rw [hnl']
    have := c.rt1.isLt
    rw [BitVec.toNat_sub]
    lia
  have hrh' : RdOK s.regs.rbx.toBitVec (8 * a.a.hdr.length) := by rw [hbx]; exact hrhm.1
  have hhl : 8 < a.a.hdr.length := by rw [hshp.1]; decide
  simp only [NMem, Slots, Recs, IbTargetMajorOf.cells, IbList, FrameF]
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
    have hk0 : (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64)).toNat = a.a.p.k := by
      have := hshp.2.1
      simp only [ShK, lo32] at this
      exact this
    have hnmwl : (nmw T a).length = a.a.p.k := by simp [nmw]
    have hil : s.regs.r13.toBitVec.toNat < (g.args.take c.n).length := by rw [List.length_take]; lia
    have hr131 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    xrun hk
    ·
      rename_i heq
      exfalso
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at this
      lia
    xcallK hno with (⟨a.S, a.B, a.fe, kk.x, kk.σ, kk.φ, false, a.lo, a.lim,
        ⟨c.rt1, nmw T a, 0, 0, g.args[s.regs.r13.toBitVec.toNat]⟩⟩ : KArgs T.V NestOccRArgs) (frame := F1)
    case hmem =>
      simp only [F7.KAt, NestOccRArgs.cells, IbList]
      xent
    case h14 => exact hS'
    case h15 => exact hB'
    case hregs =>
      refine ⟨rfl, ?_, rfl, rfl, ma_arg_word hia hargs32, hliveK, by rw [hnmwl]; lia⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64 >>> 0))).toNat = (nmw T a).length
      rw [hnmwl, BitVec.ushiftRight_zero, BitVec.toNat_setWidth, hk0, Nat.mod_eq_of_lt (by lia)]
    case hrep => exact hkok.1
    case hn => exact Nat.le_trans hkok.2.2.2.2.1 hφ
    case htop => exact Nat.le_trans hkok.2.2.2.2.1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nO + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hkok.2.2.1
    case hxacc => exact hrdN
    case harea => exact hareaC
    case hal => exact hal0
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (any_rest (by xent) hm')))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s1 v1 σ3 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hv1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
      have hm1' : @nestOcc RState T.I a.a.p.memberNames 0 0 (g.args.take c.n)[s.regs.r13.toBitVec.toNat] kk.σ =
          .ok (v1, σ3) := by
        rw [List.getElem_take, ← ma_nmw_hs T a hmsn]; exact hm1
      have hacc1 : KAcc T.V a.S a.B x1 := hkok.2.2.1.of_geom hgeo1
      have hext31 : a.σ.store.Ext σ3.store := Store.Ext.trans hkok.2.2.2.1 hext1
      have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS']; exact hra.2.1
      have hrd15 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [hB']; exact hacc1.1.2.1
      have hv3 : σ3.store.viewE? g.hd = some (.const g.I g.us) := hext31.viewE? hfix.2.1.2.2.2
      have hlf := F5.Spine.live_facts hrep1.1 hv3
      obtain ⟨hcgI, hcgU, hcg4⟩ := ConLecheX86.F2.Prove.F11.Blk.cgNode_const hrep1.1.wf2 hrep1.1.arena hv3
      have hidx : g.hd + 3 < x1.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcg4
      have hidx4 := (fun (n : Nat) (h : n + 4 ≤ x1.img.us.length) => h) g.hd hcg4
      have hhd64 : (BitVec.ofNat 64 g.hd).toNat = g.hd := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hlf.2.2.2.2; lia)
      simp only [F7.KAt, NestOccRArgs.cells, IbList, F7.KCells, StoreCells2, IbRoom]
      rw [show a.S + 944#64 = s.regs.r14.toBitVec + 944#64 by rw [hS'],
        show (X86WP.Heap.pointsToWords32 a.B x1.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us) by rw [hB']]
      xrun hk
      ·
        have hz : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
        have hv1f : v1 = false := by
          have h2 := congrArg BitVec.toNat hz
          rw [BitVec.toNat_setWidth, hv1] at h2
          cases v1
          · rfl
          · simp at h2
        subst hv1f
        xcut (.any c ⟨x1, σ3, φ1⟩ σ2)
        · refine ⟨⟨hsp104, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩, hfix,
            hnc, ⟨hrep1, ⟨ma_igeom_trans T hkok.2.1.1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hgeo1.2.2.1.trans hkok.2.1.2⟩, hacc1,
            hext31, Nat.le_trans hφ1 hkok.2.2.2.2.1,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hkok.2.2.2.1 hext1 hkok.2.2.2.2.2 hext1_pk⟩, hbx, hbp, h12, ?_, hroomN, htopN, hall, ?_, hext2⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat ≤ c.n
            rw [hr131]; lia
          · show ((g.args.take c.n).take (s.regs.r13.toBitVec + 1#64).toNat).anyM
              (@nestOcc RState T.I a.a.p.memberNames 0 0) σ2 = .ok (false, σ3)
            rw [hr131]; exact anyM_take_succ_false hil hany hm1'
        · simp only [NMem, Slots, Recs, IbTargetMajorOf.cells, IbList, FrameF, F7.KCells, StoreCells2, IbRoom]
          rw [← hbx, ← h12, show a.S + 944#64 = s.regs.r14.toBitVec + 944#64 by rw [hS'],
            show (X86WP.Heap.pointsToWords32 a.B x1.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us) by rw [hB']]
          xsep hm
        · show 2 ^ 66 + (c.n - (s.regs.r13.toBitVec + 1#64).toNat) < 2 ^ 66 + (c.n - s.regs.r13.toBitVec.toNat)
          rw [hr131]; lia
      have hnz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
      have hv1t : v1 = true := by
        cases v1
        · exfalso
          have h2 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hv1]; rfl
          simp [h2] at hnz
        · rfl
      subst hv1t
      have hwf3 : σ3.store.WF := hrep1.1.wf
      have hcf := const_facts hrep1.1.wf2 hv3
      have hI32 : g.I < 2 ^ 32 := hcf.2.2.2.1
      have hus32 : g.us < 2 ^ 32 := hcf.2.2.2.2
      have hrt1 : a.rt.toNat ≤ c.rt1.toNat := by
        have := ma_round8_le (4 * g.args.length); lia
      have hntk : (g.args.take c.n).length = c.n := by rw [List.length_take]; exact Nat.min_eq_left hnl
      have hnA : c.n ≤ (g.args.map (BitVec.ofNat 32)).length := by rw [List.length_map]; exact hnl
      refine wpS_callIE_lend T (F := ?F2) (hout := fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) (htgt := by xtgt)
        (hc := hoi a.a.mode)
        (y := (⟨a.S, a.B, a.fe, x1, σ3, φ1, a.lo, a.lim, a.rb, c.rt1, a.rl,
          ⟨g.I, g.us, a.rt + 64#64, g.args.take c.n⟩⟩ : IArgs T FSpec.OiA))
        (Own := X86WP.Heap.pointsToWords32 (a.rt + 64#64) ((g.args.map (BitVec.ofNat 32)).take c.n))
        (Lent := ConLecheX86.Prove.F9.pointsToWords32RO (a.rt + 64#64) ((g.args.map (BitVec.ofNat 32)).take c.n))
        (X := emp) (hl := lends_words32 _ _) (hx := ?hx) (hdup := ?hdup) (hmem := ?hmem) (h14 := hS') (h15 := hB')
        (hregs := ?hregs) (hxargs := trivial) (hrep := hrep1)
        (htop := Nat.le_trans hφ1 (Nat.le_trans hkok.2.2.2.2.1 hφ)) (hlo := hlim) (hneed := ?hneed)
        (hroom := hroom1) (hacc := hacc1) (hracc := ma_room_acc_mono hra hrt1 hroom1.le2) (hxacc := trivial)
        (harea := hareaC) (hal := hal0) (hdf := by first | rfl | exact hdf) (hret := ?hret) (hend := ?hend)
      case hx =>
        rw [sepConj_emp]
        show _ ⊢ HsRO (a.rt + 64#64) (g.args.take c.n)
        unfold HsRO
        refine Entails.sepExists_right ((g.args.map (BitVec.ofNat 32)).take c.n) ?_
        have hp1 : ((g.args.map (BitVec.ofNat 32)).take c.n).map BitVec.toNat = g.args.take c.n := by
          rw [← List.map_take, ma_map_toNat _ (fun x hx => hargs32 x (List.mem_of_mem_take hx))]
        have hp2 : RdOK (a.rt + 64#64) (4 * ((g.args.map (BitVec.ofNat 32)).take c.n).length) := by
          refine RdOK.within hrdA ?_
          rw [BitVec.sub_self, BitVec.toNat_zero, List.length_take, List.length_map]
          lia
        rw [pure_sepConj_of_true ⟨hp1, hp2⟩]
        all_goals exact entails_refl _
      case hdup => rw [sepConj_emp]; exact entails_refl _
      case hmem =>
        simp only [IAt]
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (ma_room_free a.S a.rb c.rt1 a.rl a.a.p.k (nmw T a) hnmwl htopN hroomN.le2))))
        simp only [F7.KCells, StoreCells2, topN]
        rw [hS', hB', h12, ma_words32_split (a.rt + 64#64) (g.args.map (BitVec.ofNat 32)) c.n hnA]
        xent
      case hregs =>
        refine ⟨?_, ?_, h12, ?_, hcf.2.1, hcf.2.2.1, ?_⟩
        · show (BitVec.setWidth 64 (x1.img.us.getD ((BitVec.ofNat 64 g.hd).toNat + 2) 0#32)).toNat = g.I
          rw [hhd64]
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          exact hcgI
        · show (BitVec.setWidth 64 (x1.img.us.getD ((BitVec.ofNat 64 g.hd).toNat + 3) 0#32)).toNat = g.us
          rw [hhd64]
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          exact hcgU
        · show (BitVec.ofNat 64 c.n).toNat = (g.args.take c.n).length
          rw [hntk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
        · intro d hd
          exact ((hsl d (List.mem_of_mem_take hd)).1).ext hext31
      case hneed =>
        show a.lo.toNat + (64 + max nF (max nI (nP + 48))) + 8 ≤ s.regs.rsp.toBitVec.toNat
        lia
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (any_rest (by xent) hm')))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
      case hret =>
        intro s2 v2 σ4 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hacc2 hext42 hφ2 hext42_pk hrt2 hroom2 hxp2
        obtain ⟨nIdx, sI⟩ := v2
        have hra2 : s2.regs.rax.toBitVec.toNat = nIdx := hres2.1
        have hnI32 : nIdx < 2 ^ 32 := hres2.2.1
        have hrd2 : s2.regs.rdx.toBitVec.toNat = sI := hres2.2.2.1
        have hwf4 : σ4.store.WF := hrep2.1.wf
        have hsI := level_facts hrep2.1.wf2 hres2.2.2.2.1
        have hext41 : a.σ.store.Ext σ4.store := Store.Ext.trans hext31 hext42
        have hrs4 : (σ4.store.decodeL a.a.p.resSort).isSome := ConLecheX86.Link.isSome_decodeL_ext hext41 hrs
        have hrsv : (BitVec.setWidth 32 (a.a.hdr.getD 2 0#64 >>> 32)).toNat = a.a.p.resSort := by
          have := hshp.2.2.2.1
          simp only [ShResSort, hi32] at this
          exact this
        have hrs32 : a.a.p.resSort < 2 ^ 32 := by rw [← hrsv]; exact BitVec.isLt _
        simp only [IAt]
        xrun hk
        xcallK hle with (⟨a.S, a.B, a.fe, x2, σ4, φ2, false, a.lo, a.lim, ⟨sI, a.a.p.resSort⟩⟩ :
            KArgs T.V LuArgs) (frame := F3)
        case hmem =>
          simp only [F7.KAt]
          xent
        case h14 => exact hS'
        case h15 => exact hB'
        case hregs =>
          refine ⟨?_, ?_, hsI.2, hrs4⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rdx.toBitVec)).toNat = sI
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrd2, Nat.mod_eq_of_lt hsI.1,
              Nat.mod_eq_of_lt (by have := hsI.1; lia)]
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 2 0#64 >>> 32))).toNat = a.a.p.resSort
            rw [BitVec.toNat_setWidth, hrsv, Nat.mod_eq_of_lt (by lia)]
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hkok.2.2.2.2.1 hφ))
        case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hkok.2.2.2.2.1 hφ))
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nL + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hacc2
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
          intro s3 v3 σ5 x3 φ3 hm3 hres3 hrep3 hgeo3 hext53 hφ3 hext53_pk
          simp only [F7.KAt]
          xrun hk stops ["ib_target_major_of__outok"]
          all_goals first
            | (xend; exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, by first | rfl | exact hdf,
                hkept⟩, any_rest (by xent) hm⟩)
            | (xend; exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.decline, h14, h15, by first | rfl | exact hdf,
                hkept⟩, any_rest (by xent) hm⟩)
            | skip
          have hz1 : BitVec.setWidth 32 s3.regs.rax.toBitVec = 1#32 := by assumption
          have hv3 : v3 = some true := by
            have h1 : (BitVec.setWidth 32 s3.regs.rax.toBitVec).toNat = ob3K v3 := hres3
            rw [hz1] at h1
            cases v3 with
            | none => simp [ob3K] at h1
            | some b =>
              cases b
              · simp [ob3K] at h1
              · rfl
          subst hv3
          have hm1t : (g.args.take c.n).anyM (@nestOcc RState T.I a.a.p.memberNames 0 0) σ2 = .ok (true, σ3) :=
            anyM_of_take_true hil hany hm1'
          obtain ⟨q, hq, hIq⟩ := hnc.1
          have hmodel : model T a.a a.fe a.σ = .ok (outV T a g c nIdx, σ5) := by
            rw [hfix.2.2.2.2]
            exact outsideM_ok T hwf0 hq hIq hnc.2.1 hnl hall hm1t hm2 hm3
          have h48 : s2.regs.rax.toBitVec = BitVec.ofNat 64 nIdx := by
            apply BitVec.eq_of_toNat_eq; rw [hra2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
          refine exit_runs fun m hm => runs_trans (runs_outok T L hok a R ra t g c ⟨x3, σ5, φ3⟩ rt2 nIdx
            ⟨⟨hsp104, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩, hfix, hnc,
              ⟨hrep3, ⟨ma_igeom_trans T (ma_igeom_trans T (ma_igeom_trans T hkok.2.1.1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1))
                hgeo2) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3), hgeo3.2.2.1.trans (hxp2.trans (hgeo1.2.2.1.trans hkok.2.1.2))⟩,
                hacc2.of_geom hgeo3, Store.Ext.trans hext41 hext53,
                Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hkok.2.2.2.2.1)),
                ConLecheX86.F2.Prove.F7.KPadsKept.trans hext41 hext53
                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext31 hext42
                    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hkok.2.2.2.1 hext1 hkok.2.2.2.2.2 hext1_pk) hext42_pk)
                  hext53_pk⟩,
              ⟨hbx, hbp, h12, hroom2, hrt2, hnI32, hmodel, hres2.2.2.2.2⟩⟩ ?_) (fun st hst => Runs.done (Or.inl hst))
          refine SepProp.Satisfies.mono ?_ hm
          simp only [OkMem, Recs, IbTargetMajorOf.cells, IbList, FrameF]
          rw [ma_words32_split (a.rt + 64#64) (g.args.map (BitVec.ofNat 32)) c.n hnA]
          simp only [hbx, ← h48]
          rw [show ∀ (y : FSpec.OiA) (v : Nat × Handle) (st : MachineData),
            (FSpec.oiSig nF nI nP).out y v st c.rt1 rt2 = memRegion c.rt1 (rt2.toNat - c.rt1.toNat) from
            fun _ _ _ => rfl]
          xent
  ·
    have hin : s.regs.r13.toBitVec.toNat = c.n := by lia
    xstep 7
    · xend
      exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, h14, h15, by first | rfl | exact hdf, hkept⟩,
        any_rest (by xent) hm⟩
    · rename_i hne _ _
      exfalso
      have e : s.regs.r13.toBitVec = BitVec.ofNat 64 c.n := by
        apply BitVec.eq_of_toNat_eq; rw [hin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      simp [e] at hne

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf.Out

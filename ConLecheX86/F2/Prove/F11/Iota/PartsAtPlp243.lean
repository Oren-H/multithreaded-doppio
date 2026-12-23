import ConLecheX86.F2.Prove.F11.Iota.PartsAtPlpLemmas243
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc ListAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Iota.PA243
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Iota.PA
open_if_ns ConLecheX86.F2.Prove.F11.Iota.PA
open ConLecheX86.Prove.F11.Leaf (LiveL LiveLs LiveNm u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink mkLParamK)
open ConLecheX86.F2.Prove.F11.Leaf.ParamLevels (restRun restRun_step restRun_nil paramLevels_ok)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

variable [XHost] (T : TierI) (L : EnvLink T.V)

local syntax "xcallKXp " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXp $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem at_plp {k : Nat} (hk : XInfixAt code k) (nd n1 n2 : Nat) (h1 : 112 + n1 ≤ nd) (h2 : 112 + n2 ≤ nd)
    (hll : (mkLListXK T L n1).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (hlp : (mkLParamK T n2).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (us : List Handle) (A : BitVec 64) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.plp g us A) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hfire, hA, hrbp, hlen, hqeq, hrt, hrun,
    hlive⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, hwa⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hnmA : ∀ n ∈ aLps T a, LiveNm g.σ.store n := fun n hn => LiveNm.ext hext (hwa.2.1.2.1 n hn)
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by omega)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; omega
  have hrlA : g.rt.toNat ≤ a.rl.toNat := by have := hroom.le2; omega
  have hgrt := g.rt.isLt
  have hr8 : 4 * (aLps T a).length ≤ round8 (4 * (aLps T a).length) := round8_ge243 _
  have hrbp' : s.regs.rbp.toBitVec = BitVec.ofNat 64 us.length := by
    apply BitVec.eq_of_toNat_eq; rw [hrbp, BitVec.toNat_ofNat]; omega
  have hA' : Leaf.EnvListAt (L.img g.x.env) A (aLps T a) := by rw [henv]; exact hA
  obtain ⟨b, ws, lim, p, hAp, hLA, hlimws, hbw, hrdb, hKb⟩ :=
    elist243 T L (S := a.S) (B := a.B) hrep.2.2.1 hka.2.2.1 hA'
  have hp1 := hLA.1
  unfold ConLecheX86.Prove.Env.listWords at hp1
  have hAb : A = b + BitVec.ofNat 64 (8 * p) := by
    apply BitVec.eq_of_toNat_eq
    rw [hAp, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hpws : p < ws.length := by
    have := hLA.1
    unfold ConLecheX86.Prove.Env.listWords at this
    omega
  delta FrameB RoomU LPart
  rw [words9 hrbx.symm hwl, RecC]
  rw [show (g.q.toNat - (a.rt + 72#64).toNat) = 0 by
    rw [hqeq]; omega, memRegion_zero, emp_sepConj]
  refine wpS_rdw (a := b) (ws := ws) (addr := A) (via_k (by xent) hKb) p 0 .W32 hpws
    (by show (0 : Nat) + 4 ≤ 8; omega)
    (by rw [hAb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) fun hrdcnt => ?_
  have hcnt : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD p 0#64 >>> 0))).toNat = (aLps T a).length := by
    have h := u32_count243 hLA
    rwa [show (8 * p) / 8 = p by omega, show 8 * ((8 * p) % 8) = 0 by omega] at h
  have hclt : (aLps T a).length < 2 ^ 32 := by
    have h2 := (BitVec.setWidth 32 (ws.getD p 0#64 >>> 0)).isLt
    rw [← hcnt, BitVec.toNat_setWidth]
    omega
  have hcn : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD p 0#64 >>> 0))
      = BitVec.ofNat 64 (aLps T a).length := by
    apply BitVec.eq_of_toNat_eq
    rw [hcnt, BitVec.toNat_ofNat]
    omega
  xrun hk
  ·
    rename_i hc
    rw [hrbp', hcn] at hc
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hc
    have hlt : us.length < (aLps T a).length := by omega
    have hname : LiveNm g.σ.store ((aLps T a)[us.length]'hlt) := hnmA _ (List.getElem_mem _)
    have e4 : (g.q + s.regs.rbp.toBitVec * 4#64).toNat = g.q.toNat + 4 * us.length := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hrbp, show (4#64 : BitVec 64).toNat = 4 from rfl]
      omega
    have haddr : g.q + BitVec.ofNat 64 (4 * us.length) = g.q + s.regs.rbp.toBitVec * 4#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [e4, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hsz : round8 (4 * (aLps T a).length) - 4 * us.length =
        4 + (round8 (4 * (aLps T a).length) - 4 * us.length - 4) := by omega
    have hwr : WrOK (g.q + s.regs.rbp.toBitVec * 4#64) 4 :=
      room_wr hra (by rw [e4]; omega) (by rw [e4]; omega)
    have hjlt : (8 * p + 4 * (us.length + 1)) / 8 < ws.length := by
      have := hLA.1
      unfold ConLecheX86.Prove.Env.listWords at this
      omega
    have haddrE : A + s.regs.rbp.toBitVec * 4#64 + 4#64
        = b + BitVec.ofNat 64 (8 * ((8 * p + 4 * (us.length + 1)) / 8))
          + BitVec.ofNat 64 ((8 * p + 4 * (us.length + 1)) % 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrbp, hAp,
        show (4#64 : BitVec 64).toNat = 4 from rfl]
      omega
    refine wpS_rdw (a := b) (ws := ws) (addr := A + s.regs.rbp.toBitVec * 4#64 + 4#64)
      (via_k (by xent) hKb) ((8 * p + 4 * (us.length + 1)) / 8)
      ((8 * p + 4 * (us.length + 1)) % 8) .W32 hjlt
      (by show (8 * p + 4 * (us.length + 1)) % 8 + 4 ≤ 8; omega) haddrE fun hrdel => ?_
    have hval243 : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((8 * p + 4 * (us.length + 1)) / 8) 0#64 >>>
        (8 * ((8 * p + 4 * (us.length + 1)) % 8))))).toNat =
        (aLps T a)[us.length]'hlt := u32_read243 hLA hlt
    xrun hk
    xcallK hlp with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨(aLps T a)[us.length]'hlt⟩⟩ : KArgs T.V N1) (frame := F1)
    case hmem =>
      rw [haddr, hsz, memRegion_split _ 4 _ (by omega)]
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      trace_state
      refine ⟨?_, hname⟩
      first
        | exact hval243
        | (rw [← hval243]; rfl)
        | simpa using hval243
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + n2 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hgeo1' : KGeom T.V g.x x1 := hgeo1
      have hext1' : g.σ.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ g.φ := hφ1
      obtain ⟨hrax, hlv1⟩ := hres1
      have hM : (@internLNodeF2 RState T.I (.param ((aLps T a)[us.length]'hlt))) g.σ = .ok (v1, σ1) := hm1
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcut (.plp ⟨σ1, x1, φ1, g.rt, g.w, g.q⟩ (us ++ [v1]) A)
      · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1'),
          hgeo1'.2.2.1.trans henv, hka.of_geom hgeo1', hext.trans hext1', Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1' hext_pk hext1'_pk), hq1, hq2,
          hroom, hwl, hcnP, hmI, hrP, hnF⟩, hfire, hA, ?_, ?_, hqeq, hrt, ?_, ?_⟩
        · show (s.regs.rbp.toBitVec + 1#64).toNat = (us ++ [v1]).length
          rw [List.length_append, List.length_singleton, BitVec.toNat_add, hrbp,
            show (1#64 : BitVec 64).toNat = 1 from rfl]
          omega
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [hrun, List.length_append, List.length_singleton, List.drop_eq_getElem_cons hlt]
          exact @restRun_step RState T.I _ _ _ _ _ _ hM
        · intro h hh
          rcases List.mem_append.mp hh with h' | h'
          · exact LiveL.ext hext1' (hlive _ h')
          · rw [List.mem_singleton.mp h']; exact hlv1
      · have hvalw : BitVec.ofNat 32 v1 = BitVec.setWidth 32 s1.regs.rax.toBitVec := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, ← hrax]; rfl
        have haddr2 : g.q + BitVec.ofNat 64 (4 * (us.length + 1)) = g.q + s.regs.rbp.toBitVec * 4#64 + 4#64 := by
          have e5 : (g.q + s.regs.rbp.toBitVec * 4#64 + 4#64).toNat = g.q.toNat + 4 * us.length + 4 := by
            rw [BitVec.toNat_add, e4, show (4#64 : BitVec 64).toNat = 4 from rfl]
            omega
          apply BitVec.eq_of_toNat_eq
          rw [e5, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        have hsz2 : round8 (4 * (aLps T a).length) - 4 * (us.length + 1) =
            round8 (4 * (aLps T a).length) - 4 * us.length - 4 := by omega
        delta FrameB RoomU LPart
        dsimp only
        rw [words9 hrbx.symm hwl, RecC]
        rw [show (g.q.toNat - (a.rt + 72#64).toNat) = 0 by rw [hqeq]; omega, memRegion_zero, emp_sepConj]
        rw [show u32s (us ++ [v1]) = u32s us ++ [BitVec.ofNat 32 v1] by simp [u32s], IbList,
          WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil,
          List.length_map, List.length_append, List.length_singleton, haddr, haddr2, hsz2, hvalw, sepConj_emp]
        simp only [IbList] at hm
        xsep hm
      · show 2 ^ 35 + 6 + ((aLps T a).length - (us ++ [v1]).length) <
          2 ^ 35 + 6 + ((aLps T a).length - us.length)
        simp only [List.length_append, List.length_singleton]
        omega
  ·
    rename_i hc
    rw [hrbp', hcn] at hc
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc
    have hge : us.length = (aLps T a).length := by omega
    have hrdq : RdOK g.q (4 * us.length) :=
      RdOK.of_wr (room_wr hra (by omega) (by omega))
    have hqlt : g.q.toNat + round8 (4 * us.length) ≤ 2 ^ 64 := by rw [hge]; omega
    xcallKXp hll with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨g.q, us, ULoc.own⟩⟩ : KArgs T.V LlA)
      (frame := F2)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, hcnt.trans hge.symm, ?_⟩
      · intro h hh
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlive h hh)
        exact ConLecheX86.Link.decodeL_isSome_of_view hrep.1.wf hv
    case hxa => trivial
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + n1 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka
    case hxacc => exact hrdq
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hgeo2' : KGeom T.V g.x x2 := hgeo2
      have hext2' : g.σ.store.Ext σ2.store := hext2
      have hext2'_pk := hext2_pk
      have hφ2' : φ2 ≤ g.φ := hφ2
      obtain ⟨hrax2, hlv2⟩ := hres2
      have hM2 : @internLsNodeMkF2 RState T.I us g.σ = .ok (v2, σ2) := hm2
      have hCL : @ctorLevelsAtMkF2 RState T.I a.a.rl (aLps T a) a.σ = .ok (v2, σ2) := by
        rw [ctorLevels_plain T hfire]
        refine @paramLevels_ok RState T.I (aLps T a) us a.σ g.σ σ2 v2 ?_ hM2
        rw [hrun, hge, List.drop_length]
        exact @restRun_nil RState T.I us g.σ
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcut (.lv ⟨σ2, x2, φ2, g.rt, g.w, g.rt⟩ v2)
      · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2'),
          hgeo2'.2.2.1.trans henv, hka.of_geom hgeo2', hext.trans hext2', Nat.le_trans hφ2' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2' hext_pk hext2'_pk), ?_, Nat.le_refl _,
          hroom, hwl, hcnP, hmI, hrP, hnF⟩, hrax2, rfl, hCL, hlv2⟩
        · show a.rt.toNat + 72 ≤ g.rt.toNat
          omega
      ·
        delta FrameA FrameB RoomU
        dsimp only
        rw [words9 hrbx.symm hwl, RecC]
        rw [show (g.rt.toNat - (a.rt + 72#64).toNat) = round8 (4 * (aLps T a).length) by
          rw [hqeq] at hrt; omega]
        rw [← hqeq]
        have h8 : 4 * us.length ≤ round8 (4 * (aLps T a).length) := by
          have := round8_ge243 (4 * (aLps T a).length); omega
        rw [show round8 (4 * (aLps T a).length)
              = 4 * us.length + (round8 (4 * (aLps T a).length) - 4 * us.length) by omega,
          memRegion_split g.q (4 * us.length) _ (by omega)]
        have hIb : IbList g.q (u32s us) ⊢ memRegion g.q (4 * us.length) := by
          have h := words32_region243 g.q (u32s us) (by simp only [u32s, List.length_map]; omega)
          simpa only [u32s, List.length_map] using h
        have hm2 := Satisfies.mono
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left hIb))) hm
        xsep hm2
      · show (2 : Nat) ^ 34 + 5 < 2 ^ 35 + 6 + ((aLps T a).length - us.length)
        omega

end ConLecheX86.F2.Prove.F11.Iota.PA243

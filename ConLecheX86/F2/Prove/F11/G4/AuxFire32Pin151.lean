import ConLecheX86.F2.Prove.F11.G4.AuxFire32151
import ConLecheX86.F2.Roots.ViewE2
import ConLecheX86.F2.Prove.F11.G4.DsGive3214
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.FireBase151
import ConLecheX86.F2.Prove.F11.G4.FireEntry151
import ConLecheX86.F2.Prove.F11.G4.FireLem151
import ConLecheX86.F2.Prove.F11.G4.FireLev151
import ConLecheX86.F2.Prove.F11.G4.FirePin151
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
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
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Env.Halves (join32)

namespace ConLecheX86.F2.Prove.F11.G4.AuxFire32Pin151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.F2.Prove.F11.G4.AuxFire151
open_if_ns ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.AuxFire32151
open ConLecheX86.F2.Prove.F11.G4.DsAt32293 (DsAt32)

section Regions

variable (T : TierI) [XHost]

/-- **The chunks and "the chunks beside a copy of the cell" are the SAME assertion**: `ds_take32` and
`DsGive3214.ds_give32` in both directions. -/
theorem ds_dup32 (y : IArgs T FireArgs32) (b : BitVec 64) (i : Nat) (h : DsAt32 T y b i)
    (hi : i < y.a.M.ds.length) :
    Dgen.ROCells32 y.a.R32 = ((b ↦₃₂ᵣ BitVec.ofNat 32 (y.a.M.ds.getD i 0)) ∗ Dgen.ROCells32 y.a.R32) :=
  SepProp.Entails.antisymm (AuxFire32151.ds_take32 T y b i h hi)
    (ConLecheX86.F2.Prove.F11.G4.DsGive3214.ds_give32 T y b i h hi)

set_option maxHeartbeats 1000000 in
theorem r_pin32 {k : Nat} (hk : XInfixAt code k) (nd dR : Nat) (hnd : 48 + dR ≤ nd)
    (hr : (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T dR).Meets 0 (Kraken.Labels.label! "abs_range")) (y : IArgs T FireArgs32)
    (R : SepProp) (ra : Int64) (t : MachineData) (xs : List Handle) (σc : RState) (xc : KImg T.V)
    (φc : Nat) :
    (cuts32 T nd y R ra t).Region ((auxFireIC32 T fireFR32 nd).Outcome 0 y R ra t) (.pin xs σc xc φc) := by
  xenter hk
  obtain ⟨hb, hpr, h13, hbx⟩ := hpre
  obtain ⟨hdf, hkept, h14, h15, hsp, hal, h12, hbp, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack, hnd', hroom,
    hkacc, hracc, hroacc, harea, hnb, hroacc32⟩ := id hb
  obtain ⟨hxlen, hapl, hrepc, hgeom, hext, hφc, hext_pk, hkaccc, hpins⟩ := id hpr
  have htl := t.regs.rsp.toBitVec.isLt
  have hlo := y.lo.isLt
  have hsp48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hnP32 := nP32_lt32 T hFR
  have hstk : StackAt 40 t.regs.rsp.toBitVec := StackArea.guard harea (by lia)
  have hrsp8 : RdOK s.regs.rsp.toBitVec 48 := by
    rw [hsp]; exact hstk.1.within (by rw [BitVec.sub_self]; decide)
  have hwsp8 : WrOK s.regs.rsp.toBitVec 48 := by
    rw [hsp]; exact hstk.2.within (by rw [BitVec.sub_self]; decide)
  rcases Nat.lt_or_ge xs.length (nP T (drop32 T y)) with hj | hj
  ·
    have hdsl : xs.length < y.a.M.ds.length := hj
    have hd32 := ConLecheX86.F2.Prove.F11.G4.DsAt32293.ds_handle_lt32 T y _ _ hbx hdsl
    have hbxr := ConLecheX86.F2.Prove.F11.G4.DsAt32293.ds_rd32 T y _ _ hbx hroacc32 hdsl
    have hne : BitVec.ofNat 64 (nP T (drop32 T y) - xs.length) ≠ 0#64 := by
      intro hz
      have h0 := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at h0
      lia
    have hw13 : WrOK s.regs.r13.toBitVec 4 := by
      rw [h13]
      exact hracc.2.2.2.sub _ _ (Nat.le_trans (pin_fits (nL T (drop32 T y)) (nP T (drop32 T y)) xs.length hj) hnb)
    have hr13 : RdOK s.regs.r13.toBitVec 4 := RdOK.of_wr hw13
    refine wpS_ent' (P' := (s.regs.rbx.toBitVec ↦₃₂ᵣ BitVec.ofNat 32 (y.a.M.ds.getD xs.length 0)) ∗
      (FrameS ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 (nP T (drop32 T y) - xs.length)) ∗
        ((Cells32 T y xc φc ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗
          Rec T (drop32 T y) (csPin T (drop32 T y) xs) ∗ R))) ?_ ?_
    · simp only [Cells32, drop32_rt]
      refine SepProp.entails_trans (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
        (SepProp.sepConj_mono_left (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (ds_take32 T y _ _ hbx hdsl)))))))) ?_
      xent
    simp only [FrameS, Rec, drop32_rt]
    xrun hk
    all_goals try exact absurd (by assumption) hne
    have hdl : LiveE σc.store (y.a.M.ds.getD xs.length 0) := by
      obtain ⟨tm, -, -, -, -, hlive⟩ := id hFR
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdsl, Option.getD_some]
      exact (hlive _ (List.getElem_mem hdsl)).ext hext
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := 48) (by lia)
      have e : t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hspN]
        lia
      rwa [e] at h1
    xcallK hr with (⟨y.S, y.B, y.fe, xc, σc, φc, false, y.lo, y.lim,
      ⟨y.a.M.ds.getD xs.length 0, 0, y.a.rP, 0⟩⟩ : KArgs T.V Leaf.HNNN) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, Cells32, drop32_rt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, rfl, ?_, rfl, hdl⟩
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (y.a.M.ds.getD xs.length 0))).toNat = _
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd32,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hd32 (Nat.pow_le_pow_right (by decide) (by decide)))]
      · show s.regs.rbp.toBitVec.toNat = y.a.rP
        rw [hbp]; exact hrsi
    case hrep => exact hrepc
    case hn => exact Nat.le_trans hφc hφt
    case htop => exact Nat.le_trans hφc hφt
    case hlo => exact hslack
    case hneed =>
      show y.lo.toNat + dR + 8 ≤ s.regs.rsp.toBitVec.toNat
      lia
    case hacc => exact hkaccc
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hv, hvl⟩ := hres1
      have hv' : s1.regs.rax.toBitVec.toNat = v := hv
      have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hvl
      have hnb64 : nbOf T (drop32 T y) ≤ 2 ^ 64 := Nat.le_trans hnb (by have := y.rl.isLt; lia)
      simp only [ConLecheX86.F2.Prove.F7.KAt, csPin_length, drop32_rt]
      rw [show nbOf T (drop32 T y) - 4 * (qOf T (drop32 T y) + 1 + xs.length) =
            4 + (nbOf T (drop32 T y) - 4 * (qOf T (drop32 T y) + 1 + xs.length) - 4) from
          pin_split (nL T (drop32 T y)) (nP T (drop32 T y)) xs.length hj,
        memRegion_split (y.rt + BitVec.ofNat 64 (4 * (qOf T (drop32 T y) + 1 + xs.length))) 4 _
          (nb_q_le _ (qOf T (drop32 T y) + 1 + xs.length) hnb64), ← h13]
      xrun hk
      xcut (.pin (xs ++ [v]) σ1 x1 φ1)
      · refine ⟨⟨by first | rfl | assumption, by first | rfl | assumption, by first | rfl | assumption,
          by first | rfl | assumption, by first | rfl | assumption, hal, by first | rfl | assumption,
          by first | rfl | assumption, hS, hB, hdi, hrsi, hFR, hrep, hφt, hslack,
          hnd', hroom, hkacc, hracc, hroacc, harea, hnb, hroacc32⟩,
          ⟨?len, ?apl, hrep1, igeom_trans T hgeom (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hext.trans hext1,
            Nat.le_trans hφ1 hφc, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hkaccc.of_geom hgeo1, ?pins⟩, ?r13, ?dsa⟩
        case pins =>
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hpins x hx
          · rw [List.mem_singleton.mp hx]; exact hv32
        case len =>
          show (xs ++ [v]).length ≤ nP T (drop32 T y)
          rw [List.length_append, List.length_cons, List.length_nil]
          lia
        case apl =>
          show @abstractPrefixListF2 RState T.I y.a.rP (y.a.M.ds.take (xs ++ [v]).length) y.σ =
            .ok (xs ++ [v], σ1)
          rw [List.length_append, List.length_cons, List.length_nil,
            show xs.length + (0 + 1) = xs.length + 1 from rfl,
            List.take_add_one, List.getElem?_eq_getElem hdsl]
          refine @ConLecheX86.F2.Prove.F11.G4.FireLem151.apl_snoc RState T.I y.a.rP _ _ y.σ σc σ1 xs v hapl ?_
          show @abstractRangeFastF2 RState T.I coreWalkFuel (y.a.M.ds[xs.length]) 0 y.a.rP 0 σc = .ok (v, σ1)
          rw [show y.a.M.ds[xs.length] = y.a.M.ds.getD xs.length 0 by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdsl, Option.getD_some]]
          exact hm1
        case r13 =>
          show s.regs.r13.toBitVec + 4#64 = y.rt + BitVec.ofNat 64 (4 * (qOf T (drop32 T y) + 1 + (xs ++ [v]).length))
          rw [h13, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm, List.length_append,
            List.length_cons, List.length_nil]
          congr 2
        case dsa =>
          show DsAt32 T y (s.regs.rbx.toBitVec + 4#64) (xs ++ [v]).length
          obtain ⟨tm, hc1, hc2, hc3, hcb⟩ := hbx
          refine ⟨tm, hc1, hc2, hc3, ?_⟩
          rw [hcb, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm, List.length_append,
            List.length_cons, List.length_nil]
          congr 2
      · simp only [FrameS, Rec, Cells32, csPin_length, drop32_rt]
        rw [show csPin T (drop32 T y) (xs ++ [v]) = csPin T (drop32 T y) xs ++ [BitVec.ofNat 32 v] by
          simp only [csPin, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.cons_append, List.nil_append]]
        rw [WordList.words32_append, csPin_length,
          show qOf T (drop32 T y) + 1 + (xs ++ [v]).length = qOf T (drop32 T y) + 1 + xs.length + 1 by
            rw [List.length_append, List.length_cons, List.length_nil]; lia,
          show 4 * (qOf T (drop32 T y) + 1 + xs.length + 1) = 4 * (qOf T (drop32 T y) + 1 + xs.length) + 4 from mul4_succ _,
          show nbOf T (drop32 T y) - (4 * (qOf T (drop32 T y) + 1 + xs.length) + 4) =
              nbOf T (drop32 T y) - 4 * (qOf T (drop32 T y) + 1 + xs.length) - 4 from (Nat.sub_sub _ _ _).symm,
          show y.rt + BitVec.ofNat 64 (4 * (qOf T (drop32 T y) + 1 + xs.length) + 4) =
              s.regs.r13.toBitVec + 4#64 from by
            rw [h13, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addr_norm],
          show (xs ++ [v]).length = xs.length + 1 by
            rw [List.length_append, List.length_cons, List.length_nil],
          cnt_dec (nP T (drop32 T y)) xs.length hj (by lia), ds_dup32 T y _ _ hbx hdsl]
        simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
        rw [show BitVec.ofNat 32 v = BitVec.setWidth 32 s1.regs.rax.toBitVec by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hv', Nat.mod_eq_of_lt hv32], ← h13]
        xsep hm
      · show nP T (drop32 T y) - (xs ++ [v]).length < nP T (drop32 T y) - xs.length
        rw [List.length_append, List.length_cons, List.length_nil]
        lia
  ·
    have hxs : xs.length = nP T (drop32 T y) := Nat.le_antisymm hxlen hj
    have hzero : BitVec.ofNat 64 (nP T (drop32 T y) - xs.length) = 0#64 := by rw [hxs, Nat.sub_self]
    have hqdef : qOf T (drop32 T y) = 2 + 2 * ((nL T (drop32 T y) + 1) / 2) := rfl
    have hnbdef : nbOf T (drop32 T y) = 8 + 4 * (2 * ((nL T (drop32 T y) + 1) / 2) + 2 * ((nP T (drop32 T y) + 2) / 2)) := rfl
    have hrl := y.rl.isLt
    have hrtlt := y.rt.isLt
    have hrt8 : y.rt.toNat % 8 = 0 := hroom.al_top
    have hnb64 : nbOf T (drop32 T y) ≤ 2 ^ 64 := by lia
    have hrtnb : (y.rt + BitVec.ofNat 64 (nbOf T (drop32 T y))).toNat = y.rt.toNat + nbOf T (drop32 T y) := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hr13n : s.regs.r13.toBitVec.toNat = y.rt.toNat + 4 * (qOf T (drop32 T y) + 1 + xs.length) := by
      rw [h13]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    obtain ⟨us, hvs, hus32⟩ := ConLecheX86.F2.Prove.F11.levels_of_fireFR32 hrep hFR
    have hlvs : lvs T (drop32 T y) = us := by
      simp only [lvs, drop32_sigma, drop32_M, hvs, Option.getD_some]
    have hvs' : y.σ.store.viewLs? y.a.M.lvls = some (lvs T (drop32 T y)) := by rw [hlvs]; exact hvs
    have hdsall : (drop32 T y).a.M.ds.take xs.length = (drop32 T y).a.M.ds := by
      rw [hxs]; exact List.take_length
    rw [hdsall] at hapl
    have hmodel : @auxRuleFireF2 RState T.I y.a.M y.a.rP y.σ = .ok (.nested (lvs T (drop32 T y)) xs, σc) :=
      @ConLecheX86.F2.Prove.F11.G4.FireLem151.auxRuleFire_ok RState T.I y.a.M y.a.rP y.σ σc (lvs T (drop32 T y)) xs
        (ConLecheX86.F2.Prove.F11.G4.FireLem151.viewLs_ok_tier T hvs') hapl
    obtain ⟨-, hu32', -, -, -⟩ := ConLecheX86.F2.Roots.ViewE.lsnode2 hrep.1.wf2 hrep.1.arena hvs'
    have hlv32 : ∀ j (hj : j < nL T (drop32 T y)), (lvs T (drop32 T y))[j]'hj < 2 ^ 32 := by
      intro j hj; rw [← hu32' j hj]; exact BitVec.isLt _
    have hL32 : nL T (drop32 T y) < 2 ^ 32 := by
      show (lvs T (drop32 T y)).length < 2 ^ 32
      rw [hlvs]; exact hus32
    have hfire : FireAt (RecRuleFireH.nested (lvs T (drop32 T y)) xs) (join32 (csEnd T (drop32 T y) xs)) :=
      ConLecheX86.F2.Prove.F11.G4.FireLem151.fire_at T (drop32 T y) xs hxs hL32 hlv32
        (fun j hj => hpins _ (List.getElem_mem hj)) hnP32
    have hfb : fireBytes (RecRuleFireH.nested (lvs T (drop32 T y)) xs) = nbOf T (drop32 T y) := ConLecheX86.F2.Prove.F11.G4.FireLem151.fire_bytes_eq T (drop32 T y) xs hxs
    have hroom' : IbRoomOK y.rb (y.rt + BitVec.ofNat 64 (nbOf T (drop32 T y))) y.rl :=
      ⟨by rw [hrtnb]; have := hroom.le1; lia, by rw [hrtnb]; lia,
        by rw [hrtnb]; lia, hroom.al_lim⟩
    have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e1 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := hsp.symm
    have e2 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hfr40 : y.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
    have houtc : RoomWith y.rt (y.rt + BitVec.ofNat 64 (nbOf T (drop32 T y))) y.rt
          (fireBytes (RecRuleFireH.nested (lvs T (drop32 T y)) xs))
          (∃∗ fw : List (BitVec 64), ⌜FireAt (RecRuleFireH.nested (lvs T (drop32 T y)) xs) fw⌝ ∗ (y.rt ↦₆₄* fw))
        = (∃∗ fw : List (BitVec 64), ⌜FireAt (RecRuleFireH.nested (lvs T (drop32 T y)) xs) fw⌝ ∗ (y.rt ↦₆₄* fw)) := by
      rw [RoomWith, hfb, Nat.sub_self, memRegion_zero, emp_sepConj, hrtnb, Nat.sub_self, memRegion_zero,
        sepConj_emp, pure_sepConj_of_true ⟨Nat.le_refl _, Nat.le_refl _⟩]
    rcases (show nP T (drop32 T y) % 2 = 0 ∨ nP T (drop32 T y) % 2 = 1 from by lia) with hpar | hpar
    ·
      have hand : s.regs.r13.toBitVec &&& 4#64 = 4#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [and4_toNat, BitVec.toNat_ofNat]
        lia
      have hw4 : WrOK s.regs.r13.toBitVec 4 := by
        rw [h13]; exact hracc.2.2.2.sub _ _ (by lia)
      have hce : csEnd T (drop32 T y) xs = csPin T (drop32 T y) xs ++ [0#32] := by
        rw [csEnd, if_pos (show xs.length % 2 = 0 from by lia)]
      simp only [FrameS, Rec, Cells32, hzero, csPin_length, drop32_rt]
      rw [show nbOf T (drop32 T y) - 4 * (qOf T (drop32 T y) + 1 + xs.length) = 4 from by lia, ← h13]
      xrun hk
      · exfalso
        have hcon : s.regs.r13.toBitVec &&& 4#64 = 0#64 := by assumption
        rw [hand] at hcon
        exact absurd hcon (by decide)
      · xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (RecRuleFireH.nested (lvs T (drop32 T y)) xs) σc xc φc
          (y.rt + BitVec.ofNat 64 (nbOf T (drop32 T y))) ?_ (by first | rfl | assumption)
          ⟨rfl, rfl, rfl, rfl, h14, h15⟩ (by first | rfl | assumption)
          ⟨hmodel, trivial, hrepc, hgeom, hkaccc, hext, hφc, hext_pk, by rw [hrtnb]; lia, hroom'⟩ ?_
        · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · dsimp only
          rw [h12, houtc]
          simp only [sepConj_sepExists, sepExists_sepConj]
          refine SepProp.Satisfies.mono (SepProp.sepExists_intro (join32 (csEnd T (drop32 T y) xs))) ?_
          rw [pure_sepConj_of_true hfire, ← ConLecheX86.F2.Prove.F11.G4.FireLem151.rec_words, hce, WordList.words32_append,
            csPin_length, ← h13, frame5 hfr40, e1, e2, e3, e4, e5, e0]
          simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]
          xsep hm
    ·
      have hand : s.regs.r13.toBitVec &&& 4#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [and4_toNat, BitVec.toNat_ofNat]
        lia
      have hce : csEnd T (drop32 T y) xs = csPin T (drop32 T y) xs := by
        rw [csEnd, if_neg (show ¬ xs.length % 2 = 0 from by lia), List.append_nil]
      simp only [FrameS, Rec, Cells32, hzero, csPin_length, drop32_rt]
      rw [show nbOf T (drop32 T y) - 4 * (qOf T (drop32 T y) + 1 + xs.length) = 0 from by lia, memRegion_zero, sepConj_emp]
      xrun hk
      xend
      refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (RecRuleFireH.nested (lvs T (drop32 T y)) xs) σc xc φc
        (y.rt + BitVec.ofNat 64 (nbOf T (drop32 T y))) ?_ (by first | rfl | assumption)
        ⟨rfl, rfl, rfl, rfl, h14, h15⟩ (by first | rfl | assumption)
        ⟨hmodel, trivial, hrepc, hgeom, hkaccc, hext, hφc, hext_pk, by rw [hrtnb]; lia, hroom'⟩ ?_
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · dsimp only
        rw [h12, houtc]
        simp only [sepConj_sepExists, sepExists_sepConj]
        refine SepProp.Satisfies.mono (SepProp.sepExists_intro (join32 (csEnd T (drop32 T y) xs))) ?_
        rw [pure_sepConj_of_true hfire, ← ConLecheX86.F2.Prove.F11.G4.FireLem151.rec_words, hce, frame5 hfr40,
          e1, e2, e3, e4, e5, e0]
        xsep hm

end Regions

end ConLecheX86.F2.Prove.F11.G4.AuxFire32Pin151

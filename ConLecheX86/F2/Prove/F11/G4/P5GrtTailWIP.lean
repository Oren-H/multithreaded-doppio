import ConLecheX86.F2.Prove.F11.G4.P5Grt
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P5Bridge
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Code.P5GenRecTy
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P5.Grt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P5

open ConLecheX86.F2.Prove.F11.G4.P5.CodeGrt
open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

omit [XHost] in
/-- The type of a live `fvar` is live (`echildF`); any other live node is its own `fvarTyP`. -/
theorem fvarTyP_live {st : Store} (hwf : st.WF2) {h : Handle} (hl : LiveE st h) :
    LiveE st (Dread.fvarTyP st h) := by
  unfold Dread.fvarTyP
  cases hv : st.viewE? h with
  | none => exact hl
  | some v => cases v <;> first | exact (echildF hwf.toWF hv).1 | exact hl

set_option maxHeartbeats 1000000 in
theorem r_tail {k : Nat} (hk : XInfixAt code k) (nd nc : Nat) (hnc : nc + 64 ≤ nd)
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nc).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (han : (mkAppNK T nc).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hap : (mkAppK T.V nc).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hct : (closeTeleIC T nc).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (a : IArgs T GrtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : CG T) :
    (cuts T nd a R ra t).Region ((grtC T nd).Outcome 0 a R ra t) (.tail g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h12, h13, hrax, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hmod,
    hM, htm, hnidx, hJ, hgok, hrg, hrp, hrm, hrl, hwb, hbs, hrt, hlm, hlt, hli, hgl, hrep, hgeo, hka, hext, hφ, hext_pk,
    hroom⟩, hr8, hrcx⟩ := hpre
  have hwl : (u32h (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store))).length =
      a.a.g.pre.length + g.ifs.length := by
    simp only [List.length_map, List.length_append]
  have hnb : 4 * (a.a.g.pre.length + g.ifs.length + 1) ≤ nbuf T a g := by unfold nbuf round8; lia
  have hb := g.bs.isLt
  have hea : s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64 =
      g.bs + BitVec.ofNat 64 (4 * (a.a.g.pre.length + g.ifs.length)) := by
    rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]; lia
  have hwj : WrOK (s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
    rw [hea]; exact hwb.sub _ _ (by lia)
  have hsplit : memRegion (g.bs + BitVec.ofNat 64 (4 * (a.a.g.pre.length + g.ifs.length)))
        (nbuf T a g - 4 * (a.a.g.pre.length + g.ifs.length)) =
      memRegion (s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 ∗
        memRegion (g.bs + BitVec.ofNat 64 (4 * (a.a.g.pre.length + g.ifs.length + 1)))
          (nbuf T a g - 4 * (a.a.g.pre.length + g.ifs.length + 1)) := by
    rw [show nbuf T a g - 4 * (a.a.g.pre.length + g.ifs.length) =
      4 + (nbuf T a g - 4 * (a.a.g.pre.length + g.ifs.length + 1)) by lia,
      memRegion_split _ _ _ (by have := hroom.le2; have := a.rl.isLt; lia), hea]
    congr 2
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 64) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec from hts] at hsr hsw
  have htl : g.tm.length = 8 := htm.len
  have hrm' : RdOK s.regs.rbp.toBitVec (8 * g.tm.length) := by rw [hrbp, htl]; exact hrm
  have hni : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tm.getD 1 0#64 >>> 32))).toNat = g.ifs.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hnidx]
    exact htm.nidx
  simp only [cpMem]
  rw [hwl, hsplit, ← hrbp]
  xrun hk
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  xcallI hmv with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.G, a.a.g, a.a.q, a.a.c⟩⟩ : IArgs T P1.GA) (frame := F1)
  case hmem =>
    delta IAt P1.motVarSig
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hrbx, h12⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (nc + 16) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc =>
    show IbRoomAcc a.S g.rt a.rl
    exact hra.mono (Nat.le_trans hbs (by lia)) hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact end_any5 hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    obtain ⟨hv1, hlv1⟩ := hres1
    delta IAt P1.motVarSig
    dsimp only
    xrun hk
    have hwf1 := hrep1.1.wf
    have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv1
    have hlt32 : ∀ x ∈ g.ifs, x < 2 ^ 32 := fun x hx => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 (hli x hx)
    refine Lend.wpS_callK_lend T.V (fun _ => X86WP.tgt_label) han
      (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨v, g.L, 0, g.ifs⟩⟩ : KArgs T.V AnA)
      (Own := X86WP.Heap.pointsToWords32 g.L (P1.u32l g.ifs)) (Lent := HsRO g.L g.ifs) (N := emp) (F := ?F2)
      (lends_hsRO g.L g.ifs hlt32 hrl) ?hlx (T.cells_noRO a.S a.B) SepProp.NoRO.emp ?hmem ?h14 ?h15 ?hregs ?hrep ?hn
      ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hlx => show HsRO (g.L + BitVec.ofNat 64 (4 * 0)) g.ifs = HsRO g.L g.ifs; simp
    case hmem => xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, h13, rfl, ?_, hlv1, fun c hc => LiveE.ext hext1 (hli c hc)⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v
        have hv1' : s1.regs.rax.toBitVec.toNat = v := hv1
        have hr32 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 := hv1' ▸ hv32
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hr32,
          Nat.mod_eq_of_lt (Nat.lt_trans hr32 (by decide)), hv1']
      · show g.ifs.length = (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tm.getD 1 0#64 >>> 32))).toNat -
          (0#64 : BitVec 64).toNat
        rw [hni]; simp
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka1
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · exact end_any5 hm' (by xent)
    case hret =>
      intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      obtain ⟨hv2, hlv2⟩ := hres2
      dsimp only
      xrun hk
      have hv2' : s2.regs.rax.toBitVec.toNat = v2 := hv2
      have hv232 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hlv2
      have htf32 : g.tf < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlt
      xcallK hap with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨v2, g.tf⟩⟩ : KArgs T.V HH) (frame := F3)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨?_, ?_, hlv2, LiveE.ext hext2 (LiveE.ext hext1 hlt)⟩
        · have hr32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := hv2' ▸ hv232
          show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = v2
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hr32,
            Nat.mod_eq_of_lt (Nat.lt_trans hr32 (by decide)), hv2']
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 g.tf)).toNat = g.tf
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htf32,
            Nat.mod_eq_of_lt (Nat.lt_trans htf32 (by decide))]
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
      case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka1 hgeo2
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_any5 hm' (by xent)
      case hret =>
        intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        obtain ⟨hv3, hlv3⟩ := hres3
        have hgl8 : 6 < a.a.q.gw.length := by rw [hgok.len]; decide
        have hrg' : RdOK s.regs.rbx.toBitVec (8 * a.a.q.gw.length) := by rw [hrbx, hgok.len]; exact hrg
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        rw [← hrbx]
        xrun hk
        obtain ⟨-, -, ⟨-, -, -, -, hbnd⟩, -⟩ := id hargs
        have hbl : a.a.g.pre.length + g.ifs.length + 1 < 2 ^ 32 := by rw [hnidx]; exact hbnd g.M hM
        have hx3 : g.σ.store.Ext σ3.store := Store.Ext.trans (Store.Ext.trans hext1 hext2) hext3
        have hx3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.trans hext1 hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk)
        have hlive3 : ∀ b ∈ a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj], LiveE σ3.store b := by
          intro b hb
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hb
          rcases hb with (hb | ⟨h, hh, rfl⟩) | rfl
          · exact LiveE.ext hx3 (hgl.pre b hb)
          · exact LiveE.ext hx3 (fvarTyP_live hrep.1.wf2 (hli h hh))
          · exact LiveE.ext hx3 hlm
        have hlt' : ∀ b ∈ a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj], b < 2 ^ 32 :=
          fun b hb => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 (hlive3 b hb)
        have hbsl : (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj]).length =
            a.a.g.pre.length + g.ifs.length + 1 := by
          rw [List.length_append, List.length_append, List.length_map, List.length_singleton]
        have hrd' : RdOK g.bs (4 * (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj]).length) :=
          fun i hi => (RdOK.of_wr hwb) i (by rw [hbsl] at hi; lia)
        have hv3' : s3.regs.rax.toBitVec.toNat = v3 := hv3
        have hv332 : v3 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlv3
        refine Lend.wpS_callI_lend T (fun _ => X86WP.tgt_label) hct
          (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, rt1, a.rl,
            ⟨g.bs, a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj], 0, v3⟩⟩ : IArgs T CtA)
          (Own := X86WP.Heap.pointsToWords32 g.bs
            (P1.u32l (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj])))
          (Lent := HsRO g.bs (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj])) (N := emp) (F := ?F4)
          (lends_hsRO g.bs _ hlt' hrd') rfl (T.cells_noRO a.S a.B) SepProp.NoRO.emp
          (fun _ _ _ => SepProp.NoRO.memRegion _ _) ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
          ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
        case hmem =>
          have hsplit2 : X86WP.Heap.pointsToWords32 g.bs
              (P1.u32l (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj])) =
              X86WP.Heap.pointsToWords32 g.bs (u32h (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store))) ∗
                ((s.regs.r8.toBitVec + s.regs.rcx.toBitVec * 4#64) ↦₃₂ BitVec.ofNat 32 g.maj ∗ emp) := by
            rw [show P1.u32l (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj]) =
              u32h (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store)) ++ [BitVec.ofNat 32 g.maj] by
                simp [P1.u32l, u32h], Lend.words32_append, hwl, hea, X86WP.Heap.pointsToWords32_cons,
              X86WP.Heap.pointsToWords32_nil]
          rw [hsplit2]
          xent
        case h14 => rw [h14]; exact hS
        case h15 => rw [h15]; exact hB
        case hregs =>
          refine ⟨rfl, ?_, rfl, ?_, by rw [hbsl]; exact hbl, hlv3, hlive3⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.tm.getD 1 0#64 >>> 32)) +
                BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)) + 1#64).toNat = _
            have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat =
                a.a.g.pre.length := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
              exact hgok.npre
            rw [hbsl, BitVec.toNat_add, BitVec.toNat_add, hni, hnp]
            simp only [BitVec.toNat_ofNat]
            lia
          · have hr32 : s3.regs.rax.toBitVec.toNat < 2 ^ 32 := hv3' ▸ hv332
            show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = v3
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hr32,
              Nat.mod_eq_of_lt (Nat.lt_trans hr32 (by decide)), hv3']
        case hrep => exact hrep3
        case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt)))
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hroom => exact hroom1
        case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) (ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka1 hgeo2) hgeo3
        case hracc =>
          show IbRoomAcc a.S rt1 a.rl
          have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
          exact hra.mono (Nat.le_trans hbs (by lia)) hroom1.le2
        case hxacc => trivial
        case harea => exact harea'
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => rfl
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact end_any5 hm' (by xent)
        case hret =>
          intro s4 v4 σ4 x4 φ4 rt4 hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
          obtain ⟨hv4, hlv4⟩ := hres4
          xrun hk
          xend
          obtain ⟨σa, σb, h0, h1, h2⟩ := hmod
          have hv4' : s4.regs.rax.toBitVec.toNat = v4 := hv4
          have hv432 : v4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlv4
          have hr32 : s4.regs.rax.toBitVec.toNat < 2 ^ 32 := hv4' ▸ hv432
          have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
          have hrt4' : rt1.toNat ≤ rt4.toNat := hrt4
          refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some v4) σ4 x4 φ4 rt4 ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
            ⟨?_, ⟨?_, hlv4⟩, hrep4, ?_, hka4, ?_, ?_, ?_, ?_, hroom4⟩ ?_
          · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
            rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · have hbr := @binders_run RState T.I g.σ g.ifs (fun h hh => by rw [T.store_eq]; exact hli h hh)
            rw [T.store_eq] at hbr
            exact @grt_run_some RState T.I a.a.g a.a.c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 hbr hM1 hM2
              (by rw [← P5.mkAppH_internE T]; exact hM3) hM4
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = v4
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hr32,
              Nat.mod_eq_of_lt (Nat.lt_trans hr32 (by decide)), hv4']
          · exact ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2)
              (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3) hgeo4)))
          · exact Store.Ext.trans hext (Store.Ext.trans hx3 hext4)
          · exact Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)))
          · exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (Store.Ext.trans hx3 hext4) hext_pk
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hx3 hext4 hx3_pk hext4_pk)
          · show a.rt.toNat ≤ rt4.toNat
            lia
          · show m ⊨ _
            simp only [grtSig]
            rw [hrbx] at hm
            have hs56' : s.regs.rsp.toBitVec + 56#64 = t.regs.rsp.toBitVec := htsp.symm
            have hlen : (P1.u32l (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj])).length =
                a.a.g.pre.length + g.ifs.length + 1 := by rw [P1.u32l, List.length_map, hbsl]
            have hroom' := Lend.room4_mr (art := a.rt) (bs := g.bs) (grt := g.rt) (rt1 := rt1) (rt4 := rt4)
              (nb := nbuf T a g) (P1.u32l (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj])) hJ
              (by rw [hlen]; exact hnb) hrt hbs hrt1' hrt4'
            rw [hlen] at hroom'
            have hfr := Lend.frame56_mr s.regs.rsp.toBitVec (by lia) t.regs.rbx.toBitVec t.regs.rbp.toBitVec
              t.regs.r12.toBitVec t.regs.r13.toBitVec g.bs (BitVec.ofNat 32 g.tf) (BitVec.ofNat 32 g.maj)
            have hlo : memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
                memRegion s.regs.rsp.toBitVec (t.regs.rsp.toBitVec.toNat - s.regs.rsp.toBitVec.toNat) =
                memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) :=
              Lend.mr_join (by have := harea.1; lia) (by lia)
            rw [show t.regs.rsp.toBitVec.toNat - s.regs.rsp.toBitVec.toNat = 56 by lia] at hlo
            have hm2 : m ⊨ ((s.regs.rbp.toBitVec ↦₆₄ᵣ* g.tm) ∗ (a.a.G ↦₆₄ᵣ* a.a.q.gw) ∗
                (gPre a.a.q.gw ↦₃₂ᵣ* P1.u32l a.a.g.pre)) ∗
                ((X86WP.Heap.pointsToWords32 g.L (P1.u32l g.ifs) ∗ g.J ∗
                  X86WP.Heap.pointsToWords32 g.bs (P1.u32l (a.a.g.pre ++ g.ifs.map (Dread.fvarTyP g.σ.store) ++ [g.maj])) ∗
                  memRegion (g.bs + BitVec.ofNat 64 (4 * (a.a.g.pre.length + g.ifs.length + 1)))
                    (nbuf T a g - 4 * (a.a.g.pre.length + g.ifs.length + 1)) ∗
                  memRegion g.rt (rt1.toNat - g.rt.toNat) ∗ memRegion rt1 (rt4.toNat - rt1.toNat)) ∗
                ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec ∗
                  (s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec ∗
                  (s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec ∗
                  (s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec ∗
                  (s.regs.rsp.toBitVec + 16#64) ↦₆₄ g.bs ∗
                  (s.regs.rsp.toBitVec + 8#64) ↦₃₂ BitVec.ofNat 32 g.tf ∗ memRegion (s.regs.rsp.toBitVec + 12#64) 4 ∗
                  s.regs.rsp.toBitVec ↦₃₂ BitVec.ofNat 32 g.maj ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 4) ∗
                ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
                (KCells T.V a.S a.B x4 ∗ KnotWords a.S a.lim φ4 false ∗ IbRoom a.S a.rb rt4 a.rl ∗
                  GRO a.a.G a.a.g a.a.q ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R) :=
              SepProp.Satisfies.mono (by xent) hm
            have hm3 := SepProp.Satisfies.mono (sepConj_mono hroom' (sepConj_mono hfr (sepConj_mono_left
              (pointsTo64_memRegion _ _)))) (SepProp.Satisfies.drop_left hm2)
            rw [hs56'] at hm3
            rw [← hlo]
            exact SepProp.Satisfies.mono (by xent) hm3

end ConLecheX86.F2.Prove.F11.G4.P5.Grt

import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Rules.AddrArith
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.WithSort
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

open_if_ns ConLecheX86.F2.Prove.F11

namespace WithSort
open_if_ns ConLecheX86.Prove.F11.Blk.WithSort

/-! ## The text -/

theorem code_eq_text : ConLecheX86.Prove.F11.Blk.WithSort.code = ConLecheX86.Text.F2.fn.ib_with_sort := by rfl

/-! ## The model -/

/-- `p.withSortF2 s` from the two calls' answers, `isProp` written as
`c == some true`. -/
theorem ws_withSort {σ : Type} [IndCtx σ] (p : BlockShape) (s z : Handle) (c : Option Bool) (σ0 σ2 σ3 : σ)
    (h2 : (zeroLevelF2 : AM σ Handle) σ0 = .ok (z, σ2)) (h3 : (lvlEq? s z : AM σ (Option Bool)) σ2 = .ok (c, σ3)) :
    p.withSortF2 s σ0 = .ok ({ p with resSort := s, isProp := c == some true }, σ3) := by
  unfold BlockShape.withSortF2
  simp only [bind, StateT.bind, h2, h3, Pure.pure, StateT.pure, Except.bind]
  rcases c with _ | _ | _ <;> rfl

variable [XHost] (T : TierI)

/-- The contract proved here. -/
abbrev wsC (nd : Nat) : Contract (IArgs T Drv.WsA) := Drv.withSortIC T nd

/-! ## The cut table: the entry only (the copy loop runs 9 times, followed by the stepper) -/

inductive Cut | entry

def cuts (nd : Nat) (a : IArgs T Drv.WsA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_with_sort"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (wsC T nd).args a s ∧ (wsC T nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((wsC T nd).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd na nz nq : Nat) (hna : 32 + na ≤ nd) (hnz : 32 + nz ≤ nd)
    (hnq : 32 + nq ≤ nd)
    (hA : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hZ : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nz).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hQ : (lvlEquivK T nq).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (a : IArgs T Drv.WsA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((wsC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, hshape, hlive⟩, hsi, hsdec, hs32⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hroa, hba⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  simp only [wsC, Drv.withSortIC]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame3 h24]
  xrun hk
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea1 : StackArea a.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hA (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨72⟩⟩ : IArgs T G2.AlA)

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
  case hneed => show a.lo.toNat + na + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea1
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    show Runs a' s' ((cuts T nd a R ra t).Tgt ((wsC T nd).Outcome 0 a R ra t) 0)
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T (st := s') hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · iterate 5 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    cases v1
    have hσ1 : σ1 = a.σ := by
      have h := hM1
      change Except.ok ((), a.σ) = Except.ok ((), σ1) at h
      cases h; rfl
    subst hσ1
    obtain ⟨hdr, hin, hhdr⟩ := hshape
    have hlen : hdr.length = 9 := hhdr.1
    intro mm hmm
    unfold IAt at hmm
    have hmm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (sepConj_mono_left (ro_take hin)))))))))))) hmm
    clear hmm
    dsimp only at hmm1
    simp only [emp_sepConj, sepConj_assoc, sepConj_pure_left_comm] at hmm1
    obtain ⟨hh, hh1, hh2⟩ := hmm1
    rw [pure_sepConj] at hh1
    obtain ⟨⟨hrax, hrt1e⟩, hh1⟩ := hh1
    have hmm2 := (⟨hh, hh1, hh2⟩ : SepProp.Satisfies _ mm)
    clear hh1 hh2
    have h72 : round8 72 = 8 * 9 := by decide
    rw [h72, memRegion_cells _ 9 (by decide)] at hmm2
    simp only [cells_succ, cells_zero, sepExists_sepConj_left, sepExists_sepConj_right, sepConj_emp,
      sepConj_assoc] at hmm2
    obtain ⟨hh, hh1, hh2⟩ := hmm2
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, hh1⟩ := hh1
    have hmm1 := (⟨hh, hh1, hh2⟩ : SepProp.Satisfies _ mm)
    clear hh1 hh2
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, rfl⟩ :
        ∃ w0 w1 w2 w3 w4 w5 w6 w7 w8, hdr = [w0, w1, w2, w3, w4, w5, w6, w7, w8] := by
      match hdr, hlen with
      | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, rfl⟩
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil] at hmm1
    have hrax' : s1.regs.rax.toBitVec = a.rt := hrax
    have hrd : RdOK s.regs.rdi.toBitVec 72 := by
      have := ws_inro_rdok hroa hin; rw [hdi]; simpa using this
    have hwr : WrOK s1.regs.rax.toBitVec 72 := by
      rw [hrax']
      have h2 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
      have hr72 : rt1.toNat = a.rt.toNat + 72 := hrt1e
      have := WrOK.sub hra.2.2.2 0 72 (by omega)
      simpa using this
    rw [← hdi, ← hrax'] at hmm1
    refine (?g : wpS _ _ _ (afterCall _ s1) (SepProp.Satisfies _)) mm hmm1
    case g =>
      xrun hk
      xcallK hZ with (⟨a.S, a.B, a.fe, x1, a.σ, φ1, false, a.lo, a.lim, ⟨⟩⟩ : KArgs T.V Leaf.U0) (frame := F2)
      case hmem =>
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => trivial
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 hφ
      case htop => exact Nat.le_trans hφ1 hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nz + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
      case hacc => exact hka1
      case hxacc => trivial
      case harea => exact harea1
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
        show Runs a' s' ((cuts T nd a R ra t).Tgt ((wsC T nd).Outcome 0 a R ra t) 0)
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T (st := s') hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
        · repeat (replace hm' := any_absorb hm')
          exact hm'
      case hret =>
        intro s2 z σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        obtain ⟨hz, hzl⟩ := hres2
        have hwf2 : σ2.store.WF := hrep2.1.wf
        obtain ⟨vz, hvz⟩ := Option.isSome_iff_exists.mp hzl
        have hz32 : z < 2 ^ 32 := (handle_bounds hwf2 (ConLecheX86.Link.node?_of_viewL hvz)).2
        have hzdec : (σ2.store.decodeL z).isSome := ConLecheX86.Link.decodeL_isSome_of_view hwf2 hvz
        have hsdec2 : (σ2.store.decodeL a.a.s).isSome := ConLecheX86.Link.isSome_decodeL_ext hext2 hsdec
        delta ConLecheX86.F2.Prove.F7.KAt
        dsimp only
        xrun hk
        xcallK hQ with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.s, z⟩⟩ : KArgs T.V LuArgs) (frame := F3)
        case hmem =>
          delta ConLecheX86.F2.Prove.F7.KAt
          dsimp only
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs =>
          refine ⟨?_, ?_, hsdec2, hzdec⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = a.a.s
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
            exact hsi
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = z
            exact zx32 hz hz32
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
        case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nq + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
        case hacc => exact hka1.of_geom hgeo2
        case hxacc => trivial
        case harea => exact harea1
        case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
          show Runs a' s' ((cuts T nd a R ra t).Tgt ((wsC T nd).Outcome 0 a R ra t) 0)
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T (st := s') hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14'
          · rw [F7.callEntry_r15]; exact h15'
          · repeat (replace hm' := any_absorb hm')
            exact hm'
        case hret =>
          intro s3 c σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
          delta ConLecheX86.F2.Prove.F7.KAt
          dsimp only
          xrun hk
          xend
          have hc : (BitVec.setWidth 32 s3.regs.rax.toBitVec).toNat = ob3K c := hres3
          have hr72 : rt1.toNat = a.rt.toNat + 72 := hrt1e
          dsimp only at hM2 hM3
          have hW : @BlockShape.withSortF2 RState T.I a.a.p a.a.s a.σ =
              .ok ({ a.a.p with resSort := a.a.s, isProp := c == some true }, σ3) :=
            @ws_withSort RState T.I a.a.p a.a.s z c a.σ σ2 σ3 hM2 hM3
          show (wsC T nd).Outcome 0 a R ra t _
          refine ConLecheX86.F2.Prove.F11.ibC.out_ret T ({ a.a.p with resSort := a.a.s, isProp := c == some true } : BlockShape) σ3 x3 φ3 rt1
            ?_ ?_ hsaved hkept
            ⟨hW, trivial, hrep3, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)),
             (hka1.of_geom hgeo2).of_geom hgeo3,
             ⟨fun h e he => hext3.nodes h e (hext2.nodes h e he), Nat.le_trans hext2.top hext3.top,
               hext3.cap.trans hext2.cap⟩,
             Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1),
             ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (ConLecheX86.Model.Store.Ext.trans hext2 hext3) hext1_pk
               (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk), hrt1, hroom1⟩ ?_
          · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
            rw [hsp]
          · first | rfl | exact hdf
          · show m ⊨ _
            dsimp only
            rw [← hsp, frame3 h24]
            have h0 : rt1.toNat - (a.rt.toNat + 72) = 0 := by omega
            rw [h0, memRegion_zero]
            rw [hrax'] at hm
            have hm3 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ( (ws_ro_give9 hdi hin))))))))))))))))))) hm
            clear hm
            refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (by
                refine Entails.sepExists_right [w0, w1, w2, w3, w4, w5, w6, w7, w8] (Entails.sepExists_right
                  [w0, w1, putW w2 4 .W32 (BitVec.setWidth 32 s.regs.rsi.toBitVec),
                   putW w3 0 .W32 (if (BitVec.setWidth 32 s3.regs.rax.toBitVec == 1#32) = false then
                     4294967293#32 &&& BitVec.setWidth 32 w3 else 2#32 ||| 4294967293#32 &&& BitVec.setWidth 32 w3),
                   w4, w5, w6, w7, w8] (pure_intro ?_))
                obtain ⟨l12, l2, l3, l4, l5, l6, l7⟩ := ws_hdr_facts w0 w1 w2 w3 w4 w5 w6 w7 w8
                  s.regs.rsi.toBitVec s3.regs.rax.toBitVec a.a.s c hsi hc
                exact ⟨hrax', by omega, hin, hhdr, l12, l2, l3, l4, l5, l6, l7⟩)))))))) ?h
            case h =>
              simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
              xsep hm3

/-! ## The result -/

theorem ws_meets_code {k : Nat} (hk : XInfixAt code k) (nd na nz nq : Nat) (hna : 32 + na ≤ nd)
    (hnz : 32 + nz ≤ nd) (hnq : 32 + nq ≤ nd)
    (hA : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hZ : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nz).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hQ : (lvlEquivK T nq).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (wsC T nd).Meets 0 (Kraken.Labels.label! "ib_with_sort") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd na nz nq hna hnz hnq hA hZ hQ x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_with_sort_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_with_sort k)
    (nd na nz nq : Nat) (hna : 32 + na ≤ nd) (hnz : 32 + nz ≤ nd) (hnq : 32 + nq ≤ nd)
    (hA : (ConLecheX86.F2.Prove.F11.G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hZ : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nz).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (hQ : (lvlEquivK T nq).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (Drv.withSortIC T nd).Meets 0 (Kraken.Labels.label! "ib_with_sort") :=
  ws_meets_code T (code_eq_text ▸ hk) nd na nz nq hna hnz hnq hA hZ hQ

end WithSort

end ConLecheX86.F2.Prove.F11.Blk

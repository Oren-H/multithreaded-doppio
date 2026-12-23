import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamPreModel
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.StreamRecTyCode
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.Prove.F11.StreamRulesCheckCode
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamPre
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model's runs -/

theorem streamPre_ok {I : IndCtx RState} {w : String} {fe : EnvV} {lps : List Handle} {s g : Handle}
    {σ0 σ1 σ2 σ3 : RState}
    (h1 : @streamClosed RState I s g σ0 = .ok (true, σ1))
    (h2 : @allLevelParamsDefined RState I lps s σ1 = .ok (true, σ2))
    (h3 : @constsResolveFFastF2 RState I fe s σ2 = .ok (true, σ3)) :
    @streamPre RState I w fe lps s g σ0 = .ok ((), σ3) := by
  unfold streamPre
  rw [RM.bind_ok h1]
  try dsimp only
  try rw [if_pos rfl]
  rw [RM.bind_ok h2]
  try dsimp only
  try rw [if_pos rfl]
  rw [RM.bind_ok h3]
  rfl

theorem ruleAgree_ok (T : TierI) {mode : ConLeche.CheckMode} {fe : EnvV} {lps : List Handle}
    {s g ts tg : Handle} {σ0 σ1 σ2 σ3 σ4 σ5 : RState}
    (h0 : @streamPre RState T.I "the recursor's rule" fe lps s g σ0 = .ok ((), σ1))
    (h1 : (T.K fe fuelTop false).infer 0 s σ1 = .ok (ts, σ2))
    (h2 : (T.K fe fuelTop false).infer 0 g σ2 = .ok (tg, σ3))
    (h3 : (T.K fe fuelTop false).defeq 0 ts tg σ3 = .ok (true, σ4))
    (h4 : (T.K fe fuelTop false).defeq 0 s g σ4 = .ok (true, σ5)) :
    @ruleAgreeF2 RState T.I mode fe lps s g σ0 = .ok ((), σ5) := by
  rw [@ruleAgree_eq RState T.I]
  have h1' : @inferTypeCore RState T.I mode fe checkFuel 0 s σ1 = .ok (ts, σ2) := by
    unfold inferTypeCore; rw [T.infer_eq]; exact h1
  have h2' : @inferTypeCore RState T.I mode fe checkFuel 0 g σ2 = .ok (tg, σ3) := by
    unfold inferTypeCore; rw [T.infer_eq]; exact h2
  have h3' : @isDefEqCore RState T.I mode fe checkFuel 0 ts tg σ3 = .ok (true, σ4) := by
    unfold isDefEqCore; rw [T.defeq_eq]; exact h3
  have h4' : @isDefEqCore RState T.I mode fe checkFuel 0 s g σ4 = .ok (true, σ5) := by
    unfold isDefEqCore; rw [T.defeq_eq]; exact h4
  rw [RM.bind_ok h0]
  try dsimp only
  try rw [if_pos rfl]
  rw [RM.bind_ok h1']
  try dsimp only
  try rw [if_pos rfl]
  rw [RM.bind_ok h2']
  try dsimp only
  try rw [if_pos rfl]
  rw [RM.bind_ok h3']
  try dsimp only
  try rw [if_pos rfl]
  rw [RM.bind_ok h4']
  rfl

/-! ## Small tools -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`: every part before `R` dropped into `anyHeap`. -/
local syntax "xdrop2 " term : tactic
macro_rules
  | `(tactic| xdrop2 $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-! ## `ib_stream_pre` -/

section Pre

variable [XHost] (T : TierI)

inductive Cut | entry

def cutsP (nd : Nat) (a : IArgs T PreArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_stream_pre"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (streamPreIC T nd).args a s ∧ (streamPreIC T nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- **A run of `unres_class` ends at a give-up**: its model throws, so no return of the call is an outcome of the
contract. -/
theorem unres_ends {nu : Nat} {x : KArgs T.V ConLecheX86.Prove.F9.Resolve.EArg} {R : SepProp} {ra : Int64}
    {t : MachineData} {st}
    (h : (ConLecheX86.F2.Prove.F9.Resolve.unresDC T nu).Outcome 0 x R ra t st) :
    ConLecheX86.Prove.Exit.GiveUpAt t st.pc st.data ∧ st.data.dmem ⊨ anyHeap ∗ R := by
  rcases h with ⟨-, ⟨-, -, -, hm⟩, -, -⟩ | ⟨⟨hg, -⟩, hman⟩
  · exfalso
    unfold Std.ExtHashMap.sep at hm
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, hs⟩⟩ := hm
    obtain ⟨_, hh, _⟩ := hs
    obtain ⟨_, _, _, _, ⟨v, σ', x', φ', hp⟩, _⟩ := hh
    dsimp only at hp
    rw [pure_sepConj] at hp
    exact hp.1.2.1
  · exact ⟨hg, hman⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem p_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.StreamRecTyCode.code k) (nd nc na nr nu : Nat)
    (hX : (closedK T nc).Meets 0 (Kraken.Labels.label! "ib_stream_closed"))
    (hA : (allLPK T na).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nr).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hU : (ConLecheX86.F2.Prove.F9.Resolve.unresDC T nu).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hnd : 32 + nc ≤ nd ∧ 32 + na ≤ nd ∧ 32 + nr ≤ nd ∧ nu ≤ nd)
    (hSorry : ∀ fe x σ, KRep T.V fe x σ → ConLecheX86.Prove.F9.Uc.SorryLive σ.store fe.wk)
    (a : IArgs T PreArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsP T nd a R ra t).Region ((streamPreIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hls, hlg, hlps, hdn⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [frame3 h24]
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by omega
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hS : s.regs.r14.toBitVec = a.S := h14
  xrun hk
  xcallK hX with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim, ⟨a.a.s, a.a.g⟩⟩ : KArgs T.V HH) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hsi, hdx, hls, hlg⟩
  case hrep => exact hrep
  case hn => exact hφ
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nc + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · xdrop2 hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hG1 : KGeom T.V a.x x1 := hgeo1
    have hX1 : a.σ.store.Ext σ1.store := hext1
    have hX1_pk := hext1_pk
    have hΦ1 : φ1 ≤ a.φ := hφ1
    have hM1 : @streamClosed RState T.I a.a.s a.a.g a.σ = .ok (v1, σ1) := hm1
    xrun hk
    case ht =>
      xend
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (by xdrop2 hm)
    rename_i hb1
    have hv := resB_true hres1 hb1
    subst hv
    xcallK hA with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨a.a.R, a.a.L, a.a.lps, a.a.s⟩⟩ :
        KArgs T.V LpsE) (frame := F2)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, hsi, hls.ext hX1, hlps, decNs_isSome_ext hX1 hdn⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφ
    case htop => exact Nat.le_trans hΦ1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + na + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
    case hacc => exact hka.of_geom hG1
    case hxacc => exact hxa
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · xdrop2 hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hG2 : KGeom T.V a.x x2 := hG1.trans hgeo2
      have hX2 : a.σ.store.Ext σ2.store := hX1.trans hext2
      have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
      have hΦ2 : φ2 ≤ a.φ := Nat.le_trans hφ2 hΦ1
      have hM2 : @allLevelParamsDefined RState T.I a.a.lps a.a.s σ1 = .ok (v2, σ2) := hm2
      xrun hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (by xdrop2 hm)
      rename_i hb2
      have hv := resB_true hres2 hb2
      subst hv
      xcallK hC with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.s⟩⟩ : KArgs T.V E1) (frame := F3)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨hsi, hls.ext hX2⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφ
      case htop => exact Nat.le_trans hΦ2 hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nr + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
      case hacc => exact hka.of_geom hG2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
        · xdrop2 hm'
      case hret =>
        intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hG3 : KGeom T.V a.x x3 := hG2.trans hgeo3
        have hX3 : a.σ.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hΦ3 : φ3 ≤ a.φ := Nat.le_trans hφ3 hΦ2
        have hM3 : @constsResolveFFastF2 RState T.I a.fe a.a.s σ2 = .ok (v3, σ3) := hm3
        xrun hk stops ["unres_class"]
        case ht =>
          have hS3 := hSorry _ _ _ hrep3
          refine X86WP.Loop.exit_runs (fun m hm => ?_)
          have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
              (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
          have hm' : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
              memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
              ((ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B x3 ∗ KnotWords a.S a.lim φ3 false ∗ emp ∗
                memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗
                (IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ R)) := by
            rw [frame3 h24]
            simp only [memRegion_zero, emp_sepConj]
            xsep hm1
          refine hU.use (x := (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ⟨a.a.s⟩⟩ :
              KArgs T.V ConLecheX86.Prove.F9.Resolve.EArg))
            (R := IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ R) (ra := ra) ?_ ?_ ?_ ?_ ?_
          · exact ⟨hal, by first | rfl | exact hdf, Std.ExtHashMap.sep_mono (fun _ h => h)
              (fun _ h => X86WP.Heap.sat_split_region (by omega) h) (X86WP.Heap.sat_split_retCell hm')⟩
          · refine ⟨⟨h14, h15, ⟨?_, hls.ext hX3⟩, hrep3, Nat.le_trans hΦ3 hφ, Nat.le_trans hΦ3 hφ, hlim, ?_⟩, hS3⟩
            · exact hsi
            · show a.lo.toNat + nu ≤ s.regs.rsp.toBitVec.toNat
              omega
          · exact ⟨hka.of_geom hG3, trivial, harea⟩
          · exact harea.guard (slack := 0) (by omega)
          · intro st hst
            obtain ⟨hg, hman⟩ := unres_ends T hst
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg h14' h15' hkept ?_))
            xdrop2 hman
        rename_i hb3
        have hv := resB_true hres3 hb3
        subst hv
        xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () σ3 x3 φ3 a.rt ?_ (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, h14', h15'⟩
          hkept ⟨streamPre_ok hM1 hM2 hM3, trivial, hrep3, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG3, hka.of_geom hG3, hX3, hΦ3, hX3_pk,
            Nat.le_refl _, hroom⟩ ?_
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]
        rw [← hsp, frame3 h24]
        have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
        dsimp only
        simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
        xsep hm'

/-- **`ib_stream_pre` meets its contract** on every host that holds the file's code, at every placement `k`, whenever
the code at its four callees meets theirs. -/
theorem stream_pre_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.StreamRecTyCode.code k) (nd nc na nr nu : Nat)
    (hX : (closedK T nc).Meets 0 (Kraken.Labels.label! "ib_stream_closed"))
    (hA : (allLPK T na).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nr).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hU : (ConLecheX86.F2.Prove.F9.Resolve.unresDC T nu).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hnd : 32 + nc ≤ nd ∧ 32 + na ≤ nd ∧ 32 + nr ≤ nd ∧ nu ≤ nd)
    (hSorry : ∀ fe x σ, KRep T.V fe x σ → ConLecheX86.Prove.F9.Uc.SorryLive σ.store fe.wk) :
    (streamPreIC T nd).Meets 0 (Kraken.Labels.label! "ib_stream_pre") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cutsP T nd x R ra t).runs_label
    (fun | .entry => p_entry T hk nd nc na nr nu hX hA hC hU hnd hSorry x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_stream_pre_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.ib_rec_ty_check k)
    (nd nc na nr nu : Nat)
    (hX : (closedK T nc).Meets 0 (Kraken.Labels.label! "ib_stream_closed"))
    (hA : (allLPK T na).Meets 0 (Kraken.Labels.label! "all_lparams_defined"))
    (hC : (constsResolveK T nr).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hU : (ConLecheX86.F2.Prove.F9.Resolve.unresDC T nu).Meets 0 (Kraken.Labels.label! "unres_class"))
    (hnd : 32 + nc ≤ nd ∧ 32 + na ≤ nd ∧ 32 + nr ≤ nd ∧ nu ≤ nd)
    (hSorry : ∀ fe x σ, KRep T.V fe x σ → ConLecheX86.Prove.F9.Uc.SorryLive σ.store fe.wk) :
    (streamPreIC T nd).Meets 0 (Kraken.Labels.label! "ib_stream_pre") :=
  stream_pre_meets_code T (ConLecheX86.F2.Prove.F11.StreamRecTyCode.code_eq_text ▸ hk) nd nc na nr nu hX hA hC hU hnd hSorry

end Pre

/-! ## `ib_rule_agree` -/

section Agree

variable [XHost] (T : TierI)

inductive CutA | entry

def cutsA (nd : Nat) (a : IArgs T PreArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutA where
  lab | .entry => "ib_rule_agree"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ruleAgreeIC T nd).args a s ∧ (ruleAgreeIC T nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem a_entry {k : Nat} (hk : XInfixAt StreamRulesCheckCode.code k) (nd np : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 32 + np ≤ nd)
    (a : IArgs T PreArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsA T nd a R ra t).Region ((ruleAgreeIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hls, hlg, hlps, hdn⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  rw [frame3 h24]
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by omega
  have hφK : a.φ ≤ knotFuel := hφ
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  xcallI hP with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨a.a.R, a.a.mode, "the recursor's rule", a.a.L, a.a.lps, a.a.s, a.a.g⟩⟩ : IArgs T PreArgs) (frame := F1)
  case hmem =>
    simp only [IAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, hsi, hdx, hls, hlg, hlps, hdn⟩
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + np + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact hxa
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · xdrop2 hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hm1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    cases v1
    simp only [IAt]
    have hM1 : @streamPre RState T.I "the recursor's rule" a.fe a.a.lps a.a.s a.a.g a.σ = .ok ((), σ1) := hm1
    have hΦ1 : φ1 ≤ a.φ := hφ1
    xrun hk
    xcallK hI with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨a.a.s, false, 0⟩⟩ : KArgs T.V HFD)
      (frame := F2)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hsi, rfl, rfl, hls.ext hext1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hΦ1 hφK
    case htop => exact Nat.le_trans hΦ1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
    case hacc => exact hka1
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · xdrop2 hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hM2 : (T.K a.fe fuelTop false).infer 0 a.a.s σ1 = .ok (v2, σ2) := hm2
      have hL2 : LiveE σ2.store v2 := hres2.2
      have hr2 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
      have hΦ2 : φ2 ≤ a.φ := Nat.le_trans hφ2 hΦ1
      have hX2 : σ1.store.Ext σ2.store := hext2
      have hX2_pk := hext2_pk
      have hG2 : KGeom T.V x1 x2 := hgeo2
      xrun hk
      xcallK hI with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨a.a.g, false, 0⟩⟩ : KArgs T.V HFD)
        (frame := F3)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨hdx, rfl, rfl, (hlg.ext hext1).ext hX2⟩
      case hrep => exact hrep2
      case hn => exact Nat.le_trans hΦ2 hφK
      case htop => exact Nat.le_trans hΦ2 hφ
      case hlo => exact hlim
      case hneed => show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
      case hacc => exact hka1.of_geom hG2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
        · xdrop2 hm'
      case hret =>
        intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hM3 : (T.K a.fe fuelTop false).infer 0 a.a.g σ2 = .ok (v3, σ3) := hm3
        have hL3 : LiveE σ3.store v3 := hres3.2
        have hr3 : s3.regs.rax.toBitVec.toNat = v3 := hres3.1
        have hΦ3 : φ3 ≤ a.φ := Nat.le_trans hφ3 hΦ2
        have hX3 : σ1.store.Ext σ3.store := hX2.trans hext3
        have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk)
        have hG3 : KGeom T.V x1 x3 := hG2.trans hgeo3
        xrun hk
        xcallK hD with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ⟨v2, v3, 0⟩⟩ : KArgs T.V HHD)
          (frame := F4)
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs => exact ⟨hr2, hr3, rfl, hL2.ext hext3, hL3⟩
        case hrep => exact hrep3
        case hn => exact Nat.le_trans hΦ3 hφK
        case htop => exact Nat.le_trans hΦ3 hφ
        case hlo => exact hlim
        case hneed => show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
        case hacc => exact hka1.of_geom hG3
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal'
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14'
          · rw [F7.callEntry_r15]; exact h15'
          · xdrop2 hm'
        case hret =>
          intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          have hΦ4 : φ4 ≤ a.φ := Nat.le_trans hφ4 hΦ3
          have hX4 : σ1.store.Ext σ4.store := hX3.trans hext4
          have hX4_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk)
          have hG4 : KGeom T.V x1 x4 := hG3.trans hgeo4
          xrun hk
          case ht =>
            xend
            exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (by xdrop2 hm)
          have hb4 : (BitVec.setWidth 32 s4.regs.rax.toBitVec == 0#32) = false := by assumption
          have hv := resB_true hres4 hb4
          subst hv
          have hM4 : (T.K a.fe fuelTop false).defeq 0 v2 v3 σ3 = .ok (true, σ4) := hm4
          xcallK hD with (⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim, ⟨a.a.s, a.a.g, 0⟩⟩ : KArgs T.V HHD)
            (frame := F5)
          case hmem =>
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs => exact ⟨hsi, hdx, rfl, (hls.ext hext1).ext hX4, (hlg.ext hext1).ext hX4⟩
          case hrep => exact hrep4
          case hn => exact Nat.le_trans hΦ4 hφK
          case htop => exact Nat.le_trans hΦ4 hφ
          case hlo => exact hlim
          case hneed => show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
          case hacc => exact hka1.of_geom hG4
          case hxacc => trivial
          case harea => exact harea'
          case hal => exact hal'
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14'
            · rw [F7.callEntry_r15]; exact h15'
            · xdrop2 hm'
          case hret =>
            intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            have hΦ5 : φ5 ≤ a.φ := Nat.le_trans hφ5 hΦ4
            have hX5 : σ1.store.Ext σ5.store := hX4.trans hext5
            have hX5_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX4 hext5 hX4_pk hext5_pk)
            have hG5 : KGeom T.V x1 x5 := hG4.trans hgeo5
            xrun hk
            case ht =>
              xend
              exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (by xdrop2 hm)
            have hb5 : (BitVec.setWidth 32 s5.regs.rax.toBitVec == 0#32) = false := by assumption
            have hv := resB_true hres5 hb5
            subst hv
            have hM5 : (T.K a.fe fuelTop false).defeq 0 a.a.s a.a.g σ4 = .ok (true, σ5) := hm5
            xend
            refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () σ5 x5 φ5 rt1 ?_ (by first | rfl | exact hdf) ⟨hbx, hbp, h12, h13, h14', h15'⟩
              hkept ⟨ruleAgree_ok T hM1 hM2 hM3 hM4 hM5, trivial, hrep5, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG5),
                hka1.of_geom hG5, hext1.trans hX5, hΦ5, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hX5 hext1_pk hX5_pk), hrt1, hroom1⟩ ?_
            · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
              rw [hsp]
            rw [← hsp, frame3 h24]
            have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
                (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
                  (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))) hm
            dsimp only
            xsep hm'

/-- **`ib_rule_agree` meets its contract** on every host that holds the file's code, at every placement `k`,
whenever the code at `ib_stream_pre`, `infer` and `defeq` meets theirs. -/
theorem rule_agree_meets_code {k : Nat} (hk : XInfixAt StreamRulesCheckCode.code k) (nd np : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 32 + np ≤ nd) :
    (ruleAgreeIC T nd).Meets 0 (Kraken.Labels.label! "ib_rule_agree") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cutsA T nd x R ra t).runs_label
    (fun | .entry => a_entry T hk nd np hP hI hD hnd x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem rules_check_code_f2 :
    ConLecheX86.Text.F2.fn.ib_stream_rules_check = ConLecheX86.Text.F11Stream1.fn.ib_stream_rules_check := rfl

theorem ib_rule_agree_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_rules_check k)
    (nd np : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 32 + np ≤ nd) :
    (ruleAgreeIC T nd).Meets 0 (Kraken.Labels.label! "ib_rule_agree") :=
  rule_agree_meets_code T (StreamRulesCheckCode.code_eq_text ▸ rules_check_code_f2 ▸ hk) nd np hP hI hD hnd

end Agree

end ConLecheX86.F2.Prove.F11.StreamPre

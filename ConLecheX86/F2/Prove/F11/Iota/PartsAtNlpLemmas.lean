import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)

theorem round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; omega

theorem words32_region' (A : BitVec 64) (hs : List (BitVec 32)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    IbList A hs ⊢ memRegion A (4 * hs.length) := by
  induction hs generalizing A with
  | nil => rw [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    refine sepConj_mono ?_ (by have := ih (A + 4#64) (by simp only [List.length_cons] at hb; omega); exact this)
    have := pointsToBytes_memRegion A [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← pointsTo32_eq] at this
    exact this

/-- A list chunk (the cells, then the pad to a word) is its bytes. -/
theorem chunk_region (q : BitVec 64) (hs : List Handle) (hb : q.toNat + round8 (4 * hs.length) ≤ 2 ^ 64) :
    LChunk q hs ⊢ memRegion q (round8 (4 * hs.length)) := by
  have hr := round8_ge (4 * hs.length)
  have e := memRegion_split q (4 * hs.length) (round8 (4 * hs.length) - 4 * hs.length) (by omega)
  rw [show 4 * hs.length + (round8 (4 * hs.length) - 4 * hs.length) = round8 (4 * hs.length) by omega] at e
  rw [e]
  unfold LChunk
  refine sepConj_mono ?_ (SepProp.entails_refl _)
  have := words32_region' q (u32s hs) (by simp only [u32s, List.length_map]; omega)
  simpa only [u32s, List.length_map] using this

/-- Bytes from `a` to `x`, then a chunk at `x`: the bytes from `a` to the chunk's end. -/
theorem region_chunk (a x : BitVec 64) (hs : List Handle) (h1 : a.toNat ≤ x.toNat)
    (hb : x.toNat + round8 (4 * hs.length) < 2 ^ 64) :
    memRegion a (x.toNat - a.toNat) ∗ LChunk x hs ⊢ memRegion a (x.toNat + round8 (4 * hs.length) - a.toNat) := by
  have hx := x.isLt
  have e := memRegion_split a (x.toNat - a.toNat) (round8 (4 * hs.length)) (by omega)
  have hxa : a + BitVec.ofNat 64 (x.toNat - a.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hxa, show x.toNat - a.toNat + round8 (4 * hs.length) = x.toNat + round8 (4 * hs.length) - a.toNat by omega]
    at e
  rw [e]
  exact sepConj_mono (SepProp.entails_refl _) (chunk_region x hs (by omega))

variable (T : TierI)

theorem cells_parl_region (r : BitVec 64) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : BitVec 64) (g : G T) (params : List Handle)
    (hq1 : r.toNat + 72 ≤ g.q.toNat) :
    (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 32#64) ↦₆₄ v4) ∗
      ((r + 40#64) ↦₆₄ v5) ∗ ((r + 48#64) ↦₆₄ v6) ∗ ((r + 56#64) ↦₆₄ v7) ∗ ((r + 64#64) ↦₆₄ v8) ∗
      memRegion (r + 72#64) (g.q.toNat - (r + 72#64).toNat) ∗ ParL T g params ⊢
    memRegion r (g.rt.toNat - r.toNat) := by
  have hg := g.rt.isLt
  have hq := g.q.isLt
  have e : ((r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗
      ((r + 32#64) ↦₆₄ v4) ∗ ((r + 40#64) ↦₆₄ v5) ∗ ((r + 48#64) ↦₆₄ v6) ∗ ((r + 56#64) ↦₆₄ v7) ∗
      ((r + 64#64) ↦₆₄ v8)) = (r ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7, v8]) := by
    rw [words9 rfl rfl]
    simp only [RecC, List.getD_cons_zero, List.getD_cons_succ]
  have h72 : (r + 72#64).toNat = r.toNat + 72 := by
    rw [BitVec.toNat_add]
    show (r.toNat + 72) % 2 ^ 64 = r.toNat + 72
    omega
  have hw : (r ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7, v8]) ⊢ memRegion r ((r + 72#64).toNat - r.toNat) := by
    have := words_region r [v0, v1, v2, v3, v4, v5, v6, v7, v8] (by simp only [List.length_cons, List.length_nil]; omega)
    rw [h72, show r.toNat + 72 - r.toNat = 8 * [v0, v1, v2, v3, v4, v5, v6, v7, v8].length by
      simp only [List.length_cons, List.length_nil]; omega]
    exact this
  simp only [← sepConj_assoc] at e ⊢
  rw [show ((((((((((r ↦₆₄ v0) ∗ (r + 8#64) ↦₆₄ v1) ∗ (r + 16#64) ↦₆₄ v2) ∗ (r + 24#64) ↦₆₄ v3) ∗
      (r + 32#64) ↦₆₄ v4) ∗ (r + 40#64) ↦₆₄ v5) ∗ (r + 48#64) ↦₆₄ v6) ∗ (r + 56#64) ↦₆₄ v7) ∗
      (r + 64#64) ↦₆₄ v8) ∗ memRegion (r + 72#64) (g.q.toNat - (r + 72#64).toNat)) ∗ ParL T g params =
    ((r ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7, v8]) ∗ memRegion (r + 72#64) (g.q.toNat - (r + 72#64).toNat)) ∗
      ParL T g params by rw [e]]
  unfold ParL
  rw [sepConj_pure_left_comm]
  refine Entails.pure_left (fun hrt => ?_)
  refine SepProp.entails_trans (sepConj_mono (sepConj_mono hw (SepProp.entails_refl _)) (SepProp.entails_refl _)) ?_
  rw [junk_join (a := r) (b := r + 72#64) (c := g.q) (by omega) (by omega)]
  refine SepProp.entails_trans (region_chunk r g.q params (by omega) (by omega)) ?_
  rw [show g.q.toNat + round8 (4 * params.length) - r.toNat = g.rt.toNat - r.toNat by omega]
  exact SepProp.entails_refl _

theorem cells_lchunk_region (r v0 v1 v2 v3 v4 v5 v6 v7 v8 q rt : BitVec 64) (params : List Handle)
    (hq1 : r.toNat + 72 ≤ q.toNat) (hrt : rt.toNat = q.toNat + round8 (4 * params.length)) :
    (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 32#64) ↦₆₄ v4) ∗
      ((r + 40#64) ↦₆₄ v5) ∗ ((r + 48#64) ↦₆₄ v6) ∗ ((r + 56#64) ↦₆₄ v7) ∗ ((r + 64#64) ↦₆₄ v8) ∗
      memRegion (r + 72#64) (q.toNat - (r + 72#64).toNat) ∗ LChunk q params ⊢
    memRegion r (rt.toNat - r.toNat) := by
  have hg := rt.isLt
  have hq := q.isLt
  have e : ((r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗
      ((r + 32#64) ↦₆₄ v4) ∗ ((r + 40#64) ↦₆₄ v5) ∗ ((r + 48#64) ↦₆₄ v6) ∗ ((r + 56#64) ↦₆₄ v7) ∗
      ((r + 64#64) ↦₆₄ v8)) = (r ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7, v8]) := by
    rw [words9 rfl rfl]
    simp only [RecC, List.getD_cons_zero, List.getD_cons_succ]
  have h72 : (r + 72#64).toNat = r.toNat + 72 := by
    rw [BitVec.toNat_add]
    show (r.toNat + 72) % 2 ^ 64 = r.toNat + 72
    omega
  have hw : (r ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7, v8]) ⊢ memRegion r ((r + 72#64).toNat - r.toNat) := by
    have := words_region r [v0, v1, v2, v3, v4, v5, v6, v7, v8] (by simp only [List.length_cons, List.length_nil]; omega)
    rw [h72, show r.toNat + 72 - r.toNat = 8 * [v0, v1, v2, v3, v4, v5, v6, v7, v8].length by
      simp only [List.length_cons, List.length_nil]; omega]
    exact this
  simp only [← sepConj_assoc] at e ⊢
  rw [show ((((((((((r ↦₆₄ v0) ∗ (r + 8#64) ↦₆₄ v1) ∗ (r + 16#64) ↦₆₄ v2) ∗ (r + 24#64) ↦₆₄ v3) ∗
      (r + 32#64) ↦₆₄ v4) ∗ (r + 40#64) ↦₆₄ v5) ∗ (r + 48#64) ↦₆₄ v6) ∗ (r + 56#64) ↦₆₄ v7) ∗
      (r + 64#64) ↦₆₄ v8) ∗ memRegion (r + 72#64) (q.toNat - (r + 72#64).toNat)) ∗ LChunk q params =
    ((r ↦₆₄* [v0, v1, v2, v3, v4, v5, v6, v7, v8]) ∗ memRegion (r + 72#64) (q.toNat - (r + 72#64).toNat)) ∗
      LChunk q params by rw [e]]
  refine SepProp.entails_trans (sepConj_mono (sepConj_mono hw (SepProp.entails_refl _)) (SepProp.entails_refl _)) ?_
  rw [junk_join (a := r) (b := r + 72#64) (c := q) (by omega) (by omega)]
  refine SepProp.entails_trans (region_chunk r q params (by omega) (by omega)) ?_
  rw [show q.toNat + round8 (4 * params.length) - r.toNat = rt.toNat - r.toNat by omega]
  exact SepProp.entails_refl _

theorem cells_chunk2_region (r v0 v1 v2 v3 v4 v5 v6 v7 v8 q rt rt2 : BitVec 64) (params pd : List Handle)
    (hq1 : r.toNat + 72 ≤ q.toNat) (hrt : rt.toNat = q.toNat + round8 (4 * params.length))
    (hrt2 : rt2.toNat = rt.toNat + round8 (4 * pd.length)) :
    ((r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 32#64) ↦₆₄ v4) ∗
      ((r + 40#64) ↦₆₄ v5) ∗ ((r + 48#64) ↦₆₄ v6) ∗ ((r + 56#64) ↦₆₄ v7) ∗ ((r + 64#64) ↦₆₄ v8) ∗
      memRegion (r + 72#64) (q.toNat - (r + 72#64).toNat) ∗
      (IbList q (u32s params) ∗ memRegion (q + BitVec.ofNat 64 (4 * params.length))
        (round8 (4 * params.length) - 4 * params.length))) ∗
      (IbList rt (u32s pd) ∗ memRegion (rt + BitVec.ofNat 64 (4 * pd.length)) (round8 (4 * pd.length) - 4 * pd.length)) ⊢
    memRegion r (rt2.toNat - r.toNat) := by
  have hl := rt2.isLt
  show (_ ∗ LChunk rt pd) ⊢ _
  refine SepProp.entails_trans (sepConj_mono (cells_lchunk_region r v0 v1 v2 v3 v4 v5 v6 v7 v8 q rt params hq1 hrt)
    (SepProp.entails_refl _)) ?_
  have := region_chunk r rt pd (by omega) (by omega)
  rw [show rt.toNat + round8 (4 * pd.length) - r.toNat = rt2.toNat - r.toNat by omega] at this
  exact this

theorem getAppArgs_len : ∀ (fuel : Nat) {σ : RState} {h : Handle} {as : List Handle} {σ' : RState},
    @getAppArgs RState T.I fuel h σ = .ok (as, σ') → as.length ≤ fuel
  | 0, _, _, _, _, e => by cases e
  | fuel + 1, σ, h, as, σ', e => by
    rw [@getAppArgs.eq_2 RState T.I] at e
    cases ht : @tagOf RState T.I h σ with
    | error err => rw [RM.bind_err ht] at e; cases e
    | ok p =>
      obtain ⟨tg, σ1⟩ := p
      rw [RM.bind_ok ht] at e
      split at e
      · cases hva : @viewApp RState T.I h σ1 with
        | error err => rw [RM.bind_err hva] at e; cases e
        | ok q =>
          obtain ⟨o, σ2⟩ := q
          rw [RM.bind_ok hva] at e
          split at e
          · cases e
          · rename_i f a
            cases hr : @getAppArgs RState T.I fuel f σ2 with
            | error err => rw [RM.bind_err hr] at e; cases e
            | ok q =>
              obtain ⟨as', σ3⟩ := q
              have ih := getAppArgs_len fuel hr
              rw [RM.bind_ok hr] at e
              have e' := Except.ok.inj e
              simp only [Prod.mk.injEq] at e'
              obtain ⟨rfl, rfl⟩ := e'
              rw [List.length_append, List.length_singleton]
              omega
      · have e' := Except.ok.inj e
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact Nat.zero_le _

end ConLecheX86.F2.Prove.F11.Iota.PA
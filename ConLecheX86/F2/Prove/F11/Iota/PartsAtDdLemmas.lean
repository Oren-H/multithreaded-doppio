import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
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

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model (Handle)

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota
open ConLecheX86.Prove.F11.Leaf (u32s)

theorem dd_round8_two (n : Nat) : round8 (4 * (n + 2)) = round8 (4 * n) + 8 := by unfold round8; omega

theorem dd_round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; omega

theorem dd_round8_mod (n : Nat) : round8 n % 8 = 0 := by unfold round8; omega

/-! ## Chunks as bytes -/

theorem dd_pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem dd_words32_region : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (dd_pts32_region a v)
      (dd_words32_region vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

/-- **A chunk is its bytes.** -/
theorem dd_chunk_region (q : BitVec 64) (hs : List Handle) (h : round8 (4 * hs.length) ≤ 2 ^ 64) :
    LChunk q hs ⊢ memRegion q (round8 (4 * hs.length)) := by
  have hge := dd_round8_ge (4 * hs.length)
  unfold LChunk
  rw [show round8 (4 * hs.length) = 4 * hs.length + (round8 (4 * hs.length) - 4 * hs.length) by omega,
    memRegion_split q _ _ (by omega)]
  refine SepProp.sepConj_mono ?_ ?_
  · have := dd_words32_region (u32s hs) q (by simp only [List.length_map]; omega)
    simp only [List.length_map] at this
    exact this
  · rw [show 4 * hs.length + (round8 (4 * hs.length) - 4 * hs.length) - 4 * hs.length =
      round8 (4 * hs.length) - 4 * hs.length by omega]
    exact SepProp.entails_refl _

theorem dd_segU32_lo (ws : List (BitVec 64)) (k : Nat) (hk : k % 2 = 0) :
    segU32 ws k = ((ws.getD (k / 2) 0#64).extractLsb' 0 32).toNat := by
  unfold segU32
  rw [hk, Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.extractLsb'_toNat]
  simp

theorem dd_segU32_hi (ws : List (BitVec 64)) (k : Nat) (hk : k % 2 = 1) :
    segU32 ws k = ((ws.getD (k / 2) 0#64).extractLsb' 32 32).toNat := by
  unfold segU32
  rw [hk, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

theorem dd_segU32_cons2 (w : BitVec 64) (ws : List (BitVec 64)) (j : Nat) :
    segU32 (w :: ws) (j + 2) = segU32 ws j := by
  unfold segU32
  rw [show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega, List.getD_cons_succ]

theorem dd_segU32_append (A B : List (BitVec 64)) (j : Nat) :
    segU32 (A ++ B) (2 * A.length + j) = segU32 B j := by
  induction A with
  | nil => simp
  | cons w A ih =>
    rw [List.cons_append, List.length_cons, show 2 * (A.length + 1) + j = (2 * A.length + j) + 2 by omega,
      dd_segU32_cons2, ih]

theorem dd_segU32_append_lt (A B : List (BitVec 64)) (j : Nat) (hj : j < 2 * A.length) :
    segU32 (A ++ B) j = segU32 A j := by
  unfold segU32
  have hl : j / 2 < A.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

theorem dd_segU32_two (v1 v2 : BitVec 32) (ws : List (BitVec 64)) :
    segU32 ((v2 ++ v1) :: ws) 0 = v1.toNat ∧ segU32 ((v2 ++ v1) :: ws) 1 = v2.toNat := by
  refine ⟨?_, ?_⟩
  · rw [dd_segU32_lo _ 0 rfl, show (0 : Nat) / 2 = 0 from rfl, List.getD_cons_zero,
      BitVec.extractLsb'_append_eq_right]
  · rw [dd_segU32_hi _ 1 rfl, show (1 : Nat) / 2 = 0 from rfl, List.getD_cons_zero,
      BitVec.extractLsb'_append_eq_left]

theorem dd_halves_word (a : BitVec 64) (v1 v2 : BitVec 32) :
    ((a ↦₃₂ v1) ∗ ((a + 4#64) ↦₃₂ v2)) = (a ↦₆₄ (v2 ++ v1)) := by
  rw [pointsTo64_halves, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

theorem dd_cells_words : ∀ (vs : List (BitVec 32)) (a : BitVec 64),
    ((a ↦₃₂* vs) ∗ memRegion (a + BitVec.ofNat 64 (4 * vs.length)) (round8 (4 * vs.length) - 4 * vs.length)) ⊢
      ∃∗ ws : List (BitVec 64), ⌜ws.length = round8 (4 * vs.length) / 8 ∧
        ∀ j (hj : j < vs.length), segU32 ws j = vs[j].toNat⌝ ∗ (a ↦₆₄* ws)
  | [], a => by
    have e : round8 (4 * ([] : List (BitVec 32)).length) - 4 * ([] : List (BitVec 32)).length = 0 := by
      simp [round8]
    rw [e, memRegion_zero, pointsToWords32_nil, sepConj_emp]
    refine Entails.sepExists_right [] ?_
    rw [pointsToWords64_nil]
    exact Entails.pure_right ⟨by simp [round8], fun j hj => absurd hj (by simp)⟩ (entails_refl _)
  | [v], a => by
    have e1 : round8 (4 * [v].length) - 4 * [v].length = 4 := by simp [round8]
    have e2 : a + BitVec.ofNat 64 (4 * [v].length) = a + 4#64 := rfl
    rw [e1, e2, ConLecheX86.Prove.F11.G4.P2.memRegion_four, pointsToWords32_cons, pointsToWords32_nil, sepConj_emp,
      sepConj_sepExists]
    refine sepExists_elim fun u => Entails.sepExists_right [u ++ v] ?_
    rw [dd_halves_word, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    refine Entails.pure_right ⟨by simp [round8], fun j hj => ?_⟩ (entails_refl _)
    obtain rfl : j = 0 := by simpa using hj
    exact (dd_segU32_two v u []).1
  | v1 :: v2 :: vs, a => by
    have ih := dd_cells_words vs (a + 8#64)
    have e1 : round8 (4 * (v1 :: v2 :: vs).length) - 4 * (v1 :: v2 :: vs).length =
        round8 (4 * vs.length) - 4 * vs.length := by
      simp only [List.length_cons]; rw [dd_round8_two]; omega
    have e2 : a + BitVec.ofNat 64 (4 * (v1 :: v2 :: vs).length) = a + 8#64 + BitVec.ofNat 64 (4 * vs.length) := by
      simp only [List.length_cons]
      rw [BitVec.add_assoc]; congr 1
      change BitVec.ofNat 64 (4 * (vs.length + 1 + 1)) = BitVec.ofNat 64 8 + BitVec.ofNat 64 (4 * vs.length)
      rw [BitVec.ofNat_add_ofNat]; congr 1; omega
    have e3 : a + 4#64 + 4#64 = a + 8#64 := by bv_omega
    rw [e1, e2, pointsToWords32_cons, pointsToWords32_cons, e3, ← sepConj_assoc, dd_halves_word, sepConj_assoc]
    refine entails_trans (sepConj_mono_right ih) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws => Entails.sepExists_right ((v2 ++ v1) :: ws) ?_
    rw [sepConj_pure_left_comm]
    refine Entails.pure_left fun ⟨hl, hc⟩ => Entails.pure_right ⟨?_, ?_⟩ ?_
    · simp only [List.length_cons] at hl ⊢; rw [hl, dd_round8_two]
      have := dd_round8_mod (4 * vs.length); omega
    · intro j hj
      match j, hj with
      | 0, _ => exact (dd_segU32_two v1 v2 ws).1
      | 1, _ => exact (dd_segU32_two v1 v2 ws).2
      | j + 2, hj =>
        rw [dd_segU32_cons2]
        simp only [List.length_cons] at hj
        exact hc j (by omega)
    · rw [pointsToWords64_cons]; exact entails_refl _

/-- **A chunk of handles below `2^32` is words** whose u32 cells are the handles. -/
theorem dd_chunk_words (q : BitVec 64) (hs : List Handle) (hlt : ∀ h ∈ hs, h < 2 ^ 32) :
    LChunk q hs ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = round8 (4 * hs.length) / 8 ∧
      ∀ j (hj : j < hs.length), segU32 ws j = hs[j]⌝ ∗ (q ↦₆₄* ws) := by
  have h := dd_cells_words (u32s hs) q
  simp only [List.length_map] at h
  refine entails_trans h (sepExists_elim fun ws => Entails.sepExists_right ws ?_)
  refine Entails.pure_left fun ⟨hl, hc⟩ => Entails.pure_right ⟨hl, fun j hj => ?_⟩ (entails_refl _)
  rw [hc j (by first | exact hj | simpa using hj)]
  first
  | (simp only [List.getElem_map, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _)))
  | (show (BitVec.ofNat 32 hs[j]).toNat = hs[j]
     rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _)))

/-! ## Words and lists of a segment -/

theorem dd_segW (base : BitVec 64) (ws : List (BitVec 64)) (k : Nat) :
    segW base ws (base.toNat + 8 * k) = (ws.getD k 0#64).toNat := by
  unfold segW
  rw [show (base.toNat + 8 * k - base.toNat) / 8 = k by omega]

/-- **A u32 list inside `pre ++ B ++ post`**: at `base + 8 |pre| + 4 o`, the cells `o ..` of `B`. -/
theorem dd_seglist (base : BitVec 64) (ws pre B post : List (BitVec 64)) (hws : ws = pre ++ B ++ post)
    (hs : List Nat) (o c : Nat)
    (hb : base.toNat % 8 = 0) (hc : c = base.toNat + 8 * pre.length + 4 * o)
    (hB : ∀ j (hj : j < hs.length), segU32 B (o + j) = hs[j]) (hBl : o + hs.length ≤ 2 * B.length) :
    SegList base ws c hs := by
  subst hws
  refine ⟨fun _ => ⟨by omega, by omega, ?_⟩, fun j hj => ?_⟩
  · simp only [List.length_append]; omega
  · rw [show (c - base.toNat) / 4 + j = 2 * pre.length + (o + j) by omega, List.append_assoc, dd_segU32_append,
      dd_segU32_append_lt _ _ _ (by omega)]
    exact hB j hj

theorem dd_getD_app {A B : List (BitVec 64)} {k : Nat} (hk : k < A.length) : (A ++ B).getD k 0#64 = A.getD k 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem dd_addr {r c : BitVec 64} {n : Nat} (h : c.toNat = r.toNat + 8 * n) : c = r + BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  have := c.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- One more piece of the room as words, appended to the words before it (continuation form). -/
theorem dd_acc {r c : BitVec 64} {ws : List (BitVec 64)} {P Rest G : SepProp} {ψ : List (BitVec 64) → Prop}
    (hc : c = r + BitVec.ofNat 64 (8 * ws.length))
    (hP : P ⊢ ∃∗ B : List (BitVec 64), ⌜ψ B⌝ ∗ (c ↦₆₄* B))
    (k : ∀ B, ψ B → ((r ↦₆₄* (ws ++ B)) ∗ Rest ⊢ G)) :
    (r ↦₆₄* ws) ∗ (P ∗ Rest) ⊢ G := by
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hP)) ?_
  rw [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun B => ?_
  rw [sepConj_assoc (⌜ψ B⌝), sepConj_pure_left_comm]
  refine Entails.pure_left fun hB => ?_
  subst hc
  rw [← sepConj_assoc (r ↦₆₄* ws), ← X86WP.Heap.WordList.words_append]
  exact k B hB

theorem dd_cells9 (r v0 v8 v16 v24 v32 v40 v48 v56 v64 : BitVec 64) (X : SepProp) :
    (((r + 24#64) ↦₆₄ v24) ∗ ((r + 16#64) ↦₆₄ v16) ∗ (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v8) ∗ ((r + 32#64) ↦₆₄ v32) ∗
      ((r + 40#64) ↦₆₄ v40) ∗ ((r + 48#64) ↦₆₄ v48) ∗ ((r + 56#64) ↦₆₄ v56) ∗ ((r + 64#64) ↦₆₄ v64) ∗ X) =
    ((r ↦₆₄* [v0, v8, v16, v24, v32, v40, v48, v56, v64]) ∗ X) := by
  rw [words9 rfl rfl, RecC]
  simp only [List.getD_cons_zero, List.getD_cons_succ, sepConj_assoc]
  rw [sepConj_left_comm ((r + 16#64) ↦₆₄ v16) (r ↦₆₄ v0), sepConj_left_comm ((r + 24#64) ↦₆₄ v24) (r ↦₆₄ v0),
    sepConj_left_comm ((r + 16#64) ↦₆₄ v16) ((r + 8#64) ↦₆₄ v8),
    sepConj_left_comm ((r + 24#64) ↦₆₄ v24) ((r + 8#64) ↦₆₄ v8),
    sepConj_left_comm ((r + 24#64) ↦₆₄ v24) ((r + 16#64) ↦₆₄ v16)]

theorem dd_none_room {r q rt PDa FDa Aa : BitVec 64} {v0 v8 v16 v24 v32 v40 v48 v56 v64 : BitVec 64}
    {params pd fd args : List Handle} {F : SepProp}
    (hrq : r.toNat + 72 ≤ q.toNat)
    (hPD : PDa.toNat = q.toNat + round8 (4 * params.length))
    (hFD : FDa.toNat = PDa.toNat + round8 (4 * pd.length))
    (hA : Aa.toNat = FDa.toNat + round8 (4 * fd.length))
    (hrt : rt.toNat = Aa.toNat + round8 (4 * args.length)) :
    ((r + 24#64) ↦₆₄ v24) ∗ ((r + 16#64) ↦₆₄ v16) ∗ (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v8) ∗ ((r + 32#64) ↦₆₄ v32) ∗
      ((r + 40#64) ↦₆₄ v40) ∗ ((r + 48#64) ↦₆₄ v48) ∗ ((r + 56#64) ↦₆₄ v56) ∗ ((r + 64#64) ↦₆₄ v64) ∗
      memRegion (r + 72#64) (q.toNat - (r + 72#64).toNat) ∗ LChunk q params ∗ LChunk PDa pd ∗ LChunk FDa fd ∗
      LChunk Aa args ∗ F ⊢ memRegion r (rt.toNat - r.toNat) ∗ F := by
  have hrt' := rt.isLt
  have e72 : (r + 72#64).toNat = r.toNat + 72 := by
    rw [BitVec.toNat_add]; have := q.isLt; simp only [BitVec.toNat_ofNat]; omega
  rw [dd_cells9]
  refine entails_trans (sepConj_mono (words_region r _ (by simp)) (sepConj_mono_right (sepConj_mono
    (dd_chunk_region q params (by omega)) (sepConj_mono (dd_chunk_region PDa pd (by omega)) (sepConj_mono
    (dd_chunk_region FDa fd (by omega)) (sepConj_mono_left (dd_chunk_region Aa args (by omega)))))))) ?_
  rw [show 8 * [v0, v8, v16, v24, v32, v40, v48, v56, v64].length = (r + 72#64).toNat - r.toNat by
      rw [e72]; simp,
    show round8 (4 * params.length) = PDa.toNat - q.toNat by omega,
    show round8 (4 * pd.length) = FDa.toNat - PDa.toNat by omega,
    show round8 (4 * fd.length) = Aa.toNat - FDa.toNat by omega,
    show round8 (4 * args.length) = rt.toNat - Aa.toNat by omega]
  rw [← sepConj_assoc, junk_join (by omega) (by omega), ← sepConj_assoc, junk_join (by omega) (by omega),
    ← sepConj_assoc, junk_join (by omega) (by omega), ← sepConj_assoc, junk_join (by omega) (by omega),
    ← sepConj_assoc, junk_join (by omega) (by omega)]
  exact entails_refl _

theorem dd_out_words {r q rt PDa FDa Aa : BitVec 64} {v0 v8 v16 v24 v32 v40 v48 v56 v64 : BitVec 64}
    {params pd fd args : List Handle} {lvls cnP : Nat} {F : SepProp}
    (hr8 : r.toNat % 8 = 0) (hq8 : q.toNat % 8 = 0) (hrq : r.toNat + 72 ≤ q.toNat)
    (hPD : PDa.toNat = q.toNat + round8 (4 * params.length))
    (hFD : FDa.toNat = PDa.toNat + round8 (4 * pd.length))
    (hA : Aa.toNat = FDa.toNat + round8 (4 * fd.length))
    (hrt : rt.toNat = Aa.toNat + round8 (4 * args.length))
    (h0 : v0 = FDa) (h8 : v8.toNat = fd.length) (h24 : v24.toNat = args.length - cnP)
    (h16 : cnP ≤ args.length → v16.toNat = Aa.toNat + 4 * cnP)
    (h32 : v32.toNat = lvls) (h40 : v40 = q) (h48 : v48.toNat = params.length) (h56 : v56 = PDa)
    (h64 : v64.toNat = pd.length)
    (hhp : ∀ h ∈ params, h < 2 ^ 32) (hhpd : ∀ h ∈ pd, h < 2 ^ 32) (hhfd : ∀ h ∈ fd, h < 2 ^ 32)
    (hhar : ∀ h ∈ args, h < 2 ^ 32) :
    ((r + 24#64) ↦₆₄ v24) ∗ ((r + 16#64) ↦₆₄ v16) ∗ (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v8) ∗ ((r + 32#64) ↦₆₄ v32) ∗
      ((r + 40#64) ↦₆₄ v40) ∗ ((r + 48#64) ↦₆₄ v48) ∗ ((r + 56#64) ↦₆₄ v56) ∗ ((r + 64#64) ↦₆₄ v64) ∗
      memRegion (r + 72#64) (q.toNat - (r + 72#64).toNat) ∗ LChunk q params ∗ LChunk PDa pd ∗ LChunk FDa fd ∗
      LChunk Aa args ∗ F ⊢
    (∃∗ ws : List (BitVec 64), ⌜PartsIn r ws r.toNat ⟨fd, args.drop cnP, lvls, params⟩ pd⌝ ∗ RoomWords r rt ws) ∗
      F := by
  have hrt' := rt.isLt
  have e72 : (r + 72#64).toNat = r.toNat + 72 := by
    rw [BitVec.toNat_add]; have := q.isLt; simp only [BitVec.toNat_ofNat]; omega
  have p1 := dd_round8_ge (4 * params.length); have p2 := dd_round8_mod (4 * params.length)
  have d1 := dd_round8_ge (4 * pd.length); have d2 := dd_round8_mod (4 * pd.length)
  have f1 := dd_round8_ge (4 * fd.length); have f2 := dd_round8_mod (4 * fd.length)
  have a1 := dd_round8_ge (4 * args.length); have a2 := dd_round8_mod (4 * args.length)
  rw [dd_cells9]
  have hJ : q.toNat - (r + 72#64).toNat = 8 * ((q.toNat - r.toNat - 72) / 8) := by rw [e72]; omega
  rw [hJ]
  refine dd_acc (by rfl) (region_words (r + 72#64) _ (by omega)) fun J hJl => ?_
  refine dd_acc (dd_addr (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    (dd_chunk_words q params hhp) fun P ⟨hPl, hPc⟩ => ?_
  refine dd_acc (dd_addr (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    (dd_chunk_words PDa pd hhpd) fun D ⟨hDl, hDc⟩ => ?_
  refine dd_acc (dd_addr (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    (dd_chunk_words FDa fd hhfd) fun Fw ⟨hFl, hFc⟩ => ?_
  refine dd_acc (dd_addr (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    (dd_chunk_words Aa args hhar) fun Aw ⟨hAl, hAc⟩ => ?_
  refine sepConj_mono_left (Entails.sepExists_right ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (Entails.pure_right ?_ ?_))
  ·
    have hv9l : [v0, v8, v16, v24, v32, v40, v48, v56, v64].length = 9 := rfl
    have hg : ∀ k, k < 9 → ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw).getD k 0#64 = [v0, v8, v16, v24, v32, v40, v48, v56, v64].getD k 0#64 := by
      intro k hk
      rw [show [v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw = [v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ (J ++ P ++ D ++ Fw ++ Aw) by simp only [List.append_assoc]]
      exact dd_getD_app (by omega)
    have hW : ∀ k, k < 9 → segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 8 * k) = ([v0, v8, v16, v24, v32, v40, v48, v56, v64].getD k 0#64).toNat := by
      intro k hk; rw [dd_segW, hg k hk]
    have hW0 : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) r.toNat = v0.toNat := by
      have := hW 0 (by decide); simpa using this
    have hW8 : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 8) = v8.toNat := hW 1 (by decide)
    have hW16 : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 16) = v16.toNat := hW 2 (by decide)
    have h24x : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 24) = v24.toNat := hW 3 (by decide)
    have hW32 : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 32) = v32.toNat := hW 4 (by decide)
    have h40x : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 40) = v40.toNat := hW 5 (by decide)
    have h48x : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 48) = v48.toNat := hW 6 (by decide)
    have h56x : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 56) = v56.toNat := hW 7 (by decide)
    have hW64 : segW r ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw) (r.toNat + 64) = v64.toNat := hW 8 (by decide)
    have hlen : ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw ++ Aw).length = 9 + J.length + P.length + D.length + Fw.length + Aw.length := by
      simp only [List.length_append, hv9l]
    unfold PartsIn
    dsimp only
    rw [hW0, hW8, hW16, h24x, hW32, h40x, h48x, h56x, hW64]
    refine ⟨⟨Nat.le_refl _, hr8, by rw [hlen]; omega⟩, h8, ?_, by rw [h24, List.length_drop], ?_, h32, h48, ?_, h64, ?_⟩
    ·
      have hv0 : v0.toNat = FDa.toNat := by rw [h0]
      exact dd_seglist r _ ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D) Fw Aw rfl fd 0 _ hr8
        (by simp only [List.length_append, hv9l]; omega) (fun j hj => by rw [Nat.zero_add]; exact hFc j hj)
        (by omega)
    ·
      by_cases hc : cnP ≤ args.length
      · rw [h16 hc]
        exact dd_seglist r _ ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P ++ D ++ Fw) Aw [] (by simp) _ cnP _ hr8
          (by simp only [List.length_append, hv9l]; omega)
          (fun j hj => by
            rw [hAc (cnP + j) (by simp only [List.length_drop] at hj; omega), List.getElem_drop])
          (by simp only [List.length_drop]; omega)
      · have hnil : args.drop cnP = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil]
        exact ⟨fun h => absurd rfl h, fun j hj => absurd hj (by simp)⟩
    ·
      have hv40 : v40.toNat = q.toNat := by rw [h40]
      exact dd_seglist r _ ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J) P (D ++ Fw ++ Aw) (by simp only [List.append_assoc]) params 0 _ hr8
        (by simp only [List.length_append, hv9l]; omega) (fun j hj => by rw [Nat.zero_add]; exact hPc j hj)
        (by omega)
    ·
      have hv56 : v56.toNat = PDa.toNat := by rw [h56]
      exact dd_seglist r _ ([v0, v8, v16, v24, v32, v40, v48, v56, v64] ++ J ++ P) D (Fw ++ Aw) (by simp only [List.append_assoc]) pd 0 _ hr8
        (by simp only [List.length_append, hv9l]; omega) (fun j hj => by rw [Nat.zero_add]; exact hDc j hj)
        (by omega)
  · unfold RoomWords
    refine Entails.pure_right ?_ (entails_refl _)
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

end ConLecheX86.F2.Prove.F11.Iota.PA

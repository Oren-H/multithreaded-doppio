import ConLecheX86.F2.Prove.F11.Blk.ReadBlockCuts2
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Store.Views
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Pilot.WordArrays
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Prove.F11 (lo32 hi32 IbRoom IbRoomOK IbRoomAcc IbList round8 TierI IArgs ISig ibC)
open ConLecheX86.F2.Prove.F11.Blk.RbCut
open ConLecheX86.F2.Store.Given (wpS_rd wpS_wr)

namespace ConLecheX86.F2.Prove.F11.Blk.RbLoops
open_if_ns ConLecheX86.Prove.F11.Blk.RbLoops ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

/-! ## Word lists -/

theorem words_join (a : BitVec 64) (L : List (BitVec 64)) (n : Nat) (h : n ≤ L.length) :
    ((a ↦₆₄* L.take n) ∗ ((a + BitVec.ofNat 64 (8 * n)) ↦₆₄* L.drop n)) = (a ↦₆₄* L) := by
  conv => rhs; rw [← List.take_append_drop n L]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left h]

theorem words_joinRO (a : BitVec 64) (L : List (BitVec 64)) (n : Nat) (h : n ≤ L.length) :
    ((a ↦₆₄ᵣ* L.take n) ∗ ((a + BitVec.ofNat 64 (8 * n)) ↦₆₄ᵣ* L.drop n)) = (a ↦₆₄ᵣ* L) := by
  conv => rhs; rw [← List.take_append_drop n L]
  rw [ConLecheX86.WordArrays.pointsToWords64RO_append, List.length_take, Nat.min_eq_left h]

theorem add_ofNat (a : BitVec 64) (n k : Nat) :
    a + BitVec.ofNat 64 n + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (n + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem take_append_getD {L E : List (BitVec 64)} {n j : Nat} (hj : j < n) (hn : n ≤ L.length) :
    (L.take n ++ E).getD j 0#64 = L.getD j 0#64 := by
  have h1 : j < (L.take n).length := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_take, if_pos hj]

theorem take_append_getD_r {L E : List (BitVec 64)} {n : Nat} (j : Nat) (hn : n ≤ L.length) :
    (L.take n ++ E).getD (n + j) 0#64 = E.getD j 0#64 := by
  have h1 : (L.take n).length = n := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (L.take n).length ≤ n + j), h1,
    Nat.add_sub_cancel_left]

theorem drop_getD (L : List (BitVec 64)) (n j : Nat) : (L.drop n).getD j 0#64 = L.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## Loads and stores of half a word, each by one lemma -/

/-- `movl c(%a)` in a read-only list of words: one half of word `j`, for `c = 8 j` or `c = 8 j + 4`. -/
theorem rdRO32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (c j k : Nat) (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F)
    (hc : c = 8 * j + k / 8) (hk : k = 0 ∨ k = 32) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) (a + BitVec.ofNat 64 c) .W32 (BitVec.setWidth 32 (ws.getD j 0#64 >>> k)) := by
  have h2 := MemRd.of_words64RO_word (j := j) (o := k / 8) (w := .W32) h (by rcases hk with rfl | rfl <;> decide) hj
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← hc, show 8 * (k / 8) = k by omega] at h2
  exact h2

/-- `movl (%a)`: the low half of word 0. -/
theorem rdRO32_0 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F)
    (hj : 0 < ws.length) : X86WP.MemRd (Satisfies P) a .W32 (BitVec.setWidth 32 (ws.getD 0 0#64 >>> 0)) := by
  have h2 := rdRO32 0 0 0 h rfl (Or.inl rfl) hj
  rwa [BitVec.add_zero] at h2

/-- `movl v, (%a)` at the start of a list of words: word 0 with its low half replaced. -/
theorem wr_lo32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (v : BitVec 32) (h : P ⊢ (a ↦₆₄* ws) ∗ F)
    (hl : 0 < ws.length) : X86WP.MemWr (Satisfies P) a .W32 v
      (Satisfies ((a ↦₆₄* ws.set 0 (putW (ws.getD 0 0#64) 0 .W32 v)) ∗ F)) := by
  have h2 := MemWr.of_words64_word (j := 0) (o := 0) (w := .W32) (v := v) h (by decide) hl
  simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h2

/-! ## Narrow stores (`putW`, the rule library's form) -/

theorem putW_lo0 (w : BitVec 64) (v : BitVec 32) : (putW w 0 .W32 v).toNat % 2 ^ 32 = v.toNat := by
  rw [toNat_putW _ _ _ _ (by decide)]
  have := v.isLt
  simp only [Width.bytes]
  omega

theorem putW_hi4_lo (w : BitVec 64) (v : BitVec 32) : (putW w 4 .W32 v).toNat % 2 ^ 32 = w.toNat % 2 ^ 32 := by
  rw [toNat_putW _ _ _ _ (by decide)]
  have := v.isLt
  simp only [Width.bytes]
  omega

theorem putW_hi4_hi (w : BitVec 64) (v : BitVec 32) : (putW w 4 .W32 v).toNat / 2 ^ 32 % 2 ^ 32 = v.toNat := by
  rw [toNat_putW _ _ _ _ (by decide)]
  have := v.isLt
  have := w.isLt
  simp only [Width.bytes]
  omega

theorem lps_addr (bb w : BitVec 64) :
    bb + BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64 =
      bb + BitVec.ofNat 64 (8 * (w.toNat / 2 ^ 32)) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := w.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-! ## The flag bits -/

/-- `(1 + flagBits f) & 16128 = flagBits f` (the `CIF_*` bits 8..13 of a TYPE word). -/
theorem flags_mask (f : Option ConLeche.IndFlags) :
    (1 + F1.Decl.flagBits f) &&& 16128 = F1.Decl.flagBits f := by
  rcases f with _ | ⟨a, b, c, d, e⟩
  · decide
  · cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem flagBits_lt (f : Option ConLeche.IndFlags) : F1.Decl.flagBits f < 2 ^ 14 := by
  rcases f with _ | ⟨a, b, c, d, e⟩
  · decide
  · cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem and256_flagBits (f : Option ConLeche.IndFlags) :
    256 &&& F1.Decl.flagBits f = if f.isSome then 256 else 0 := by
  rcases f with _ | ⟨a, b, c, d, e⟩
  · decide
  · cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-! ## E1 for the TYPE records -/

theorem ciWords_of_kind1 {c : CInfoH} (h : F1.Decl.ciKind c = 1) : F1.Decl.ciWords c = 4 := by
  cases c <;> simp_all [F1.Decl.ciKind, F1.Decl.ciWords]

theorem membersAt_get {ws : List (BitVec 64)} {top : Nat} : ∀ (bl : List CInfoH) (p i : Nat) (hi : i < bl.length),
    F1.Decl.MembersAt ws top p bl → (∀ j (hj : j < i), F1.Decl.ciKind (bl[j]'(by omega)) = 1) →
    F1.Decl.MemberAt ws top (p + 4 * i) bl[i] ∧ 4 * i + 4 ≤ F1.Decl.membersWords bl
  | [], _, _, hi, _, _ => absurd hi (by simp)
  | c :: bl, p, 0, _, h, _ => by
      refine ⟨by simpa using h.1, ?_⟩
      simp only [F1.Decl.membersWords]
      have : 4 ≤ F1.Decl.ciWords c := by cases c <;> simp [F1.Decl.ciWords]
      omega
  | c :: bl, p, i+1, hi, h, hk => by
      have h4 : F1.Decl.ciWords c = 4 := ciWords_of_kind1 (hk 0 (by omega))
      have := membersAt_get bl (p + F1.Decl.ciWords c) i (by simp at hi; omega) h.2
        (fun j hj => hk (j+1) (by omega))
      rw [h4] at this
      refine ⟨by simpa [show p + 4 + 4 * i = p + 4 * (i + 1) by omega] using this.1, ?_⟩
      simp only [F1.Decl.membersWords, h4]
      omega

/-- The header's three counts are `BlockAt`'s. -/
theorem blockAt_counts {x : RbA} (h : F1.Decl.BlockAt x.b.bw x.b.top x.o x.block) :
    x.block.length = x.nT + x.nC + x.nR ∧
    (∀ i (hi : i < x.block.length), F1.Decl.ciKind x.block[i] =
      if i < x.nT then 1 else if i < x.nT + x.nC then 2 else 3) ∧
    x.o + 1 + F1.Decl.membersWords x.block ≤ x.b.top ∧ F1.Decl.MembersAt x.b.bw x.b.top (x.o + 1) x.block := by
  obtain ⟨nT, nC, nR, h1, h2, h3, hl, hw, hk, htop, hm⟩ := h
  have eT : x.nT = nT := by simp only [RbA.nT, RbA.hw, hw]; omega
  have eC : x.nC = nC := by simp only [RbA.nC, RbA.hw, hw]; omega
  have eR : x.nR = nR := by simp only [RbA.nR, RbA.hw, hw]; omega
  rw [eT, eC, eR]
  exact ⟨hl, hk, htop, hm⟩

/-- **TYPE record `i < nT`**: an `indInfo` at word `o + 1 + 4 i`, its four words below `top`. -/
theorem type_rec {x : RbA} (h : F1.Decl.BlockAt x.b.bw x.b.top x.o x.block) {i : Nat} (hi : i < x.nT) :
    ∃ cv caps, x.block[i]? = some (.indInfo cv caps) ∧
      F1.Decl.MemberAt x.b.bw x.b.top (x.o + 1 + 4 * i) (.indInfo cv caps) ∧ x.o + 1 + 4 * i + 4 ≤ x.b.top := by
  obtain ⟨hl, hk, htop, hm⟩ := blockAt_counts h
  have hil : i < x.block.length := by omega
  have hkind : ∀ j (hj : j < i), F1.Decl.ciKind (x.block[j]'(by omega)) = 1 := by
    intro j hj; rw [hk j (by omega)]; simp [show j < x.nT by omega]
  obtain ⟨hma, hmw⟩ := membersAt_get x.block (x.o + 1) i hil hm hkind
  have hki := hk i hil
  simp only [hi, if_true] at hki
  revert hma hki
  rw [List.getElem?_eq_getElem hil]
  cases x.block[i] with
  | indInfo cv caps => intro hma _; exact ⟨cv, caps, rfl, hma, by omega⟩
  | _ => intro _ hki; simp [F1.Decl.ciKind] at hki

/-- The kinds of the records before `nT` are TYPE. -/
theorem kinds_lt {x : RbA} (h : F1.Decl.BlockAt x.b.bw x.b.top x.o x.block) {m : Nat} (hm : m < x.nT) :
    ∀ j (hj : j < x.block.length), j ≤ m → F1.Decl.ciKind x.block[j] = 1 := by
  obtain ⟨hl, hk, -, -⟩ := blockAt_counts h
  intro j hj hjm
  rw [hk j hj]; simp [show j < x.nT by omega]

/-- The flags of TYPE record `m` when the records up to `m` are TYPEs. -/
theorem flagRecs_get : ∀ (block : List CInfoH) (m : Nat) (cv : CValH) (caps : IndCapsH),
    (∀ j (hj : j < block.length), j ≤ m → F1.Decl.ciKind block[j] = 1) →
    block[m]? = some (.indInfo cv caps) → (blockFlagRecs block)[m]? = some caps.flags
  | [], _, _, _, _, h => by simp at h
  | c :: rest, m, cv, caps, hk, h => by
    have hc : F1.Decl.ciKind c = 1 := hk 0 (by simp) (Nat.zero_le _)
    cases c with
    | indInfo cv' caps' =>
      cases m with
      | zero => simp at h; obtain ⟨-, rfl⟩ := h; simp [blockFlagRecs]
      | succ k =>
        simp only [blockFlagRecs, List.getElem?_cons_succ]
        exact flagRecs_get rest k cv caps (fun j hj hjk => by
          have := hk (j + 1) (by simp; omega) (by omega); simpa using this) (by simpa using h)
    | _ => simp [F1.Decl.ciKind] at hc

theorem cvTs_get : ∀ (block : List CInfoH) (m : Nat) (cv : CValH),
    (parts block).1[m]? = some cv → ∃ caps, block[m]? = some (.indInfo cv caps)
  | [], m, cv, h => by simp [parts, blockSplit, blockSplitCtors, blockSplitRecs] at h
  | c :: rest, m, cv, h => by
    cases c with
    | indInfo cvT caps =>
      cases hq : blockSplit rest with
      | none => simp [parts, blockSplit, hq] at h
      | some q =>
        have hp : (parts (CInfoH.indInfo cvT caps :: rest)).1 = cvT :: q.1 := by simp [parts, blockSplit, hq]
        rw [hp] at h
        cases m with
        | zero => simp at h; subst h; exact ⟨caps, rfl⟩
        | succ k =>
          simp only [List.getElem?_cons_succ] at h ⊢
          exact cvTs_get rest k cv (by simp only [parts, hq, Option.getD_some]; exact h)
    | _ =>
      exfalso
      revert h
      simp only [parts, blockSplit]
      split <;> simp

/-! ## Handles below `2^32` -/

theorem words_e_ge (w : NodeE) : 3 ≤ (Node.e w).words := by
  cases w <;> simp only [Node.words] <;> (try split) <;> omega

theorem entry_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
  unfold Store.viewE? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    cases ent.node <;> simp

/-- A live expression handle of a well-formed store an arena stands for is below `2^32`. -/
theorem lt32_of_liveE {st : Store} (hwf : st.WF) {h : Handle}
    (hl : LiveE st h) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  obtain ⟨_, h2⟩ := hwf.span h ent he
  rw [hn] at h2
  have h3 := words_e_ge v
  have hcap := hwf.cap_le
  have htop := hwf.top_le
  simp only [Handle] at *
  omega

def msEntry (D B : List (BitVec 64)) (r11 : BitVec 64) : List (BitVec 64) :=
  let n := BitVec.setWidth 32 (B.getD 1 0#64 >>> 0)
  let t := BitVec.setWidth 32 (B.getD 2 0#64 >>> 0)
  let D2 := D.set 0 (putW ((D.set 0 (putW (D.getD 0 0#64) 0 .W32 n)).getD 0 0#64) 4 .W32 t)
  let D3 := D2.set 1 (putW (D2.getD 1 0#64) 0 .W32 t)
  let D4 := D3.set 3 (r11 + BitVec.setWidth 64 (BitVec.setWidth 32 (B.getD 1 0#64 >>> 32)) * 8#64)
  D4.set 4 (BitVec.setWidth 64 (BitVec.setWidth 32 (B.getD 0 0#64 >>> 0) &&& 16128#32))

theorem msEntry_len (D B : List (BitVec 64)) (r : BitVec 64) : (msEntry D B r).length = D.length := by
  simp [msEntry]

theorem msEntry_get {D B : List (BitVec 64)} {r : BitVec 64} (hD : 5 ≤ D.length) :
    (msEntry D B r).getD 0 0#64 = putW (putW (D.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 (B.getD 1 0#64 >>> 0))) 4
      .W32 (BitVec.setWidth 32 (B.getD 2 0#64 >>> 0)) ∧
    (msEntry D B r).getD 1 0#64 = putW (D.getD 1 0#64) 0 .W32 (BitVec.setWidth 32 (B.getD 2 0#64 >>> 0)) ∧
    (msEntry D B r).getD 3 0#64 = r + BitVec.setWidth 64 (BitVec.setWidth 32 (B.getD 1 0#64 >>> 32)) * 8#64 ∧
    (msEntry D B r).getD 4 0#64 =
      BitVec.setWidth 64 (BitVec.setWidth 32 (B.getD 0 0#64 >>> 0) &&& 16128#32) := by
  simp only [msEntry, List.getD_eq_getElem?_getD, List.getElem?_set]
  simp [show 0 < D.length by omega, show 1 < D.length by omega, show 3 < D.length by omega,
    show 4 < D.length by omega]

section Ms

variable {T : TierI} (a : IArgs T RbA)

/-- The entries before `m` stay written when entry `m` is replaced. -/
theorem msW_old {mw E : List (BitVec 64)} {mi i : Nat} {cv : CValH} (hmw : 5 * mi ≤ mw.length) (hi : i < mi)
    (h : MsW a mw i cv) : MsW a (mw.take (5 * mi) ++ E) i cv := by
  have g : ∀ j, j < 5 * mi → (mw.take (5 * mi) ++ E).getD j 0#64 = mw.getD j 0#64 :=
    fun j hj => take_append_getD hj hmw
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [lo32, hi32] at h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [lo32]; rw [g _ (by omega)]; exact h1
  · simp only [hi32]; rw [g _ (by omega)]; exact h2
  · simp only [lo32]; rw [g _ (by omega)]; exact h3
  · rw [g _ (by omega)]; exact h4
  · rw [g _ (by omega)]; exact h5

theorem msW_new {mw : List (BitVec 64)} {mi : Nat} {cv : CValH} {caps : IndCapsH} {r11 : BitVec 64}
    (h11 : r11 = a.a.b.bb) (hty32 : cv.type < 2 ^ 32)
    (hmat : F1.Decl.MemberAt a.a.b.bw a.a.b.top (a.a.o + 1 + 4 * mi) (.indInfo cv caps))
    (hfl : tyFlags a.a.block mi = caps.flags) (hmw : 5 * mi + 5 ≤ mw.length) :
    MsW a (mw.take (5 * mi) ++ msEntry (mw.drop (5 * mi)) (a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) r11) mi cv := by
  obtain ⟨hw0, -, ⟨hn, hlps, hty⟩, -⟩ := hmat
  have hD : 5 ≤ (mw.drop (5 * mi)).length := by simp; omega
  obtain ⟨e0, e1, e3, e4⟩ := msEntry_get (B := a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) (r := r11) hD
  have hmw' : 5 * mi ≤ mw.length := by omega
  have g0 := take_append_getD_r (E := msEntry (mw.drop (5 * mi)) (a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) r11) 0 hmw'
  have g1 := take_append_getD_r (E := msEntry (mw.drop (5 * mi)) (a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) r11) 1 hmw'
  have g3 := take_append_getD_r (E := msEntry (mw.drop (5 * mi)) (a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) r11) 3 hmw'
  have g4 := take_append_getD_r (E := msEntry (mw.drop (5 * mi)) (a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) r11) 4 hmw'
  simp only [Nat.add_zero] at g0
  simp only [drop_getD, Nat.add_zero] at e0 e1 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [lo32]; rw [g0, e0]
    rw [BitVec.toNat_setWidth, putW_hi4_lo, putW_lo0, BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
    exact hn
  · simp only [hi32]; rw [g0, e0]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, putW_hi4_hi,
      BitVec.toNat_setWidth, BitVec.ushiftRight_zero, ← hty]
    exact Nat.mod_eq_of_lt (hty ▸ hty32)
  · simp only [lo32]; rw [g1, e1]
    rw [BitVec.toNat_setWidth, putW_lo0, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, ← hty]
    exact Nat.mod_eq_of_lt (hty ▸ hty32)
  · rw [g3, e3]
    exact ⟨_, by rw [h11, lps_addr], hlps⟩
  · rw [g4, e4, hfl]
    have hfb := flagBits_lt caps.flags
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.ushiftRight_zero, hw0]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 1 + F1.Decl.flagBits caps.flags < 2 ^ 32), flags_mask]
    exact Nat.mod_eq_of_lt (by omega)

end Ms

section RMs

variable [XHost] {T : TierI} {nd : Nat}

set_option maxHeartbeats 8000000 in
theorem r_ms {kk : Nat} (hk : XInfixAt RbCode.code kk) (a : IArgs T RbA) (R : SepProp) (ra : Int64)
    (t : MachineData) (mi : Nat) (w : W T) :
    (cuts T nd a R ra t).Region ((readBlockIC T nd).Outcome 0 a R ra t) (.ms mi w) := by
  xenter hk
  have hfx := hpre.toFx
  obtain ⟨hargs, hacc0⟩ := hfx.ent
  obtain ⟨-, -, ⟨⟨-, -, -, -, hblk, htopl, hnw, hlive⟩, -⟩, hrep, -⟩ := hargs
  obtain ⟨-, hroomacc, ⟨hbacc, -⟩, -⟩ := hacc0
  have hnT0 := hfx.nT0
  have hle := hpre.le
  obtain ⟨-, -, -, -, htopT⟩ := type_rec hblk (i := a.a.nT - 1) (by omega)
  have hp : a.a.o + 1 + 4 * mi ≤ a.a.b.bw.length := by omega
  have hrsi : s.regs.rsi.toBitVec = a.a.b.bb + BitVec.ofNat 64 (8 * (a.a.o + 1 + 4 * mi)) := by
    rw [hpre.rsi]; simp only [typeA, RbA.a]; rw [add_ofNat]; congr 2; omega
  have hrdi : s.regs.rdi.toBitVec = msA a + BitVec.ofNat 64 (8 * (5 * mi)) := by
    rw [hpre.rdi]; congr 2; omega
  have hmwl : w.mw.length = 5 * a.a.nT := hpre.ms.1
  simp only [MemL, Frm, Core, RecsM, rbSig, Blk.cells, IbList] at hmem ⊢
  rw [← words_joinRO a.a.b.bb a.a.b.bw (a.a.o + 1 + 4 * mi) hp, ← hrsi,
    ← words_join (msA a) w.mw (5 * mi) (by omega), ← hrdi,
    show X86WP.Heap.pointsToWords32 (nmA a) w.nw = X86WP.Heap.pointsToWords32 s.regs.r8.toBitVec w.nw by
      rw [hpre.r8]] at hmem ⊢
  have hfit := hfx.fit
  have hroom := hfx.room.le2
  have hnT16 : a.a.nT < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hrcxN : s.regs.rcx.toBitVec.toNat = mi := by
    rw [hpre.rcx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hr9N : s.regs.r9.toBitVec.toNat = a.a.nT := by
    rw [hpre.r9, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnwl : w.nw.length = a.a.nT := hpre.nm.1
  have hr8 := hpre.r8
  have hr11 := hpre.r11
  have hr8o : s.regs.r8.toBitVec = a.rt + BitVec.ofNat 64 (72 + 40 * a.a.nT + 24 * a.a.nC + 48 * a.a.nR) := hr8
  have hrdio : s.regs.rdi.toBitVec = a.rt + BitVec.ofNat 64 (72 + 40 * mi) := by
    rw [hrdi]; simp only [msA]; rw [add_ofNat]; congr 2; omega
  have hr8 := hpre.r8
  have hround : 4 * a.a.nT ≤ round8 (4 * a.a.nT) := by unfold round8; omega
  have hWr := hroomacc.2.2.2
  xstep 3
  ·
    have hge : mi = a.a.nT := by
      have h' : s.regs.rcx.toBitVec.ult s.regs.r9.toBitVec = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, hrcxN, hr9N] at h'
      omega
    xcut (.msEnd w)
    · refine
        { toFx := { hfx with }, r10 := ?_, rbx := hpre.rbx, rbp := hpre.rbp, r13 := hpre.r13, hdr := hpre.hdr,
          ms := ?_, nm := ?_ }
      · show s.regs.r10.toBitVec = presW T a
        rw [hpre.r10, presW, hge]
      · rw [← hge]; exact hpre.ms
      · rw [← hge]; exact hpre.nm
    · rw [hrsi, hrdi, hr8, words_joinRO a.a.b.bb a.a.b.bw (a.a.o + 1 + 4 * mi) hp,
        words_join (msA a) w.mw (5 * mi) (by omega)] at hm
      simp only [MemL, Frm, Core, RecsM, rbSig, Blk.cells, IbList]
      xsep hm
    · show 13 * ph < 14 * ph + (a.a.nT - mi)
      simp only [ph]; omega
  · have hlt : mi < a.a.nT := by
      have h' : s.regs.rcx.toBitVec.ult s.regs.r9.toBitVec = true := by assumption
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.lt_def, hrcxN, hr9N] at h'
      exact h'
    obtain ⟨cv, caps, hget, hmat, hp4⟩ := type_rec hblk hlt
    have hR : RdOK s.regs.rsi.toBitVec 32 := by rw [hrsi]; exact hbacc.sub _ 32 (by omega)
    have hW : WrOK s.regs.rdi.toBitVec 40 := by rw [hrdio]; exact hWr.sub _ 40 (by omega)
    have hRd : RdOK s.regs.rdi.toBitVec 40 := RdOK.of_wr hW
    have hW8 : WrOK s.regs.r8.toBitVec (4 * a.a.nT) := by rw [hr8o]; exact hWr.sub _ _ (by omega)
    have hR8 : RdOK s.regs.r8.toBitVec (4 * a.a.nT) := RdOK.of_wr hW8
    have hdl : (a.a.b.bw.drop (a.a.o + 1 + 4 * mi)).length = a.a.b.bw.length - (a.a.o + 1 + 4 * mi) :=
      List.length_drop
    have hdl2 : (w.mw.drop (5 * mi)).length = 5 * a.a.nT - 5 * mi := by rw [List.length_drop, hmwl]
    have hwf : a.σ.store.WF := hrep.1.wf
    have hmem' := List.mem_of_getElem? hget
    have hty32 : cv.type < 2 ^ 32 := lt32_of_liveE hwf (hlive.cv _ hmem').1.2
    have hfr := flagRecs_get a.a.block mi cv caps (kinds_lt hblk hlt) hget
    have hfl : tyFlags a.a.block mi = caps.flags := by
      simp only [tyFlags, List.getD_eq_getElem?_getD, hfr, Option.getD_some]
    have hw0 := hmat.1
    have hn := hmat.2.2.1.1
    have hmw5 : 5 * mi + 5 ≤ w.mw.length := by omega
    refine wpS_rd (rdRO32 (ws := a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) 8 1 0 (by xent) (by decide) (by decide) (by omega)) (fun _ => ?_)
    xstep 1
    refine wpS_wr (wr_lo32 (a := s.regs.rdi.toBitVec) (ws := w.mw.drop (5 * mi))
      (BitVec.setWidth 32 ((a.a.b.bw.drop (a.a.o + 1 + 4 * mi)).getD 1 0#64 >>> 0)) (by xent) (by omega)) (fun _ => ?_)
    xstep 2
    refine wpS_rd (rdRO32 (ws := a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) 16 2 0 (by xent) (by decide) (by decide) (by omega)) (fun _ => ?_)
    xstep 3
    refine wpS_rd (rdRO32 (ws := a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) 12 1 32 (by xent) (by decide) (by decide) (by omega)) (fun _ => ?_)
    xstep 3
    refine wpS_rd (rdRO32_0 (ws := a.a.b.bw.drop (a.a.o + 1 + 4 * mi)) (by xent) (by omega)) (fun _ => ?_)
    xrun hk
    xcut (.ms (mi + 1) { w with
      mw := w.mw.take (5 * mi) ++ msEntry (w.mw.drop (5 * mi)) (a.a.b.bw.drop (a.a.o + 1 + 4 * mi))
        s.regs.r11.toBitVec
      nw := w.nw.set mi (BitVec.setWidth 32 ((a.a.b.bw.drop (a.a.o + 1 + 4 * mi)).getD 1 0#64 >>> 0)) })
    ·
      have hle1 : mi + 1 ≤ a.a.nT := by omega
      refine
        { toFx := { hfx with }, le := hle1, rcx := ?_, rsi := ?_, rdi := ?_, r8 := hpre.r8, r9 := hpre.r9,
          r10 := ?_, r11 := hpre.r11, rbx := hpre.rbx, rbp := hpre.rbp, r12 := hpre.r12, r13 := hpre.r13,
          hdr := hpre.hdr, ms := ?_, nm := ?_ }
      · show s.regs.rcx.toBitVec + 1#64 = BitVec.ofNat 64 (mi + 1)
        rw [hpre.rcx, BitVec.ofNat_add_ofNat]
      · show s.regs.rsi.toBitVec + 32#64 = typeA a (mi + 1)
        rw [hpre.rsi]; simp only [typeA]; rw [add_ofNat]; congr 2
      · show s.regs.rdi.toBitVec + 40#64 = msA a + BitVec.ofNat 64 (40 * (mi + 1))
        rw [hpre.rdi, add_ofNat]; congr 2
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r10.toBitVec &&&
            (BitVec.setWidth 32 ((a.a.b.bw.drop (a.a.o + 1 + 4 * mi)).getD 0 0#64 >>> 0) &&& 16128#32)) =
          BitVec.ofNat 64 (if presUpTo a.a.block (mi + 1) then 256 else 0)
        have hpres : presUpTo a.a.block (mi + 1) = (presUpTo a.a.block mi && caps.flags.isSome) := by
          unfold presUpTo
          rw [List.take_succ, hfr]
          simp [List.all_append]
        have hfb := flagBits_lt caps.flags
        apply BitVec.eq_of_toNat_eq
        rw [hpre.r10, hpres]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.ushiftRight_zero,
          drop_getD, Nat.add_zero, hw0]
        rw [Nat.mod_eq_of_lt (by omega : 1 + F1.Decl.flagBits caps.flags < 2 ^ 32),
          show (16128 : Nat) % 2 ^ 32 = 16128 from rfl, flags_mask]
        cases presUpTo a.a.block mi
        · simp
        · simp only [if_true, Bool.true_and]
          rw [show (256 : Nat) % 2 ^ 64 % 2 ^ 32 = 256 from rfl, and256_flagBits]
      · refine ⟨by simp [msEntry_len]; omega, ?_⟩
        intro m' cv' hm' hcv'
        by_cases hlt' : m' < mi
        · exact msW_old a (by omega) hlt' (hpre.ms.2 m' cv' hlt' hcv')
        · have he : m' = mi := by omega
          subst he
          obtain ⟨caps', hget'⟩ := cvTs_get a.a.block m' cv' hcv'
          rw [hget] at hget'
          cases hget'
          exact msW_new a hpre.r11 hty32 hmat hfl hmw5
      · refine ⟨by simp [hnwl], ?_⟩
        intro m' cv' hm' hcv'
        by_cases hlt' : m' < mi
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
          exact hpre.nm.2 m' cv' hlt' hcv'
        · have he : m' = mi := by omega
          subst he
          obtain ⟨caps', hget'⟩ := cvTs_get a.a.block m' cv' hcv'
          rw [hget] at hget'
          cases hget'
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some,
            BitVec.toNat_setWidth, BitVec.ushiftRight_zero, drop_getD]
          exact hn
    ·
      rw [hrcxN, hrsi, hrdi, hr8, words_joinRO a.a.b.bb a.a.b.bw (a.a.o + 1 + 4 * mi) hp] at hm
      simp only [MemL, Frm, Core, RecsM, rbSig, Blk.cells, IbList]
      rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take,
        Nat.min_eq_left (by omega : 5 * mi ≤ w.mw.length)]
      simp only [msEntry]
      xsep hm
    · show 14 * ph + (a.a.nT - (mi + 1)) < 14 * ph + (a.a.nT - mi)
      omega

end RMs

end ConLecheX86.F2.Prove.F11.Blk.RbLoops

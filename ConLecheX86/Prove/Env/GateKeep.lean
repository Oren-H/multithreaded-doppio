import ConLecheX86.Prove.Env.Frame

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvRep CRecOK KindAt crecSize kindOf c5Of u32At tableWords listWords AgreeBelow)

namespace ConLecheX86.Prove.Env.Laid

/-- Word agreement on `[lo, hi)`. -/
def WAgree (ws ws' : List (BitVec 64)) (lo hi : Nat) : Prop := ∀ q, lo ≤ q → q < hi → ws'.getD q 0 = ws.getD q 0

theorem WAgree.mono {ws ws' : List (BitVec 64)} {lo hi lo' hi' : Nat} (h : WAgree ws ws' lo hi)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : WAgree ws ws' lo' hi' :=
  fun q hq1 hq2 => h q (by omega) (by omega)

def TileAgree (ws ws' : List (BitVec 64)) (o : Nat) : Prop :=
  WAgree ws ws' o (o + 2) ∧ WAgree ws ws' (o + 4) (o + crecSize ws o) ∧ WAgree ws ws' 0 1

theorem TileAgree.of_whole {ws ws' : List (BitVec 64)} {o : Nat}
    (h : WAgree ws ws' o (o + crecSize ws o)) (h0 : WAgree ws ws' 0 1) (h6 : 6 ≤ crecSize ws o) :
    TileAgree ws ws' o :=
  ⟨fun q h1 h2 => h q h1 (by omega), fun q h1 h2 => h q (by omega) h2, h0⟩

theorem InTile.agree {ws ws' : List (BitVec 64)} {o p n : Nat} (ht : InTile ws o p n) (ha : TileAgree ws ws' o) :
    WAgree ws ws' p (p + n) := by
  intro q h1 h2
  rcases ht with h | ⟨hp, hn⟩ | ⟨hp, hn⟩
  · omega
  · exact ha.2.2 q (by omega) (by omega)
  · exact ha.2.1 q (by omega) (by omega)

theorem TileAgree.hdr {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o) (h6 : 6 ≤ crecSize ws o)
    (d : Nat) (hd : d < 2 ∨ (4 ≤ d ∧ d < 6)) : ws'.getD (o + d) 0 = ws.getD (o + d) 0 := by
  rcases hd with hd | hd
  · exact ha.1 (o + d) (by omega) (by omega)
  · exact ha.2.1 (o + d) (by omega) (by omega)

theorem crecSize_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o) (h6 : 6 ≤ crecSize ws o) :
    crecSize ws' o = crecSize ws o := by
  unfold crecSize; have := ha.hdr h6 0 (by omega); simp only [Nat.add_zero] at this; rw [this]

theorem fire_parts_of {ws ws' : List (BitVec 64)} {o : Nat} (hb : fireBase ws' o = fireBase ws o)
    (key : ∀ q, (fireExtent ws o).1 ≤ q → q < (fireExtent ws o).1 + (fireExtent ws o).2 →
      ws'.getD q 0 = ws.getD q 0) :
    fireLv ws' o = fireLv ws o ∧ firePin ws' o = firePin ws o ∧ fireKind ws' o = fireKind ws o ∧
      (fireKind ws o = 1 → u32At ws' (firePin ws o) 0 = u32At ws (firePin ws o) 0) := by
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  have hpos := fireExtent_pos ws o
  have h0 : ws'.getD (fireBase ws o) 0 = ws.getD (fireBase ws o) 0 := key (fireBase ws o) (by omega) (by omega)
  have hl : fireLv ws' o = fireLv ws o := by unfold fireLv; rw [hb, h0]
  have hp : firePin ws' o = firePin ws o := by unfold firePin; rw [hb, hl]
  have hk : fireKind ws' o = fireKind ws o := by unfold fireKind; rw [hb, h0]
  refine ⟨hl, hp, hk, fun h1 => ?_⟩
  have hext := fireExtent_one h1
  have hpq : fireBase ws o < firePin ws o := by simp only [firePin]; omega
  unfold u32At
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero]
  rw [key (firePin ws o) (by omega) (by omega)]

theorem fireExtent_of {ws ws' : List (BitVec 64)} {o : Nat} (hb : fireBase ws' o = fireBase ws o)
    (key : ∀ q, (fireExtent ws o).1 ≤ q → q < (fireExtent ws o).1 + (fireExtent ws o).2 →
      ws'.getD q 0 = ws.getD q 0) :
    fireExtent ws' o = fireExtent ws o := by
  obtain ⟨hl, hp, hk, hu⟩ := fire_parts_of hb key
  unfold fireExtent
  rw [hb, hk, hp, hl]
  by_cases h1 : fireKind ws o = 1
  · rw [if_pos h1, if_pos h1, hu h1]
  · rw [if_neg h1, if_neg h1]

/-- The words of the by-position fire record are the tile's when its extent lies in the tile. -/
theorem fire_words {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (hin : InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) :
    ∀ q, (fireExtent ws o).1 ≤ q → q < (fireExtent ws o).1 + (fireExtent ws o).2 →
      ws'.getD q 0 = ws.getD q 0 := by
  intro q h1 h2
  rcases hin with h | ⟨hp, hn⟩ | ⟨hp, hn⟩
  · omega
  · exact ha.2.2 q (by omega) (by omega)
  · exact ha.2.1 q (by omega) (by omega)

theorem fireBase_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) : fireBase ws' o = fireBase ws o := by
  have w4 := ha.hdr h6 4 (by omega)
  simp only [fireBase, rulesExtent, w4]

theorem fire_parts_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) (hin : InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) :
    fireLv ws' o = fireLv ws o ∧ firePin ws' o = firePin ws o ∧ fireKind ws' o = fireKind ws o ∧
      (fireKind ws o = 1 → u32At ws' (firePin ws o) 0 = u32At ws (firePin ws o) 0) :=
  fire_parts_of (fireBase_frame ha h6) (fire_words ha hin)

theorem fireExtent_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) (hin : InTile ws o (fireExtent ws o).1 (fireExtent ws o).2) :
    fireExtent ws' o = fireExtent ws o :=
  fireExtent_of (fireBase_frame ha h6) (fire_words ha hin)

/-- **Whether the text walks the fire record is read in the header** (word 4 and the size word). -/
theorem fireWalked_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o)
    (h6 : 6 ≤ crecSize ws o) : FireWalked ws' o ↔ FireWalked ws o := by
  have w4 := ha.hdr h6 4 (by omega)
  unfold FireWalked
  rw [w4, fireBase_frame ha h6, crecSize_frame ha h6]

/-- **The runs of a record are read in its tile**: their first words are header words or words inside the
tail before them, and their lengths are the view's or words in the tile. -/
theorem tailRuns_frame {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ht : TailsIn ws o c)
    (ha : TileAgree ws ws' o) : tailRuns ws' o c = tailRuns ws o c := by
  have h6 := ht.1
  have w1 := ha.hdr h6 1 (by omega)
  have w4 := ha.hdr h6 4 (by omega)
  have w5 := ha.hdr h6 5 (by omega)
  have hc5 : c5Of ws' o = c5Of ws o := by unfold c5Of; rw [w5]
  have kt := ht.2.2.1
  cases c with
  | indInfo v caps =>
    simp only [KTails] at kt
    have wt : (if c5Of ws o = 0 then 0 else tableWords (fld (ws'.getD (c5Of ws o) 0) 32 32)) =
        (if c5Of ws o = 0 then 0 else tableWords (fld (ws.getD (c5Of ws o) 0) 32 32)) := by
      by_cases h5 : c5Of ws o = 0
      · rw [if_pos h5, if_pos h5]
      · rw [if_neg h5, if_neg h5]
        rcases kt.2.2 h5 with h | ⟨hp, _⟩ | ⟨hp, hn⟩
        · unfold tableWords at h; omega
        · exact absurd hp h5
        · rw [ha.2.1 (c5Of ws o) (by omega) (by unfold tableWords at hn; omega)]
    unfold tailRuns
    rw [w1, w4, hc5, wt]
  | recInfo v mI rP isK rules =>
    simp only [KTails] at kt
    have hfw := fireWalked_frame ha h6
    have wf : (if FireWalked ws' o then (⟨(fireExtent ws' o).1, (fireExtent ws' o).2, true⟩ : TRun)
          else ⟨0, 0, false⟩) =
        (if FireWalked ws o then (⟨(fireExtent ws o).1, (fireExtent ws o).2, true⟩ : TRun)
          else ⟨0, 0, false⟩) := by
      by_cases hne : FireWalked ws o
      · rw [if_pos (hfw.mpr hne), if_pos hne, fireExtent_frame ha h6 (kt.2.2.1 hne)]
      · rw [if_neg (fun h => hne (hfw.mp h)), if_neg hne]
    unfold tailRuns
    rw [w1, w4, wf]
  | axiomInfo v => unfold tailRuns; rw [w1]
  | defnInfo v x hint => unfold tailRuns; rw [w1]
  | thmInfo v => unfold tailRuns; rw [w1]
  | ctorInfo v nP nF T => unfold tailRuns; rw [w1]

/-- The tails stay in the tile when the tile's words do not move. -/
theorem TailsIn.frame {ws ws' : List (BitVec 64)} {o : Nat} {c : CInfoH} (ht : TailsIn ws o c)
    (ha : TileAgree ws ws' o) : TailsIn ws' o c := by
  have h6 := ht.1
  have hs := crecSize_frame ha h6
  have w1 := ha.hdr h6 1 (by omega)
  have w4 := ha.hdr h6 4 (by omega)
  have w5 := ha.hdr h6 5 (by omega)
  have hc5 : c5Of ws' o = c5Of ws o := by unfold c5Of; rw [w5]
  have iT : ∀ p n, InTile ws o p n → InTile ws' o p n := fun p n h => by unfold InTile at h ⊢; rw [hs]; exact h
  refine ⟨by rw [hs]; exact h6, by rw [w1]; exact iT _ _ ht.2.1, ?_,
    by unfold TailsApart; rw [tailRuns_frame ht ha]; exact ht.2.2.2⟩
  have kt := ht.2.2.1
  cases c with
  | indInfo v caps =>
    simp only [KTails] at kt ⊢
    rw [w4, hc5]
    refine ⟨iT _ _ kt.1, iT _ _ kt.2.1, fun hne => ?_⟩
    have hin := kt.2.2 hne
    rcases hin with h | ⟨hp, _⟩ | ⟨hp, hn⟩
    · unfold tableWords at h; omega
    · exact absurd hp hne
    · have wc := ha.2.1 (c5Of ws o) (by omega) (by unfold tableWords at hn; omega)
      rw [wc]; exact iT _ _ (Or.inr (Or.inr ⟨hp, hn⟩))
  | recInfo v mI rP isK rules =>
    have hfw := fireWalked_frame ha h6
    simp only [KTails] at kt ⊢
    rw [w4, hfw]
    refine ⟨iT _ _ kt.1, fun i hi => ?_, fun hne => ?_, fun hp => ?_⟩
    · have hrun := kt.1.agree ha
      have wr := hrun (fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) (by omega) (by omega)
      rw [wr]; exact iT _ _ (kt.2.1 i hi)
    · rw [fireExtent_frame ha h6 (kt.2.2.1 hne)]
      exact iT _ _ (kt.2.2.1 hne)
    · rw [hs]; exact kt.2.2.2 hp
  | axiomInfo v => trivial
  | defnInfo v x hint => trivial
  | thmInfo v => trivial
  | ctorInfo v nP nF T => trivial

theorem kind_c5_frame {ws ws' : List (BitVec 64)} {o : Nat} (ha : TileAgree ws ws' o) (h6 : 6 ≤ crecSize ws o) :
    kindOf ws' o = kindOf ws o ∧ c5Of ws' o = c5Of ws o := by
  have w0 := ha.hdr h6 0 (by omega)
  have w5 := ha.hdr h6 5 (by omega)
  simp only [Nat.add_zero] at w0
  exact ⟨by unfold kindOf; rw [w0], by unfold c5Of; rw [w5]⟩

/-- The kind byte at `o` is 6 only for a REC row. -/
theorem fire_in_tile {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ht : TailsIn ws o c) (h6 : kindOf ws o = 6) (hne : FireWalked ws o) :
    InTile ws o (fireExtent ws o).1 (fireExtent ws o).2 := by
  have hk := hc.2.2.2.2
  unfold kindOf at h6
  cases c with
  | recInfo v mI rP isK rules =>
    have kt := ht.2.2.1
    simp only [KTails] at kt
    exact kt.2.2.1 hne
  | axiomInfo v => exfalso; simp only [KindAt] at hk; omega
  | defnInfo v w hint => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | thmInfo v => exfalso; simp only [KindAt] at hk; omega
  | indInfo v caps => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | ctorInfo v nP nF T => exfalso; simp only [KindAt] at hk; have := hk.1; omega

theorem rule_word_frame {ws ws' : List (BitVec 64)} {lim o i : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) (h6 : kindOf ws o = 6)
    (hi : i < (rulesExtent ws o).2 / 2) :
    ws'.getD ((rulesExtent ws o).1 + 2 * i + 1) 0 = ws.getD ((rulesExtent ws o).1 + 2 * i + 1) 0 := by
  have hk := hc.2.2.2.2
  unfold kindOf at h6
  cases c with
  | recInfo v mI rP isK rules =>
    have kt := ht.2.2.1
    simp only [KTails] at kt
    simp only [KindAt] at hk
    have hlen := hk.2.2.2.2.1
    simp only [rulesExtent] at hi ⊢
    exact (kt.1.agree ha) _ (by omega) (by omega)
  | axiomInfo v => exfalso; simp only [KindAt] at hk; omega
  | defnInfo v w hint => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | thmInfo v => exfalso; simp only [KindAt] at hk; omega
  | indInfo v caps => exfalso; simp only [KindAt] at hk; have := hk.1; omega
  | ctorInfo v nP nF T => exfalso; simp only [KindAt] at hk; have := hk.1; omega

theorem FireAtW.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : FireAtW ws o)
    (hc : CRecOK ws lim o c) (ht : TailsIn ws o c) (ha : TileAgree ws ws' o) : FireAtW ws' o := by
  have h6 := ht.1
  have hk := (kind_c5_frame ha h6).1
  have w4 := ha.hdr h6 4 (by omega)
  have hre : rulesExtent ws' o = rulesExtent ws o := by simp only [rulesExtent, w4]
  have hfe : (fireExtent ws' o).1 = (fireExtent ws o).1 := fireBase_frame ha h6
  intro h6' i hi
  rw [hk] at h6'
  rw [hre] at hi ⊢
  rw [hfe, rule_word_frame hc ht ha h6' hi]
  exact h h6' i hi

/-- **An old record keeps `FireNamed`** when the words of its tile and word 0 are kept: its kind, its rules'
place and count and whether the text walks the fire record are header words, the fire word by position lies in
the tile (`fire_in_tile`), and a rule's fire word too (`rule_word_frame`). -/
theorem FireNamed.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH}
    (h : FireNamed ws o) (hc : CRecOK ws lim o c) (ht : TailsIn ws o c)
    (ha : TileAgree ws ws' o) : FireNamed ws' o := by
  have h6 := ht.1
  have hk := (kind_c5_frame ha h6).1
  have w4 := ha.hdr h6 4 (by omega)
  have hre : rulesExtent ws' o = rulesExtent ws o := by simp only [rulesExtent, w4]
  have hfb : fireBase ws' o = fireBase ws o := fireBase_frame ha h6
  intro h6' hne
  rw [hk] at h6'
  rw [fireWalked_frame ha h6] at hne
  rw [hre, hfb]
  have hin := fire_in_tile hc ht h6' hne
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  have hp := fireExtent_pos ws o
  have hw : ws'.getD (fireBase ws o) 0 = ws.getD (fireBase ws o) 0 :=
    fire_words ha hin _ (by omega) (by omega)
  rcases h h6' hne with hn | ⟨i, hi, hfi⟩ | hz
  · left; rw [hw]; exact hn
  · right; left
    exact ⟨i, hi, by rw [rule_word_frame hc ht ha h6' hi]; exact hfi⟩
  · right; right; exact hz

theorem FireDead.frame {ws ws' : List (BitVec 64)} {st st' : Store} {lim o : Nat} {c : CInfoH}
    (h : FireDead ws st o) (hc : CRecOK ws lim o c) (ht : TailsIn ws o c) (ha : TileAgree ws ws' o)
    (htop : st.top ≤ st'.top) (hnode : ∀ x, (st.node? x).isSome → (st'.node? x).isSome) :
    FireDead ws' st' o := by
  have h6 := ht.1
  have hk := (kind_c5_frame ha h6).1
  have w4 := ha.hdr h6 4 (by omega)
  have hre : rulesExtent ws' o = rulesExtent ws o := by simp only [rulesExtent, w4]
  have hfb : fireBase ws' o = fireBase ws o := fireBase_frame ha h6
  intro h6' hne hr0
  rw [hk] at h6'
  rw [fireWalked_frame ha h6] at hne
  rw [hre] at hr0
  have hin := fire_in_tile hc ht h6' hne
  have key := fire_words ha hin
  obtain ⟨hl, hp, -, hu⟩ := fire_parts_frame ha h6 hin
  have he1 : (fireExtent ws o).1 = fireBase ws o := rfl
  have hpos := fireExtent_pos ws o
  have hw0 : ws'.getD (fireBase ws o) 0 = ws.getD (fireBase ws o) 0 := key _ (by omega) (by omega)
  have hpb : fireBase ws o < firePin ws o := by simp only [firePin]; omega
  obtain ⟨h1, h2⟩ := h h6' hne hr0
  rw [hfb, hl, hp, hw0]
  refine ⟨fun hk12 i hi => ?_, fun hk1 i hi => ?_⟩
  · have hlt := fireExtent_lv hk12
    have hw : ws'.getD (fireBase ws o + 1 + i / 2) 0 = ws.getD (fireBase ws o + 1 + i / 2) 0 :=
      key _ (by omega) (by simp only [firePin] at hlt; omega)
    have hq : u32At ws' (fireBase ws o + 1) i = u32At ws (fireBase ws o + 1) i := by unfold u32At; rw [hw]
    rw [hq]
    obtain ⟨a, b⟩ := h1 hk12 i hi
    exact ⟨by omega, hnode _ b⟩
  · have hk1' : fireKind ws o = 1 := hk1
    rw [hu hk1'] at hi
    have hext := fireExtent_one hk1'
    have hw : ws'.getD (firePin ws o + (i + 1) / 2) 0 = ws.getD (firePin ws o + (i + 1) / 2) 0 :=
      key _ (by omega) (by omega)
    have hq : u32At ws' (firePin ws o) (i + 1) = u32At ws (firePin ws o) (i + 1) := by unfold u32At; rw [hw]
    rw [hq]
    obtain ⟨a, b⟩ := h2 hk1 i hi
    exact ⟨by omega, hnode _ b⟩

/-- **No zero-rule REC, no obligation**: a record whose kind byte is not 6, or whose rules are not empty. -/
theorem FireDead.of_rules {ws : List (BitVec 64)} {st : Store} {o : Nat}
    (h : kindOf ws o = 6 → (rulesExtent ws o).2 ≠ 0) : FireDead ws st o :=
  fun h6 _ h0 => absurd h0 (h h6)

theorem FireDead.push_new {off : List Nat} {et et' : Nat} {ws0 : List (BitVec 64)}
    (hrz : kindOf ws0 et = 6 → (rulesExtent ws0 et).2 ≠ 0) (h5 : et + 5 ≤ et') :
    ∀ k o, off.length ≤ k → (off ++ [et])[k]? = some o →
      ∀ (ws : List (BitVec 64)) (s : Store), (∀ j, j < et' → ws.getD j 0#64 = ws0.getD j 0#64) →
        FireDead ws s o := by
  intro k o hk ho ws s hw
  rw [List.getElem?_append_right hk] at ho
  cases h : k - off.length with
  | zero =>
    rw [h] at ho; simp only [List.getElem?_cons_zero, Option.some.injEq] at ho; subst ho
    apply FireDead.of_rules
    have w0 := hw et (by omega)
    have w4 := hw (et + 4) (by omega)
    have hk0 : kindOf ws et = kindOf ws0 et := congrArg (fun w => fld w 0 8) w0
    have hr0 : rulesExtent ws et = rulesExtent ws0 et :=
      congrArg (fun w => (fld w 32 32, 2 * fld w 0 32)) w4
    rw [hk0, hr0]; exact hrz
  | succ n => rw [h] at ho; simp at ho

/-- **A record stays laid out** when the words of its tile and word 0 are kept. -/
theorem LaidOut.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : LaidOut ws o c)
    (hc : CRecOK ws lim o c) (ha : TileAgree ws ws' o) : LaidOut ws' o c :=
  ⟨h.1.frame ha, FireAtW.frame h.2.1 hc h.1 ha, FireNamed.frame h.2.2 hc h.1 ha⟩

theorem LaidOut.of_except {ws ws' : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (h : LaidOut ws o c)
    (hc : CRecOK ws lim o c) (hne : ∀ q, q ≠ o + 2 → ws'.getD q 0 = ws.getD q 0) : LaidOut ws' o c :=
  h.frame hc ⟨fun q _ h2 => hne q (by omega), fun q h1 _ => hne q (by omega), fun q _ h2 => hne q (by omega)⟩

/-- **Two constants with the same record shape**: the same kind, the same lengths of the level parameters (and of an
IND's `all` and `ctors`), and a REC's rules with the same fire sizes in order. `LaidOut` reads its constant only
through these (`TailsIn`'s lengths, `KTails`, `tailRuns`), so a renaming of handles (`CInfoH.mapH`, `rowT`) keeps it
(`LaidOut.rename`). -/
def Shape : CInfoH → CInfoH → Prop
  | .axiomInfo v, .axiomInfo v' => v.lps.length = v'.lps.length
  | .defnInfo v _ _, .defnInfo v' _ _ => v.lps.length = v'.lps.length
  | .thmInfo v, .thmInfo v' => v.lps.length = v'.lps.length
  | .ctorInfo v _ _ _, .ctorInfo v' _ _ _ => v.lps.length = v'.lps.length
  | .indInfo v caps, .indInfo v' caps' => v.lps.length = v'.lps.length ∧ caps.all.length = caps'.all.length ∧
      caps.ctors.length = caps'.ctors.length
  | .recInfo v _ _ _ rs, .recInfo v' _ _ _ rs' => v.lps.length = v'.lps.length ∧
      rs.map (fun r => fireWords r.fire) = rs'.map (fun r => fireWords r.fire)
  | _, _ => False

theorem Shape.lps {c c' : CInfoH} (h : Shape c c') : c.cv.lps.length = c'.cv.lps.length := by
  cases c <;> cases c' <;> first | exact False.elim h | exact h | exact And.left h

theorem Shape.runs {c c' : CInfoH} (h : Shape c c') (ws : List (BitVec 64)) (o : Nat) :
    tailRuns ws o c = tailRuns ws o c' := by
  cases c <;> cases c' <;> (try exact False.elim h) <;> simp only [Shape] at h
  all_goals first
    | (simp only [tailRuns, h]; done)
    | (obtain ⟨h1, h2, h3⟩ := h; simp only [tailRuns, h1, h2, h3])
    | (obtain ⟨h1, h2⟩ := h
       have hl : _ := congrArg List.length h2
       simp only [List.length_map] at hl
       simp only [tailRuns, h1, hl])

theorem Shape.ktails {c c' : CInfoH} (h : Shape c c') {ws : List (BitVec 64)} {o : Nat} (hk : KTails ws o c) :
    KTails ws o c' := by
  cases c <;> cases c' <;> (try exact False.elim h) <;> simp only [Shape] at h
  all_goals first
    | trivial
    | (obtain ⟨-, h2, h3⟩ := h; simp only [KTails, ← h2, ← h3] at hk ⊢; exact hk)
    | (obtain ⟨-, h2⟩ := h
       have hl : _ := congrArg List.length h2
       simp only [List.length_map] at hl
       simp only [KTails] at hk ⊢
       obtain ⟨k1, k2, k3, k4⟩ := hk
       refine ⟨hl ▸ k1, fun i hi => ?_, k3, k4⟩
       have hi0 : i < _ := hl ▸ hi
       have he := List.getElem_of_eq h2 (by simpa only [List.length_map] using hi0)
       simp only [List.getElem_map] at he
       rw [← he]; exact k2 i hi0)

theorem LaidOut.rename {ws : List (BitVec 64)} {o : Nat} {c c' : CInfoH} (h : LaidOut ws o c) (hs : Shape c c') :
    LaidOut ws o c' := by
  obtain ⟨⟨h6, hl, hk, hap⟩, hf, hn⟩ := h
  refine ⟨⟨h6, ?_, hs.ktails hk, ?_⟩, hf, hn⟩
  · rw [← hs.lps]; exact hl
  · unfold TailsApart at hap ⊢; rw [← hs.runs]; exact hap

/-- A tile that ends at or below `lim ≥ 1` agrees when every word below `lim` does. -/
theorem tileAgree_of_below {ws ws' : List (BitVec 64)} {o lim : Nat} (ht : o + crecSize ws o ≤ lim)
    (h6 : 6 ≤ crecSize ws o) (h1 : 1 ≤ lim) (hb : AgreeBelow ws ws' lim) : TileAgree ws ws' o :=
  ⟨fun q _ hq => hb q (by omega), fun q _ hq => hb q (by omega), fun q _ hq => hb q (by omega)⟩

/-- **A prefix record of an `EnvRep` lies below the top** (`EnvRep.tile`, and the next offset's header). -/
theorem tile_end {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} (hR : EnvRep st V img e) {k o : Nat}
    (ho : e.off[k]? = some o) : o + crecSize e.ews o ≤ e.et := by
  have ht := hR.tile k o ho
  have hl : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  cases hn : e.off[k + 1]? with
  | none => rw [hn] at ht; simp only [Option.getD_none] at ht; omega
  | some o' =>
    rw [hn] at ht
    simp only [Option.getD_some] at ht
    have hl' : k + 1 < e.off.length := (List.getElem?_eq_some_iff.mp hn).1
    have hc : ∃ c, V.base.consts[k + 1]? = some c := by
      have := hR.off_len
      exact ⟨V.base.consts[k + 1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨c, hc⟩ := hc
    have := (hR.crec (k + 1) c o' hc hn).1
    omega

/-- **Every word below the old top kept: every prefix record stays laid out** (the old records of an install). -/
theorem laid_frame {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} (hR : EnvRep st V img e)
    {ws' : List (BitVec 64)} (hb : AgreeBelow e.ews ws' e.et) {k : Nat} {c : CInfoH} {o : Nat}
    (hc : V.base.consts[k]? = some c) (ho : e.off[k]? = some o) : LaidOut ws' o c :=
  (hR.laid k c o hc ho).frame (hR.crec k c o hc ho) (tileAgree_of_below (tile_end hR ho) (hR.laid k c o hc ho).1.1 hR.et_pos hb)

theorem fireDead_frame {st s s' : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} (hR : EnvRep st V img e)
    {ws' : List (BitVec 64)} (hb : AgreeBelow e.ews ws' e.et) {k : Nat} {c : CInfoH} {o : Nat}
    (hc : V.base.consts[k]? = some c) (ho : e.off[k]? = some o) (hd : FireDead e.ews s o)
    (htop : s.top ≤ s'.top) (hnode : ∀ x, (s.node? x).isSome → (s'.node? x).isSome) : FireDead ws' s' o :=
  hd.frame (hR.crec k c o hc ho) (hR.laid k c o hc ho).1
    (tileAgree_of_below (tile_end hR ho) (hR.laid k c o hc ho).1.1 hR.et_pos hb) htop hnode

end ConLecheX86.Prove.Env.Laid

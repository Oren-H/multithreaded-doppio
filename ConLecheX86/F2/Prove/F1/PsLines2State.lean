import ConLecheX86.F2.Prove.F1.PsLines2Image

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.F2.Prove.F1.PsLines2

open ConLecheX86.Prove.F1 (bytesU line)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_succ digitsN_length HitN)
open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (win8 win8_length map_toBitVec_bytesU bytesU_map_toBitVec
  parse_digitsN)
open ConLecheX86.Prove.F1.Swar (hor wob_toNat map_toNat_lt)

/-- `},"ie":` and a byte. -/
def ieW (d1 : BitVec 8) : BitVec 64 :=
  wordOfBytes .W64 [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8, d1]
/-- `,"fn":` and two bytes. -/
def fnW (d1 d2 : BitVec 8) : BitVec 64 :=
  wordOfBytes .W64 [0x2C#8, 0x22#8, 0x66#8, 0x6E#8, 0x22#8, 0x3A#8, d1, d2]

/-- The eight bytes at `i` of a list, as a load gives them. -/
abbrev win (L : List (BitVec 8)) (i : Nat) : BitVec 64 := wordOfBytes .W64 ((L.drop i).take 8)

/-- The first digit of a number of nine digits. -/
def first9 (v : Nat) : BitVec 8 := ((digitsN 9 v).headD 0).toBitVec

/-- What is known of the next id, without the id before it. -/
inductive MidSt (N : Nat) (r13 : BitVec 64) (off : BitVec 32) (ie fn : BitVec 64) : Prop
  | none (h13 : r13.toNat % 256 = 0) (ho : off = 0#32) (hi : ie = ieW 255#8) (hf : fn = fnW 255#8 255#8)
  | live (n : Nat) (d1 d2 : BitVec 8) (h3 : 3 ≤ n) (h9 : n ≤ 9) (ho : off = BitVec.ofInt 32 ((n : Int) - 8))
      (hi : ie = ieW d1) (hf : fn = fnW d1 d2) (hd : Due n N r13) (h1 : n = 9 → d1 = first9 N)

/-- What is known between two lines. -/
inductive PredSt (N : Nat) (r12 r13 : BitVec 64) (off : BitVec 32) (ie fn : BitVec 64) : Prop
  | none (h12 : r12.toNat % 256 = 0) (h13 : r13.toNat % 256 = 0) (ho : off = 0#32) (hi : ie = ieW 255#8)
      (hf : fn = fnW 255#8 255#8)
  | live (n : Nat) (d1 d2 : BitVec 8) (h3 : 3 ≤ n) (h9 : n ≤ 9) (ho : off = BitVec.ofInt 32 ((n : Int) - 8))
      (hi : ie = ieW d1) (hf : fn = fnW d1 d2) (hd : Due n N r13) (h1 : n = 9 → d1 = first9 N)
      (hN : 1 ≤ N) (hl : Due n (N - 1) r12) (h1' : n = 9 → d1 = first9 (N - 1))

theorem PredSt.mid {N : Nat} {r12 r13 : BitVec 64} {off : BitVec 32} {ie fn : BitVec 64}
    (h : PredSt N r12 r13 off ie fn) : MidSt N r13 off ie fn := by
  cases h with
  | none h12 h13 ho hi hf => exact .none h13 ho hi hf
  | live n d1 d2 h3 h9 ho hi hf hd h1 hN hl h1' => exact .live n d1 d2 h3 h9 ho hi hf hd h1

/-- The state of the entry, and behind four nines. -/
theorem PredSt.reset (N : Nat) : PredSt N 0#64 0#64 0#32 (ieW 255#8) (fnW 255#8 255#8) :=
  .none (by decide) (by decide) rfl rfl rfl

theorem first9_congr {v w : Nat} (h : v / 10 ^ 8 = w / 10 ^ 8) : first9 v = first9 w := by
  unfold first9
  rw [digitsN_succ 8 v, digitsN_succ 8 w, List.headD_cons, List.headD_cons, h]

/-- **One id further** (`ps_lines__step`, `ps_lines__carry`): `r12` takes `r13`, `r13` its next image. -/
theorem MidSt.step {N : Nat} {r13 r' : BitVec 64} {off : BitVec 32} {ie fn : BitVec 64}
    (h : MidSt N r13 off ie fn) (hr : nextImg r13 = some r') : PredSt (N + 1) r13 r' off ie fn := by
  cases h with
  | none h13 ho hi hf => exact .none h13 (by rw [nextImg_low hr]; exact h13) ho hi hf
  | live n d1 d2 h3 h9 ho hi hf hd h1 =>
    refine .live n d1 d2 h3 h9 ho hi hf (hd.next h3 hr) ?_ (by omega) (by simpa using hd) (by simpa using h1)
    intro hn
    subst hn
    rw [h1 rfl]
    exact (first9_congr (hd.first_nine hr)).symm

/-! ## What a hit says -/

theorem wob_inj {l1 l2 : List (BitVec 8)} (h1 : l1.length = 8) (h2 : l2.length = 8)
    (h : wordOfBytes .W64 l1 = wordOfBytes .W64 l2) : l1 = l2 := by
  have h' := congrArg BitVec.toNat h
  rw [wob_toNat _ h1, wob_toNat _ h2] at h'
  have h3 := ConLecheX86.Hand.Prove.F1.PsLinesPredict.hor_inj _ _ (by simp [h1, h2])
    (fun a ha => map_toNat_lt a ha) (fun a ha => map_toNat_lt a ha) h'
  exact (List.map_inj_right (fun x y hxy => BitVec.eq_of_toNat_eq hxy)).1 h3

/-- Byte `k` of a load is byte `k` of the list. -/
theorem byteAt_wob {l : List (BitVec 8)} (hl : l.length = 8) {k : Nat} (hk : k < 8) :
    byteAt (wordOfBytes .W64 l) k = (l[k]'(by omega)).toNat := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
    have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
    unfold byteAt
    rw [wob_toNat _ rfl]
    simp only [List.map_cons, List.map_nil, hor]
    match k, hk with
    | 0, _ => simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega
    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | 2, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | 3, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | 4, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | 5, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | 6, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega
    | 7, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega

theorem byteAt_win {L : List (BitVec 8)} {i k : Nat} (hk : k < 8) (hi : i + 8 ≤ L.length) :
    byteAt (win L i) k = (L[i + k]'(by omega)).toNat := by
  rw [win, byteAt_wob (by simp; omega) hk]
  simp

/-- The digits from the window that ends at the last of them (and, with nine, the first one by itself). -/
theorem img_bytes {L : List (BitVec 8)} {o v n : Nat} {pre : List UInt8} (h3 : 3 ≤ n) (h9 : n ≤ 9)
    (hpre : pre.length = 8 - n) (ho : 5 ≤ o) (hL : o + 9 ≤ L.length) (heq : win L (o + n - 8) = imgW pre n v)
    (hfb : n = 9 → L[o]'(by omega) = first9 v) : bytesU ((L.drop o).take n) = digitsN n v := by
  have hX : (L.drop (o + n - 8)).take 8 = (win8 pre n v).map UInt8.toBitVec :=
    wob_inj (by simp; omega) (by rw [List.length_map, win8_length hpre]) heq
  rcases (by omega : n ≤ 8 ∨ n = 9) with h7 | rfl
  · have hw : win8 pre n v = pre ++ digitsN n v := by
      unfold win8; rw [show pre.length + n - 8 = 0 by omega, List.drop_zero]
    rw [hw, List.map_append] at hX
    have hd := congrArg (List.drop (8 - n)) hX
    rw [List.drop_left' (by simp [hpre])] at hd
    rw [List.drop_take, List.drop_drop, show o + n - 8 + (8 - n) = o by omega,
      show 8 - (8 - n) = n by omega] at hd
    rw [hd]
    exact bytesU_map_toBitVec _
  · have hp0 : pre = [] := List.length_eq_zero_iff.1 (by omega)
    subst hp0
    have hw : win8 [] 9 v = (digitsN 9 v).drop 1 := rfl
    rw [hw, show o + 9 - 8 = o + 1 by omega] at hX
    have hfb := hfb rfl
    unfold first9 at hfb
    obtain ⟨d, ds, hdd⟩ : ∃ d ds, digitsN 9 v = d :: ds := ⟨_, _, digitsN_succ 8 v⟩
    rw [hdd] at hX hfb
    rw [List.drop_eq_getElem_cons (by omega : o < L.length), List.take_succ_cons, hX, hfb, hdd]
    simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
    simp only [bytesU, List.map_cons, List.map_map, Function.comp_def, UInt8.ofBitVec_toBitVec, List.map_id']

/-- An image met behind a `:` is its number. -/
theorem Due.hit {n N : Nat} {r : BitVec 64} (h : Due n N r) (h3 : 3 ≤ n) (h9 : n ≤ 9) {L : List (BitVec 8)} {o : Nat}
    (ho : 5 ≤ o) (hL : o + 9 ≤ L.length) (hc : L[o - 1]'(by omega) = 0x3A#8) (hw : win L (o + n - 8) = r)
    (hfb : n = 9 → L[o]'(by omega) = first9 N) : HitN (L.drop o) n N := by
  cases h with
  | img pre hpre h1 h2 h => exact ⟨h3, h9, img_bytes h3 h9 hpre ho hL (hw.trans h) hfb, h1, h2⟩
  | dead hn h4 =>
    subst hn
    exfalso
    apply h4
    rw [← hw, byteAt_win (by decide) (by omega)]
    have e : L[o + 3 - 8 + 4]'(by omega) = L[o - 1]'(by omega) := by congr 1; omega
    rw [e, hc]
    rfl

/-- **All that a hit says**: with a `:` before `o`, the kept first digit at `o` and a kept image in its window, the
next id (or the one before it) stands at `o`. -/
theorem PredSt.sound {N : Nat} {r12 r13 : BitVec 64} {off : BitVec 32} {ie fn : BitVec 64}
    (h : PredSt N r12 r13 off ie fn) :
    ∃ (n : Nat) (d1 d2 : BitVec 8), 3 ≤ n ∧ n ≤ 9 ∧ off = BitVec.ofInt 32 ((n : Int) - 8) ∧ ie = ieW d1 ∧
      fn = fnW d1 d2 ∧ ∀ (L : List (BitVec 8)) (o : Nat) (_ : 5 ≤ o) (hL : o + 9 ≤ L.length),
        L[o - 1]'(by omega) = 0x3A#8 → L[o]'(by omega) = d1 →
          (win L (o + n - 8) = r13 → HitN (L.drop o) n N) ∧
          (win L (o + n - 8) = r12 → 1 ≤ N ∧ HitN (L.drop o) n (N - 1)) := by
  cases h with
  | none h12 h13 ho hi hf =>
    refine ⟨8, 255#8, 255#8, by decide, by decide, by rw [ho]; decide, hi, hf, ?_⟩
    intro L o ho5 hL hc hd
    have key : ∀ r : BitVec 64, r.toNat % 256 = 0 → win L (o + 8 - 8) = r → False := by
      intro r hr hw
      have h0 : byteAt (win L o) 0 = (L[o]'(by omega)).toNat := by
        rw [byteAt_win (by decide) (by omega)]; rfl
      rw [Nat.add_sub_cancel] at hw
      rw [hw, hd] at h0
      unfold byteAt at h0
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, hr] at h0
      exact absurd h0 (by decide)
    exact ⟨fun hw => (key _ h13 hw).elim, fun hw => (key _ h12 hw).elim⟩
  | live n d1 d2 h3 h9 ho hi hf hd h1 hN hl h1' =>
    refine ⟨n, d1, d2, h3, h9, ho, hi, hf, ?_⟩
    intro L o ho5 hL hc hd1
    exact ⟨fun hw => hd.hit h3 h9 ho5 hL hc hw (fun h => by rw [hd1]; exact h1 h),
      fun hw => ⟨hN, hl.hit h3 h9 ho5 hL hc hw (fun h => by rw [hd1]; exact h1' h)⟩⟩

/-! ## Learning an id from a line -/

/-! ## The ids of names: at most eight digits, and one nine by sum -/

/-- `ps_lines__nm_made`, `ps_lines__nm_carry`: one more in the last digit, or the last two; else nothing is known. -/
def nextName (r : BitVec 64) : Option (BitVec 64) :=
  if r.toNat < cNine.toNat then some (r + cOne)
  else if 48 ≤ byteAt r 6 ∧ byteAt r 6 < 57 then some (r + cSum1)
  else none

theorem nextName_img {r r' : BitVec 64} (h : nextName r = some r') : nextImg r = some r' := by
  unfold nextName at h
  unfold nextImg
  split at h
  · rename_i h1; rw [ite_eq_left h1]; exact h
  · rename_i h1
    rw [ite_eq_right h1]
    split at h
    · rename_i h2; rw [ite_eq_left (by omega)]; exact h
    · exact absurd h (by simp)

/-- What is known of the next name's id `M` (`img`) and of the one before (`last`); `off` = digits less 8. -/
inductive NameSt (M : Nat) (img last : BitVec 64) (off : BitVec 32) : Prop
  | none (hi : img.toNat % 256 = 0) (hl : last.toNat % 256 = 0) (ho : off = BitVec.ofInt 32 (-6))
  | live (n : Nat) (h3 : 3 ≤ n) (h8 : n ≤ 8) (ho : off = BitVec.ofInt 32 ((n : Int) - 8)) (hd : Due n M img)
      (hM : 1 ≤ M) (hl : Due n (M - 1) last)

theorem NameSt.reset (M : Nat) : NameSt M 0#64 0#64 (BitVec.ofInt 32 (-6)) := .none (by decide) (by decide) rfl

/-- One name further, from an image just used or learnt. -/
theorem NameSt.step {n M : Nat} {r r' : BitVec 64} (h3 : 3 ≤ n) (h8 : n ≤ 8) (hd : Due n M r)
    (hr : nextName r = some r') : NameSt (M + 1) r' r (BitVec.ofInt 32 ((n : Int) - 8)) :=
  .live n h3 h8 rfl (hd.next h3 (nextName_img hr)) (by omega) (by simpa using hd)

theorem NameSt.step_none {M : Nat} {r r' : BitVec 64} (h : r.toNat % 256 = 0) (hr : nextName r = some r') :
    NameSt (M + 1) r' r (BitVec.ofInt 32 (-6)) :=
  .none (by rw [nextImg_low (nextName_img hr)]; exact h) h rfl

/-- **What a hit on a name's image says.** `z`: a byte six before `o` that is not 0 (a quote or a brace the code has
seen there); it makes a hit impossible when nothing is known. -/
theorem NameSt.sound {M : Nat} {img last : BitVec 64} {off : BitVec 32} (h : NameSt M img last off) :
    ∃ n : Nat, 2 ≤ n ∧ n ≤ 8 ∧ off = BitVec.ofInt 32 ((n : Int) - 8) ∧
      ∀ (L : List (BitVec 8)) (o : Nat) (_ : 6 ≤ o) (hL : o + 9 ≤ L.length),
        L[o - 1]'(by omega) = 0x3A#8 → L[o - 6]'(by omega) ≠ 0#8 →
          (win L (o + n - 8) = img → HitN (L.drop o) n M) ∧
          (win L (o + n - 8) = last → 1 ≤ M ∧ HitN (L.drop o) n (M - 1)) := by
  cases h with
  | none hi hl ho =>
    refine ⟨2, by decide, by decide, by rw [ho]; rfl, ?_⟩
    intro L o ho6 hL hc hz
    have key : ∀ r : BitVec 64, r.toNat % 256 = 0 → win L (o + 2 - 8) = r → False := by
      intro r hr hw
      have h0 : byteAt (win L (o + 2 - 8)) 0 = (L[o + 2 - 8 + 0]'(by omega)).toNat := byteAt_win (by decide) (by omega)
      have e : L[o + 2 - 8 + 0]'(by omega) = L[o - 6]'(by omega) := by congr 1
      rw [hw, e] at h0
      unfold byteAt at h0
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, hr] at h0
      exact hz (BitVec.eq_of_toNat_eq h0.symm)
    exact ⟨fun hw => (key _ hi hw).elim, fun hw => (key _ hl hw).elim⟩
  | live n h3 h8 ho hd hM hl =>
    refine ⟨n, by omega, h8, ho, ?_⟩
    intro L o ho6 hL hc _
    exact ⟨fun hw => hd.hit h3 (by omega) (by omega) hL hc hw (fun h => by omega),
      fun hw => ⟨hM, hl.hit h3 (by omega) (by omega) hL hc hw (fun h => by omega)⟩⟩

end ConLecheX86.F2.Prove.F1.PsLines2

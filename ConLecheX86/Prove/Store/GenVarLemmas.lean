import ConLecheX86.Prove.Store.FixMakers
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.GenVar

/-! ## The three kinds of chunk -/

theorem var_cases {v : Node} (hv : genVar v = true) :
    (∃ n, v = .e (.natLit n) ∧ 2 ^ 64 ≤ n) ∨ (∃ us, v = .ls us) ∨ (∃ x, v = .s x) ∨ ∃ b, v = .bs b := by
  rcases v with ((_|_|_|_|_|_|_|_|n|_|_)|_|us|_|x|b) <;> simp_all [genVar]

theorem var_not_fixed {v : Node} (hv : genVar v = true) : genFixed v = false := by
  cases h : genFixed v
  · rfl
  · rw [gen_genFixed_genVar h] at hv; cases hv

theorem var_inGen {v : Node} (hv : genVar v = true) : inGen v = true := by
  simp [inGen, hv]

theorem keys_none_of_var {v : Node} (hv : genVar v = true) :
    keyApp v = none ∧ keyLam v = none ∧ keyPi v = none := by
  rcases var_cases hv with ⟨n, rfl, -⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Sizes -/

/-- The key part of a chunk ends at the chunk's end. -/
theorem var_span {v : Node} (hv : genVar v = true) :
    genOff v + 1 + (genKeyWords v).length = v.words := by
  rcases var_cases hv with ⟨n, rfl, hn⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩
  · have : ¬ n < 2 ^ 64 := by omega
    simp only [genOff, genKeyWords, List.length_cons, gen_limbList_length, Node.words, this, ite_false]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, gen_pairs_length, Node.words]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, Node.words]
    rw [gen_chunk8_length _ _ (Nat.le_refl _), gen_utf8Bytes_length]
    omega
  · simp only [genOff, genKeyWords, List.length_cons, Node.words]
    rw [gen_chunk8_length _ _ (Nat.le_refl _), Array.length_toList]
    show 0 + 1 + ((b.size + 7) / 8 + 1) = 2 + (b.size + 7) / 8
    omega

theorem var_klen_pos {v : Node} (hv : genVar v = true) : 0 < (genKeyWords v).length := by
  rcases var_cases hv with ⟨n, rfl, -⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩ <;> simp [genKeyWords]

theorem var_off {v : Node} (hv : genVar v = true) : genOff v = 0 ∨ genOff v = 3 := by
  rcases var_cases hv with ⟨n, rfl, -⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩ <;> simp [genOff]

theorem var_words_lt {v : Node} (hv : genVar v = true) (hfit : v.fits = true) : v.words < 2 ^ 33 := by
  rcases var_cases hv with ⟨n, rfl, hn⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩
  · have : ¬ n < 2 ^ 64 := by omega
    simp only [Node.fits, decide_eq_true_eq] at hfit
    simp only [Node.words, this, ite_false]
    omega
  · simp only [Node.fits, decide_eq_true_eq] at hfit
    simp only [Node.words]
    omega
  · simp only [Node.fits, decide_eq_true_eq] at hfit
    simp only [Node.words]
    omega
  · simp only [Node.fits, Bool.and_eq_true, decide_eq_true_eq] at hfit
    simp only [Node.words]
    omega

/-- The first tag decides the kind: the same prefix length and the same key tag. -/
theorem var_tag {v w : Node} (hv : genVar v = true) (hw : genVar w = true) (ht : tagOf w = tagOf v) :
    genOff w = genOff v ∧ genKeyTag w = genKeyTag v := by
  rcases var_cases hv with ⟨n, rfl, -⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩ <;>
  rcases var_cases hw with ⟨m, rfl, -⟩ | ⟨vs, rfl⟩ | ⟨y, rfl⟩ | ⟨b', rfl⟩ <;>
  simp_all [tagOf, genOff, genKeyTag]

/-- The same kind and the same length word: the same size. -/
theorem var_words_of_len {v w : Node} (hv : genVar v = true) (hw : genVar w = true) (ht : tagOf w = tagOf v)
    (hfv : v.fits = true) (hfw : w.fits = true)
    (hl : (genKeyWords w).getD 0 0#64 = (genKeyWords v).getD 0 0#64) : w.words = v.words := by
  rcases var_cases hv with ⟨n, rfl, hn⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩ <;>
  rcases var_cases hw with ⟨m, rfl, hm⟩ | ⟨vs, rfl⟩ | ⟨y, rfl⟩ | ⟨b', rfl⟩ <;>
  simp only [tagOf] at ht <;> (try omega) <;>
  simp only [Node.fits, Bool.and_eq_true, decide_eq_true_eq] at hfv hfw <;>
  simp only [genKeyWords, List.getD_cons_zero] at hl <;>
  have hl' := congrArg BitVec.toNat hl <;>
  simp only [BitVec.toNat_ofNat] at hl'
  · have h1 : ¬ n < 2 ^ 64 := by omega
    have h2 : ¬ m < 2 ^ 64 := by omega
    simp only [Node.words, h1, h2, ite_false]
    omega
  · simp only [Node.words]
    have : vs.length = us.length := by omega
    rw [this]
  · simp only [Node.words]
    have : y.utf8ByteSize = x.utf8ByteSize := by omega
    rw [this]
  · simp only [Node.words]
    have : b'.size = x.utf8ByteSize := by omega
    rw [this]
  · simp only [Node.words]
    have : y.utf8ByteSize = b.size := by omega
    rw [this]
  · simp only [Node.words]
    have : b'.size = b.size := by omega
    rw [this]

/-! ## The hash loop -/

/-- The hash after `j` key words: `rax` at the head of the hash loop. The multiplier stands FIRST in every
product (`HC * a`, as in `genH64`): the kernel's `Nat.mul` recurses on its second argument, so a product whose
second factor is symbolic is stuck at once, while `a * HC` would unfold the literal. -/
def hpart (v : Node) (j : Nat) : BitVec 64 :=
  ((genKeyWords v).take j).foldl (fun a w => 11400714819323198485#64 * (a ^^^ w))
    (11400714819323198485#64 * BitVec.ofNat 64 (genKeyTag v))

theorem hpart_succ (v : Node) {j : Nat} (hj : j < (genKeyWords v).length) :
    (hpart v j ^^^ (genKeyWords v).getD j 0#64) * 11400714819323198485#64 = hpart v (j + 1) := by
  unfold hpart
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    BitVec.mul_comm]

/-- One chain: the hash after the last key word is the node's. -/
theorem hpart_full {v : Node} (hv : genVar v = true) (hl : keyLong v = false) : hpart v (genKeyWords v).length = genH64 v := by
  unfold hpart genH64
  rw [hv, if_pos rfl, hl, if_neg (by decide), List.take_length]
  rfl

/-- The words `ws` that are left, folded into the hash `a` of those before them. -/
def restKey (ws : List (BitVec 64)) (a : BitVec 64) : BitVec 64 := ws.foldl (fun a w => 11400714819323198485#64 * (a ^^^ w)) a

/-- One word more: a step of the loop of one word. -/
theorem restKey_step {ws : List (BitVec 64)} {j : Nat} (hj : j < ws.length) (a : BitVec 64) :
    restKey (ws.drop j) a = restKey (ws.drop (j + 1)) ((a ^^^ ws.getD j 0#64) * 11400714819323198485#64) := by
  rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, BitVec.mul_comm (_ ^^^ _)]
  rfl

theorem restKey_end {ws : List (BitVec 64)} {j : Nat} (hj : ws.length ≤ j) (a : BitVec 64) : restKey (ws.drop j) a = a := by
  rw [List.drop_eq_nil_of_le hj]; rfl

/-- In a chunk of one chain the words from the `j`-th on, folded into the hash of the first `j`, give the hash. -/
theorem restKey_hpart {v : Node} (hv : genVar v = true) (hl : keyLong v = false) (j : Nat) : restKey ((genKeyWords v).drop j) (hpart v j) = genH64 v := by
  unfold restKey hpart genH64
  rw [hv, if_pos rfl, hl, if_neg (by decide), ← List.foldl_append, List.take_append_drop]
  rfl

/-- A long chunk begins its four chains behind the first key word. -/
theorem keyFour_start {v : Node} (hv : genVar v = true) (hl : keyLong v = true) :
    keyFour ((genKeyWords v).drop 1) (hpart v 1) 11400714819323198485#64 11400714819323198485#64 11400714819323198485#64 = genH64 v := by
  unfold genH64
  rw [hv, if_pos rfl, hl, if_pos rfl]
  rfl

/-- A round of the four chains. -/
theorem keyFour_step {ws : List (BitVec 64)} {j : Nat} (hj : j + 4 ≤ ws.length) (a b c d : BitVec 64) :
    keyFour (ws.drop j) a b c d = keyFour (ws.drop (j + 4)) ((a ^^^ ws.getD j 0#64) * 11400714819323198485#64) ((b ^^^ ws.getD (j + 1) 0#64) * 11400714819323198485#64)
      ((c ^^^ ws.getD (j + 2) 0#64) * 11400714819323198485#64) ((d ^^^ ws.getD (j + 3) 0#64) * 11400714819323198485#64) := by
  have h : ∀ i, i < ws.length → ws.getD i 0#64 = ws[i]! := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, getElem!_pos ws i hi]
  rw [List.drop_eq_getElem_cons (by omega : j < ws.length), List.drop_eq_getElem_cons (by omega : j + 1 < ws.length),
    List.drop_eq_getElem_cons (by omega : j + 1 + 1 < ws.length), List.drop_eq_getElem_cons (by omega : j + 1 + 1 + 1 < ws.length)]
  rw [h j (by omega), h (j + 1) (by omega), h (j + 2) (by omega), h (j + 3) (by omega), getElem!_pos ws j (by omega), getElem!_pos ws (j + 1) (by omega),
    getElem!_pos ws (j + 2) (by omega), getElem!_pos ws (j + 3) (by omega)]
  rw [BitVec.mul_comm (a ^^^ _), BitVec.mul_comm (b ^^^ _), BitVec.mul_comm (c ^^^ _), BitVec.mul_comm (d ^^^ _)]
  rfl

/-- Behind the last round: the four chains folded into one, the words that are left folded into it. -/
theorem keyFour_end {ws : List (BitVec 64)} {j : Nat} (hj : ws.length < j + 4) (a b c d : BitVec 64) :
    keyFour (ws.drop j) a b c d = restKey (ws.drop j) ((((a ^^^ b) * 11400714819323198485#64 ^^^ c) * 11400714819323198485#64 ^^^ d) * 11400714819323198485#64) := by
  have hl : (ws.drop j).length < 4 := by rw [List.length_drop]; omega
  rw [BitVec.mul_comm (a ^^^ b), BitVec.mul_comm (_ ^^^ c), BitVec.mul_comm (_ ^^^ d)]
  generalize ws.drop j = l at hl ⊢
  match l, hl with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega

def KeyRest (v : Node) (j : Nat) (a : BitVec 64) : Prop := restKey ((genKeyWords v).drop j) a = genH64 v

def KeyRest4 (v : Node) (j : Nat) (a b c d : BitVec 64) : Prop := keyFour ((genKeyWords v).drop j) a b c d = genH64 v

theorem KeyRest.of_hpart {v : Node} (hv : genVar v = true) (hl : keyLong v = false) (j : Nat) : KeyRest v j (hpart v j) := restKey_hpart hv hl j

theorem KeyRest.step {v : Node} {j : Nat} {a : BitVec 64} (h : KeyRest v j a) (hj : j < (genKeyWords v).length) :
    KeyRest v (j + 1) ((a ^^^ (genKeyWords v).getD j 0#64) * 11400714819323198485#64) := (restKey_step hj a).symm.trans h

theorem KeyRest.done {v : Node} {j : Nat} {a : BitVec 64} (h : KeyRest v j a) (hj : (genKeyWords v).length ≤ j) : a = genH64 v := (restKey_end hj a).symm.trans h

theorem KeyRest4.start {v : Node} (hv : genVar v = true) (hl : keyLong v = true) :
    KeyRest4 v 1 (hpart v 1) 11400714819323198485#64 11400714819323198485#64 11400714819323198485#64 := keyFour_start hv hl

theorem KeyRest4.step {v : Node} {j : Nat} {a b c d : BitVec 64} (h : KeyRest4 v j a b c d) (hj : j + 4 ≤ (genKeyWords v).length) :
    KeyRest4 v (j + 4) ((a ^^^ (genKeyWords v).getD j 0#64) * 11400714819323198485#64) ((b ^^^ (genKeyWords v).getD (j + 1) 0#64) * 11400714819323198485#64)
      ((c ^^^ (genKeyWords v).getD (j + 2) 0#64) * 11400714819323198485#64) ((d ^^^ (genKeyWords v).getD (j + 3) 0#64) * 11400714819323198485#64) :=
  (keyFour_step hj a b c d).symm.trans h

theorem KeyRest4.fold {v : Node} {j : Nat} {a b c d : BitVec 64} (h : KeyRest4 v j a b c d) (hj : (genKeyWords v).length < j + 4) :
    KeyRest v j ((((a ^^^ b) * 11400714819323198485#64 ^^^ c) * 11400714819323198485#64 ^^^ d) * 11400714819323198485#64) := (keyFour_end hj a b c d).symm.trans h

/-- A chunk of one chain that is no level list has fewer than 16 words, a chunk of four has 16 or more. -/
theorem keyLong_iff {v : Node} (hv : ∀ us, v ≠ .ls us) : keyLong v = true ↔ 16 ≤ v.words := by
  unfold keyLong
  split
  · exact absurd rfl (hv _)
  · exact decide_eq_true_iff

/-- (helper) `y ||| 2^31` for a 32-bit `y`. -/
theorem or_two31 {y : Nat} (hy : y < 2 ^ 32) : y ||| 2 ^ 31 = y % 2 ^ 31 + 2 ^ 31 := by
  have hr : y % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have e1 : 2 ^ 31 * (y / 2 ^ 31) ||| y % 2 ^ 31 = y := by
    rw [← Nat.two_pow_add_eq_or_of_lt hr]
    omega
  have hq : y / 2 ^ 31 = 0 ∨ y / 2 ^ 31 = 1 := by omega
  have e2 : 2 ^ 31 * (y / 2 ^ 31) ||| 2 ^ 31 = 2 ^ 31 * 1 := by
    rcases hq with h | h <;> rw [h]
    · simp
    · simp
  have e3 : y ||| 2 ^ 31 = (2 ^ 31 * (y / 2 ^ 31) ||| y % 2 ^ 31) ||| 2 ^ 31 := by rw [e1]
  rw [e3, Nat.or_assoc, Nat.or_comm (y % 2 ^ 31), ← Nat.or_assoc, e2, ← Nat.two_pow_add_eq_or_of_lt hr]
  omega

/-- `hash32` of a chunk as `st_gen_var` computes it in `r10`: `shrq $32` of the hash, `orl $0x80000000`. -/
theorem hash32_reg_var {v : Node} (hv : genVar v = true) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (genH64 v >>> 32) ||| 2147483648#32) =
      BitVec.ofNat 64 (hash32 v) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := hash32_lt v
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold hash32
  rw [hv]
  simp only [ite_true]
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have h1 : (2147483648#32).toNat = 2 ^ 31 := rfl
  rw [h1]
  have hy : (genH64 v).toNat / 2 ^ 32 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [or_two31 hy]
  have := (genH64 v).isLt
  omega

/-! ## The key decides the chunk -/

theorem leNat_lt : ∀ (bs : List UInt8), leNat bs < 256 ^ bs.length
  | [] => by simp [leNat]
  | b :: bs => by
    have h1 := leNat_lt bs
    have h2 := b.toNat_lt
    simp only [leNat, List.length_cons, Nat.pow_succ]
    omega

theorem leNat_inj : ∀ (bs cs : List UInt8), bs.length = cs.length → leNat bs = leNat cs → bs = cs
  | [], [], _, _ => rfl
  | b :: bs, c :: cs, hl, h => by
    simp only [leNat] at h
    simp only [List.length_cons] at hl
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have e1 : b.toNat = c.toNat := by omega
    have e2 : leNat bs = leNat cs := by omega
    rw [UInt8.toNat_inj.mp e1, leNat_inj bs cs (by omega) e2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem leNat_take8_lt (l : List UInt8) : leNat (l.take 8) < 2 ^ 64 := by
  have h1 := leNat_lt (l.take 8)
  have h2 : (l.take 8).length ≤ 8 := by simp only [List.length_take]; omega
  have h3 : 256 ^ (l.take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) h2
  have h4 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

theorem chunk8_ne {bs : List UInt8} (hb : bs ≠ []) :
    chunk8 bs = BitVec.ofNat 64 (leNat (bs.take 8)) :: chunk8 (bs.drop 8) := by
  conv => lhs; rw [chunk8]
  rw [dif_neg hb]

theorem chunk8_inj : ∀ (n : Nat) (bs cs : List UInt8), bs.length ≤ n → bs.length = cs.length →
    chunk8 bs = chunk8 cs → bs = cs
  | 0, bs, cs, h, hl, _ => by
    have e1 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have e2 : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e1, e2]
  | n + 1, bs, cs, h, hl, hc => by
    by_cases hb : bs = []
    · have e2 : cs = [] := List.eq_nil_of_length_eq_zero (by rw [← hl, hb]; rfl)
      rw [hb, e2]
    · have hcne : cs ≠ [] := by
        intro e
        rw [e] at hl
        exact hb (List.eq_nil_of_length_eq_zero hl)
      rw [chunk8_ne hb, chunk8_ne hcne] at hc
      obtain ⟨h1, h2⟩ := List.cons.inj hc
      have e1 : leNat (bs.take 8) = leNat (cs.take 8) := by
        have := congrArg BitVec.toNat h1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (leNat_take8_lt bs),
          Nat.mod_eq_of_lt (leNat_take8_lt cs)] at this
        exact this
      have et : bs.take 8 = cs.take 8 := leNat_inj _ _ (by simp only [List.length_take, hl]) e1
      have hp := List.length_pos_iff.mpr hb
      have ed : bs.drop 8 = cs.drop 8 :=
        chunk8_inj n _ _ (by simp only [List.length_drop]; omega) (by simp only [List.length_drop, hl]) h2
      rw [← List.take_append_drop 8 bs, ← List.take_append_drop 8 cs, et, ed]

theorem pairs_inj : ∀ (l l' : List Nat), l.length = l'.length → (∀ u ∈ l, u < 2 ^ 32) →
    (∀ u ∈ l', u < 2 ^ 32) → pairs l = pairs l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [a], [a'], _, h1, h2, h => by
    simp only [pairs, List.cons.injEq, and_true] at h
    have := pack_inj (h1 a (by simp)) (by decide) (h2 a' (by simp)) (by decide) h
    rw [this.1]
  | a :: b :: r, a' :: b' :: r', hl, h1, h2, h => by
    simp only [pairs, List.cons.injEq] at h
    have hp := pack_inj (h1 a (by simp)) (h1 b (by simp)) (h2 a' (by simp)) (h2 b' (by simp)) h.1
    have hr := pairs_inj r r' (by simp only [List.length_cons] at hl; omega)
      (fun u hu => h1 u (by simp [hu])) (fun u hu => h2 u (by simp [hu])) h.2
    rw [hp.1, hp.2, hr]
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _, _, _ => by simp at hl

theorem limbList_mod : ∀ (k v w : Nat), limbList k v = limbList k w → v % 2 ^ (64 * k) = w % 2 ^ (64 * k)
  | 0, v, w, _ => by simp [Nat.mod_one]
  | k + 1, v, w, h => by
    simp only [limbList, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : v % 2 ^ 64 = w % 2 ^ 64 := by
      have := congrArg BitVec.toNat h1
      simpa using this
    have e2 := limbList_mod k _ _ h2
    have hp : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hp, Nat.mod_mul, Nat.mod_mul, e1, e2]

theorem lt_limbs (n : Nat) : n < 2 ^ (64 * limbs n) := by
  unfold limbs
  split
  · rename_i h
    subst h
    simp
  · have h1 := Nat.lt_log2_self (n := n)
    have h2 : 2 ^ (n.log2 + 1) ≤ 2 ^ (64 * (n.log2 / 64 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem utf8Bytes_inj {x y : String} (h : utf8Bytes x = utf8Bytes y) : x = y := by
  unfold utf8Bytes at h
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  exact Array.toList_inj.mp h

/-- The children of a level list are below `2^32` (live nodes and the nodes the makers hand over). -/
def VarBounds : Node → Prop
  | .ls us => ∀ u ∈ us, u < 2 ^ 32
  | _ => True

theorem var_inj_nat {n m : Nat} (hn : limbs n < 2 ^ 32) (hm : limbs m < 2 ^ 32)
    (hk : genKeyWords (.e (.natLit m)) = genKeyWords (.e (.natLit n))) : m = n := by
  simp only [genKeyWords, List.cons.injEq] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : limbs m = limbs n := by
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at this
    omega
  rw [e1] at h2
  have := limbList_mod _ _ _ h2
  have a := lt_limbs m
  have b := lt_limbs n
  rw [e1] at a
  rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
  exact this

theorem var_inj_ls {us vs : List Nat} (hu : us.length < 2 ^ 32) (hv : vs.length < 2 ^ 32)
    (hbu : ∀ u ∈ us, u < 2 ^ 32) (hbv : ∀ u ∈ vs, u < 2 ^ 32)
    (hk : genKeyWords (.ls vs) = genKeyWords (.ls us)) : vs = us := by
  simp only [genKeyWords, List.cons.injEq] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : vs.length = us.length := by
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at this
    omega
  exact pairs_inj vs us e1 hbv hbu h2

theorem var_inj_s {x y : String} (hx : x.utf8ByteSize < 2 ^ 32) (hy : y.utf8ByteSize < 2 ^ 32)
    (hk : genKeyWords (.s y) = genKeyWords (.s x)) : y = x := by
  simp only [genKeyWords, List.cons.injEq] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : y.utf8ByteSize = x.utf8ByteSize := by
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at this
    omega
  apply utf8Bytes_inj
  exact chunk8_inj _ _ _ (Nat.le_refl _) (by rw [gen_utf8Bytes_length, gen_utf8Bytes_length, e1]) h2

/-- Byte strings of the same length word and chunk words are equal. -/
theorem bytes_inj {a b : ByteArray} (ha : a.size < 2 ^ 32) (hb : b.size < 2 ^ 32)
    (hk : BitVec.ofNat 64 a.size :: chunk8 a.data.toList = BitVec.ofNat 64 b.size :: chunk8 b.data.toList) :
    a = b := by
  simp only [List.cons.injEq] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : a.size = b.size := by
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat] at this
    omega
  apply ByteArray.ext
  exact Array.toList_inj.mp (chunk8_inj _ _ _ (Nat.le_refl _) (by
    rw [Array.length_toList, Array.length_toList]; exact e1) h2)

/-- **The key decides the chunk**: two chunks with the same first tag and the same key words are equal (when
they fit and a level list's handles are below `2^32`). -/
theorem var_inj {v w : Node} (hv : genVar v = true) (hw : genVar w = true) (ht : tagOf w = tagOf v)
    (hfv : v.fits = true) (hfw : w.fits = true) (hbv : VarBounds v) (hbw : VarBounds w)
    (hk : genKeyWords w = genKeyWords v) : w = v := by
  rcases var_cases hv with ⟨n, rfl, hn⟩ | ⟨us, rfl⟩ | ⟨x, rfl⟩ | ⟨b, rfl⟩ <;>
  rcases var_cases hw with ⟨m, rfl, hm⟩ | ⟨vs, rfl⟩ | ⟨y, rfl⟩ | ⟨b', rfl⟩ <;>
  simp only [tagOf] at ht <;> (try omega) <;>
  simp only [Node.fits, Bool.and_eq_true, Bool.not_eq_true', ByteArray.validateUTF8_eq_false_iff,
    decide_eq_true_eq] at hfv hfw
  · rw [var_inj_nat hfv hfw hk]
  · rw [var_inj_ls hfv hfw hbv hbw hk]
  · rw [var_inj_s hfv hfw hk]
  · exact absurd (bytes_inj hfw.1 (b := x.toUTF8) hfv hk ▸ x.isValidUTF8) hfw.2
  · exact absurd (bytes_inj hfv.1 (b := y.toUTF8) hfw hk.symm ▸ y.isValidUTF8) hfv.2
  · rw [bytes_inj hfw.1 hfv.1 hk]

theorem varBounds_of_live {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    VarBounds v := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hb := handle_bounds hwf hv
  have hk := ConLecheX86.Link.decodes_kids_lt hv (hwf.decodes h ent hent)
  generalize ent.node = w at hk
  rcases w with (_|_|us|_|_|_)
  · trivial
  · trivial
  · intro u hu
    have := hk u hu
    simp only [Handle] at *
    omega
  · trivial
  · trivial
  · trivial

theorem varBounds_of_kids {st : Store} (hwf : st.WF) {v : Node} (hk : st.KidsOK v) : VarBounds v := by
  have hp := ConLecheX86.Link.kidsOK_present hk
  rcases v with (_|_|us|_|_|_)
  · trivial
  · trivial
  · intro u hu
    have hs := hp u hu
    obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hs
    have h1 := hwf.span u ent hent
    have h2 := Node.words_pos ent.node
    have h3 := hwf.top_le
    have h4 := hwf.cap_le
    simp only [Handle] at *
    omega
  · trivial
  · trivial
  · trivial

theorem fits_of_live {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    v.fits = true := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  exact hwf.fits h ent hent

/-! ## The fields of a new chunk from its key words (FieldsOK of strings and level lists) -/

theorem getD_of_lt {α : Type} {l : List α} {j : Nat} (h : j < l.length) (d : α) : l.getD j d = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem leNat_eq : ∀ bs : List UInt8, leNat bs = bytesLE bs
  | [] => rfl
  | b :: bs => by simp only [leNat, bytesLE, leNat_eq bs]

theorem itT' {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem itF' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem toList_loop' (b : ByteArray) : ∀ (n i : Nat) (r : List UInt8), b.size - i = n →
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i
  | 0, i, r, h => by
    rw [ByteArray.toList.loop, itF' (by omega)]
    rw [List.drop_eq_nil_of_le (by simp only [Array.length_toList]; exact Nat.le_of_lt_succ (by
      have : b.size = b.data.size := rfl; omega))]
    simp
  | n + 1, i, r, h => by
    rw [ByteArray.toList.loop, itT' (by omega), toList_loop' b n (i + 1) _ (by omega)]
    have hi : i < b.data.toList.length := by
      simp only [Array.length_toList]; have : b.size = b.data.size := rfl; omega
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    simp only [ByteArray.get!, Array.getElem_toList]
    exact getElem!_pos b.data i (by simpa using hi)

theorem byteArray_toList (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, toList_loop' b _ 0 [] rfl]; simp

theorem utf8Bytes_eq (x : String) : utf8Bytes x = x.toUTF8.toList := by
  rw [byteArray_toList, String.toUTF8_eq_toByteArray]
  rfl

theorem chunk8_getD : ∀ (j : Nat) (bs : List UInt8), j < (bs.length + 7) / 8 →
    (chunk8 bs).getD j 0#64 = BitVec.ofNat 64 (leNat ((bs.drop (8 * j)).take 8))
  | 0, bs, hj => by
    have hb : bs ≠ [] := by
      intro e
      rw [e] at hj
      simp at hj
    rw [chunk8_ne hb, List.getD_cons_zero, Nat.mul_zero, List.drop_zero]
  | j + 1, bs, hj => by
    have hb : bs ≠ [] := by
      intro e
      rw [e] at hj
      simp at hj
    have hd : List.drop (8 * j) (List.drop 8 bs) = List.drop (8 * (j + 1)) bs := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [chunk8_ne hb, List.getD_cons_succ,
      chunk8_getD j (bs.drop 8) (by simp only [List.length_drop]; omega), hd]

theorem pairs_getD : ∀ (l : List Nat), (∀ u ∈ l, u < 2 ^ 32) → ∀ (i : Nat) (hi : i < l.length),
    ((pairs l).getD (i / 2) 0#64).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32 = l[i]
  | [], _, i, hi => by simp at hi
  | [a], hl, i, hi => by
    have ha := hl a (by simp)
    simp only [List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    show (pack a 0).toNat / 2 ^ 0 % 2 ^ 32 = a
    rw [pack_toNat ha (by decide)]
    omega
  | a :: b :: r, hl, i, hi => by
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    match i, hi with
    | 0, _ =>
      show (pack a b).toNat / 2 ^ 0 % 2 ^ 32 = a
      rw [pack_toNat ha hb]
      omega
    | 1, _ =>
      show (pack a b).toNat / 2 ^ 32 % 2 ^ 32 = b
      rw [pack_toNat ha hb]
      omega
    | k + 2, hk =>
      have e1 : (k + 2) / 2 = k / 2 + 1 := by omega
      have e2 : (k + 2) % 2 = k % 2 := by omega
      rw [e1, e2]
      simp only [pairs, List.getD_cons_succ, List.getElem_cons_succ]
      exact pairs_getD r (fun u hu => hl u (by simp [hu])) k (by simp only [List.length_cons] at hk; omega)

/-! ## The probe of a chunk: the node at an occupied slot, hit, next, the read bound -/

/-! ## The miss: the new image -/

end ConLecheX86.Prove.Store.GenVar

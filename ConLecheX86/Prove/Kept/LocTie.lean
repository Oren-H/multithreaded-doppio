import ConLecheX86.Prove.Kept.LocRel
import ConLecheX86.Prove.Kept.LmGetC

open Kraken.X64

namespace ConLecheX86.Prove.Kept

open ConLecheX86.Model (LWay RState)
open ConLecheX86.Prove.Store

/-! ## The key word and its fields -/

/-- The key's value as a `Nat`, inside the bounds: the packing does not wrap. -/
theorem keyOf_toNat {h sid g : Nat} (hh : h < 2 ^ 32) (hs : sid < 8) (hg : g < 2 ^ LM_GEN_BITS) :
    (keyOf h sid g).toNat = h + 2 ^ 32 * sid + 2 ^ 35 * g := by
  have hlt : h + 2 ^ 32 * sid + 2 ^ 35 * g < 2 ^ 64 := by
    simp only [LM_GEN_BITS] at hg; omega
  rw [keyOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- **The three fields of ANY 64-bit number recompose to it.** `32 + 3 + 29 = 64`, so this is total: it is the
converse of `keyOf_inj` and the fact that makes the machine's whole-word comparison and the model's field-wise
`LWay.at?` the same test. -/
theorem fld_recompose {N : Nat} (h : N < 2 ^ 64) :
    X86WP.Heap.fld N 0 32 + 2 ^ 32 * X86WP.Heap.fld N 32 3
      + 2 ^ 35 * X86WP.Heap.fld N 35 LM_GEN_BITS = N := by
  simp only [X86WP.Heap.fld, LM_GEN_BITS]
  omega

/-- `fld_recompose` at the key word itself. -/
theorem keyOf_fld (w : BitVec 64) :
    keyOf (X86WP.Heap.fld w.toNat 0 32) (X86WP.Heap.fld w.toNat 32 3)
      (X86WP.Heap.fld w.toNat 35 LM_GEN_BITS) = w := by
  have hw : w.toNat < 2 ^ 64 := w.isLt
  apply BitVec.eq_of_toNat_eq
  rw [keyOf, BitVec.toNat_ofNat, fld_recompose hw, Nat.mod_eq_of_lt hw]

/-- The handle read back out of a key. -/
theorem fld_keyOf_h {h sid g : Nat} (hh : h < 2 ^ 32) (hs : sid < 8) (hg : g < 2 ^ LM_GEN_BITS) :
    X86WP.Heap.fld (keyOf h sid g).toNat 0 32 = h := by
  rw [keyOf_toNat hh hs hg]
  simp only [X86WP.Heap.fld]
  omega

/-- The memo index read back out of a key. -/
theorem fld_keyOf_sid {h sid g : Nat} (hh : h < 2 ^ 32) (hs : sid < 8) (hg : g < 2 ^ LM_GEN_BITS) :
    X86WP.Heap.fld (keyOf h sid g).toNat 32 3 = sid := by
  rw [keyOf_toNat hh hs hg]
  simp only [X86WP.Heap.fld]
  omega

/-- The generation read back out of a key. -/
theorem fld_keyOf_gen {h sid g : Nat} (hh : h < 2 ^ 32) (hs : sid < 8) (hg : g < 2 ^ LM_GEN_BITS) :
    X86WP.Heap.fld (keyOf h sid g).toNat 35 LM_GEN_BITS = g := by
  rw [keyOf_toNat hh hs hg]
  simp only [X86WP.Heap.fld, LM_GEN_BITS] at hg ⊢
  omega

/-! ## One way -/

/-- **The two comparisons are the same test.** On the left the model asks its three fields; on the right the
machine asks the whole word. Both directions of fact 3 are here: `keyOf_fld` carries a matching triple back to
word equality, and `fld_keyOf_*` carry word equality to the fields. `keyOf_ne_zero` (from `LocRel.gen_pos`)
settles the empty way: it decodes to `none`, and no live key is the zero word, so both sides refuse. -/
theorem wayOf_at? {kw vw : BitVec 64} {sid gen h : Nat}
    (hh : h < 2 ^ 32) (hs : sid < 8) (hg : gen < 2 ^ LM_GEN_BITS) (hp : 1 ≤ gen) :
    LWay.at? (LImg.wayOf kw vw) sid gen h
      = (if kw = keyOf h sid gen then some (X86WP.Heap.fld vw.toNat 0 32) else none) := by
  by_cases hz : kw = 0#64
  · subst hz
    have hne : ¬ (0#64 : BitVec 64) = keyOf h sid gen := fun e =>
      keyOf_ne_zero hh hs hg hp e.symm
    simp [LImg.wayOf, LWay.at?, hne]
  · simp only [LImg.wayOf, hz, if_false, LWay.at?, Option.bind_some]
    by_cases he : kw = keyOf h sid gen
    · subst he
      rw [if_pos rfl, fld_keyOf_h hh hs hg, fld_keyOf_sid hh hs hg, fld_keyOf_gen hh hs hg]
      simp
    · rw [if_neg he]
      have : ¬ (X86WP.Heap.fld kw.toNat 0 32 = h ∧ X86WP.Heap.fld kw.toNat 32 3 = sid
          ∧ X86WP.Heap.fld kw.toNat 35 LM_GEN_BITS = gen) := by
        rintro ⟨e0, e1, e2⟩
        exact he (by rw [← keyOf_fld kw, e0, e1, e2])
      simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      exact if_neg (fun hq => this ⟨hq.1.1, hq.1.2, hq.2⟩)

theorem wayRead_eq {s : RState} {l : LImg} (hr : LocRel s l) {o sid h : Nat}
    (hh : h < 2 ^ 32) (hs : sid < 8) :
    l.wayRead o sid h = LWay.at? (LImg.wayOf (l.word o) (l.word (o + 1))) sid s.lgen h := by
  rw [wayOf_at? hh hs hr.gen_lt hr.gen_pos, LImg.wayRead, keyOf_eq, hr.gen]
  by_cases he : l.word o = keyOf h sid s.lgen
  · rw [if_pos he, if_pos he]
    simp only [X86WP.Heap.fld, Nat.pow_zero, Nat.div_one]
  · rw [if_neg he, if_neg he]

/-! ## The set index -/

/-- **Fact 1: the set index agrees, with no bound on the generation.** -/
theorem set_eq_locSet {s : RState} {l : LImg} (hr : LocRel s l) (sid h : Nat) :
    l.set sid h = ConLecheX86.Model.locSet s.localLog h sid s.lgen := by
  have hhc : HC.toNat = ConLecheX86.Model.hcBin := by
    simp [HC, ConLecheX86.Model.hcBin]
  have hmul : ∀ a b n : Nat, a * (b % n) % n = a * b % n := by
    intro a b n; simp [Nat.mul_mod]
  rw [LImg.set, ConLecheX86.Model.locSet, ConLecheX86.Model.hcTop, Nat.shiftRight_eq_div_pow,
    hr.lg, BitVec.toNat_mul, hhc, keyOf_eq, keyOf, BitVec.toNat_ofNat, hr.gen]
  rw [hmul, Nat.mul_comm ConLecheX86.Model.hcBin]

/-- **Fact 2: the index is in range,** so `LocRel.sets` and never `LocRel.big`. -/
theorem set_lt (l : LImg) (hlg : l.lg ≤ 64) (sid h : Nat) : l.set sid h < 2 ^ l.lg := by
  rw [LImg.set]
  refine Nat.div_lt_of_lt_mul ?_
  have h64 : (2 : Nat) ^ (64 - l.lg) * 2 ^ l.lg = 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h64]
  exact (HC * l.key sid h).isLt

/-! ## The tie -/

/-- **THE T15 TIE.** `lm_get`'s exact answer is the model's probe, with `0` for the model's `none`. The
hypotheses are the caller's two standing ones -- the handle is a `u32` and the memo index is one of the eight
(`kr_x_get`/`kr_x_put` pass 0..5, `kr_type_put` 6, `kr_wcore_put` 7) -- and `LocRel` itself, which carries the
generation bound and `1 ≤ lgen`. -/
theorem get_eq {s : RState} {l : LImg} (hr : LocRel s l) {sid h : Nat}
    (hh : h < 2 ^ 32) (hs : sid < 8) :
    l.get sid h = (s.getL sid h).getD 0 := by
  have hlg : l.lg ≤ 64 := Nat.le_trans hr.ok.lg_le (by omega)
  have hlt : l.set sid h < 2 ^ l.lg := set_lt l hlg sid h
  have e0 : l.wayRead (4 * l.set sid h) sid h
      = LWay.at? (LImg.wayOf (l.word (4 * l.set sid h))
          (l.word (4 * l.set sid h + 1))) sid s.lgen h := wayRead_eq hr hh hs
  have e1 : l.wayRead (4 * l.set sid h + 2) sid h
      = LWay.at? (LImg.wayOf (l.word (4 * l.set sid h + 2))
          (l.word (4 * l.set sid h + 3))) sid s.lgen h := by
    have hw := wayRead_eq (o := 4 * l.set sid h + 2) hr hh hs
    rwa [show 4 * l.set sid h + 2 + 1 = 4 * l.set sid h + 3 from by omega] at hw
  have hsets : s.loc[ConLecheX86.Model.locSet s.localLog h sid s.lgen]?
      = l.decSet (l.set sid h) := by
    rw [← set_eq_locSet hr sid h]; exact hr.sets _ hlt
  rw [ConLecheX86.Model.RState.getL, hsets, LImg.get, e0, e1, LImg.decSet]
  by_cases hz : l.word (4 * l.set sid h) = 0#64 ∧ l.word (4 * l.set sid h + 2) = 0#64
  ·
    have hne : ¬ (0#64 : BitVec 64) = keyOf h sid s.lgen := fun e =>
      keyOf_ne_zero hh hs hr.gen_lt hr.gen_pos e.symm
    rw [if_pos hz]
    simp [LImg.wayOf, LWay.at?, hz.1, hz.2]
  · rw [if_neg hz]
    rcases hw0 : LWay.at? (LImg.wayOf (l.word (4 * l.set sid h))
        (l.word (4 * l.set sid h + 1))) sid s.lgen h with _ | v0
    · rcases hw1 : LWay.at? (LImg.wayOf (l.word (4 * l.set sid h + 2))
          (l.word (4 * l.set sid h + 3))) sid s.lgen h with _ | v1 <;>
        simp [Option.or, hw0, hw1]
    · simp [Option.or, hw0]

namespace LImg

@[simp] theorem lg_put (l : LImg) (sid h : Nat) (v : BitVec 64) : (l.put sid h v).lg = l.lg := rfl

@[simp] theorem gen_put (l : LImg) (sid h : Nat) (v : BitVec 64) : (l.put sid h v).gen = l.gen := rfl

@[simp] theorem base_put (l : LImg) (sid h : Nat) (v : BitVec 64) : (l.put sid h v).base = l.base := rfl

@[simp] theorem length_put (l : LImg) (sid h : Nat) (v : BitVec 64) :
    (l.put sid h v).ws.length = l.ws.length := by
  simp only [LImg.put, List.length_set]

/-- The write lands inside the words: the set's four are all in range. -/
theorem put_bound {l : LImg} (hok : LOK l) (sid h : Nat) : 4 * l.set sid h + 3 < l.ws.length := by
  have hlg : l.lg ≤ 64 := Nat.le_trans hok.lg_le (by omega)
  have h1 : l.set sid h < 2 ^ l.lg := set_lt l hlg sid h
  rw [hok.len]; omega

/-- Way 0's key word after the write is the key. -/
theorem word_put_key {l : LImg} (hok : LOK l) (sid h : Nat) (v : BitVec 64) :
    (l.put sid h v).word (4 * l.set sid h) = l.key sid h := by
  have hb := put_bound hok sid h
  simp only [LImg.put, LImg.word, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (show 4 * l.set sid h + 1 ≠ 4 * l.set sid h by omega),
    List.getElem?_set_self (by simp only [List.length_set]; omega)]
  simp

/-- Way 0's value word after the write is the written word. -/
theorem word_put_val {l : LImg} (hok : LOK l) (sid h : Nat) (v : BitVec 64) :
    (l.put sid h v).word (4 * l.set sid h + 1) = v := by
  have hb := put_bound hok sid h
  simp only [LImg.put, LImg.word, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self (by simp only [List.length_set]; omega)]
  simp

/-- Way 1's key word after the write is way 0's old key word. -/
theorem word_put_old_key {l : LImg} (hok : LOK l) (sid h : Nat) (v : BitVec 64) :
    (l.put sid h v).word (4 * l.set sid h + 2) = l.word (4 * l.set sid h) := by
  have hb := put_bound hok sid h
  simp only [LImg.put, LImg.word, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (show 4 * l.set sid h + 1 ≠ 4 * l.set sid h + 2 by omega),
    List.getElem?_set_ne (show 4 * l.set sid h ≠ 4 * l.set sid h + 2 by omega),
    List.getElem?_set_ne (show 4 * l.set sid h + 3 ≠ 4 * l.set sid h + 2 by omega),
    List.getElem?_set_self (by omega)]
  simp [LImg.word, List.getD_eq_getElem?_getD]

/-- Way 1's value word after the write is way 0's old value word. -/
theorem word_put_old_val {l : LImg} (hok : LOK l) (sid h : Nat) (v : BitVec 64) :
    (l.put sid h v).word (4 * l.set sid h + 3) = l.word (4 * l.set sid h + 1) := by
  have hb := put_bound hok sid h
  simp only [LImg.put, LImg.word, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (show 4 * l.set sid h + 1 ≠ 4 * l.set sid h + 3 by omega),
    List.getElem?_set_ne (show 4 * l.set sid h ≠ 4 * l.set sid h + 3 by omega),
    List.getElem?_set_self (by simp only [List.length_set]; omega)]
  simp [LImg.word, List.getD_eq_getElem?_getD]

/-- Every word outside the key's four is untouched. -/
theorem word_put_ne (l : LImg) (sid h : Nat) (v : BitVec 64) {i : Nat}
    (hi : i < 4 * l.set sid h ∨ 4 * l.set sid h + 3 < i) :
    (l.put sid h v).word i = l.word i := by
  simp only [LImg.put, LImg.word, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (show 4 * l.set sid h + 1 ≠ i by omega),
    List.getElem?_set_ne (show 4 * l.set sid h ≠ i by omega),
    List.getElem?_set_ne (show 4 * l.set sid h + 3 ≠ i by omega),
    List.getElem?_set_ne (show 4 * l.set sid h + 2 ≠ i by omega)]

/-- **The written set, decoded**: way 0 is the new entry, way 1 is way 0 as it was. -/
theorem decSet_put_self {l : LImg} (hok : LOK l) (sid h : Nat) (v : BitVec 64)
    (hk : l.key sid h ≠ 0#64) :
    (l.put sid h v).decSet (l.set sid h)
      = some (wayOf (l.key sid h) v,
              wayOf (l.word (4 * l.set sid h)) (l.word (4 * l.set sid h + 1))) := by
  rw [LImg.decSet, word_put_key hok, word_put_val hok, word_put_old_key hok, word_put_old_val hok,
    if_neg (fun hz => hk hz.1)]

/-- **Every other set is untouched**, because its four words are. -/
theorem decSet_put_ne (l : LImg) (sid h : Nat) (v : BitVec 64) {j : Nat} (hj : j ≠ l.set sid h) :
    (l.put sid h v).decSet j = l.decSet j := by
  rw [LImg.decSet, LImg.decSet,
    word_put_ne l sid h v (show 4 * j < 4 * l.set sid h ∨ 4 * l.set sid h + 3 < 4 * j by omega),
    word_put_ne l sid h v (show 4 * j + 1 < 4 * l.set sid h ∨ 4 * l.set sid h + 3 < 4 * j + 1 by omega),
    word_put_ne l sid h v (show 4 * j + 2 < 4 * l.set sid h ∨ 4 * l.set sid h + 3 < 4 * j + 2 by omega),
    word_put_ne l sid h v (show 4 * j + 3 < 4 * l.set sid h ∨ 4 * l.set sid h + 3 < 4 * j + 3 by omega)]

end LImg

/-- The safety part survives a write: only words change, and `List.set` keeps the length. -/
theorem LOK.put {l : LImg} (hok : LOK l) (sid h : Nat) (v : BitVec 64) : LOK (l.put sid h v) where
  lg_le := hok.lg_le
  len := by rw [LImg.length_put]; exact hok.len
  gen_lt := hok.gen_lt
  wrap := by rw [LImg.base_put, LImg.length_put]; exact hok.wrap

/-- The new way 0, decoded, IS the model's new entry. -/
theorem wayOf_key {l : LImg} {s : RState} (hr : LocRel s l) {sid h : Nat} {q : BitVec 64} {v : Nat}
    (hh : h < 2 ^ 32) (hs : sid < 8) (hq : X86WP.Heap.fld q.toNat 0 32 = v) :
    LImg.wayOf (l.key sid h) q = some ⟨h, sid, v, s.lgen⟩ := by
  have hk : l.key sid h ≠ 0#64 := by
    rw [keyOf_eq, hr.gen]; exact keyOf_ne_zero hh hs hr.gen_lt hr.gen_pos
  rw [LImg.wayOf, if_neg hk, keyOf_eq, hr.gen, fld_keyOf_h hh hs hr.gen_lt,
    fld_keyOf_sid hh hs hr.gen_lt, fld_keyOf_gen hh hs hr.gen_lt, hq]

theorem putL {s : RState} {l : LImg} (hr : LocRel s l) {sid h : Nat} {q : BitVec 64} {v : Nat}
    (hh : h < 2 ^ 32) (hs : sid < 8) (hq : X86WP.Heap.fld q.toNat 0 32 = v) :
    LocRel (s.putLRaw sid h v) (l.put sid h q) := by
  have hlg : l.lg ≤ 64 := Nat.le_trans hr.ok.lg_le (by omega)
  have hlt : l.set sid h < 2 ^ l.lg := set_lt l hlg sid h
  have hidx : ConLecheX86.Model.locSet s.localLog h sid s.lgen = l.set sid h :=
    (set_eq_locSet hr sid h).symm
  have hk : l.key sid h ≠ 0#64 := by
    rw [keyOf_eq, hr.gen]; exact keyOf_ne_zero hh hs hr.gen_lt hr.gen_pos
  have hold : (match s.loc[ConLecheX86.Model.locSet s.localLog h sid s.lgen]? with
        | some (w, _) => w | none => none)
      = LImg.wayOf (l.word (4 * l.set sid h)) (l.word (4 * l.set sid h + 1)) := by
    rw [hidx, hr.sets _ hlt, LImg.decSet]
    by_cases hz : l.word (4 * l.set sid h) = 0#64 ∧ l.word (4 * l.set sid h + 2) = 0#64
    · rw [if_pos hz]; simp [LImg.wayOf, hz.1]
    · rw [if_neg hz]
  refine { ok := hr.ok.put sid h q, lg := ?_, gen := ?_, gen_lt := ?_, gen_pos := ?_,
           sets := ?_, big := ?_ }
  · exact hr.lg
  · exact hr.gen
  · exact hr.gen_lt
  · exact hr.gen_pos
  · intro j hj
    simp only [LImg.lg_put] at hj
    by_cases he : j = l.set sid h
    · subst he
      rw [ConLecheX86.Model.RState.putLRaw, hidx, Std.HashMap.getElem?_insert_self,
        LImg.decSet_put_self hr.ok sid h q hk, wayOf_key hr hh hs hq, ← hold, hidx]
      rfl
    · rw [ConLecheX86.Model.RState.putLRaw, Std.HashMap.getElem?_insert,
        if_neg (by simp only [beq_iff_eq, hidx]; omega),
        LImg.decSet_put_ne l sid h q he]
      exact hr.sets j hj
  · intro j hj
    simp only [LImg.lg_put] at hj
    rw [ConLecheX86.Model.RState.putLRaw, Std.HashMap.getElem?_insert,
      if_neg (by simp only [beq_iff_eq, hidx]; omega)]
    exact hr.big j hj

end ConLecheX86.Prove.Kept

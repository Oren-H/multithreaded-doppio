import ConLecheX86.Prove.Env.FactsLemmas

open Kraken.X64

open ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.Env.FactsOk

/-! ## Address arithmetic without wrap -/

theorem idx_sub {a b : BitVec 64} {o : Nat} (h : a.toNat = b.toNat + o) : (a - b).toNat = o := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_sub]; omega

theorem idx_add_sub {a b : BitVec 64} {o c : Nat} (h : a.toNat = b.toNat + o) (hc : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c - b).toNat = o + c := by
  have := a.isLt; have := b.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem add_c {a : BitVec 64} {c : Nat} (hc : a.toNat + c < 2 ^ 64) :
    (a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem add_mul8 {a v : BitVec 64} (h : a.toNat + 8 * v.toNat < 2 ^ 64) :
    (a + v * 8#64).toNat = a.toNat + 8 * v.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem sub_one_toNat {a : BitVec 64} (h : a.toNat ≠ 0) : (a - 1#64).toNat = a.toNat - 1 := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem toNat_ne_of_beq {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro he; have : a = b := BitVec.eq_of_toNat_eq he; simp [this] at h

/-! ## Halves and bytes of a word -/

theorem fld_lt (w : BitVec 64) (lo n : Nat) : fld w lo n < 2 ^ n := by
  unfold fld; exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem lo32 (w : BitVec 64) : (BitVec.setWidth 32 w).toNat = fld w 0 32 := by
  simp [fld, BitVec.toNat_setWidth]

theorem lo32_shr0 (w : BitVec 64) : (BitVec.setWidth 32 (w >>> 0)).toNat = fld w 0 32 := by
  simp [fld, BitVec.toNat_setWidth]

theorem lo32_64 (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = fld w 0 32 := by
  have h := lo32 w
  have h2 := fld_lt w 0 32
  rw [BitVec.toNat_setWidth, h]; omega

theorem byte_32 (w : BitVec 64) : (BitVec.setWidth 32 (BitVec.setWidth 8 w)).toNat = fld w 0 8 := by
  simp only [BitVec.toNat_setWidth, fld, Nat.pow_zero, Nat.div_one]; omega

theorem shr32 (w : BitVec 64) : (w >>> 32).toNat = fld w 32 32 := by
  have := w.isLt
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, fld]; omega

/-- The high half of word `o`, read as the high half (byte 4) of a 4-byte load at byte `8o + 4`. -/
theorem hi32_at (ws : List (BitVec 64)) {n o : Nat} (hn : n = 8 * o + 4) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (n / 8) 0#64 >>> (8 * (n % 8))))).toNat =
      fld (ws.getD o 0) 32 32 := by
  have h1 : n / 8 = o := by omega
  have h2 : 8 * (n % 8) = 32 := by omega
  rw [h1, h2, lo32_64]
  change fld (ws.getD o 0#64 >>> 32) 0 32 = fld (ws.getD o 0#64) 32 32
  have := (ws.getD o 0#64).isLt
  simp only [fld, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

theorem byte_eq_iff (w : BitVec 64) (c : Nat) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.ofNat 32 c) ↔ fld w 0 8 = c := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [byte_32, BitVec.toNat_ofNat] at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; rw [byte_32, BitVec.toNat_ofNat]; omega

theorem byte_beq_false (w : BitVec 64) (c : Nat) (hc : c < 2 ^ 32)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == BitVec.ofNat 32 c) = false) : fld w 0 8 ≠ c := by
  intro he; have := (byte_eq_iff w c hc).2 he; simp [this] at h

theorem lo32_eq_zero (w : BitVec 64) (h : BitVec.setWidth 32 w = 0#32) : fld w 0 32 = 0 := by
  have := congrArg BitVec.toNat h; rw [lo32] at this; exact this

theorem lo32_ne_zero (w : BitVec 64) (h : (BitVec.setWidth 32 w == 0#32) = false) : fld w 0 32 ≠ 0 := by
  intro he
  have : BitVec.setWidth 32 w = 0#32 := BitVec.eq_of_toNat_eq (by rw [lo32, he]; rfl)
  simp [this] at h

theorem ofNat8_eq (b c : Bool) : (BitVec.ofNat 8 b.toNat = BitVec.ofNat 8 c.toNat) ↔ b = c := by
  cases b <;> cases c <;> decide

theorem ofNat8_beq (b c : Bool) : (BitVec.ofNat 8 b.toNat == BitVec.ofNat 8 c.toNat) = (b == c) := by
  cases b <;> cases c <;> decide

theorem toNat_sw64 (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  simp [BitVec.toNat_setWidth]; omega

/-! ## A name's name word lies in the arena (`Base.name_word_lt`, over `Nat` so that `omega` reads it) -/

/-! ## The entry's Boolean algebra (the text's order of the tests) -/

theorem entry_bool {a b c d e f g r : Bool} (h1 : a = b) (h2 : a = c) (h3 : d = true ∨ e = true) :
    ((a == b) && (a == c) && (!(d || e) || (f && g)) && r) = (f && g && r) := by
  subst h1 h2; rcases h3 with h | h <;> subst h <;> simp

theorem entry_slice {a b c d e f g r : Bool} (h1 : a = b) (h2 : a = c) (hd : d = false) (he : e = false) :
    ((a == b) && (a == c) && (!(d || e) || (f && g)) && r) = r := by
  subst h1 h2 hd he; simp

theorem entry_fail1 {a b c d e f g r : Bool} (h : (a == b) = false) :
    ((a == b) && (a == c) && (!(d || e) || (f && g)) && r) = false := by
  simp [h]

theorem entry_fail2 {a b c d e f g r : Bool} (h : (a == c) = false) :
    ((a == b) && (a == c) && (!(d || e) || (f && g)) && r) = false := by
  simp [h]

end ConLecheX86.Prove.Env.FactsOk

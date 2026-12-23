import ConLecheX86.Prove.Env.LitRes
import ConLecheX86Text.G6b1
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Env.LitRes (litResC litWord litSlots hsl Keeps leaf_ret)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.Store (pack)

namespace ConLecheX86.Prove.Env.InstallCv

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

/-! ## The ghost values and what the code computes -/

/-- The ghost values of a call. -/
structure Args where
  /-- the arena words (`r15`) -/
  ws : List (BitVec 64)
  /-- the H slots (`S + 8192`) -/
  hs : List (BitVec 32)
  /-- the word at `S + 704` -/
  lr : BitVec 64
  /-- `S_ENV_BASE` -/
  eb : BitVec 64
  /-- `S_ENV_TOP = eb + 8 et` -/
  et : Nat
  /-- the ENV words from `S_ENV_TOP` to `S_ENV_LIMIT` (the free room) -/
  fr : List (BitVec 64)
  /-- the u32 cells at `rsi`: the count `p`, then the `p` handles (and anything after) -/
  ls : List (BitVec 32)
  /-- the name handle (`rdi`) -/
  n : Nat

/-- `S_ENV_TOP`. -/
def top (x : Args) : BitVec 64 := x.eb + BitVec.ofNat 64 (8 * x.et)

/-- `S_ENV_LIMIT`. -/
def lim (x : Args) : BitVec 64 := top x + BitVec.ofNat 64 (8 * x.fr.length)

/-- The count `p` of the lps list. -/
def cnt (x : Args) : Nat := (x.ls.getD 0 0#32).toNat

/-- The CREC's words: 6 header words and the list's words. -/
def size (x : Args) : Nat := 6 + (cnt x + 2) / 2

/-- The arena after the name word store: the low half of word `n + 2` is `et`. -/
def nameSet (ws : List (BitVec 64)) (n et : Nat) : List (BitVec 64) :=
  ws.set (n + 2) (putW (ws.getD (n + 2) 0#64) 0 .W32 (BitVec.ofNat 32 et))

/-- The u32 cells the copy writes: the count and the `p` handles, a zero pad when `p` is even. -/
def cells (x : Args) : List (BitVec 32) := x.ls.take (cnt x + 1) ++ (if cnt x % 2 = 0 then [0#32] else [])

/-- The six header words. -/
def hdr (t : MachineData) (x : Args) : List (BitVec 64) :=
  [pack (t.regs.rdx.toBitVec.toNat % 2 ^ 32) (size x), pack x.n (x.et + 6),
    pack (t.regs.rcx.toBitVec.toNat % 2 ^ 32) (t.regs.r8.toBitVec.toNat % 2 ^ 32), t.regs.r9.toBitVec, 0#64, 0#64]

/-- **The CREC's words** (`size` words). -/
def crec (t : MachineData) (x : Args) : List (BitVec 64) := hdr t x ++ join32 (cells x)

/-! ## The contract -/

/-- The cells the function reads or writes besides the arena: state words of `S` and the two lists. -/
def cellsPre (x : Args) (t : MachineData) : SepProp :=
  (t.regs.r15.toBitVec ↦₆₄* x.ws) ∗ ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr) ∗ ((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
    ((t.regs.r14.toBitVec + 1256#64) ↦₆₄ top x) ∗ ((t.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x) ∗
    (top x ↦₆₄* x.fr) ∗ (t.regs.rsi.toBitVec ↦₃₂* x.ls)

/-- The cells after a successful install. -/
def cellsPost (x : Args) (t : MachineData) : SepProp :=
  (t.regs.r15.toBitVec ↦₆₄* nameSet x.ws x.n x.et) ∗ ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄ litWord x.lr (nameSet x.ws x.n x.et) x.hs x.n) ∗
    ((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
    ((t.regs.r14.toBitVec + 1256#64) ↦₆₄ (top x + BitVec.ofNat 64 (8 * size x))) ∗
    ((t.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x) ∗
    (top x ↦₆₄* (crec t x ++ x.fr.drop (size x))) ∗ (t.regs.rsi.toBitVec ↦₃₂* x.ls)

variable [XHost]

/-- **The contract of `env_install_cv`** (System V; `rdi` = the name, `rsi` = the u32 lps list, `edx` = c0's low half,
`ecx` = the type, `r8d` = c2's high half, `r9` = c3; `r14` = S, `r15` = B). Ends: a give-up (`cl_exhausted`, ENV
full). -/
def envCvC : Contract Args where
  pre x t := cellsPre x t
  args x t := t.regs.rdi.toBitVec.toNat = x.n ∧ x.n < 2 ^ 32 ∧ x.n + 3 ≤ x.ws.length ∧ 101 ≤ x.hs.length ∧
    (∀ i ∈ litSlots, hsl x.hs i + 3 ≤ x.ws.length) ∧ cnt x + 1 ≤ x.ls.length ∧
    8 * (x.et + x.fr.length) < 2 ^ 64 ∧ x.et + x.fr.length ≤ 2 ^ 32 ∧ 4 * x.ls.length < 2 ^ 64
  post x t _ := cellsPost x t
  res x t s := s.regs.rax.toBitVec = top x ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
    s.regs.r9 = t.regs.r9 ∧ size x ≤ x.fr.length
  ends _ t a s := GiveUpAt t a s
  acc x t := WrOK t.regs.r15.toBitVec (8 * x.ws.length) ∧ RdOK (t.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧
    WrOK (t.regs.r14.toBitVec + 704#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1248#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 1256#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1264#64) 8 ∧
    WrOK (top x) (8 * x.fr.length) ∧ RdOK t.regs.rsi.toBitVec (4 * x.ls.length)

open X86WP.Heap.SepProp

theorem sub_shr3 (a : BitVec 64) (k : Nat) (hk : 8 * k < 2 ^ 64) :
    ((a + BitVec.ofNat 64 (8 * k) - a) >>> 3).toNat = k := by
  rw [show a + BitVec.ofNat 64 (8 * k) - a = BitVec.ofNat 64 (8 * k) by
      rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow]
  omega

theorem r11_toNat (v : BitVec 32) : ((BitVec.setWidth 64 v + 2#64) >>> 1 + 6#64).toNat = 6 + (v.toNat + 2) / 2 := by
  have hv := v.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat]
  omega

theorem or_shl_pack {a b : BitVec 64} {x y : Nat} (ha : a.toNat = y) (hb : b.toNat = x) (hx : x < 2 ^ 32)
    (hy : y < 2 ^ 32) : (a <<< 32 ||| b) = pack x y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ha, hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    mul_two_pow_lor _ hx]
  rw [show pack x y = BitVec.ofNat 64 (x + y * 2 ^ 32) from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem or_shl_pack' {a b : BitVec 64} {x y : Nat} (ha : a.toNat % 2 ^ 32 = y) (hb : b.toNat = x) (hx : x < 2 ^ 32) :
    (b ||| a <<< 32) = pack x y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hb, Nat.shiftLeft_eq]
  have : a.toNat * 2 ^ 32 % 2 ^ 64 = (a.toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [show (2:Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by rfl, Nat.mul_mod_mul_right]
  rw [this, ha, lor_mul_two_pow _ hx]
  rw [show pack x y = BitVec.ofNat 64 (x + y * 2 ^ 32) from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := Nat.mod_lt a.toNat (show 0 < 2^32 by decide); omega)]

theorem sw32_ofNat (e : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 e) = BitVec.ofNat 32 e := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem zext32_toNat (r : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))

theorem six_sets {α : Type} (l : List α) (hl : l.length = 6) (a b c d e f : α) :
    (((((l.set 3 a).set 4 b).set 5 c).set 2 d).set 0 e).set 1 f = [e, f, d, a, b, c] := by
  match l, hl with
  | [_, _, _, _, _, _], _ => rfl

theorem cells0 (ls : List (BitVec 32)) (X : List (BitVec 32)) : ls.take 0 ++ X.drop 0 = X := by simp

theorem low_bit (v : BitVec 64) : (BitVec.setWidth 8 v &&& 1#8).toNat = v.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.and_one_is_mod]
  omega

theorem bit_odd {v : BitVec 64} (h : (BitVec.setWidth 8 v &&& 1#8 == 0#8) = false) : v.toNat % 2 = 1 := by
  rw [beq_eq_false_iff_ne] at h
  have : (BitVec.setWidth 8 v &&& 1#8).toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  rw [low_bit] at this; omega

theorem bit_even {v : BitVec 64} (h : BitVec.setWidth 8 v &&& 1#8 = 0#8) : v.toNat % 2 = 0 := by
  have := congrArg BitVec.toNat h
  rw [low_bit] at this; exact this

theorem rdx_last {a b : BitVec 64} {c : Nat} (h : a + 1#64 = b) (hb : b.toNat = c + 1) (ha : a.toNat < c + 1) :
    a.toNat = c := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, hb] at this
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem rdx_next {a b : BitVec 64} {c : Nat} (h : (a + 1#64 == b) = false) (hb : b.toNat = c + 1)
    (ha : a.toNat < c + 1) : (a + 1#64).toNat = a.toNat + 1 ∧ a.toNat + 1 < c + 1 := by
  rw [beq_eq_false_iff_ne] at h
  have e : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := b.isLt; omega
  refine ⟨e, ?_⟩
  have : a.toNat + 1 ≠ c + 1 := fun h' => h (BitVec.eq_of_toNat_eq (by rw [e, hb, h']))
  omega

theorem set_step {α : Type} (ls X : List α) (j : Nat) (d : α) (h1 : j < ls.length) (h2 : j < X.length) :
    (ls.take j ++ X.drop j).set j (ls.getD j d) = ls.take (j + 1) ++ X.drop (j + 1) := by
  rw [List.set_append_right _ _ (by simp; omega)]
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt h1), Nat.sub_self]
  rw [List.take_add_one, List.append_assoc, List.drop_eq_getElem_cons h2, List.set_cons_zero,
    List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  simp

theorem pad_step {α : Type} (A X : List α) (v : α) (h : A.length < A.length + X.length) :
    (A ++ X).set A.length v = A ++ [v] ++ X.drop 1 := by
  rw [List.set_append_right _ _ (by omega), Nat.sub_self]
  cases X with
  | nil => simp at h
  | cons y X => simp

/-- The CREC's tail words and the free words after them, from the 6 header words and the u32 cells. -/
theorem tail_words (a : BitVec 64) (hd : List (BitVec 64)) (hhd : hd.length = 6) (cs : List (BitVec 32))
    (hcs : cs.length % 2 = 0) (Y : List (BitVec 64)) :
    ((a ↦₆₄* hd) ∗ ((a + 48#64) ↦₃₂* (cs ++ halves Y))) = (a ↦₆₄* (hd ++ join32 cs ++ Y)) := by
  rw [List.append_assoc, WordList.words_append, hhd, show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl,
    words_halves (a + 48#64), halves_append, halves_join cs hcs]

theorem idx4 (a b : BitVec 64) (h : b.toNat < 2 ^ 62) :
    (a + b * 4#64 + 48#64 - (a + 48#64)).toNat / 4 = b.toNat := by
  have e : a + b * 4#64 + 48#64 - (a + 48#64) = b * 4#64 := by bv_omega
  rw [e, BitVec.toNat_mul]
  simp only [BitVec.toNat_ofNat]
  omega

theorem cells_even (x : Args) (h : cnt x + 1 ≤ x.ls.length) : (cells x).length % 2 = 0 := by
  unfold cells
  split <;> simp only [List.length_append, List.length_take, List.length_cons, List.length_nil] <;> omega

inductive Cut | entry | copy

/-- The registers at every cut: System V's, DF, `Kept`, the entry's alignment and stack. -/
def Base (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    Kraken.X64.Stack.EntryAligned s ∧ StackOK 0 s ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
    s.regs.r9 = t.regs.r9

/-- **A tail jump into a contract, as an exit of a region**: at the jump the stack is as at the function's entry, the callee's `pre` and a frame `R`
beside; every outcome of the callee continues to `T`. -/
theorem exit_tail {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α} {R : SepProp}
    {ra : Int64} {s : MachineData} {M : DataMem → Prop} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : ∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : Kraken.X64.Stack.EntryAligned s) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, M m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s M := by
  refine X86WP.Loop.exit_runs fun m hm => ?_
  have h1 := hmem m hm
  exact hc.use (x := x) (R := R) (ra := ra) (t := { s with dmem := m })
    ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) (sat_split_retCell h1)⟩
    hargs hacc hstk (fun st h => Eventually.done _ (hout m st hm h))

theorem envCvC_pre (x : Args) (u : MachineData) : envCvC.pre x u = cellsPre x u := rfl

/-! ## The contract is met -/

end ConLecheX86.Prove.Env.InstallCv

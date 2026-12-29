import X86Arm.Kernel.Laid
import Doppio.Bytes.Fast

/-!
# A part, checked by Lean's kernel

`walk` translates the directives of a part and lays the result over the bytes of the file, which are ONE number: Lean's
kernel computes with large numbers much faster than with lists. The live flags after each directive are one number too,
four bits each. `Laid.of_check` says that what it accepts holds.
-/

namespace X86Arm.Kernel

open X86Arm.Bytes
open Doppio (File Segment)
open Doppio.Bytes (nameKey force force_eq)
open Kraken (Directive)

/-- The word `w` at the address `a` is the instruction `x`. -/
def instrOk (t : Tree) (a w : Nat) (x : AInstr) : Bool :=
  match resolve t.place a x with
  | some y => decide (decode w = some (.instr y))
  | none => false

/-- The label `l` is at the address `a`, and is the directive `i`. -/
def labelOk (t : Tree) (i a : Nat) (l : String) : Bool :=
  match t.find (nameKey l) with
  | some e => Nat.beq (e % 4294967296) a && Nat.beq (e / 4294967296 % 4294967296) i
  | none => false

/-- The directives `ds` of a block of code, laid over the bytes in the number `N`; then `k`. -/
def cells (t : Tree) : List ADir → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Bool) → Bool
  | [], N, i, a, n, k => k N i a n
  | .label l :: ds, N, i, a, n, k =>
    labelOk t i a l && force (Nat.succ i) fun i' => force (Nat.succ n) fun n' => cells t ds N i' a n' k
  | .instr x :: ds, N, i, a, n, k =>
    force (Nat.mod N 4294967296) (fun w => instrOk t a w x) &&
      force (Nat.shiftRight N 32) fun N' => force (Nat.succ i) fun i' => force (Nat.add a 4) fun a' =>
        cells t ds N' i' a' n k
  | .word n (.int64 v) :: ds, N, i, a, m, k =>
    (Nat.beq n 4 && Nat.beq v.toBitVec.toNat 3556769793) &&
      (Nat.beq (Nat.mod N 4294967296) 3556769793 && force (Nat.shiftRight N 32) fun N' => force (Nat.succ i) fun i' =>
        force (Nat.add a 4) fun a' => cells t ds N' i' a' m k)
  | _, _, _, _, _, _ => false

/-- At the end of a part: the place must be `u`, the flags `gu`. -/
def done (u : Pos) (i a n : Nat) : Bool := Nat.beq i u.i && (Nat.beq a u.a && Nat.beq n u.n)

/-- The directives `ds` of a part of code, translated and laid over the bytes in the number `N`. The number `G` has the
live flags after each of them. At the end the place must be `u`, the flags `gu`. -/
def walk (t : Tree) (u : Pos) (gu : Nat) : XProg → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, i, a, n, g => done u i a n && Nat.beq g gu
  | d :: ds, G, N, i, a, n, g =>
    force (Nat.mod G 16) fun g' =>
    match trDir t.live (liveOf g) (liveOf g') d with
    | some b => cells t b N i a n fun N i a n => force (Nat.shiftRight G 4) fun G' => walk t u gu ds G' N i a n g'
    | none => false

/-- The label `l` is at the address `a`, is the directive `i`, and no flag is live there. -/
def dataLabelOk (t : Tree) (i a : Nat) (l : String) : Bool :=
  match t.find (nameKey l) with
  | some e => Nat.beq (e % 4294967296) a && (Nat.beq (e / 4294967296 % 4294967296) i &&
      Nat.beq (e / 18446744073709551616) 0)
  | none => false

/-- The directives `ds` of a part of tables, laid over the bytes in the number `N`. The translator leaves them as they
are. -/
def walkData (t : Tree) (u : Pos) : XProg → Nat → Nat → Nat → Nat → Bool
  | [], _, i, a, n => done u i a n
  | .label l :: ds, N, i, a, n =>
    dataLabelOk t i a l && force (Nat.succ i) fun i' => force (Nat.succ n) fun n' => walkData t u ds N i' a n'
  | .word k (.int64 v) :: ds, N, i, a, n =>
    (Doppio.Bytes.wordOk k && (Nat.beq (Nat.mod N (Nat.pow 256 k)) (Nat.mod v.toBitVec.toNat (Nat.pow 256 k)) &&
        !(Nat.beq k 4 && Nat.beq v.toBitVec.toNat 3556769793))) &&
      force (Nat.shiftRight N (Nat.mul 8 k)) fun N' => force (Nat.succ i) fun i' => force (Nat.add a k) fun a' =>
        walkData t u ds N' i' a' n
  | .byteArray c :: ds, N, i, a, n =>
    decide (Doppio.Bytes.leBytes c.size N = c.data.toList.map UInt8.toNat) &&
      force (Nat.shiftRight N (Nat.mul 8 c.size)) fun N' => force (Nat.succ i) fun i' => force (Nat.add a c.size) fun a' =>
        walkData t u ds N' i' a' n
  | _, _, _, _, _ => false

/-! ## Soundness -/

/-- The `m` bytes of the number `N` are the bytes at the address `a`. -/
def Reads (f : File) (g : Segment) (a m N : Nat) : Prop := Doppio.Bytes.Reads (g.section f) (a - g.addr) m N

theorem Reads.byte {f : File} {g : Segment} {a m N j : Nat} (h : Reads f g a m N) (hj : j < m) :
    f.byte (g.offset + (a - g.addr) + j) = N / 256 ^ j % 256 := by
  rw [h j hj, Nat.add_assoc]; rfl

theorem Reads.shift {f : File} {g : Segment} {a m N n : Nat} (h : Reads f g a m N) (hg : g.addr ≤ a) (hn : n ≤ m) :
    Reads f g (a + n) (m - n) (N >>> (8 * n)) := by
  unfold Reads at h ⊢
  rw [show a + n - g.addr = a - g.addr + n by omega]
  exact Doppio.Bytes.Reads.shift h hn

/-- The segment `g` is the one that the processor reads code from. -/
def CodeAt (f : File) (g : Segment) : Prop :=
  g ∈ f.loaded ∧ ∀ a, g.addr ≤ a → a < g.addr + g.filesz →
    f.code.find? (fun g => g.addr ≤ a && a < g.addr + g.filesz) = some g

theorem word_eq (N : Nat) : ((List.range 4).map fun i => N / 256 ^ i % 256).foldr (fun b v => b + 256 * v) 0 =
    N % 4294967296 := by
  show N / 256 ^ 0 % 256 + 256 * (N / 256 ^ 1 % 256 + 256 * (N / 256 ^ 2 % 256 + 256 * (N / 256 ^ 3 % 256 + 256 * 0))) = _
  omega

/-- What the processor reads at an address of code: the low 32 bits of the number. -/
theorem fetch_word {f : File} {g : Segment} (hc : CodeAt f g) {a m N : Nat} (h : Reads f g a m N) (hm : 4 ≤ m)
    (ha : g.addr ≤ a) (h4 : a % 4 = 0) (he : a + 4 ≤ g.addr + g.filesz) (hs : a < 2 ^ 32) :
    Bytes.fetch f (.ofNat a) = decode (N % 4294967296) := by
  rw [← fetchBy_eq f (by omega)]
  unfold fetchBy
  rw [hc.2 a ha (by omega)]
  dsimp only
  rw [ite_eq_left ⟨h4, he⟩, ← word_eq]
  congr 2
  apply List.map_congr_left
  intro i hi
  exact h.byte (by have := List.mem_range.mp hi; omega)

theorem labelOk_place {t : Tree} {i a : Nat} {l : String} (h : labelOk t i a l = true) : t.place l = some (a, i) := by
  unfold labelOk at h
  unfold Tree.place
  split at h
  · rename_i e he
    rw [Bool.and_eq_true] at h
    rw [he, Option.map_some, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  · cases h

theorem hasData {f : File} {g : Segment} {a m N : Nat} {bs : List (BitVec 8)} (hg : g ∈ f.loaded) (ha : g.addr ≤ a)
    (h : Reads f g a m N) (hm : bs.length ≤ m) (he : a + bs.length ≤ g.addr + g.filesz)
    (hb : bs.map BitVec.toNat = Doppio.Bytes.leBytes bs.length N) : HasData f a bs := by
  refine ⟨g, ⟨hg, ha, he⟩, fun j b hj => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  rw [h.byte (by omega)]
  have := congrArg (·[j]?) hb
  rw [List.getElem?_map, hj, Doppio.Bytes.leBytes_getElem? _ _ _ hlt] at this
  exact (Option.some.inj this).symm

theorem leBytes_lt : ∀ (k N : Nat), ∀ b ∈ Doppio.Bytes.leBytes k N, b < 256
  | 0, _, b, h => by cases h
  | k + 1, N, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.mod_lt _ (by decide)
    · exact leBytes_lt k _ b h

theorem leBytes_mod (k N : Nat) : Doppio.Bytes.leBytes k (N % 256 ^ k) = Doppio.Bytes.leBytes k N := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < k
  · have hd : (256 : Nat) ∣ 256 ^ (k - j) := ⟨256 ^ (k - j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
    rw [Doppio.Bytes.leBytes_getElem? _ _ _ hj, Doppio.Bytes.leBytes_getElem? _ _ _ hj,
      show (256 : Nat) ^ k = 256 ^ j * 256 ^ (k - j) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]
  · rw [List.getElem?_eq_none (by rw [Doppio.Bytes.leBytes_length]; omega),
      List.getElem?_eq_none (by rw [Doppio.Bytes.leBytes_length]; omega)]

/-- The bytes of a data word. -/
theorem word_bytes {k N : Nat} {v : Int64} (hk : Doppio.Bytes.wordOk k = true)
    (h : N % 256 ^ k = v.toBitVec.toNat % 256 ^ k) :
    (@dirImage noLabels (.word k (.int64 v)) 0).map BitVec.toNat = Doppio.Bytes.leBytes k N := by
  have hn : k = 8 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by
    simp only [Doppio.Bytes.wordOk, Bool.or_eq_true, Nat.beq_eq] at hk
    omega
  have hi : v.toInt = v.toBitVec.toNat ∨ v.toInt = (v.toBitVec.toNat : Int) - 2 ^ 64 := by
    rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]
    split <;> simp
  have e : @dirImage noLabels (.word k (.int64 v)) 0 = (Int.toBytes k v.toInt).map (·.toBitVec) := rfl
  rw [e, Doppio.Bytes.word_image_aux k hn v.toInt _ v.toBitVec.isLt hi, List.map_map, ← h, leBytes_mod]
  refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
  show (BitVec.ofNat 8 b).toNat = b
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (leBytes_lt _ _ _ hb)]

theorem svc_of {n : Nat} {v : Int64} (h : (Nat.beq n 4 && Nat.beq v.toBitVec.toNat 3556769793) = true) :
    (.word n (.int64 v) : ADir) = svc := by
  rw [Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1]
  have : v = 0xd4000001 := Int64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h.2))
  rw [this]; rfl

theorem decode_svc : decode 3556769793 = some .syscall := by decide

theorem not_label {d : ADir} (h : one d = 0) (n : Nat) : n + one d = n := by rw [h]; rfl

/-- What `cells` accepts, the file holds; and then `k` accepts what is left. -/
theorem cells_sound {f : File} {t : Tree} {g : Segment} (hc : CodeAt f g) (hs : g.addr + g.filesz < 2 ^ 32)
    {k : Nat → Nat → Nat → Nat → Bool} : ∀ {ds : List ADir} {N i a n : Nat}, cells t ds N i a n k = true →
    ∃ N' i' a' n', k N' i' a' n' = true ∧ a ≤ a' ∧ ∀ m, a' ≤ a + m → a' ≤ g.addr + g.filesz → g.addr ≤ a →
      a % 4 = 0 → Reads f g a m N →
      Cells f t.place ⟨i, a, n⟩ ds ⟨i', a', n'⟩ ∧ a' % 4 = 0 ∧ Reads f g a' (m - (a' - a)) N'
  | [], N, i, a, n, h =>
    ⟨N, i, a, n, h, Nat.le_refl _, fun m _ _ _ h4 hr => ⟨.nil, h4, by rwa [Nat.sub_self, Nat.sub_zero]⟩⟩
  | .label l :: ds, N, i, a, n, h => by
    simp only [cells, force_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨N', i', a', n', h3, h4, h5⟩ := cells_sound hc hs h2
    refine ⟨N', i', a', n', h3, h4, fun m h6 h7 h8 h9 h10 => ?_⟩
    obtain ⟨c1, c2⟩ := h5 m h6 h7 h8 h9 h10
    exact ⟨.cons (d := .label l) (b := a) ⟨labelOk_place h1, rfl⟩ c1, c2⟩
  | .instr x :: ds, N, i, a, n, h => by
    simp only [cells, force_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨N', i', a', n', h3, h4, h5⟩ := cells_sound hc hs h2
    have h4 : a + 4 ≤ a' := h4
    refine ⟨N', i', a', n', h3, by omega, fun m h6 h7 h8 h9 h10 => ?_⟩
    obtain ⟨c1, c2, c3⟩ := h5 (m - 4) (show a' ≤ a + 4 + (m - 4) by omega) h7 (show g.addr ≤ a + 4 by omega)
      (show (a + 4) % 4 = 0 by omega) (h10.shift h8 (by omega))
    refine ⟨.cons (d := .instr x) (b := a + 4) ⟨rfl, ⟨g, hc.1, h8, by omega⟩, ?_⟩ c1, c2, ?_⟩
    · unfold instrOk at h1
      split at h1
      · rename_i y hy
        exact ⟨y, hy, (fetch_word hc h10 (by omega) h8 h9 (by omega) (by omega)).trans (of_decide_eq_true h1)⟩
      · cases h1
    · have c3 : Reads f g a' (m - 4 - (a' - (a + 4))) N' := c3
      rwa [show m - 4 - (a' - (a + 4)) = m - (a' - a) by omega] at c3
  | .word n (.int64 v) :: ds, N, i, a, l, h => by
    simp only [cells, force_eq] at h
    rw [Bool.and_eq_true, @Bool.and_eq_true (Nat.beq (Nat.mod N _) _)] at h
    obtain ⟨h0, h1, h2⟩ := h
    obtain ⟨N', i', a', n', h3, h4, h5⟩ := cells_sound hc hs h2
    have h4 : a + 4 ≤ a' := h4
    have h1 : N % 4294967296 = 3556769793 := Nat.eq_of_beq_eq_true h1
    refine ⟨N', i', a', n', h3, by omega, fun m h6 h7 h8 h9 h10 => ?_⟩
    obtain ⟨c1, c2, c3⟩ := h5 (m - 4) (show a' ≤ a + 4 + (m - 4) by omega) h7 (show g.addr ≤ a + 4 by omega)
      (show (a + 4) % 4 = 0 by omega) (h10.shift h8 (by omega))
    rw [svc_of h0]
    refine ⟨.cons (d := svc) (b := a + 4) ⟨rfl, ?_, fun _ => ?_⟩ c1, c2, ?_⟩
    · have hl : (@dirImage noLabels (.word 4 (.int64 0xd4000001)) 0).length = 4 := by
        simp [dirImage, Int.toBytes_length]
      refine hasData hc.1 h8 h10 (by rw [hl]; omega) (by rw [hl]; omega) ?_
      rw [hl]
      exact word_bytes rfl h1
    · rw [fetch_word hc h10 (by omega) h8 h9 (by omega) (by omega), h1, decode_svc]
    · have c3 : Reads f g a' (m - 4 - (a' - (a + 4))) N' := c3
      rwa [show m - 4 - (a' - (a + 4)) = m - (a' - a) by omega] at c3
  | .word _ (.label _) :: _, _, _, _, _, h | .word _ (.add _ _) :: _, _, _, _, _, h
  | .word _ (.sub _ _) :: _, _, _, _, _, h | .word _ (.pg_hi21 _) :: _, _, _, _, _, h
  | .word _ (.lo12 _) :: _, _, _, _, _, h | .word _ .after_current_instruction :: _, _, _, _, _, h
  | .byteArray _ :: _, _, _, _, _, h | .align _ _ :: _, _, _, _, _, h
  | .nop _ :: _, _, _, _, _, h | .nops _ :: _, _, _, _, _, h => by simp [cells] at h

theorem done_eq {u : Pos} {i a n : Nat} (h : done u i a n = true) : u = ⟨i, a, n⟩ := by
  unfold done at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, Nat.eq_of_beq_eq_true h.2.2]

theorem walk_sound {f : File} {t : Tree} {g : Segment} (hc : CodeAt f g) (hs : g.addr + g.filesz < 2 ^ 32)
    {u : Pos} {gu : Nat} (hu : u.a ≤ g.addr + g.filesz) : ∀ {ds : XProg} {G N i a n l : Nat},
    walk t u gu ds G N i a n l = true → a ≤ u.a ∧ ∀ m, u.a ≤ a + m → g.addr ≤ a → a % 4 = 0 → Reads f g a m N →
      Laid f t ⟨⟨i, a, n⟩, liveOf l⟩ ds ⟨u, liveOf gu⟩
  | [], G, N, i, a, n, l, h => by
    unfold walk at h
    rw [Bool.and_eq_true] at h
    rw [done_eq h.1, Nat.eq_of_beq_eq_true h.2]
    exact ⟨Nat.le_refl _, fun _ _ _ _ _ => Laid.nil⟩
  | d :: ds, G, N, i, a, n, l, h => by
    simp only [walk, force_eq] at h
    split at h
    · rename_i b hb
      obtain ⟨N', i', a', n', h1, h2, h3⟩ := cells_sound hc hs h
      obtain ⟨h4, h5⟩ := walk_sound hc hs hu h1
      refine ⟨by omega, fun m h6 h7 h8 h9 => ?_⟩
      obtain ⟨c1, c2, c3⟩ := h3 m (by omega) (by omega) h7 h8 h9
      obtain ⟨bs, r1, r2⟩ := h5 _ (by omega) (by omega) c2 c3
      exact ⟨b :: bs, .cons hb r1, c1.append r2⟩
    · cases h

theorem dataLabelOk_place {t : Tree} {i a : Nat} {l : String} (h : dataLabelOk t i a l = true) :
    t.place l = some (a, i) ∧ t.live l = some .none := by
  unfold dataLabelOk at h
  unfold Tree.place Tree.live
  split at h
  · rename_i e he
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rw [he, Option.map_some, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, Option.map_some,
      Nat.eq_of_beq_eq_true h.2.2]
    exact ⟨rfl, rfl⟩
  · cases h

theorem walkData_sound {f : File} {t : Tree} {g : Segment} (hg : g ∈ f.loaded)
    {u : Pos} (hu : u.a ≤ g.addr + g.filesz) : ∀ {ds : XProg} {N i a n : Nat},
    walkData t u ds N i a n = true → a ≤ u.a ∧ ∀ m, u.a ≤ a + m → g.addr ≤ a → Reads f g a m N →
      Laid f t ⟨⟨i, a, n⟩, .none⟩ ds ⟨u, .none⟩
  | [], N, i, a, n, h => by
    unfold walkData at h
    rw [done_eq h]
    exact ⟨Nat.le_refl _, fun _ _ _ _ => Laid.nil⟩
  | .label l :: ds, N, i, a, n, h => by
    simp only [walkData, force_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨p1, p2⟩ := dataLabelOk_place h1
    obtain ⟨h4, h5⟩ := walkData_sound hg hu h2
    refine ⟨h4, fun m h6 h7 h8 => ?_⟩
    obtain ⟨bs, r1, r2⟩ := h5 m h6 h7 h8
    refine ⟨[.label l] :: bs, .cons (g1 := .none) ?_ r1, .cons (d := .label l) (b := a) ⟨p1, rfl⟩ r2⟩
    show (if t.live l = some .none ∧ Live.none = .none then _ else _) = _
    rw [ite_eq_left ⟨p2, rfl⟩]
  | .word k (.int64 v) :: ds, N, i, a, n, h => by
    simp only [walkData, force_eq] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h0, h1, h3⟩, h2⟩ := h
    have h1 : N % 256 ^ k = v.toBitVec.toNat % 256 ^ k := Nat.eq_of_beq_eq_true h1
    obtain ⟨h4, h5⟩ := walkData_sound hg hu h2
    have h4 : a + k ≤ u.a := h4
    refine ⟨by omega, fun m h6 h7 h8 => ?_⟩
    obtain ⟨bs, r1, r2⟩ := h5 (m - k) (show u.a ≤ a + k + (m - k) by omega) (show g.addr ≤ a + k by omega)
      (h8.shift h7 (by omega))
    refine ⟨[.word k (.int64 v)] :: bs, .cons (g1 := .none) ?_ r1,
      .cons (d := .word k (.int64 v)) (b := a + k) ⟨rfl, ?_, fun e => ?_⟩ r2⟩
    · show (if Live.none = .none ∧ Live.none = .none then _ else _) = _
      rw [ite_eq_left ⟨rfl, rfl⟩]; rfl
    · have hl : (@dirImage noLabels (.word k (.int64 v)) 0).length = k := by simp [dirImage, Int.toBytes_length]
      refine hasData hg h7 h8 (by rw [hl]; omega) (by rw [hl]; omega) ?_
      rw [hl]
      exact word_bytes h0 h1
    · injection e with e1 e2
      injection e2 with e2
      rw [e1, e2] at h3
      exact absurd h3 (by decide)
  | .byteArray c :: ds, N, i, a, n, h => by
    simp only [walkData, force_eq] at h
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h4, h5⟩ := walkData_sound hg hu h2
    have h4 : a + c.size ≤ u.a := h4
    refine ⟨by omega, fun m h6 h7 h8 => ?_⟩
    obtain ⟨bs, r1, r2⟩ := h5 (m - c.size) (show u.a ≤ a + c.size + (m - c.size) by omega)
      (show g.addr ≤ a + c.size by omega) (h8.shift h7 (by omega))
    refine ⟨[.byteArray c] :: bs, .cons (g1 := .none) ?_ r1, .cons (d := .byteArray c) (b := a + c.size) ⟨rfl, ?_⟩ r2⟩
    · show (if Live.none = .none ∧ Live.none = .none then _ else _) = _
      rw [ite_eq_left ⟨rfl, rfl⟩]
    · have hl : (@dirImage noLabels (.byteArray c) 0).length = c.size := by
        show (c.data.toList.map _).length = _
        rw [List.length_map, Array.length_toList]
        rfl
      refine hasData hg h7 h8 (by rw [hl]; omega) (by rw [hl]; omega) ?_
      rw [hl, h1]
      show (c.data.toList.map (·.toBitVec)).map BitVec.toNat = _
      rw [List.map_map]
      rfl
  | .word _ (.label _) :: _, _, _, _, _, h | .word _ (.add _ _) :: _, _, _, _, _, h
  | .word _ (.sub _ _) :: _, _, _, _, _, h | .word _ .after_current_instruction :: _, _, _, _, _, h
  | .instr _ :: _, _, _, _, _, h | .align _ _ :: _, _, _, _, _, h
  | .nop _ :: _, _, _, _, _, h | .nops _ :: _, _, _, _, _, h => by simp [walkData] at h

/-! ## The checks that Lean's kernel computes -/

/-- The number that holds the bytes of the file at the addresses from `a` to `b`. -/
def window (f : File) (g : Segment) (a b : Nat) : Nat := (g.section f).window (Nat.sub a g.addr) (Nat.sub b a)

/-- The bytes at the addresses from `a` to `b` are the segment's, and in the file. -/
def inside (f : File) (g : Segment) (a b : Nat) : Bool :=
  Nat.ble g.addr a && (Nat.ble b (g.addr + g.filesz) && Nat.ble (g.offset + (b - g.addr)) f.size)

theorem reads_window {f : File} {g : Segment} (hw : f.WF) {a b : Nat} (hi : inside f g a b = true) (hab : a ≤ b) :
    g.addr ≤ a ∧ b ≤ g.addr + g.filesz ∧ Reads f g a (b - a) (window f g a b) := by
  unfold inside at hi
  rw [Bool.and_eq_true, Bool.and_eq_true] at hi
  have h1 := Nat.le_of_ble_eq_true hi.1
  have h3 := Nat.le_of_ble_eq_true hi.2.2
  refine ⟨h1, Nat.le_of_ble_eq_true hi.2.1, fun j hj => ?_⟩
  exact Doppio.Bytes.Section.window_byte (s := g.section f) hw hj
    (show g.offset + (a - g.addr) + (b - a) ≤ f.size by omega)

/-- **The check of a part of code**, from the place `s` to the place `u`. -/
def codeCheck (f : File) (g : Segment) (t : Tree) (s : Pos) (gs : Nat) (ds : XProg) (G : Nat) (u : Pos) (gu : Nat) : Bool :=
  inside f g s.a u.a && (Nat.beq (Nat.mod s.a 4) 0 && walk t u gu ds G (window f g s.a u.a) s.i s.a s.n gs)

/-- **The check of a part of tables.** -/
def dataCheck (f : File) (g : Segment) (t : Tree) (s : Pos) (ds : XProg) (u : Pos) : Bool :=
  inside f g s.a u.a && walkData t u ds (window f g s.a u.a) s.i s.a s.n

/-- **The check of a part that is written for AArch64.** -/
def armCheck (f : File) (g : Segment) (t : Tree) (s : Pos) (ds : AProg) (u : Pos) : Bool :=
  inside f g s.a u.a && (Nat.beq (Nat.mod s.a 4) 0 &&
    cells t ds (window f g s.a u.a) s.i s.a s.n fun _ i a n => done u i a n)

/-- The segment `g` is the only one with code at its addresses. -/
def codeAt (f : File) (g : Segment) : Bool :=
  f.loaded.contains g && (find f.code && Nat.blt (g.addr + g.filesz) 4294967296)
where
  find : List Segment → Bool
    | [] => false
    | h :: hs => decide (h = g) || ((Nat.ble (h.addr + h.filesz) g.addr || Nat.ble (g.addr + g.filesz) h.addr) && find hs)

theorem codeAt_sound {f : File} {g : Segment} (h : codeAt f g = true) : CodeAt f g ∧ g.addr + g.filesz < 2 ^ 32 := by
  unfold codeAt at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨⟨List.contains_iff_mem.mp h.1, ?_⟩, Nat.le_of_ble_eq_true h.2.2⟩
  have key : ∀ gs : List Segment, codeAt.find g gs = true → ∀ a, g.addr ≤ a → a < g.addr + g.filesz →
      gs.find? (fun g => g.addr ≤ a && a < g.addr + g.filesz) = some g := by
    intro gs
    induction gs with
    | nil => intro h; cases h
    | cons x gs ih =>
      intro h a h1 h2
      unfold codeAt.find at h
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff] at h
      rw [List.find?_cons]
      by_cases hx : x = g
      · subst hx
        simp [h1, h2]
      · obtain ⟨h3, h4⟩ := h.resolve_left hx
        have : (decide (x.addr ≤ a) && decide (a < x.addr + x.filesz)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          rcases h3 with h3 | h3 <;> have := Nat.le_of_ble_eq_true h3 <;> omega
        rw [this]
        exact ih h4 a h1 h2
  exact key _ h.2.1

/-- **What the check of a part of code finds.** -/
theorem Laid.of_code {f : File} {g : Segment} {t : Tree} (hw : f.WF) (hc : codeAt f g = true) {s u : Pos}
    {gs G gu : Nat} {ds : XProg} (h : codeCheck f g t s gs ds G u gu = true) :
    Laid f t ⟨s, liveOf gs⟩ ds ⟨u, liveOf gu⟩ := by
  unfold codeCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c1, c2⟩ := codeAt_sound hc
  have hu : u.a ≤ g.addr + g.filesz := by
    unfold inside at h1
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    exact Nat.le_of_ble_eq_true h1.2.1
  obtain ⟨h4, h5⟩ := walk_sound c1 c2 hu h3
  obtain ⟨h6, _, h7⟩ := reads_window hw h1 h4
  exact h5 _ (by omega) h6 (Nat.eq_of_beq_eq_true h2) h7

/-- **What the check of a part of tables finds.** -/
theorem Laid.of_data {f : File} {g : Segment} {t : Tree} (hw : f.WF) (hg : f.loaded.contains g = true) {s u : Pos}
    {ds : XProg} (h : dataCheck f g t s ds u = true) : Laid f t ⟨s, .none⟩ ds ⟨u, .none⟩ := by
  unfold dataCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h3⟩ := h
  have hu : u.a ≤ g.addr + g.filesz := by
    unfold inside at h1
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    exact Nat.le_of_ble_eq_true h1.2.1
  obtain ⟨h4, h5⟩ := walkData_sound (List.contains_iff_mem.mp hg) hu h3
  obtain ⟨h6, _, h7⟩ := reads_window hw h1 h4
  exact h5 _ (by omega) h6 h7

/-- **What the check of a part that is written for AArch64 finds.** -/
theorem Cells.of_arm {f : File} {g : Segment} {t : Tree} (hw : f.WF) (hc : codeAt f g = true) {s u : Pos}
    {ds : AProg} (h : armCheck f g t s ds u = true) : Cells f t.place s ds u := by
  unfold armCheck at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨c1, c2⟩ := codeAt_sound hc
  obtain ⟨N', i', a', n', h4, h5, h6⟩ := cells_sound c1 c2 h3
  obtain rfl := done_eq h4
  obtain ⟨h7, h8, h9⟩ := reads_window hw h1 h5
  exact (h6 (a' - s.a) (show a' ≤ s.a + (a' - s.a) by omega) h8 h7 (Nat.eq_of_beq_eq_true h2) h9).1

end X86Arm.Kernel

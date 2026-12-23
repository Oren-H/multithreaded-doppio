import ConLecheX86.Prove.Nat.BigLend
import ConLecheX86.F2.Prove.Nat.ViewSlice
import ConLecheX86.F2.Prove.Nat.Make
import ConLecheX86.F2.Store.GenMade2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Nat.Big

open ConLecheX86 ConLecheX86.Prove.Nat ConLecheX86.Pilot
open ConLecheX86.Prove.Nat.Big (lends_drop swap_mid noRO_out keep_last2 noRO_words32 noRO_gen size_le)

set_option linter.unusedSectionVars false

/-! ## Read-only 32-bit cells, and two of them as a 64-bit limb -/

/-- The 32-bit cells `vs` at `a`, `a + 4`, ..., read-only (the read-only image of `pointsToWords32`). -/
def words32RO (a : BitVec 64) : List (BitVec 32) → SepProp
  | [] => emp
  | v :: vs => (a ↦₃₂ᵣ v) ∗ words32RO (a + 4#64) vs

/-- An owned run of 32-bit cells is lent as its read-only image. -/
theorem lends_words32 (a : BitVec 64) (us : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 a us) (words32RO a us) := by
  induction us generalizing a with
  | nil => exact Lends.emp
  | cons v vs ih => exact Lends.sepConj (Lends.pointsTo32 a v) (ih (a + 4#64))

theorem roPlain_words32 (a : BitVec 64) (us : List (BitVec 32)) : ROPlain (words32RO a us) := by
  induction us generalizing a with
  | nil => exact ROPlain.emp
  | cons v vs ih => exact ROPlain.sepConj (ROPlain.pointsTo32RO a v) (ih (a + 4#64))

/-- A read-only 64-bit cell is its two read-only 32-bit halves (the read-only `pointsTo64_halves`). -/
theorem pointsTo64RO_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

theorem addr8u (B : BitVec 64) (i : Nat) :
    B + BitVec.ofNat 64 (4 * i) + 8#64 = B + BitVec.ofNat 64 (4 * (i + 2)) := by
  rw [BitVec.add_assoc]
  congr 1
  show BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 8 = BitVec.ofNat 64 (4 * (i + 2))
  rw [BitVec.ofNat_add_ofNat, show 4 * i + 8 = 4 * (i + 2) by omega]

theorem words32RO_split (a : BitVec 64) (xs ys : List (BitVec 32)) :
    words32RO a (xs ++ ys) = words32RO a xs ∗ words32RO (a + BitVec.ofNat 64 (4 * xs.length)) ys := by
  induction xs generalizing a with
  | nil =>
    have e : a + BitVec.ofNat 64 (4 * ([] : List (BitVec 32)).length) = a := by simp
    rw [e, List.nil_append, show words32RO a [] = emp from rfl, emp_sepConj]
  | cons v xs ih =>
    simp only [List.cons_append, words32RO, List.length_cons, ih (a + 4#64), sepConj_assoc]
    rw [WordList.addr4_succ]

/-- Two read-only units as one read-only 64-bit cell (low unit first), and the rest. -/
theorem words32RO_pair (a : BitVec 64) (lo hi : BitVec 32) (rest : List (BitVec 32)) :
    words32RO a (lo :: hi :: rest) = (a ↦₆₄ᵣ (hi ++ lo)) ∗ words32RO (a + 8#64) rest := by
  rw [pointsTo64RO_halves, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left,
    show words32RO a (lo :: hi :: rest) = (a ↦₃₂ᵣ lo) ∗ ((a + 4#64) ↦₃₂ᵣ hi) ∗ words32RO (a + 4#64 + 4#64) rest
      from rfl, WordsU.addr_pair, sepConj_assoc]

/-- From unit `i` on, the read-only cells hold the `k` limbs of `limbsAt us i k` (and more). -/
theorem slice32_from (B : BitVec 64) (us : List (BitVec 32)) :
    ∀ (k i : Nat), i + 2 * k ≤ us.length →
      words32RO (B + BitVec.ofNat 64 (4 * i)) (us.drop i) ⊢
        ((B + BitVec.ofNat 64 (4 * i)) ↦₆₄ᵣ* View.limbsAt us i k) ∗ anyHeap := by
  intro k
  induction k with
  | zero =>
    intro i _
    rw [show View.limbsAt us i 0 = [] from rfl, pointsToWords64RO_nil, emp_sepConj]
    exact entails_anyHeap _
  | succ k ih =>
    intro i hik
    have h0 : i < us.length := by omega
    have h1 : i + 1 < us.length := by omega
    have hu : u64At us i = us[i + 1] ++ us[i] := by
      unfold u64At
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
        Option.getD_some]
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1, View.limbsAt_succ, words32RO_pair, hu,
      show ∀ (a : BitVec 64) (w : BitVec 64) (ws : List (BitVec 64)),
        (a ↦₆₄ᵣ* (w :: ws)) = ((a ↦₆₄ᵣ w) ∗ ((a + 8#64) ↦₆₄ᵣ* ws)) from fun _ _ _ => rfl,
      addr8u, show i + 1 + 1 = i + 2 from rfl]
    refine entails_trans (sepConj_mono_right (ih (i + 2) (by omega))) ?_
    rw [sepConj_assoc]
    exact entails_refl _

theorem slice32_out (B : BitVec 64) (us : List (BitVec 32)) (i k : Nat) (h : i + 2 * k ≤ us.length) :
    words32RO B us ⊢ ((B + BitVec.ofNat 64 (4 * i)) ↦₆₄ᵣ* View.limbsAt us i k) ∗ anyHeap := by
  have e := words32RO_split B (us.take i) (us.drop i)
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at e
  rw [e, sepConj_comm]
  refine entails_trans (sepConj_mono_left (slice32_from B us k i h)) ?_
  rw [sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

/-- **Two limb slices of an owned arena of units, lent read-only** (equal, overlapping or apart). -/
theorem lends_two (B : BitVec 64) (us : List (BitVec 32)) (i k j l : Nat) (h1 : i + 2 * k ≤ us.length)
    (h2 : j + 2 * l ≤ us.length) :
    Lends (X86WP.Heap.pointsToWords32 B us) (((B + BitVec.ofNat 64 (4 * i)) ↦₆₄ᵣ* View.limbsAt us i k) ∗
      ((B + BitVec.ofNat 64 (4 * j)) ↦₆₄ᵣ* View.limbsAt us j l)) := by
  refine lends_drop (J := anyHeap ∗ anyHeap) (Lends.mono (Lends.mono (lends_words32 B us)
    (Lend.dup (roPlain_words32 B us))) ?_)
  refine entails_trans (sepConj_mono (slice32_out B us i k h1) (slice32_out B us j l h2)) ?_
  rw [swap_mid]
  exact entails_refl _

/-- One limb slice of an owned arena of units, lent read-only. -/
theorem lends_one (B : BitVec 64) (us : List (BitVec 32)) (i k : Nat) (h1 : i + 2 * k ≤ us.length) :
    Lends (X86WP.Heap.pointsToWords32 B us) ((B + BitVec.ofNat 64 (4 * i)) ↦₆₄ᵣ* View.limbsAt us i k) := by
  refine Lends.mono (lends_two B us i k 0 0 h1 (by omega)) ?_
  rw [show View.limbsAt us 0 0 = [] from rfl, pointsToWords64RO_nil, sepConj_emp]
  exact entails_refl _

/-! ## A kernel on arena slices: the contract pulled back and lent -/

structure A2 (β : Type) where
  B : BitVec 64
  us : List (BitVec 32)
  i : Nat
  k : Nat
  j : Nat
  l : Nat
  z : β
  hb : i + 2 * k ≤ us.length ∧ j + 2 * l ≤ us.length

abbrev A2.pa {β : Type} (y : A2 β) : BitVec 64 := y.B + BitVec.ofNat 64 (4 * y.i)
abbrev A2.pb {β : Type} (y : A2 β) : BitVec 64 := y.B + BitVec.ofNat 64 (4 * y.j)
abbrev A2.a {β : Type} (y : A2 β) : List (BitVec 64) := View.limbsAt y.us y.i y.k
abbrev A2.b {β : Type} (y : A2 β) : List (BitVec 64) := View.limbsAt y.us y.j y.l

variable [XHost]

def pullC {α β : Type} (c : Contract α) (mk : A2 β → α) : Contract (A2 β) where
  pre y t := c.pre (mk y) t
  args y t := c.args (mk y) t
  acc y t := c.acc (mk y) t
  post y t s := c.post (mk y) t s
  res y t s := c.res (mk y) t s
  ends y t a s := c.ends (mk y) t a s

theorem pull_meets {α β : Type} {c : Contract α} {d : Nat} {e : Int64} (h : c.Meets d e) (mk : A2 β → α) :
    (pullC c mk).Meets d e :=
  fun y R ra t hc ha hac hs => h (mk y) R ra t hc ha hac hs

/-- The kernel `c` with its input slices taken from the caller's owned arena of units. -/
def arenaC {α β : Type} (c : Contract α) (mk : A2 β → α) (Q : A2 β → MachineData → SepProp)
    (Q' : A2 β → MachineData → MachineData → SepProp) : Contract (A2 β) :=
  lendC (pullC c mk) (fun y _ => X86WP.Heap.pointsToWords32 y.B y.us) Q Q'

/-- Two input slices. -/
theorem arena2_meets {α β : Type} {c : Contract α} {d : Nat} {e : Int64} (h : c.Meets d e) (mk : A2 β → α)
    (Q : A2 β → MachineData → SepProp) (Q' : A2 β → MachineData → MachineData → SepProp)
    (hpre : ∀ y t, ((y.pa ↦₆₄ᵣ* y.a) ∗ (y.pb ↦₆₄ᵣ* y.b)) ∗ Q y t ⊢ c.pre (mk y) t)
    (hpost : ∀ y t s, c.post (mk y) t s ⊢ Q' y t s ∗ anyHeap)
    (hnoro : ∀ y t s, SepProp.NoRO (Q' y t s)) : (arenaC c mk Q Q').Meets d e :=
  meets_lend (pull_meets h mk) _ (fun y _ => (y.pa ↦₆₄ᵣ* y.a) ∗ (y.pb ↦₆₄ᵣ* y.b)) Q Q'
    (fun y _ => lends_two y.B y.us y.i y.k y.j y.l y.hb.1 y.hb.2) hpre hpost hnoro

/-- One input slice. -/
theorem arena1_meets {α β : Type} {c : Contract α} {d : Nat} {e : Int64} (h : c.Meets d e) (mk : A2 β → α)
    (Q : A2 β → MachineData → SepProp) (Q' : A2 β → MachineData → MachineData → SepProp)
    (hpre : ∀ y t, (y.pa ↦₆₄ᵣ* y.a) ∗ Q y t ⊢ c.pre (mk y) t)
    (hpost : ∀ y t s, c.post (mk y) t s ⊢ Q' y t s ∗ anyHeap)
    (hnoro : ∀ y t s, SepProp.NoRO (Q' y t s)) : (arenaC c mk Q Q').Meets d e :=
  meets_lend (pull_meets h mk) _ (fun y _ => y.pa ↦₆₄ᵣ* y.a) Q Q'
    (fun y _ => lends_one y.B y.us y.i y.k y.hb.1) hpre hpost hnoro

/-! ## The kernels of `nat_big` on arena slices -/

/-- The owned out buffer of a kernel: base and words. -/
abbrev OutZ : Type := BitVec 64 × List (BitVec 64)

abbrev outQ (y : A2 OutZ) (_ : MachineData) : SepProp := y.z.1 ↦₆₄* y.z.2

def addMk (y : A2 OutZ) : Pilot.Args := ⟨y.pa, y.pb, y.z.1, y.a, y.b, y.z.2⟩
def addAC : Contract (A2 OutZ) := arenaC natAddC addMk outQ
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜AddResult (addMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem addA_meets {d : Nat} {e : Int64} (h : natAddC.Meets d e) : addAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _)
    (fun y t s => by simp only [natAddC]; exact Lend.post_sepExists fun o' => keep_last3 _ _ _ _)
    (fun y t s => noRO_out _ _)

def subMk (y : A2 OutZ) : Sub.Args := ⟨y.pa, y.pb, y.z.1, y.a, y.b, y.z.2⟩
def subAC : Contract (A2 OutZ) := arenaC Sub.natSubC subMk outQ
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜Sub.SubResult (subMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem subA_meets {d : Nat} {e : Int64} (h : Sub.natSubC.Meets d e) : subAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _)
    (fun y t s => by simp only [Sub.natSubC]; exact Lend.post_sepExists fun o' => keep_last3 _ _ _ _)
    (fun y t s => noRO_out _ _)

def andMk (y : A2 OutZ) : And.Args := ⟨y.pa, y.pb, y.z.1, y.a, y.b, y.z.2⟩
def andAC : Contract (A2 OutZ) := arenaC And.natAndC andMk outQ
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜And.AndResult (andMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem andA_meets {d : Nat} {e : Int64} (h : And.natAndC.Meets d e) : andAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _)
    (fun y t s => by simp only [And.natAndC]; exact Lend.post_sepExists fun o' => keep_last3 _ _ _ _)
    (fun y t s => noRO_out _ _)

def orMk (y : A2 OutZ) : Or.Args := ⟨y.pa, y.pb, y.z.1, y.a, y.b, y.z.2⟩
def orAC : Contract (A2 OutZ) := arenaC Or.natOrC orMk outQ
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜Or.OrResult (orMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem orA_meets {d : Nat} {e : Int64} (h : Or.natOrC.Meets d e) : orAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _)
    (fun y t s => by simp only [Or.natOrC]; exact Lend.post_sepExists fun o' => keep_last3 _ _ _ _)
    (fun y t s => noRO_out _ _)

def xorMk (y : A2 OutZ) : Xor.Args := ⟨y.pa, y.pb, y.z.1, y.a, y.b, y.z.2⟩
def xorAC : Contract (A2 OutZ) := arenaC Xor.natXorC xorMk outQ
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜Xor.XorResult (xorMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem xorA_meets {d : Nat} {e : Int64} (h : Xor.natXorC.Meets d e) : xorAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _)
    (fun y t s => by simp only [Xor.natXorC]; exact Lend.post_sepExists fun o' => keep_last3 _ _ _ _)
    (fun y t s => noRO_out _ _)

def mulMk (y : A2 OutZ) : MulArgs := ⟨y.pa, y.pb, y.z.1, y.a, y.b, y.z.2⟩
def mulAC : Contract (A2 OutZ) := arenaC natMulC mulMk outQ
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜MulResult (mulMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem mulA_meets {d : Nat} {e : Int64} (h : natMulC.Meets d e) : mulAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _)
    (fun y t s => by simp only [natMulC]; exact Lend.post_sepExists fun o' => keep_last3 _ _ _ _)
    (fun y t s => noRO_out _ _)

def cmpMk (y : A2 Unit) : Cmp.Args := ⟨y.pa, y.pb, y.a, y.b⟩
def cmpAC : Contract (A2 Unit) := arenaC Cmp.natCmpC cmpMk (fun _ _ => emp) (fun _ _ _ => emp)
theorem cmpA_meets {d : Nat} {e : Int64} (h : Cmp.natCmpC.Meets d e) : cmpAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_emp]; exact entails_refl _)
    (fun y t s => by rw [emp_sepConj]; exact entails_anyHeap _) (fun _ _ _ => SepProp.NoRO.emp)

/-- The out buffer and the shift count of `nat_shl` / `nat_shr`. -/
abbrev ShZ : Type := BitVec 64 × List (BitVec 64) × BitVec 64

def shlMk (y : A2 ShZ) : ShlArgs := ⟨y.pa, y.z.1, y.a, y.z.2.1, y.z.2.2⟩
def shlAC : Contract (A2 ShZ) := arenaC natShlC shlMk (fun y _ => y.z.1 ↦₆₄* y.z.2.1)
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜ShlResult (shlMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem shlA_meets {d : Nat} {e : Int64} (h : natShlC.Meets d e) : shlAC.Meets d e :=
  arena1_meets h _ _ _ (fun y t => entails_refl _)
    (fun y t s => by simp only [natShlC]; exact Lend.post_sepExists fun o' => keep_last2 _ _ _)
    (fun y t s => noRO_out _ _)

def shrAC : Contract (A2 ShZ) := arenaC natShrC shlMk (fun y _ => y.z.1 ↦₆₄* y.z.2.1)
  (fun y _ s => ∃∗ o' : List (BitVec 64), ⌜ShrResult (shlMk y) s.regs.rax.toBitVec o'⌝ ∗ (y.z.1 ↦₆₄* o'))
theorem shrA_meets {d : Nat} {e : Int64} (h : natShrC.Meets d e) : shrAC.Meets d e :=
  arena1_meets h _ _ _ (fun y t => entails_refl _)
    (fun y t s => by simp only [natShrC]; exact Lend.post_sepExists fun o' => keep_last2 _ _ _)
    (fun y t s => noRO_out _ _)

/-- The limb space and the exponent of `nat_pow_limbs`. -/
abbrev PwZ : Type := BitVec 64 × Nat × List (BitVec 64)

def powMk (y : A2 PwZ) : PowLimbs.Args := ⟨y.pa, y.z.1, y.a, y.z.2.1, y.z.2.2⟩
def powAC : Contract (A2 PwZ) := arenaC PowLimbs.powC powMk (fun y _ => y.z.1 ↦₆₄* y.z.2.2)
  (fun y _ s => ∃∗ l' : List (BitVec 64), ⌜LimbRes y.z.1 y.z.2.2.length (natOfWords y.a ^ y.z.2.1)
    s.regs.rax.toBitVec s.regs.rdx.toBitVec l'⌝ ∗ (y.z.1 ↦₆₄* l'))
theorem powA_meets {d : Nat} {e : Int64} (h : PowLimbs.powC.Meets d e) : powAC.Meets d e :=
  arena1_meets h _ _ _ (fun y t => entails_refl _)
    (fun y t s => by simp only [PowLimbs.powC]; exact Lend.post_sepExists fun o' => keep_last2 _ _ _)
    (fun y t s => noRO_out _ _)

def gcdMk (y : A2 OutZ) : GcdLimbs.Args := ⟨y.pa, y.pb, y.z.1, y.a, y.b, y.z.2⟩
def gcdAC : Contract (A2 OutZ) := arenaC GcdLimbs.gcdC gcdMk outQ
  (fun y _ s => ∃∗ l' : List (BitVec 64), ⌜LimbRes y.z.1 y.z.2.length (Nat.gcd (natOfWords y.a) (natOfWords y.b))
    s.regs.rax.toBitVec s.regs.rdx.toBitVec l'⌝ ∗ (y.z.1 ↦₆₄* l'))
theorem gcdA_meets {d : Nat} {e : Int64} (h : GcdLimbs.gcdC.Meets d e) : gcdAC.Meets d e :=
  arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _)
    (fun y t s => by simp only [GcdLimbs.gcdC]; exact Lend.post_sepExists fun o' => keep_last3 _ _ _ _)
    (fun y t s => noRO_out _ _)

/-- The two out buffers of `nat_divmod`: bases and words. -/
abbrev DvZ : Type := BitVec 64 × BitVec 64 × List (BitVec 64) × List (BitVec 64)

def divMk (y : A2 DvZ) : DivArgs := ⟨y.pa, y.pb, y.z.1, y.z.2.1, y.a, y.b, y.z.2.2.1, y.z.2.2.2⟩
def divAC : Contract (A2 DvZ) := arenaC natDivC divMk
  (fun y _ => (y.z.1 ↦₆₄* y.z.2.2.1) ∗ (y.z.2.1 ↦₆₄* y.z.2.2.2))
  (fun y _ s => ∃∗ w : List (BitVec 64) × List (BitVec 64),
    ⌜DivResult (divMk y) s.regs.rax.toBitVec s.regs.rdx.toBitVec w.1 w.2⌝ ∗
      ((y.z.1 ↦₆₄* w.1) ∗ (y.z.2.1 ↦₆₄* w.2)))
theorem divA_meets {d : Nat} {e : Int64} (h : natDivC.Meets d e) : divAC.Meets d e := by
  refine arena2_meets h _ _ _ (fun y t => by rw [sepConj_assoc]; exact entails_refl _) (fun y t s => ?_)
    (fun y t s => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
      (SepProp.NoRO.sepConj (SepProp.NoRO.pointsToWords64 _ _) (SepProp.NoRO.pointsToWords64 _ _)))
  simp only [natDivC]
  refine sepExists_elim fun q' => sepExists_elim fun r' => ?_
  refine entails_trans (keep_last4 _ _ _ _ _) (sepConj_mono_left ?_)
  exact sepExists_intro (P := fun w : List (BitVec 64) × List (BitVec 64) =>
    ⌜DivResult (divMk y) s.regs.rax.toBitVec s.regs.rdx.toBitVec w.1 w.2⌝ ∗
      ((y.z.1 ↦₆₄* w.1) ∗ (y.z.2.1 ↦₆₄* w.2))) (q', r')

/-! ## `nat_make` on a slice of the limb space, second form -/

/-- `nat_make` with the limbs owned by the caller. -/
def makeOwnC : Contract ConLecheX86.F2.Prove.Nat.Make.Args :=
  lendC ConLecheX86.F2.Prove.Nat.Make.makeC (fun x t => t.regs.rdi.toBitVec ↦₆₄* x.ls)
    (fun x t => (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗
      LitCell t.regs.r14.toBitVec x.lr)
    (fun x t s => GenMadePost2 (x.st.mkNatLitC2 (natOfWords x.ls)) x.img x.g [2]
      (ConLecheX86.F2.Prove.Nat.Node.litPad x.img (natOfWords x.ls) s) t s ∗ LitCell t.regs.r14.toBitVec x.lr)

theorem makeOwn_meets {d : Nat} {e : Int64} (h : ConLecheX86.F2.Prove.Nat.Make.makeC.Meets d e) :
    makeOwnC.Meets d e := by
  refine meets_lend h _ (fun x t => t.regs.rdi.toBitVec ↦₆₄ᵣ* x.ls) _ _
    (fun x t => Lends.pointsToWords64 _ _)
    (fun x t => by
      simp only [ConLecheX86.F2.Prove.Nat.Make.makeC]; rw [SepProp.sepConj_comm]; exact SepProp.entails_refl _)
    (fun x t s => by
      simp only [ConLecheX86.F2.Prove.Nat.Make.makeC]; exact SepProp.sepConj_mono_right (SepProp.entails_anyHeap _))
    (fun x t s => ?_)
  unfold GenMadePost2 LitCell
  exact SepProp.NoRO.sepConj (SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
    SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
      (SepProp.NoRO.sepConj (View.noRO_store2 _ _ _) (noRO_gen _ _))) (SepProp.NoRO.pointsTo64 _ _)

/-! ## Pure facts -/

omit [XHost] in
theorem us_le {st : Store} {img : StoreImg2} (h : StoreImgOK2 st img) : img.us.length ≤ 2 ^ 32 := by
  have e : img.us.length = st.cap := h.arena.len
  have := h.wf2.cap_le
  omega

end ConLecheX86.F2.Prove.Nat.Big

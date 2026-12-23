import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.RecKExp

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLeche (IndFlags)

namespace ConLecheX86.Prove.F11

/-! ## The answer's bits -/

def cifBits (f : IndFlags) : Nat :=
  512 * f.isImpredicative.toNat + 1024 * f.isK.toNat + 2048 * f.hasProjections.toNat + 4096 * f.hasEta.toNat +
    8192 * f.hasLargeElim.toNat

/-- `edx`: `noRules` (bit 0) and `boundedProp` (bit 1). -/
def nrBits (p : BlockShape) : Nat := p.noRules.toNat + 2 * p.boundedProp.toNat

/-! ## The SHAPE fields `ib_flags_at` reads that no other file states -/

/-- `SH_BITS` bit 1 (`SHB_ISPROP`, byte 24): `p.isProp`. -/
def ShIsProp (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 3).getLsbD 1 = p.isProp

/-- `SH_BITS` bit 2 (`SHB_FLAGS`): the block declares its members' flags. -/
def ShHasFlags (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 3).getLsbD 2 = p.flags.isSome

/-- `MS_FLAGS` of member `t` (byte 32 of its entry). -/
abbrev msFlags (mw : List (BitVec 64)) (t : Nat) : BitVec 32 := lo32 mw (5 * t + 4)

/-- With declared flags `fl`: one per member, and the CIF bits of member `t`'s `MS_FLAGS` (bits 9 .. 13, mask
15872) are `fl[t]`'s. -/
def MsFlags (p : BlockShape) (mw : List (BitVec 64)) : Prop :=
  match p.flags with
  | some fl => fl.length = p.k ∧ ∀ t, t < p.members.length →
      msFlags mw t &&& 15872#32 = BitVec.ofNat 32 (cifBits (fl.getD t default))
  | none => True

/-- `MS_NCTORS` (byte 20): each member's constructor count. -/
def MsNCtors (p : BlockShape) (mw : List (BitVec 64)) : Prop :=
  mw.length = 5 * p.k ∧ ∀ t (ht : t < p.members.length), (msNCtors mw t).toNat = (p.members[t]).ctors.length

/-- Member `t`'s constructors are the CS entries from `MS_CTOR0`, each with its field count `CS_NF` (byte 8 of
the 24-byte entry). -/
def MsCtorsNF (p : BlockShape) (mw cw : List (BitVec 64)) : Prop :=
  ∀ t (ht : t < p.members.length) j (hj : j < (p.members[t]).ctors.length),
    3 * ((msCtor0 mw t).toNat + j) + 3 ≤ cw.length ∧
      (lo32 cw (3 * ((msCtor0 mw t).toNat + j) + 1)).toNat = ((p.members[t]).ctors[j]).2

/-- **What `ib_flags_at` reads of a SHAPE** `hdr` (its 9 header words), its member array `mw` and its CS array
`cw`, standing for `p`. -/
structure FlView (p : BlockShape) (hdr mw cw : List (BitVec 64)) : Prop where
  hlen : hdr.length = shWords
  k : ShK p hdr
  large : ShLarge p hdr
  isProp : ShIsProp p hdr
  hasFlags : ShHasFlags p hdr
  nidx : MsNIdx p mw
  nctors : MsNCtors p mw
  flags : MsFlags p mw
  nf : MsCtorsNF p mw cw

/-- The end of member `t`'s CS entries, `MS_CTOR0 + MS_NCTORS`, when it has a constructor (`0` otherwise). -/
def csEndOf (p : BlockShape) (mw : List (BitVec 64)) (t : Nat) : Nat :=
  if h : t < p.members.length then
    (if (p.members[t]).ctors.length = 0 then 0 else (msCtor0 mw t).toNat + (p.members[t]).ctors.length)
  else 0

/-- The largest `csEndOf` of the first `n` members (`0` for none). -/
def csEndN (p : BlockShape) (mw : List (BitVec 64)) : Nat → Nat
  | 0 => 0
  | n + 1 => max (csEndN p mw n) (csEndOf p mw n)

/-- **The end of the CS entries the members address** (in entries of 3 words). -/
def csEnd (p : BlockShape) (mw : List (BitVec 64)) : Nat := csEndN p mw p.members.length

/-- **The CS array is exactly the entries the members address.** -/
def FlTight (p : BlockShape) (mw cw : List (BitVec 64)) : Prop := cw.length = 3 * csEnd p mw

theorem csEndOf_eq {p : BlockShape} {mw : List (BitVec 64)} {t : Nat} (ht : t < p.members.length)
    (hne : (p.members[t]).ctors.length ≠ 0) :
    csEndOf p mw t = (msCtor0 mw t).toNat + (p.members[t]).ctors.length := by
  unfold csEndOf
  rw [dif_pos ht, if_neg hne]

theorem csEndOf_le_csEndN (p : BlockShape) (mw : List (BitVec 64)) :
    ∀ n t, t < n → csEndOf p mw t ≤ csEndN p mw n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, t, h => by
    simp only [csEndN]
    by_cases ht : t < n
    · have := csEndOf_le_csEndN p mw n t ht
      omega
    · have e : t = n := by omega
      subst e
      omega

theorem csEndN_attained (p : BlockShape) (mw : List (BitVec 64)) :
    ∀ n, csEndN p mw n = 0 ∨ ∃ t, t < n ∧ csEndN p mw n = csEndOf p mw t
  | 0 => Or.inl rfl
  | n + 1 => by
    simp only [csEndN]
    rcases csEndN_attained p mw n with h | ⟨t, ht, he⟩
    · exact Or.inr ⟨n, by omega, by omega⟩
    · by_cases hle : csEndN p mw n ≤ csEndOf p mw n
      · exact Or.inr ⟨n, by omega, by omega⟩
      · exact Or.inr ⟨t, by omega, by omega⟩

/-- Every addressed end is at most `csEnd`. -/
theorem csEndOf_le_csEnd {p : BlockShape} {mw : List (BitVec 64)} {t : Nat} (ht : t < p.members.length) :
    csEndOf p mw t ≤ csEnd p mw :=
  csEndOf_le_csEndN p mw p.members.length t ht

/-- **`csEnd` below a bound on every member's CS entries**: if every member with a constructor has its entries
below `L` words, so does `csEnd`. -/
theorem three_csEnd_le {p : BlockShape} {mw : List (BitVec 64)} {L : Nat}
    (hb : ∀ t (ht : t < p.members.length), (p.members[t]).ctors.length ≠ 0 →
      3 * ((msCtor0 mw t).toNat + (p.members[t]).ctors.length) ≤ L) :
    3 * csEnd p mw ≤ L := by
  show 3 * csEndN p mw p.members.length ≤ L
  rcases csEndN_attained p mw p.members.length with h | ⟨t, ht, he⟩
  · rw [h]
    omega
  · rw [he]
    by_cases hz : (p.members[t]).ctors.length = 0
    · unfold csEndOf
      rw [dif_pos ht, if_pos hz]
      omega
    · rw [csEndOf_eq ht hz]
      exact hb t ht hz

/-- A `cw` with `FlView` holds at least the entries the members address. -/
theorem three_csEnd_le_of_flView {p : BlockShape} {hdr mw cw : List (BitVec 64)} (h : FlView p hdr mw cw) :
    3 * csEnd p mw ≤ cw.length :=
  three_csEnd_le fun t ht hne => by
    have := (h.nf t ht ((p.members[t]).ctors.length - 1) (by omega)).1
    omega

/-- **`FlView` survives the cut to the addressed entries**: every CS index it reads is below `3 * csEnd`. -/
theorem flView_take {p : BlockShape} {hdr mw cw : List (BitVec 64)} (h : FlView p hdr mw cw) :
    FlView p hdr mw (cw.take (3 * csEnd p mw)) := by
  refine ⟨h.hlen, h.k, h.large, h.isProp, h.hasFlags, h.nidx, h.nctors, h.flags, ?_⟩
  intro t ht j hj
  have hle := csEndOf_le_csEnd (mw := mw) ht
  have heq := csEndOf_eq (mw := mw) ht (by omega)
  have hL := three_csEnd_le_of_flView h
  have hlt : 3 * ((msCtor0 mw t).toNat + j) + 3 ≤ 3 * csEnd p mw := by omega
  refine ⟨by rw [List.length_take]; omega, ?_⟩
  have hk : (cw.take (3 * csEnd p mw))[3 * ((msCtor0 mw t).toNat + j) + 1]? =
      cw[3 * ((msCtor0 mw t).toNat + j) + 1]? := List.getElem?_take_of_lt (by omega)
  rw [← (h.nf t ht j hj).2]
  simp only [lo32, List.getD_eq_getElem?_getD, hk]

/-- The cut `cw` is tight. -/
theorem flTight_take {p : BlockShape} {hdr mw cw : List (BitVec 64)} (h : FlView p hdr mw cw) :
    FlTight p mw (cw.take (3 * csEnd p mw)) := by
  have := three_csEnd_le_of_flView h
  show (cw.take (3 * csEnd p mw)).length = 3 * csEnd p mw
  rw [List.length_take]
  omega

variable [XHost]

/-- The SHAPE's three word lists, read-only. -/
def flCells (a : BitVec 64) (hdr mw cw : List (BitVec 64)) : SepProp :=
  (a ↦₆₄ᵣ* hdr) ∗ ((shMembers hdr) ↦₆₄ᵣ* mw) ∗ ((shCtors hdr) ↦₆₄ᵣ* cw)

/-- The access facts of the three lists. -/
def FlAcc (a : BitVec 64) (hdr mw cw : List (BitVec 64)) : Prop :=
  RdOK a (8 * hdr.length) ∧ RdOK (shMembers hdr) (8 * mw.length) ∧ RdOK (shCtors hdr) (8 * cw.length)

def shapeV : RecK.ShapeV where
  cells p a := ∃∗ hdr : List (BitVec 64), ∃∗ mw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
    ⌜FlView p hdr mw cw ∧ FlAcc a hdr mw cw ∧ FlTight p mw cw⌝ ∗ flCells a hdr mw cw
  ok _ _ := True
  acc _ _ := True
  need := 0

def flagsAtC : Contract RecK.FlArgs :=
  { RecK.flagsAtKC shapeV with
    res := fun x _ s => s.regs.rax.toBitVec = BitVec.ofNat 64 (cifBits (x.p.flagsAt x.i)) ∧
      s.regs.rdx.toBitVec = BitVec.ofNat 64 (nrBits x.p) }

/-! ## The core: the SHAPE's words fixed -/

/-- The ghost of the core contract: the block, the SHAPE's address, the member index and the SHAPE's three word
lists. -/
structure FlCore where
  p : BlockShape
  a : BitVec 64
  i : Nat
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  cw : List (BitVec 64)

/-- The whole answer: `rax` the CIF bits of `p.flagsAt i`, `rdx` `nrBits p`. -/
def flRes (p : BlockShape) (i : Nat) (s : MachineData) : Prop :=
  s.regs.rax.toBitVec = BitVec.ofNat 64 (cifBits (p.flagsAt i)) ∧
    s.regs.rdx.toBitVec = BitVec.ofNat 64 (nrBits p)

/-- **The core contract of `ib_flags_at`** (stack reservation 0), the SHAPE's three word lists as ghost values:
the answer `flRes` (in `res` and, as a pure fact, in `post`, so that a form whose `post` carries the answer
follows by `Contract.Meets.refine`); the memory as it was. The other forms are derived from it. -/
def flagsAtCoreC : Contract FlCore where
  pre x _ := flCells x.a x.hdr x.mw x.cw
  args x t := t.regs.rdi.toBitVec = x.a ∧ (BitVec.setWidth 32 t.regs.rsi.toBitVec).toNat = x.i ∧
    FlView x.p x.hdr x.mw x.cw
  post x _ s := ⌜flRes x.p x.i s⌝ ∗ flCells x.a x.hdr x.mw x.cw
  res x _ s := flRes x.p x.i s
  acc x _ := FlAcc x.a x.hdr x.mw x.cw

end ConLecheX86.Prove.F11

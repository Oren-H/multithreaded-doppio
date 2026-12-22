import ConLecheX86.M5.Parse

open ConLeche ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse

namespace ConLecheX86.Prove.F1

/-- Word `j` of a word list, as a natural number. -/
abbrev wn (ws : List (BitVec 64)) (j : Nat) : Nat := (ws.getD j 0#64).toNat

/-- A resolver: the word that stands for a stream index (`none`: unbound). -/
abbrev Rsv := Nat → Option Nat

/-- The raw form: an id stands for itself. -/
def rawR : Rsv := some

/-- The resolved form for names at `p`. -/
def namesR (p : PState) : Rsv := fun i => p.names[i]?

/-- The resolved form for expressions at `p`. -/
def exprsR (p : PState) : Rsv := fun i => p.exprs[i]?

/-- A list field `(ptr, cnt)`: `xs` stands at word offset `off` of LISTBUF (`lb ↦₆₄* LW`), one word per element. -/
def ListAt (f : Rsv) (lb : BitVec 64) (LW : List (BitVec 64)) (ptr cnt : BitVec 64) (xs : List Nat) : Prop :=
  cnt.toNat = xs.length ∧ ∃ off, ptr = lb + BitVec.ofNat 64 (8 * off) ∧ off + xs.length ≤ LW.length ∧
    ∀ j (hj : j < xs.length), f xs[j] = some (wn LW (off + j))

/-- An optional Bool field: its word holds the value when present. -/
def OptBoolAt (w : Nat) : Option Bool → Prop
  | some b => w = b.toNat
  | none => True

/-- An optional Nat field (`cidx`): its word holds the value when present. -/
def OptNatAt (w : Nat) : Option Nat → Prop
  | some v => w = v
  | none => True

/-- An optional id field (`induct`): its word holds the resolved id when present. -/
def OptIdAt (f : Rsv) (w : Nat) : Option Nat → Prop
  | some v => f v = some w
  | none => True

/-- The seen bits of the five feature flags of a type record (`IT_FLAG_BITS` = 63488). -/
def flagsMask (t : IndTypeRec) : Nat :=
  (if t.isImpredicative.isSome then 2048 else 0) + (if t.isK.isSome then 4096 else 0) +
  (if t.hasProjections.isSome then 8192 else 0) + (if t.hasEta.isSome then 16384 else 0) +
  (if t.hasLargeElim.isSome then 32768 else 0)

/-- A TYPE block (20 words at offset `o` of `IW`) stands for `t`. -/
structure TyAt (nm ex : Rsv) (lb : BitVec 64) (LW IW : List (BitVec 64)) (o : Nat) (t : IndTypeRec) : Prop where
  flags : wn IW o &&& 63488 = flagsMask t
  all : ListAt nm lb LW (IW.getD (o + 1) 0) (IW.getD (o + 2) 0) t.all
  ctors : ListAt nm lb LW (IW.getD (o + 3) 0) (IW.getD (o + 4) 0) t.ctors
  isRec : wn IW (o + 5) = t.isRec.toNat
  isUnsafe : wn IW (o + 7) = t.isUnsafe.toNat
  lps : ListAt rawR lb LW (IW.getD (o + 8) 0) (IW.getD (o + 9) 0) t.cv.levelParams
  name : nm t.cv.name = some (wn IW (o + 10))
  numIndices : wn IW (o + 11) = t.numIndices
  numNested : wn IW (o + 12) = t.numNested
  numParams : wn IW (o + 13) = t.numParams
  type : ex t.cv.type = some (wn IW (o + 14))
  isImpredicative : OptBoolAt (wn IW (o + 15)) t.isImpredicative
  isK : OptBoolAt (wn IW (o + 16)) t.isK
  hasProjections : OptBoolAt (wn IW (o + 17)) t.hasProjections
  hasEta : OptBoolAt (wn IW (o + 18)) t.hasEta
  hasLargeElim : OptBoolAt (wn IW (o + 19)) t.hasLargeElim

/-- A CTOR block (10 words at offset `o` of `IW`) stands for `c`. -/
structure CtAt (nm ex : Rsv) (lb : BitVec 64) (LW IW : List (BitVec 64)) (o : Nat) (c : IndCtorRec) : Prop where
  hasCidx : (wn IW o).testBit 0 = c.cidx.isSome
  hasInduct : (wn IW o).testBit 1 = c.induct.isSome
  cidx : OptNatAt (wn IW (o + 1)) c.cidx
  induct : OptIdAt nm (wn IW (o + 2)) c.induct
  isUnsafe : wn IW (o + 3) = c.isUnsafe.toNat
  lps : ListAt rawR lb LW (IW.getD (o + 4) 0) (IW.getD (o + 5) 0) c.cv.levelParams
  name : nm c.cv.name = some (wn IW (o + 6))
  numFields : wn IW (o + 7) = c.numFields
  numParams : wn IW (o + 8) = c.numParams
  type : ex c.cv.type = some (wn IW (o + 9))

/-- A REC block (15 words at offset `o` of `IW`) stands for `r`, its rules left to the RULEBUF view
(`IR_RULES`, words 12-13: not read by `pi_validate`). -/
structure RcAt (nm ex : Rsv) (lb : BitVec 64) (LW IW : List (BitVec 64)) (o : Nat) (r : IndRecRec) : Prop where
  all : ListAt nm lb LW (IW.getD (o + 1) 0) (IW.getD (o + 2) 0) r.all
  isUnsafe : wn IW (o + 3) = r.isUnsafe.toNat
  k : wn IW (o + 4) = r.k.toNat
  lps : ListAt rawR lb LW (IW.getD (o + 5) 0) (IW.getD (o + 6) 0) r.cv.levelParams
  name : nm r.cv.name = some (wn IW (o + 7))
  numIndices : wn IW (o + 8) = r.numIndices
  numMinors : wn IW (o + 9) = r.numMinors
  numMotives : wn IW (o + 10) = r.numMotives
  numParams : wn IW (o + 11) = r.numParams
  type : ex r.cv.type = some (wn IW (o + 14))

/-- The TYPE blocks of a line: `tys` at `o, o + 20, ...`, inside `IW`. -/
def TysAt (nm ex : Rsv) (lb : BitVec 64) (LW IW : List (BitVec 64)) (o : Nat) (tys : List IndTypeRec) : Prop :=
  o + 20 * tys.length ≤ IW.length ∧ ∀ i (hi : i < tys.length), TyAt nm ex lb LW IW (o + 20 * i) tys[i]

/-- The CTOR blocks of a line: `cts` at `o, o + 10, ...`, inside `IW`. -/
def CtsAt (nm ex : Rsv) (lb : BitVec 64) (LW IW : List (BitVec 64)) (o : Nat) (cts : List IndCtorRec) : Prop :=
  o + 10 * cts.length ≤ IW.length ∧ ∀ i (hi : i < cts.length), CtAt nm ex lb LW IW (o + 10 * i) cts[i]

/-- The REC blocks of a line: `rcs` at `o, o + 15, ...`, inside `IW`. -/
def RcsAt (nm ex : Rsv) (lb : BitVec 64) (LW IW : List (BitVec 64)) (o : Nat) (rcs : List IndRecRec) : Prop :=
  o + 15 * rcs.length ≤ IW.length ∧ ∀ i (hi : i < rcs.length), RcAt nm ex lb LW IW (o + 15 * i) rcs[i]

def CountsOK (tys : List IndTypeRec) (cts : List IndCtorRec) (rcs : List IndRecRec) : Prop :=
  (∀ t ∈ tys, t.numParams < 2 ^ 32 ∧ t.numIndices < 2 ^ 32 ∧ t.numNested < 2 ^ 32) ∧
  (∀ c ∈ cts, c.numParams < 2 ^ 32 ∧ c.numFields < 2 ^ 32 ∧ ∀ v, c.cidx = some v → v < 2 ^ 32) ∧
  (∀ r ∈ rcs, r.numParams < 2 ^ 32 ∧ r.numMotives < 2 ^ 32 ∧ r.numMinors < 2 ^ 32 ∧ r.numIndices < 2 ^ 32 ∧
    ∀ ru ∈ r.rules, ru.nfields < 2 ^ 32)

/-! ## The five flags: the mask decides `blockFlagsErr` -/

theorem flagsMask_zero_iff (t : IndTypeRec) :
    flagsMask t = 0 ↔ (t.isImpredicative = none ∧ t.isK = none ∧ t.hasProjections = none ∧ t.hasEta = none ∧
      t.hasLargeElim = none) := by
  unfold flagsMask
  cases t.isImpredicative <;> cases t.isK <;> cases t.hasProjections <;> cases t.hasEta <;>
    cases t.hasLargeElim <;> simp

theorem flagsMask_full_iff (t : IndTypeRec) :
    flagsMask t = 63488 ↔ (t.isImpredicative.isSome ∧ t.isK.isSome ∧ t.hasProjections.isSome ∧
      t.hasEta.isSome ∧ t.hasLargeElim.isSome) := by
  unfold flagsMask
  cases t.isImpredicative <;> cases t.isK <;> cases t.hasProjections <;> cases t.hasEta <;>
    cases t.hasLargeElim <;> simp

theorem flags_isSome_of_full {t : IndTypeRec} (h : flagsMask t = 63488) : t.flags.isSome := by
  rw [flagsMask_full_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold IndTypeRec.flags
  cases hi : t.isImpredicative <;> cases hk : t.isK <;> cases hp : t.hasProjections <;>
    cases he : t.hasEta <;> cases hl : t.hasLargeElim <;> simp_all

theorem flags_isNone_of_zero {t : IndTypeRec} (h : flagsMask t = 0) : t.flags.isNone := by
  rw [flagsMask_zero_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold IndTypeRec.flags
  rw [h1]; rfl

theorem not_partial_of_full {t : IndTypeRec} (h : flagsMask t = 63488) : t.flagsPartial = false := by
  have := flags_isSome_of_full h
  unfold IndTypeRec.flagsPartial
  cases hf : t.flags <;> simp_all

theorem not_partial_of_zero {t : IndTypeRec} (h : flagsMask t = 0) : t.flagsPartial = false := by
  rw [flagsMask_zero_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold IndTypeRec.flagsPartial
  simp [h1, h2, h3, h4, h5]

/-- **The flags' check passes** when every type's mask is the first one's and that is `0` or all five. -/
theorem flagsBad_false {tys : List IndTypeRec} (m : Nat) (hall : ∀ t ∈ tys, flagsMask t = m)
    (hm : tys ≠ [] → m = 0 ∨ m = 63488) : flagsBad tys = false := by
  unfold flagsBad blockFlagsErr
  rcases tys with _ | ⟨t0, ts⟩
  · simp
  · rcases hm (by simp) with h0 | h1
    · have hp : ∀ t ∈ t0 :: ts, t.flagsPartial = false := fun t ht => not_partial_of_zero (h0 ▸ hall t ht)
      have hn : ∀ t ∈ t0 :: ts, t.flags.isNone = true := fun t ht => flags_isNone_of_zero (h0 ▸ hall t ht)
      have ha : (t0 :: ts).any (·.flagsPartial) = false := by
        rw [List.any_eq_false]; intro t ht; simp [hp t ht]
      have hb : (t0 :: ts).all (·.flags.isNone) = true := by
        rw [List.all_eq_true]; intro t ht; exact hn t ht
      simp [ha, hb]
    · have hp : ∀ t ∈ t0 :: ts, t.flagsPartial = false := fun t ht => not_partial_of_full (h1 ▸ hall t ht)
      have hs : ∀ t ∈ t0 :: ts, t.flags.isSome = true := fun t ht => flags_isSome_of_full (h1 ▸ hall t ht)
      have ha : (t0 :: ts).any (·.flagsPartial) = false := by
        rw [List.any_eq_false]; intro t ht; simp [hp t ht]
      have hb : (t0 :: ts).all (·.flags.isSome) = true := by
        rw [List.all_eq_true]; intro t ht; exact hs t ht
      simp [ha, hb]

end ConLecheX86.Prove.F1

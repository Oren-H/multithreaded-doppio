import ConLecheX86.FlushCone.Cap16.PromoteGo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.Prove.Cap16

variable [XHost]

def O_ENV_BASE : Nat := 1248

/-- One rule of a recursor: `CREC_RULE_WORDS = 2` words, four `u32`, of which only `ctor` (byte 0) and `rhs`
(byte 8) are handles; `nfields` (byte 4) and `fire` (byte 12, a word offset) are NUMBERS. -/
structure Rule where
  ctor : BitVec 32
  nfields : BitVec 32
  rhs : BitVec 32
  fire : BitVec 32

/-- A rule's two handle words, in the order `cap_promote_rules`' loop takes them (326-331). -/
abbrev Rule.hs (r : Rule) : List Handle := [r.ctor.toNat, r.rhs.toNat]

/-- The cells of a run of rules at `a`, 16 bytes each. -/
def RuleCells (a : BitVec 64) : List Rule → SepProp
  | [] => SepProp.emp
  | r :: rs => (a ↦₃₂ r.ctor) ∗ ((a + 4#64) ↦₃₂ r.nfields) ∗ ((a + 8#64) ↦₃₂ r.rhs) ∗
      ((a + 12#64) ↦₃₂ r.fire) ∗ RuleCells (a + 16#64) rs

/-- The handle words of a run of rules, flattened in walk order. -/
abbrev ruleHs (rs : List Rule) : List Handle := rs.flatMap Rule.hs

/-- A fire record: the kind in the low byte of word 0 (1 nested, 2 levels, anything else untouched), the
level count at byte 4, the level handles from byte 8 PADDED TO AN EVEN COUNT, and for kind 1 a counted pin
list after that padding. -/
structure Fire where
  kind : BitVec 32
  lev : List (BitVec 32)
  pins : List (BitVec 32)

abbrev Fire.pinOff (f : Fire) : Nat := 8 + 4 * (2 * ((f.lev.length + 1) / 2))

def FireCells (a : BitVec 64) (f : Fire) : SepProp :=
  if f.kind.toNat % 256 = 1 then
    (a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + 8#64) f.lev ∗
      ((a + BitVec.ofNat 64 f.pinOff) ↦₃₂ BitVec.ofNat 32 f.pins.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (f.pinOff + 4)) f.pins
  else if f.kind.toNat % 256 = 2 then
    (a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + 8#64) f.lev
  else
    (a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length)

/-- `FireCells` at kind 1. -/
theorem FireCells_one {a : BitVec 64} {f : Fire} (h : f.kind.toNat % 256 = 1) :
    FireCells a f = ((a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + 8#64) f.lev ∗
      ((a + BitVec.ofNat 64 f.pinOff) ↦₃₂ BitVec.ofNat 32 f.pins.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (f.pinOff + 4)) f.pins) := by
  unfold FireCells; rw [if_pos h]

/-- `FireCells` at kind 2: no pin count, no pins. -/
theorem FireCells_two {a : BitVec 64} {f : Fire} (h : f.kind.toNat % 256 = 2) :
    FireCells a f = ((a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + 8#64) f.lev) := by
  unfold FireCells; rw [if_neg (show f.kind.toNat % 256 ≠ 1 by omega), if_pos h]

/-- `FireCells` at any other kind: the kind word alone. -/
theorem FireCells_other {a : BitVec 64} {f : Fire} (h1 : f.kind.toNat % 256 ≠ 1)
    (h2 : f.kind.toNat % 256 ≠ 2) :
    FireCells a f = ((a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length)) := by
  unfold FireCells; rw [if_neg h1, if_neg h2]

/-- `FireCells` at kind 1 or 2: the level cells, which the two kinds share, then the
pin cells at kind 1 only. -/
theorem FireCells_lev12 {a : BitVec 64} {f : Fire} (h : f.kind.toNat % 256 = 1 ∨ f.kind.toNat % 256 = 2) :
    FireCells a f = (((a ↦₃₂ f.kind) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 f.lev.length) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + 8#64) f.lev) ∗
      (if f.kind.toNat % 256 = 1 then
        ((a + BitVec.ofNat 64 f.pinOff) ↦₃₂ BitVec.ofNat 32 f.pins.length) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (f.pinOff + 4)) f.pins
      else SepProp.emp)) := by
  rcases h with h | h
  · rw [FireCells_one h, if_pos h]; simp only [sepConj_assoc]
  · rw [FireCells_two h, if_neg (show f.kind.toNat % 256 ≠ 1 by omega), sepConj_emp]

/-- **The bytes of a fire record that `FireCells` covers**, by its kind byte: kind 1 up to the end
of its pin list, kind 2 up to the end of its levels, any other kind its kind word. The writable span the
contracts ask for (`acc`). -/
def Fire.span (f : Fire) : Nat :=
  if f.kind.toNat % 256 = 1 then f.pinOff + 4 + 4 * f.pins.length
  else if f.kind.toNat % 256 = 2 then 8 + 4 * f.lev.length
  else 8

theorem Fire.span_one {f : Fire} (h : f.kind.toNat % 256 = 1) : f.span = f.pinOff + 4 + 4 * f.pins.length := by
  unfold Fire.span; rw [if_pos h]

theorem Fire.span_two {f : Fire} (h : f.kind.toNat % 256 = 2) : f.span = 8 + 4 * f.lev.length := by
  unfold Fire.span; rw [if_neg (show f.kind.toNat % 256 ≠ 1 by omega), if_pos h]

theorem Fire.span_other {f : Fire} (h1 : f.kind.toNat % 256 ≠ 1) (h2 : f.kind.toNat % 256 ≠ 2) :
    f.span = 8 := by
  unfold Fire.span; rw [if_neg h1, if_neg h2]

/-- `Fire.span` at kind 1 or 2: the levels' bytes, then (kind 1) the pad, the pin count and the pins. -/
theorem Fire.span_lev12 {f : Fire} (h : f.kind.toNat % 256 = 1 ∨ f.kind.toNat % 256 = 2) :
    f.span = 8 + 4 * f.lev.length +
      (if f.kind.toNat % 256 = 1 then (f.pinOff - (8 + 4 * f.lev.length)) + 4 + 4 * f.pins.length else 0) := by
  rcases h with h | h
  · rw [Fire.span_one h, if_pos h]; simp only [Fire.pinOff]; omega
  · rw [Fire.span_two h, if_neg (show f.kind.toNat % 256 ≠ 1 by omega)]; omega

def Fire.hs (f : Fire) : List Handle :=
  if f.kind.toNat % 256 = 1 then (f.lev ++ f.pins).map (·.toNat)
  else if f.kind.toNat % 256 = 2 then f.lev.map (·.toNat) else []

/-- The ghost values of a call of `cap_promote_rules`: the ENV base, the word offset, the rules and the fire
record that follows them by position. -/
structure RulesArgs (V : Tables) extends GoArgs V where
  eb : BitVec 64
  off : Nat
  rs : List Rule
  fire : Fire
  endA : BitVec 64

/-- The address the rules walk ends at, which is where a fire record would begin. -/
def RulesArgs.fireAt {V : Tables} (x : RulesArgs V) : BitVec 64 :=
  x.eb + BitVec.ofNat 64 (8 * x.off + 16 * x.rs.length)

def RulesArgs.hasFire {V : Tables} (x : RulesArgs V) : Prop := (x.fireAt.ult x.endA) = true

instance {V : Tables} (x : RulesArgs V) : Decidable x.hasFire := by
  unfold RulesArgs.hasFire; exact inferInstance

/-- A projection table of an inductive: the constructor name at byte 0 is a HANDLE, `nfields` (byte 4) and
`nparams` (byte 8) are NUMBERS, and the `nfields` body handles run from byte 16. -/
structure ProjTab where
  ctor : BitVec 32
  nparams : BitVec 32
  w3 : BitVec 32
  bodies : List (BitVec 32)

/-- The cells of a projection table at `a`: four header `u32` and then the bodies. -/
def ProjCells (a : BitVec 64) (p : ProjTab) : SepProp :=
  (a ↦₃₂ p.ctor) ∗ ((a + 4#64) ↦₃₂ BitVec.ofNat 32 p.bodies.length) ∗ ((a + 8#64) ↦₃₂ p.nparams) ∗
    ((a + 12#64) ↦₃₂ p.w3) ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 16#64) p.bodies

/-- A projection table's handle words in walk order: the constructor name first (427-429), then the bodies
(432-444). -/
abbrev ProjTab.hs (p : ProjTab) : List Handle := p.ctor.toNat :: p.bodies.map (·.toNat)

end ConLecheX86.Prove.Cap16

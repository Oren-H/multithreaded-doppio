import ConLecheX86.F2.Again.RestartC
import ConLecheX86.Isa.Loose

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Isa.Loose

namespace ConLecheX86.F2.Again

/-- The places and sizes that differ from call to call. -/
structure Places where
  /-- the call's work region: its first byte and its bytes -/
  W : BitVec 64
  L : Nat
  /-- the state block, the arena -/
  S : BitVec 64
  B : BitVec 64
  /-- the names' handles -/
  nh : Nat
  /-- the instantiation memo -/
  ib : BitVec 64
  n : Nat
  /-- DECL, BLOCK, ORDER with their bytes -/
  db : BitVec 64
  dl : Nat
  bb : BitVec 64
  bl : Nat
  ob : BitVec 64
  ol : Nat
  /-- the end of the reading, in units -/
  top : Nat

/-- The state block without the tables' count words (`S + 152`, `216`, `280`, `344`). -/
def blockParts : List (Nat × Nat) := [(0, 152), (160, 56), (224, 56), (288, 56), (352, 3744)]

/-- **The stretches that are the same at both starts**: address and bytes. -/
def keptParts (p : Places) : List (BitVec 64 × Nat) :=
  (blockParts ++ restartAreas.filter fun q => q.1 ≠ bvarOff).map (fun q => (p.S + BitVec.ofNat 64 q.1, q.2)) ++
    [(p.S + 8192#64, 4 * p.nh), (p.ib, p.n), (p.db, p.dl), (p.bb, p.bl), (p.ob, p.ol), (p.B, 4 * p.top)]

/-- **A byte that may differ**: of the work region, and in none of the stretches. -/
def Outside1 (p : Places) (x : Nat) : Prop := InRegion p.W p.L (BitVec.ofNat 64 x) ∧ ∀ q ∈ keptParts p, ¬ InRegion q.1 q.2 (BitVec.ofNat 64 x)

theorem outside1_iff (p : Places) (x : BitVec 64) : Outside1 p x.toNat ↔ InRegion p.W p.L x ∧ ∀ q ∈ keptParts p, ¬ InRegion q.1 q.2 x := by
  unfold Outside1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte of one of the stretches does not differ. -/
theorem not_outside1 {p : Places} {x : BitVec 64} {q : BitVec 64 × Nat} (hq : q ∈ keptParts p) (hx : InRegion q.1 q.2 x) : ¬ Outside1 p x.toNat :=
  fun h => ((outside1_iff p x).mp h).2 q hq hx

end ConLecheX86.F2.Again

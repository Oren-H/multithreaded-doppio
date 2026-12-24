import ConLecheX86.Prove.Kept.View
import X86WP.Heap.Store

open Kraken.X64

open X86WP.Heap

namespace ConLecheX86.Prove.Kept

/-- T1's write: the low half of word `h + 2` := `v`. -/
def putT1 (ws : List (BitVec 64)) (h v : Nat) : List (BitVec 64) :=
  ws.set (h + 2) (putW (ws.getD (h + 2) 0#64) 0 .W32 (BitVec.ofNat 32 v))

/-- T2's write: the high half of word `h + 2` := `v`. -/
def putT2 (ws : List (BitVec 64)) (h v : Nat) : List (BitVec 64) :=
  ws.set (h + 2) (putW (ws.getD (h + 2) 0#64) 4 .W32 (BitVec.ofNat 32 v))

namespace XImg

/-- The slot where the probe from distance `d` with `f` steps left stops: the first slot on the chain that is
empty or holds `h` in its low half. -/
def stopAux (t : XImg) (h : Nat) : Nat → Nat → Nat
  | 0, d => t.place h d
  | f + 1, d =>
    if t.slot (t.place h d) = 0#64 then t.place h d
    else if lo32 (t.slot (t.place h d)) = h then t.place h d
    else t.stopAux h f (d + 1)

/-- The slot where the machine's probe of key `h` stops. -/
def stop (t : XImg) (h : Nat) : Nat := t.stopAux h t.len 0

/-- Record word `4x + k / 2` with its half `k % 2` set to `v`. -/
def setRec (recs : List (BitVec 64)) (x k v : Nat) : List (BitVec 64) :=
  recs.set (4 * x + k / 2) (putW (recs.getD (4 * x + k / 2) 0#64) (4 * (k % 2)) .W32 (BitVec.ofNat 32 v))

def putK (t : XImg) (k h v : Nat) : XImg :=
  if t.slot (t.stop h) ≠ 0#64 then { t with recs := setRec t.recs (hi32 (t.slot (t.stop h))) k v }
  else if t.count < t.limit ∧ t.top < t.rlim then
    { t with
      slots := t.slots.set (t.stop h) (BitVec.ofNat 64 (h + 2 ^ 32 * t.top))
      count := t.count + 1
      top := t.top + 1
      recs := setRec ((((t.recs.set (4 * t.top) 0#64).set (4 * t.top + 1) 0#64).set (4 * t.top + 2) 0#64).set
        (4 * t.top + 3) 0#64) t.top k v }
  else t

def putKW (t : XImg) (q : Bool) (h v : Nat) : XImg :=
  if t.slot (t.stop h) = 0#64 ∧ ¬ (t.count < t.limit ∧ t.top < t.rlim) then
    if q then { t with m2 := ConLecheX86.F2.Prove.Kept.SecondX.takeIs t.off2 t.m2 h (BitVec.ofNat 32 v) } else t
  else t.putK 0 h v

end XImg

namespace PairImg

/-- The value qword of a PAIR way: `r + 256 * tower`. -/
def val (e r : Bool) : BitVec 64 := BitVec.ofNat 64 (r.toNat + 256 * e.toNat)

/-- **`pm_put`'s effect** (after its guards): way 0 of the key's set moves to way 1; way 0 := key, value. -/
def put (p : PairImg) (e : Bool) (a b : Nat) (r : Bool) : PairImg :=
  let j := 4 * p.set a b
  { p with ws := (((p.ws.set (j + 2) (p.word j)).set (j + 3) (p.word (j + 1))).set j (key a b)).set (j + 1) (val e r) }

/-- The value qword of a phase entry: `r + 256 * (2 + tower) + 2^32 * generation`. -/
def valP (e r : Bool) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (r.toNat + 256 * (2 + e.toNat) + 2 ^ 32 * g)

/-- **`pm_put`'s effect in a phase** at the generation `g`: the same shift, the phase entry in way 0. -/
def putP (p : PairImg) (e : Bool) (a b : Nat) (r : Bool) (g : Nat) : PairImg :=
  let j := 4 * p.set a b
  let ws := ((p.ws.set (j + 2) (p.word j)).set (j + 3) (p.word (j + 1))).set j (key a b)
  { p with ws := ws.set (j + 1) (valP e r g) }

end PairImg

end ConLecheX86.Prove.Kept

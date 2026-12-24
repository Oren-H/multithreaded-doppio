import ConLecheX86.Prove.F10.HoistPureC16

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.F10.HoistC16

/-- The home slot of key `n` in a table of `2^lg` slots: `(HC * n) >> (64 - lg)` (R0 `HC_BIN`). -/
def homeOf (lg n : Nat) : Nat := (HC * BitVec.ofNat 64 n).toNat / 2 ^ (64 - lg)

/-- The step of key `n`: its product with the last bit set, an odd number (the machine's r10). -/
def stepW (n : Nat) : BitVec 64 := HC * BitVec.ofNat 64 n ||| 1#64

/-- The slot `d` steps of `n`'s own after `n`'s home. -/
def probeAt (lg n d : Nat) : Nat := (homeOf lg n + d * (stepW n).toNat) % 2 ^ lg

/-- An IX slot: name `n`, position `p`. -/
def ixEnc (n p : Nat) : BitVec 64 := BitVec.ofNat 64 (n + (p + 1) * 2 ^ 32)

/-- The low half of a slot (the key). -/
def lo32 (w : BitVec 64) : Nat := w.toNat % 2 ^ 32

/-- The high half of a slot (IX: `1 + position`; VIS: the generation). -/
def hi32 (w : BitVec 64) : Nat := w.toNat / 2 ^ 32

/-- **IX stands for the map `f`** (name ↦ first position), with `cnt` occupied slots: every occupied slot is
`ixEnc n p` with `f n = some p`; every key of `f` sits at a slot reached from its home over occupied slots only. -/
structure IXOK (lg : Nat) (ixs : List (BitVec 64)) (f : Handle → Option Nat) (cnt : Nat) : Prop where
  len : ixs.length = 2 ^ lg
  sound : ∀ i, i < 2 ^ lg → ixs.getD i 0 ≠ 0 →
    ∃ n p, n < 2 ^ 32 ∧ p + 1 < 2 ^ 32 ∧ ixs.getD i 0 = ixEnc n p ∧ f n = some p
  complete : ∀ n p, f n = some p → ∃ d, d < 2 ^ lg ∧ ixs.getD (probeAt lg n d) 0 = ixEnc n p ∧
    ∀ e, e < d → ixs.getD (probeAt lg n e) 0 ≠ 0
  count : cnt = ixs.countP (· != 0)

/-- A VIS slot: generation `gen`, handle `e`. -/
def vEnc (gen e : Nat) : BitVec 64 := BitVec.ofNat 64 (e + gen * 2 ^ 32)

/-- **VIS before a walk**: every slot's generation is at most `gen` (so every slot is empty for `gen + 1`). -/
structure VISPre (vlg : Nat) (vs : List (BitVec 64)) (gen : Nat) : Prop where
  len : vs.length = 2 ^ vlg
  tags : ∀ i, i < 2 ^ vlg → hi32 (vs.getD i 0) ≤ gen

/-- **VIS stands for the seen set `seen` of generation `gen`**, with `vcnt` slots of that generation. -/
structure VISOK (vlg : Nat) (vs : List (BitVec 64)) (gen : Nat) (seen : Std.HashSet Handle) (vcnt : Nat) :
    Prop where
  pre : VISPre vlg vs gen
  gen_pos : 1 ≤ gen
  gen_lt : gen < 2 ^ 32
  sound : ∀ i, i < 2 ^ vlg → hi32 (vs.getD i 0) = gen → seen.contains (lo32 (vs.getD i 0)) = true
  complete : ∀ e, seen.contains e = true → e < 2 ^ 32 ∧ ∃ d, d < 2 ^ vlg ∧
    vs.getD (probeAt vlg e d) 0 = vEnc gen e ∧ ∀ d', d' < d → hi32 (vs.getD (probeAt vlg e d') 0) = gen
  count : vcnt = vs.countP (fun w => hi32 w == gen)

/-- **The two stacks in one list** `sk` of `R0` u32 cells: the DFS stack `ds` (bottom first) in the low cells,
the walk stack `ws` (top first) in the high cells. -/
structure StkOK (R0 : Nat) (sk : List (BitVec 32)) (ds ws : List Nat) : Prop where
  len : sk.length = R0
  room : ds.length + ws.length ≤ R0
  dlo : sk.take ds.length = ds.map (BitVec.ofNat 32)
  whi : sk.drop (R0 - ws.length) = ws.map (BitVec.ofNat 32)
  dlt : ∀ m ∈ ds, m < 2 ^ 32
  wlt : ∀ m ∈ ws, m < 2 ^ 32

end ConLecheX86.Prove.F10.HoistC16

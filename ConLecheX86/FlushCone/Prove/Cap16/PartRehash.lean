import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.M2.FlushTiles

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Cap16

variable [XHost]

/-! ## The two tier words -/

def O_SCR_BASE : Nat := 2048

def O_PROMO_TOP : Nat := 2104

/-- The two state-block words `cap_rehash` reads and does not write. -/
def TierCells (S : BitVec 64) (P sb : Nat) : SepProp :=
  ((S + BitVec.ofNat 64 O_PROMO_TOP) ↦₆₄ BitVec.ofNat 64 P) ∗
    ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 sb)

/-! ## The cut store -/

structure CutAt (st : Store) (P : Nat) (st' : Store) : Prop where
  wf : st'.WF
  nodes_below : ∀ h : Handle, h < P → st'.nodes[h]? = st.nodes[h]?
  /-- Nothing at or above `P`. -/
  nodes_above : ∀ h : Handle, P ≤ h → st'.nodes[h]? = none
  resBit : ∀ h : Handle, h < P → st'.resBit h = st.resBit h
  resBit_above : ∀ h : Handle, P ≤ h → st'.resBit h = false
  /-- The capacity, which is the arena's word count (`ArenaOK.len`). -/
  cap : st'.cap = st.cap
  top : st'.top = P
  /-- The two literal flags are the store's (`restrict_natRes`). -/
  natRes : st'.natRes = st.natRes
  /-- As above (`restrict_strRes`). -/
  strRes : st'.strRes = st.strRes
  /-- The declaration rows of the handles that are kept (`restrict_declOf`). -/
  declOf_below : ∀ h : Handle, h < P → st'.declOf h = st.declOf h
  /-- No declaration row at or above `P`. -/
  declOf_above : ∀ h : Handle, P ≤ h → st'.declOf h = 0

omit [XHost] in
/-- The nodes below `P` are the cut store's, read through `node?`. -/
theorem CutAt.below {st : Store} {P : Nat} {st' : Store} (hc : CutAt st P st') (h : Handle)
    (hlt : h < P) : st'.node? h = st.node? h := by
  unfold ConLecheX86.Model.Store.node?; rw [hc.nodes_below h hlt]

omit [XHost] in
/-- No node at or above `P`, read through `node?`. -/
theorem CutAt.above {st : Store} {P : Nat} {st' : Store} (hc : CutAt st P st') (h : Handle)
    (hge : P ≤ h) : st'.node? h = none := by
  unfold ConLecheX86.Model.Store.node?; rw [hc.nodes_above h hge]; rfl

/-! ## What the scan of `[1, P)` needs of the store and of the tables -/

structure ZeroOK (img : StoreImg) (g : GenImg) : Prop where
  lg_app : 4 ≤ img.tapp.lg
  lg_lam : 4 ≤ img.tlam.lg
  lg_pi : 4 ≤ img.tpi.lg
  lg_gen : 3 ≤ g.lg
  al_app : img.tapp.base.toNat % 8 = 0
  al_lam : img.tlam.base.toNat % 8 = 0
  al_pi : img.tpi.base.toNat % 8 = 0
  al_gen : g.base.toNat % 8 = 0
  wrap_app : img.tapp.base.toNat + 4 * img.tapp.n ≤ 2 ^ 64
  wrap_lam : img.tlam.base.toNat + 4 * img.tlam.n ≤ 2 ^ 64
  wrap_pi : img.tpi.base.toNat + 4 * img.tpi.n ≤ 2 ^ 64
  wrap_gen : g.base.toNat + 8 * g.n ≤ 2 ^ 64

/-! ## What the scan leaves of the arena -/

/-- A 32-bit half after the scan: as it was, or 0 where it held a scratch handle (`sb ≤` it). -/
def HalfCut (sb a b : Nat) : Prop := b = a ∨ (b = 0 ∧ sb ≤ a)

/-- One arena word after the scan: each half as `HalfCut` allows. -/
def WordCut (sb : Nat) (w w' : BitVec 64) : Prop :=
  HalfCut sb (w.toNat % 2 ^ 32) (w'.toNat % 2 ^ 32) ∧ HalfCut sb (w.toNat / 2 ^ 32) (w'.toNat / 2 ^ 32)

def HalfCutF (sb a b : Nat) : Prop := (sb ≤ a → b = 0) ∧ (a < sb → b = a)

/-- One visited arena word, both halves decided. -/
def WordCutF (sb : Nat) (w w' : BitVec 64) : Prop :=
  HalfCutF sb (w.toNat % 2 ^ 32) (w'.toNat % 2 ^ 32) ∧ HalfCutF sb (w.toNat / 2 ^ 32) (w'.toNat / 2 ^ 32)

/-- One visited arena word whose LOW half alone is decided, the high half kept as it was: the level arm writes byte 16 and never byte 20. -/
def WordCutFLo (sb : Nat) (w w' : BitVec 64) : Prop :=
  HalfCutF sb (w.toNat % 2 ^ 32) (w'.toNat % 2 ^ 32) ∧ w'.toNat / 2 ^ 32 = w.toNat / 2 ^ 32

structure NodeCutF (st : Store) (P sb : Nat) (ws ws' : List (BitVec 64)) (h : Handle) : Prop where
  cache2 : ∀ n : NodeE, st.node? h = some (.e n) → h + 2 < P →
    WordCutF sb (ws.getD (h + 2) 0#64) (ws'.getD (h + 2) 0#64)
  /-- **T11**: the low half of word 2 of a level node, written at `cap_rehash__notexpr` (byte 16); its high half
  is never written and no relation reads it. -/
  cache2lo : ∀ l : NodeL, st.node? h = some (.l l) → h + 2 < P →
    WordCutFLo sb (ws.getD (h + 2) 0#64) (ws'.getD (h + 2) 0#64)
  cache3 : ∀ nm us : Handle, st.node? h = some (.e (.const nm us)) → h + 3 < P →
    WordCutF sb (ws.getD (h + 3) 0#64) (ws'.getD (h + 3) 0#64)

structure ArenaCut (st : Store) (P sb : Nat) (ws ws' : List (BitVec 64)) : Prop where
  len : ws'.length = ws.length
  high : ∀ j, P ≤ j → ws'.getD j 0#64 = ws.getD j 0#64
  /-- The licence, where the text uses it: a half of a word below `P` may be zero where it held a scratch
  handle. The fields below say WHICH words that licence may not touch; the text's own writes are the two
  halves of word 2 of an expression node (`cap_rehash__node`, bytes 16 and 20 from the node, each under
  `cmpq %r9`) and the two halves of word 3 of a const node (`cap_rehash__const`, bytes 24 and 28). -/
  low : ∀ j, j < P → WordCut sb (ws.getD j 0#64) (ws'.getD j 0#64)
  /-- **The header word of every live node is kept.** Read by `ArenaOK.node` (`HdrOK`) and by `PayloadOK.natBit`
  (the F_BIGNAT bit of a natural literal). The text never writes word `h` of a node. -/
  hdr : ∀ (h : Handle) (v : Node), st.node? h = some v → ws'.getD h 0#64 = ws.getD h 0#64
  /-- **Word 1 of every live node is kept**: the key word of a fixed node (`PayloadOK.fixW`), the children of an
  application, a lambda or a pi node, a chunk's length word, a big literal's link to its NAT part
  (`PayloadOK.bigLink`). The text never writes word `h + 1`. -/
  w1 : ∀ (h : Handle) (v : Node), st.node? h = some v → ws'.getD (h + 1) 0#64 = ws.getD (h + 1) 0#64
  /-- **Word 3 of a node whose word 3 is part of its key is kept** (`letE`, `proj`, `n.num`;
  `PayloadOK.fixW`'s second half). `cap_rehash__w3key` sets the size and jumps to the hash WITHOUT zeroing;
  only `cap_rehash__const`, whose node is not key at word 3, writes there. The `T_NAT` word of a big literal
  is NOT here -- `genKey3 (natLit n) = false` -- it is `big`, the last field. -/
  w3 : ∀ (h : Handle) (v : Node), st.node? h = some v → genKey3 v = true →
    ws'.getD (h + 3) 0#64 = ws.getD (h + 3) 0#64
  /-- **Every key word of a live chunk is kept** (`PayloadOK.key`, `ChunkKeyAt`): the handles of a level list,
  the bytes of a string, the limbs of a big literal. A level list and a string have a tag above 11 and never
  reach `cap_rehash__node`; a big literal's key words start at `h + 4` (`genOff = 3`), above the word 2 that
  the expression path writes. -/
  chunk : ∀ (h : Handle) (v : Node), st.node? h = some v → genVar v = true →
    ∀ j, j < (genKeyWords v).length →
      ws'.getD (h + genOff v + 1 + j) 0#64 = ws.getD (h + genOff v + 1 + j) 0#64
  /-- **Word 2 of a live NAME node is kept**: it carries the declaration row's
  offset, which `EnvRep.word` and `DeclWordOK` read through `nw ws h`. A name node's tag is above 11, so it
  never reaches `cap_rehash__node`, the only arm that writes word 2. -/
  decl : ∀ (h : Handle) (nm : NodeN), st.node? h = some (.n nm) →
    ws'.getD (h + 2) 0#64 = ws.getD (h + 2) 0#64
  /-- **Word 3 of a live BIG natural literal is kept**: it holds the value `29`
  (`T_NAT`), the header of the NAT part its word 1 points to, and `PayloadOK.bigLink` reads BOTH words. A
  literal's tag is 9 and only `cap_rehash__const`, whose tag is 4, writes word 3;
  `cap_rehash__node` writes word 2. Without this field the post's `PayloadOK` is not derivable, because `low`
  licenses a zero there whenever `sb ≤ 29`. -/
  big : ∀ (h : Handle) (n : Nat), st.node? h = some (.e (.natLit n)) → 2 ^ 64 ≤ n →
    ws'.getD (h + 3) 0#64 = ws.getD (h + 3) 0#64
  /-- **What the text's five zeroing writes decide**, one node at a time (`NodeCutF`). This is the field the
  promote side needs: `low` alone licenses a kept half at or above `S_SCR_BASE`, which no relation of the
  promoted store admits. It is LAST, so every `{h with ...}` transport of this structure is unaffected. -/
  nodes : ∀ h : Handle, NodeCutF st P sb ws ws' h

/-! ## What the four tables hold afterwards -/

/-- The four intern tables after step 1: each holds exactly the cut store `st'` (`HotOK`/`GenOK`: the
re-insertion by the maker's hash and probe, the count word = the number of occupied slots, the load bound), and
each keeps its base and size, so a caller's access facts carry over (`StoreAcc.of_grow`, `GenAcc`). -/
structure TablesCut (st' : Store) (img img' : StoreImg) (g g' : GenImg) : Prop where
  tapp : HotOK keyApp st' img'.tapp
  tlam : HotOK keyLam st' img'.tlam
  tpi : HotOK keyPi st' img'.tpi
  tgen : GenOK st' g'
  base_app : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg
  base_lam : img'.tlam.base = img.tlam.base ∧ img'.tlam.lg = img.tlam.lg
  base_pi : img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg
  base_gen : g'.base = g.base ∧ g'.lg = g.lg

/-! ## Counting the nodes of one kind: the tables' room -/

/-- **The number of handles below `P` whose node satisfies `p`.** The tables' room is counted with it: a hot
table must hold every node of its kind below `P`, T_GEN every node of its own. -/
def nodeCount (st : Store) (P : Nat) (p : Node → Bool) : Nat :=
  (List.range P).countP (fun h => match st.node? h with | some v => p v | none => false)

/-- The nodes of a hot table's kind: those with a key. -/
def kindCount (st : Store) (P : Nat) (keyOf : Node → Option (BitVec 64)) : Nat :=
  nodeCount st P (fun v => (keyOf v).isSome)

/-- The nodes T_GEN holds. -/
def genCount (st : Store) (P : Nat) : Nat := nodeCount st P inGen

/-! ## The contract -/

end ConLecheX86.Prove.Cap16

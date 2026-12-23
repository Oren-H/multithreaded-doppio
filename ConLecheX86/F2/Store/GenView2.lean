import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.GenBehind
import ConLecheX86.Prove.Store.FixMakers

open Kraken.X64

open ConLecheX86.Model X86WP.Heap SepProp

namespace ConLecheX86.Prove.Store

/-- The key part of the chunk of `v` at `h`, second form: chunk word `genOff v + 1 + j` (at unit
`h + 2 (genOff v + 1 + j)`) is `genKeyWords v`'s word `j`. -/
def ChunkKeyAt2 (us : List (BitVec 32)) (h : Nat) (v : Node) : Prop :=
  ∀ j, j < (genKeyWords v).length → u64At us (h + 2 * (genOff v + 1 + j)) = (genKeyWords v).getD j 0#64

structure PayloadOK2 (st : Store) (us : List (BitVec 32)) : Prop where
  fixW2 : ∀ (h : Handle) (v : Node), st.node? h = some v → genFixed v = true →
    u64At us (h + 2) = genW1 v ∧ (genKey3 v = true → u64At us (h + 6) = genW3 v)
  key2 : ∀ (h : Handle) (v : Node), st.node? h = some v → genVar v = true → ChunkKeyAt2 us h v
  bigLink2 : ∀ (h : Handle) (n : Nat), st.node? h = some (.e (.natLit n)) → 2 ^ 64 ≤ n →
    u64At us (h + 2) = BitVec.ofNat 64 (h + 6) ∧ u64At us (h + 6) = 29#64
  natBit2 : ∀ (h : Handle) (v : Node), st.node? h = some v → NatBitOK (hdrAt us h) v

/-- The images every T_GEN maker needs, second form: the store, T_GEN (record form), the payload units. -/
def GenImgsOK2 (st : Store) (img : StoreImg2) (g : GenImg) : Prop :=
  StoreImgOK2 st img ∧ GenOKx st g ∧ PayloadOK2 st img.us

/-- The declaration word of every live name node, second form: word 2's low half, unit `h + 4` (`0` = not installed),
as M1's `declOf` says. An environment fact. -/
def DeclWordOK2 (st : Store) (us : List (BitVec 32)) : Prop :=
  ∀ h : Handle, (st.decodeN h).isSome → ((u64At us (h + 4)).toNat % 2 ^ 32 = 0 ↔ st.declOf h = 0)

/-- The low half of `u64At us j` is unit `j`. -/
theorem u64At_low (us : List (BitVec 32)) (j : Nat) : (u64At us j).toNat % 2 ^ 32 = (us.getD j 0).toNat := by
  unfold u64At
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD j 0).isLt, Nat.shiftLeft_eq]
  have h1 := (us.getD j 0).isLt
  omega

/-- `DeclWordOK2` read on the unit itself. -/
theorem DeclWordOK2.unit {st : Store} {us : List (BitVec 32)} (hd : DeclWordOK2 st us) {h : Handle}
    (hn : (st.decodeN h).isSome) : (us.getD (h + 4) 0).toNat = 0 ↔ st.declOf h = 0 := by
  rw [← u64At_low]; exact hd h hn

end ConLecheX86.Prove.Store

import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.RoomRegain

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model.Ind (NestState)

namespace ConLecheX86.Prove.F11.Nest

variable [XHost]

/-- **The out of a nest function, room kept**: the model's new state in the state words and every byte the call
added to the room, `[rt, rt')`. -/
def nsOutR (C : BitVec 64) (ns' : NestState) (rt rt' : BitVec 64) : SepProp :=
  NsCells C ns' ∗ RoomBytes rt (rt'.toNat - rt.toNat)

/-- The out opened: the state words (handed to the next call's `wpre`) and the span (kept in the frame). A loop
whose body calls a nest function carries `nsOutR C ns rt rtj` at its head; at the call `NsCells C ns` goes in and
`RoomBytes rt (rtj - rt)` stays in the frame; after it `nsOutR_join_left` puts the callee's out at `[rtj, r)`
behind the frame's span: the chain of callees' spans, with no own block between them. -/
theorem nsOutR_def (C : BitVec 64) (ns' : NestState) (rt rt' : BitVec 64) :
    nsOutR C ns' rt rt' = (NsCells C ns' ∗ RoomBytes rt (rt'.toNat - rt.toNat)) := rfl

theorem nsOutR_nsOut (C : BitVec 64) (ns' : NestState) (rt rt' : BitVec 64) :
    nsOutR C ns' rt rt' ⊢ nsOut C ns' :=
  sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
/-- The end of the span `[a, b)` as an address. -/
theorem span_end {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64),
    Nat.add_sub_of_le h, Nat.mod_eq_of_lt hb]

omit [XHost] in
/-- Two adjacent spans of the room are one. -/
theorem roomSpan_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    RoomBytes a (b.toNat - a.toNat) ∗ RoomBytes b (c.toNat - b.toNat) ⊢ RoomBytes a (c.toNat - a.toNat) := by
  have hc := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by omega
  rw [e, roomBytes_split a _ _ (by omega), span_end h1]
  exact entails_refl _

omit [XHost] in
/-- The empty span. -/
theorem roomSpan_empty (a : BitVec 64) : emp ⊢ RoomBytes a (a.toNat - a.toNat) := by
  rw [Nat.sub_self, roomBytes_zero]
  exact entails_refl _

omit [XHost] in
/-- An owned region of the room (a function's own block) as room bytes. -/
theorem roomSpan_of_mem (a : BitVec 64) (n : Nat) : memRegion a n ⊢ RoomBytes a n :=
  memRegion_entails_roomBytes a n

/-- The function's own bytes `[rt, r1)` before a callee's out at `[r1, r2)`. -/
theorem nsOutR_join_left {C : BitVec 64} {ns : NestState} {rt r1 r2 : BitVec 64} (h1 : rt.toNat ≤ r1.toNat)
    (h2 : r1.toNat ≤ r2.toNat) :
    RoomBytes rt (r1.toNat - rt.toNat) ∗ nsOutR C ns r1 r2 ⊢ nsOutR C ns rt r2 := by
  unfold nsOutR
  rw [sepConj_left_comm]
  exact sepConj_mono_right (roomSpan_join h1 h2)

/-- A callee's out at `[r1, r2)` before the function's own bytes `[r2, r3)`. -/
theorem nsOutR_join_right {C : BitVec 64} {ns : NestState} {r1 r2 r3 : BitVec 64} (h1 : r1.toNat ≤ r2.toNat)
    (h2 : r2.toNat ≤ r3.toNat) :
    nsOutR C ns r1 r2 ∗ RoomBytes r2 (r3.toNat - r2.toNat) ⊢ nsOutR C ns r1 r3 := by
  unfold nsOutR
  rw [sepConj_assoc]
  exact sepConj_mono_right (roomSpan_join h1 h2)

/-- A call that adds nothing to the room. -/
theorem nsOutR_empty (C : BitVec 64) (ns : NestState) (rt : BitVec 64) : NsCells C ns ⊢ nsOutR C ns rt rt := by
  unfold nsOutR
  rw [Nat.sub_self, roomBytes_zero, sepConj_emp]
  exact entails_refl _

end ConLecheX86.Prove.F11.Nest

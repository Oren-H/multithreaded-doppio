import ConLecheX86.Prove.F1.ObjKindAll
import ConLecheX86.Prove.F1.ObjFrame
import ConLecheX86.Prove.F1.ObjListLemmas
import ConLecheX86.Prove.F1.ObjC
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86.Prove.F1.PsNat
import ConLecheX86.Prove.F1.PiBool
import ConLecheX86.Prove.F1.PiKey
import ConLecheX86.Prove.F1.PiDesc
import ConLecheX86.Prove.F1.NatList
import ConLecheX86.Prove.F1.KeyLemmas
import ConLecheX86.Prove.F1.NatListLemmas
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Heap.Narrow
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

/-! ## con-leche's object reader, one member at a time -/

def ContO (L : List (BitVec 8)) (kvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseMembers (line (L.drop c)) = some (ws, rest) →
    parseValue (line L) = some (.obj (kvs ++ ws), rest)

/-- What the loop has read after a member's value: the line's value is an object of the members `kvs` (the last
one included) followed by whatever con-leche reads after a member from the cursor `c` on (`,` and more members,
or `}`). -/
def ContA (L : List (BitVec 8)) (kvs : List (String × Json)) (c : Nat) : Prop :=
  ∀ ws rest, parseAfterMember (line (L.drop c)) = some (ws, rest) →
    parseValue (line L) = some (.obj (kvs ++ ws), rest)

/-- The cells after word `i` of kind `k`'s area (RULEBUF for a RULE, INDBUF else) is written with `v`. -/
def setW (k : Nat) (c : Cells) (i : Nat) (v : BitVec 64) : Cells :=
  if k = 4 then { c with RA := { c.RA with W := c.RA.W.set i v } }
  else { c with IA := { c.IA with W := c.IA.W.set i v } }

/-- The cells after `pi_natlist` wrote the NATs `xs` at LISTBUF's top, the list's pointer and count at words `i`,
`i + 1` of kind `k`'s area, and left the fuel word `f`. -/
def nlCells (k : Nat) (c : Cells) (i : Nat) (xs : List Nat) (f : BitVec 64) : Cells :=
  let c1 := setW k (setW k c i (c.LA.b + BitVec.ofNat 64 (8 * c.LA.n))) (i + 1) (BitVec.ofNat 64 xs.length)
  { c1 with LA := { c.LA with W := NatList.put c.LA.W c.LA.n xs, n := c.LA.n + xs.length }, fuel := f }

/-! ## The windows of the object's lists (`ObjRes`'s `Fresh`) -/

structure FSt (x : OArgs) (sn : Nat) (cc : Cells) : Prop where
  nl : ∀ j, j < (tabOf x.k).m → (rowOf x.k j).vk = 3 → sn.testBit j = true →
    WinIn (wOff cc.IA.W cc.LA.b (x.ob + (rowOf x.k j).off)) (wn cc.IA.W (x.ob + (rowOf x.k j).off + 1))
      x.c.LA.n cc.LA.n
  nl2 : ∀ j j', j < (tabOf x.k).m → j' < (tabOf x.k).m → (rowOf x.k j).vk = 3 → (rowOf x.k j').vk = 3 → j ≠ j' →
    sn.testBit j = true → sn.testBit j' = true →
    WinApart (wOff cc.IA.W cc.LA.b (x.ob + (rowOf x.k j).off)) (wn cc.IA.W (x.ob + (rowOf x.k j).off + 1))
      (wOff cc.IA.W cc.LA.b (x.ob + (rowOf x.k j').off)) (wn cc.IA.W (x.ob + (rowOf x.k j').off + 1))
  rl : x.k = 3 → ∀ j, j < (tabOf x.k).m → (rowOf x.k j).vk = 4 → sn.testBit j = true →
    WinIn (wOff cc.IA.W cc.RA.b (x.ob + (rowOf x.k j).off)) (4 * wn cc.IA.W (x.ob + (rowOf x.k j).off + 1))
      x.c.RA.n cc.RA.n
  ind : x.k = 5 → ∃ T : Nat → Tops × Tops,
    (∀ j, j < (tabOf x.k).m → (rowOf x.k j).vk = 4 → sn.testBit j = true →
      ListFresh (rowOf x.k j).sub cc.IA.W cc.LA.b cc.RA.b (wOff cc.IA.W cc.IA.b (x.ob + (rowOf x.k j).off))
        (wn cc.IA.W (x.ob + (rowOf x.k j).off + 1)) (T j).1 (T j).2 ∧
      (T j).1.i ≤ wOff cc.IA.W cc.IA.b (x.ob + (rowOf x.k j).off) ∧
      wOff cc.IA.W cc.IA.b (x.ob + (rowOf x.k j).off) +
        blockWords (rowOf x.k j).sub * wn cc.IA.W (x.ob + (rowOf x.k j).off + 1) ≤ (T j).2.i ∧
      x.c.IA.n ≤ (T j).1.i ∧ (T j).2.i ≤ cc.IA.n ∧ (T j).2.l ≤ cc.LA.n) ∧
    (∀ j j', j < (tabOf x.k).m → j' < (tabOf x.k).m → (rowOf x.k j).vk = 4 → (rowOf x.k j').vk = 4 → j ≠ j' →
      sn.testBit j = true → sn.testBit j' = true →
      ((T j).2.l ≤ (T j').1.l ∨ (T j').2.l ≤ (T j).1.l) ∧ ((T j).2.i ≤ (T j').1.i ∨ (T j').2.i ≤ (T j).1.i))

/-! ## The loop's facts -/

structure OSt (x : OArgs) (kvs : List (String × Json)) (sn : Nat) (cc : Cells) : Prop where
  dec : ∃ (seen : UInt32) (st : (kindOf x.k).σ),
    decodeMembers (kindOf x.k).fields kvs 0 (kindOf x.k).init = .ok (seen, st) ∧ seen.toNat = sn
  mem : Members x.k cc x.ob sn kvs
  tr : Tr x.k x.ob x.c cc
  ok : cc.OK
  top1 : x.k ≠ 5 → (areaOf x.k cc).n = (areaOf x.k x.c).n
  top2 : x.k = 4 → cc.IA.n = x.c.IA.n
  fr : FSt x sn cc

variable [XHost]

end ConLecheX86.Prove.F1.PiObj

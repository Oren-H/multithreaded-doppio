import ConLecheX86.Prove.F1.ObjView
import ConLecheX86.Prove.F1.ObjFresh
import ConLeche.Verify.Scan.Proof.JsonParse

open Kraken.X64

open X86WP.Heap X86WP.Mech
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.Obj

open ConLecheX86.Prove.F1

/-- `pi_obj`'s grant at rank bound `r`. -/
def dObj (r : Nat) : Nat := 80 + 96 * r

/-- `pi_objlist`'s grant at rank bound `r`. -/
def dList (r : Nat) : Nat := 128 + 96 * r

/-- The area the blocks of kind `k` go to: RULEBUF for a RULE, INDBUF for the others. -/
def areaOf (k : Nat) (c : Cells) : Area := if k = 4 then c.RA else c.IA

theorem areaOf_def (k : Nat) (c : Cells) : areaOf k c = if k = 4 then c.RA else c.IA := by rw [areaOf]

/-- The word offsets `[o, o + w)`. -/
def Span (o w : Nat) (j : Nat) : Prop := o ≤ j ∧ j < o + w

/-! ## `pi_obj` -/

/-- `pi_obj`'s ghost values: the cursor and the line from it, the kind, the state block, the reader's cells, the
block's word offset in its area. -/
structure OArgs where
  p : BitVec 64
  L : List (BitVec 8)
  k : Nat
  S : BitVec 64
  c : Cells
  ob : Nat

def ObjRes (x : OArgs) (rdx : BitVec 64) (c' : Cells) : Prop :=
  ∃ q v o, rdx = x.p + BitVec.ofNat 64 q ∧ q ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take q ∧
    Json.parseValue (line x.L) = some (v, (line x.L).drop q) ∧ decodeK x.k v = .ok o ∧
    BlockAt x.k c'.LA c'.IA c'.RA x.ob o ∧
    x.c.Keep c' (if x.k = 4 then fun _ => False else Span x.ob (blockWords x.k))
      (if x.k = 4 then Span x.ob (blockWords x.k) else fun _ => False) ∧ c'.OK ∧
    (x.k ≠ 5 → (areaOf x.k c').n = (areaOf x.k x.c).n) ∧ (x.k = 4 → c'.IA.n = x.c.IA.n) ∧
    Fresh x.k c'.IA.W c'.IA.b c'.LA.b c'.RA.b x.ob (tops x.c) (tops c')

variable [XHost]

/-- **`pi_obj`'s contract at rank bound `r`**. -/
def objC (r : Nat) : Contract OArgs where
  pre x _ := (x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S x.c
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.k ∧
    1 ≤ x.k ∧ x.k ≤ 5 ∧ rank x.k ≤ r ∧
    t.regs.rdx.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * x.ob) ∧ t.regs.r14.toBitVec = x.S ∧
    x.c.OK ∧ x.ob + blockWords x.k ≤ (areaOf x.k x.c).n
  post x _ s := ∃∗ c' : Cells, ⌜ObjRes x s.regs.rdx.toBitVec c'⌝ ∗ ((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S c')
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length ∧ ObjAcc x.S x.c

/-! ## `pi_objlist` -/

/-- `pi_objlist`'s ghost values: the cursor and the line from it, the element kind, the state block, the reader's
cells, the word offset `od` in INDBUF of the two words `d` (`rsi`) that get the list's pointer and count. -/
structure LArgs where
  p : BitVec 64
  L : List (BitVec 8)
  k : Nat
  S : BitVec 64
  c : Cells
  od : Nat

def ListRes (x : LArgs) (rdx : BitVec 64) (c' : Cells) : Prop :=
  ∃ q vs os, rdx = x.p + BitVec.ofNat 64 q ∧ q ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take q ∧
    Json.parseValue (line x.L) = some (.arr vs, (line x.L).drop q) ∧ vs.mapM (decodeK x.k) = .ok os ∧
    c'.IA.W.getD x.od 0#64 = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (areaOf x.k x.c).n) ∧
    c'.IA.W.getD (x.od + 1) 0#64 = BitVec.ofNat 64 os.length ∧
    (areaOf x.k c').n = (areaOf x.k x.c).n + blockWords x.k * os.length ∧
    (∀ i (hi : i < os.length),
      BlockAt x.k c'.LA c'.IA c'.RA ((areaOf x.k x.c).n + blockWords x.k * i) os[i]) ∧
    x.c.Keep c' (fun j => j = x.od ∨ j = x.od + 1) (fun _ => False) ∧ c'.OK ∧ (x.k = 4 → c'.IA.n = x.c.IA.n) ∧
    ListFresh x.k c'.IA.W c'.LA.b c'.RA.b (areaOf x.k x.c).n os.length (tops x.c) (tops c')

/-- **`pi_objlist`'s contract at rank bound `r`**. -/
def objlistC (r : Nat) : Contract LArgs where
  pre x _ := (x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S x.c
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧
    t.regs.rsi.toBitVec = x.c.IA.b + BitVec.ofNat 64 (8 * x.od) ∧ t.regs.rdx.toBitVec.toNat % 2 ^ 32 = x.k ∧
    1 ≤ x.k ∧ x.k ≤ 4 ∧ rank x.k ≤ r ∧ t.regs.r14.toBitVec = x.S ∧ x.c.OK ∧ x.od + 2 ≤ x.c.IA.n
  post x _ s := ∃∗ c' : Cells, ⌜ListRes x s.regs.rdx.toBitVec c'⌝ ∗ ((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S c')
  ends _ t a s := GiveUpAt t a s
  acc x _ := X86WP.RdOK x.p x.L.length ∧ ObjAcc x.S x.c

theorem objlistC_post (r : Nat) (x : LArgs) (t s : MachineData) :
    (objlistC r).post x t s = ∃∗ c' : Cells, ⌜ListRes x s.regs.rdx.toBitVec c'⌝ ∗ ((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S c') := by
  simp only [objlistC]

theorem objC_pre (r : Nat) (x : OArgs) (t : MachineData) :
    (objC r).pre x t = (x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S x.c := by
  simp only [objC]

theorem objC_args (r : Nat) (x : OArgs) (t : MachineData) :
    (objC r).args x t = (t.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = x.k ∧
      1 ≤ x.k ∧ x.k ≤ 5 ∧ rank x.k ≤ r ∧
      t.regs.rdx.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * x.ob) ∧ t.regs.r14.toBitVec = x.S ∧
      x.c.OK ∧ x.ob + blockWords x.k ≤ (areaOf x.k x.c).n) := by
  simp only [objC]

theorem objC_post (r : Nat) (x : OArgs) (t s : MachineData) :
    (objC r).post x t s = ∃∗ c' : Cells, ⌜ObjRes x s.regs.rdx.toBitVec c'⌝ ∗ ((x.p ↦ᵣ x.L) ∗ Desc.DescImg ∗ ObjCells x.S c') := by
  simp only [objC]

end ConLecheX86.Prove.F1.Obj

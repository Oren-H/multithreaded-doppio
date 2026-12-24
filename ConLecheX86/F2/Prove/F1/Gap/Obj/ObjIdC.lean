import ConLecheX86.F2.Prove.F1.Gap.Obj.ObjRel

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

/-- `pi_obj`'s grant at rank bound `r`. -/
def dObj (r : Nat) : Nat := 136 + 96 * r

/-- `pi_objlist`'s grant at rank bound `r`. -/
def dList (r : Nat) : Nat := 184 + 96 * r

/-- **What a return of `pi_obj` gives** (besides the cells `c'`): the value `v` read from the line, the value `w` it stands for by places, `w`'s object `o` in the block; the rest as in `Obj.ObjRes`. -/
def ObjRes (q : Rd) (x : OArgs) (rdx : BitVec 64) (c' : Cells) : Prop :=
  ∃ n v w o, rdx = x.p + BitVec.ofNat 64 n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧ parseValue (line x.L) = some (v, (line x.L).drop n) ∧ ObjV q x.k v w ∧
    decodeK x.k w = .ok o ∧ BlockAt x.k c'.LA c'.IA c'.RA x.ob o ∧
    x.c.Keep c' (if x.k = 4 then fun _ => False else Span x.ob (blockWords x.k)) (if x.k = 4 then Span x.ob (blockWords x.k) else fun _ => False) ∧ c'.OK ∧
    (x.k ≠ 5 → (areaOf x.k c').n = (areaOf x.k x.c).n) ∧ (x.k = 4 → c'.IA.n = x.c.IA.n) ∧
    Fresh x.k c'.IA.W c'.IA.b c'.LA.b c'.RA.b x.ob (tops x.c) (tops c')

/-- **What a return of `pi_objlist` gives**: the array `vs` read from the line, the values `ws` it stands for by places, their objects `os` in the blocks; the rest as in `Obj.ListRes`. -/
def ListRes (q : Rd) (x : LArgs) (rdx : BitVec 64) (c' : Cells) : Prop :=
  ∃ n vs ws os, rdx = x.p + BitVec.ofNat 64 n ∧ n ≤ x.L.length ∧ 0x0A#8 ∉ x.L.take n ∧ parseValue (line x.L) = some (.arr vs, (line x.L).drop n) ∧
    Pairs (ObjV q x.k) vs ws ∧ ws.mapM (decodeK x.k) = .ok os ∧ c'.IA.W.getD x.od 0#64 = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (areaOf x.k x.c).n) ∧
    c'.IA.W.getD (x.od + 1) 0#64 = BitVec.ofNat 64 os.length ∧ (areaOf x.k c').n = (areaOf x.k x.c).n + blockWords x.k * os.length ∧
    (∀ i (hi : i < os.length), BlockAt x.k c'.LA c'.IA c'.RA ((areaOf x.k x.c).n + blockWords x.k * i) os[i]) ∧
    x.c.Keep c' (fun j => j = x.od ∨ j = x.od + 1) (fun _ => False) ∧ c'.OK ∧ (x.k = 4 → c'.IA.n = x.c.IA.n) ∧
    ListFresh x.k c'.IA.W c'.LA.b c'.RA.b (areaOf x.k x.c).n os.length (tops x.c) (tops c')

variable [XHost]

/-- **`pi_obj`'s contract at rank bound `r`.** -/
def objC (r : Nat) : Contract (OArgs × Rd) where
  pre y _ := (((y.1.p ↦ᵣ y.1.L) ∗ DescImg ∗ ObjCells y.1.S y.1.c) ∗ y.2.cells y.1.S)
  args y t := (t.regs.rdi.toBitVec = y.1.p ∧ LineInv y.1.L ∧ t.regs.rsi.toBitVec.toNat % 2 ^ 32 = y.1.k ∧ 1 ≤ y.1.k ∧ y.1.k ≤ 5 ∧ rank y.1.k ≤ r ∧
    t.regs.rdx.toBitVec = (areaOf y.1.k y.1.c).b + BitVec.ofNat 64 (8 * y.1.ob) ∧ t.regs.r14.toBitVec = y.1.S ∧ y.1.c.OK ∧
    y.1.ob + blockWords y.1.k ≤ (areaOf y.1.k y.1.c).n) ∧ y.2.ok ∧ Spans y.2.cs y.1.p y.1.L
  post y _ s := ∃∗ c' : Cells, ⌜ObjRes y.2 y.1 s.regs.rdx.toBitVec c'⌝ ∗ (((y.1.p ↦ᵣ y.1.L) ∗ DescImg ∗ ObjCells y.1.S c') ∗ y.2.cells y.1.S)
  ends _ t a s := GiveUpAt t a s
  acc y _ := (X86WP.RdOK y.1.p y.1.L.length ∧ ObjAcc y.1.S y.1.c) ∧ y.2.acc y.1.S

/-- **`pi_objlist`'s contract at rank bound `r`.** -/
def objlistC (r : Nat) : Contract (LArgs × Rd) where
  pre y _ := (((y.1.p ↦ᵣ y.1.L) ∗ DescImg ∗ ObjCells y.1.S y.1.c) ∗ y.2.cells y.1.S)
  args y t := (t.regs.rdi.toBitVec = y.1.p ∧ LineInv y.1.L ∧ t.regs.rsi.toBitVec = y.1.c.IA.b + BitVec.ofNat 64 (8 * y.1.od) ∧
    t.regs.rdx.toBitVec.toNat % 2 ^ 32 = y.1.k ∧ 1 ≤ y.1.k ∧ y.1.k ≤ 4 ∧ rank y.1.k ≤ r ∧ t.regs.r14.toBitVec = y.1.S ∧ y.1.c.OK ∧ y.1.od + 2 ≤ y.1.c.IA.n) ∧
    y.2.ok ∧ Spans y.2.cs y.1.p y.1.L
  post y _ s := ∃∗ c' : Cells, ⌜ListRes y.2 y.1 s.regs.rdx.toBitVec c'⌝ ∗ (((y.1.p ↦ᵣ y.1.L) ∗ DescImg ∗ ObjCells y.1.S c') ∗ y.2.cells y.1.S)
  ends _ t a s := GiveUpAt t a s
  acc y _ := (X86WP.RdOK y.1.p y.1.L.length ∧ ObjAcc y.1.S y.1.c) ∧ y.2.acc y.1.S

end ConLecheX86.Prove.F1.PlacedObj

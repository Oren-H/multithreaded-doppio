import ConLecheX86Text.Checker3C16
import Kraken.X64.Parser
import ConLecheX86.Prove.F10.HoistPTC16
import ConLecheX86.Prove.F10.HoistPUC16
import ConLecheX86.Prove.F10.HoistPFC16
import ConLecheX86.Prove.F10.HoistPMC16
import ConLecheX86.Prove.F10.HoistPIXC16
import ConLecheX86.Prove.F10.HoistPSC16
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.Prove.F10.Prep
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.Prove.F10.HoistC16

variable [XHost]

/-! ## The model's values of a call -/

/-- ORDER's DECL indices `[0, M)`. -/
abbrev olOf (x : HArgs hoistV) : List Nat := (x.o.cells.take x.o.m).map (·.toNat)

/-- The records ORDER names: position `p` is record `xs[p]` (= `all[ORDER[p]]`). -/
abbrev xsOf (x : HArgs hoistV) : Array DeclH := ofOrder x.all (olOf x)

/-- The hoist area's image. -/
abbrev hiOf (x : HArgs hoistV) : HImg := x.hi

/-- The op positions of the whole order. -/
abbrev opsL (x : HArgs hoistV) : List Nat := opsF x.st (xsOf x) x.o.m

/-- The position of op `o`. -/
abbrev opI (x : HArgs hoistV) (o : Nat) : Nat := (opsL x).getD o 0

/-- The roots of one member of a block (`rootsH` of an IND record is their concatenation, `rootsH_ind`). -/
def rootsCI (ci : CInfoH) : List Handle := ci.cv.type :: (match ci with
  | .recInfo _ _ _ _ rules => rules.map (·.rhs)
  | _ => [])

omit [XHost] in
theorem rootsH_ind (b : List CInfoH) (n : Nat) : rootsH (.indDecl b n) = b.flatMap rootsCI := rfl

/-- The number of positions below `M` with a target (the machine's generation counter). -/
def genOf (M : Nat) (tg : Std.HashMap Nat Nat) : Nat := (List.range M).countP (fun q => tg[q]?.isSome)

/-- The merged order of the positions below `p` (H3's ORDER prefix after position `p - 1`). -/
def preL (M : Nat) (tg : Std.HashMap Nat Nat) (p : Nat) : List Nat := (List.range p).flatMap (mergeAt M tg)

/-- The positions `q` of `(p, q0)` whose target is `p` (H3's inner loop at `q0`). -/
def filtL (tg : Std.HashMap Nat Nat) (p q0 : Nat) : List Nat :=
  (List.range' (p + 1) (q0 - (p + 1))).filter (fun q => tg[q]? == some p)

/-! ## The geometry of the hoist area -/

/-- The two table sizes: IX has `2^lg` slots, VIS `2^vlg`. -/
structure Geo where
  lg : Nat
  vlg : Nat

def r8Of (M : Nat) : Nat := (4 * M + 7) / 8 * 8

/-- The hoist area's size in bytes (the state word `S_HOISTIX_BYTES`). -/
abbrev hxOf (x : HArgs hoistV) : Nat := (hiOf x).hx

def r10Of (x : HArgs hoistV) (lg : Nat) : Nat := hxOf x - (8 * 2 ^ lg + 2 * r8Of x.o.m)

def R0Of (x : HArgs hoistV) (g : Geo) : Nat := (r10Of x g.lg - 8 * 2 ^ g.vlg) / 4

abbrev tOff (g : Geo) : Nat := 8 * 2 ^ g.lg
abbrev oOff (M : Nat) (g : Geo) : Nat := 8 * 2 ^ g.lg + r8Of M
abbrev vOff (M : Nat) (g : Geo) : Nat := 8 * 2 ^ g.lg + 2 * r8Of M
abbrev sOff (M : Nat) (g : Geo) : Nat := 8 * 2 ^ g.lg + 2 * r8Of M + 8 * 2 ^ g.vlg
abbrev eOff (x : HArgs hoistV) (g : Geo) : Nat := 8 * 2 ^ g.lg + 2 * r8Of x.o.m + 8 * 2 ^ g.vlg + 4 * R0Of x g

/-- The addresses of the carved parts. -/
abbrev aT (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (tOff g)
abbrev aO (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (oOff x.o.m g)
abbrev aV (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (vOff x.o.m g)
abbrev aS (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (sOff x.o.m g)
abbrev aE (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (eOff x g)

/-! ## The images and the memory -/

structure FImg where
  fw : List (BitVec 64)
  ixs : List (BitVec 64)
  ts : List (BitVec 32)
  os : List (BitVec 32)
  vs : List (BitVec 64)
  sk : List (BitVec 32)
  cs : List (BitVec 32)

/-- The carved hoist area (the right side of `area_split`). -/
def areaC (x : HArgs hoistV) (g : Geo) (im : FImg) : SepProp :=
  ((hiOf x).hb ↦₆₄* im.ixs) ∗ ((aT x g ↦₃₂* im.ts) ∗ ((aO x g ↦₃₂* im.os) ∗ ((aV x g ↦₆₄* im.vs) ∗
    ((aS x g ↦₃₂* im.sk) ∗ (aE x g ↦ₛ List.replicate (hxOf x - eOff x g) 0)))))

/-- The body after the carve (`S` = r14, `B` = r15): the contract's `pre` with ORDER's cells `im.cs` and the area
carved. -/
def bodyC (x : HArgs hoistV) (g : Geo) (S B : BitVec 64) (im : FImg) : SepProp :=
  StoreCells B S x.img ∗ (DeclCells S x.d ∗ (OrderCells S ⟨x.o.ob, x.o.m, im.cs⟩ ∗
    (((S + 1608#64) ↦₆₄ (hiOf x).hb) ∗ (((S + 2160#64) ↦₆₄ BitVec.ofNat 64 (hxOf x)) ∗
      (areaC x g im ∗ (depsA ↦ᵣ depsBytes))))))

/-- The frame at a cut (`r` = the cut's `rsp` = the entry's `rsp - 664`): the return cell, the four saved
registers, the 79 local words `fw`, then `B`. -/
def fr (t : MachineData) (ra : Int64) (r : BitVec 64) (fw : List (BitVec 64)) (B : SepProp) : SepProp :=
  ((r + 664#64) ↦₆₄ ra.toBitVec) ∗ ((r + 656#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 648#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 640#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 632#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄* fw) ∗ B

/-! ## What the cuts know -/

/-- IX's words (48 mask, 56 shift, 72 limit). -/
def FixL (lg : Nat) (fw : List (BitVec 64)) : Prop :=
  fw.getD 6 0 = BitVec.ofNat 64 (2 ^ lg - 1) ∧ fw.getD 7 0 = BitVec.ofNat 64 (64 - lg) ∧
  fw.getD 9 0 = BitVec.ofNat 64 (2 ^ (lg - 1))

/-- The H2 ghost: op `o`, its next dependency `gi`, the targets `tg`. -/
structure OpG where
  o : Nat
  gi : Nat
  tg : Std.HashMap Nat Nat

structure WalkG where
  ds0 : List Nat
  k : Nat
  seen : Std.HashSet Handle
  acc : Array Handle
  ws : List Handle
  rest : List Handle
  vcnt : Nat

def dsCur (x : HArgs hoistV) (og : OpG) (w : WalkG) : List Nat :=
  (pushAll (opI x og.o) w.k w.ds0.toArray (w.acc.map ((idxH (xsOf x))[·]?))).toList

/-! ## The cut table -/

inductive Cut
  | entry
  | cap (fw : List (BitVec 64))
  | vcap (lg : Nat) (fw : List (BitVec 64))
  | fp0 (g : Geo) (fw : List (BitVec 64))
  | h1Rec (g : Geo) (im : FImg)
  | n1Probe (g : Geo) (im : FImg) (n d : Nat)
  | h1Mem (g : Geo) (im : FImg) (blk : List CInfoH) (nm : List Handle)
  | n2Probe (g : Geo) (im : FImg) (blk : List CInfoH) (nm : List Handle) (n d : Nat)
  | h2Op (g : Geo) (im : FImg) (og : OpG)
  | h2G (g : Geo) (im : FImg) (og : OpG)
  | dfs (g : Geo) (im : FImg) (og : OpG) (ds : List Nat)
  | dset (g : Geo) (im : FImg) (og : OpG) (ds0 : List Nat) (k : Nat)
  | root (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
  | wl (g : Geo) (im : FImg) (og : OpG) (w : WalkG)
  | vprobe (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e d : Nat)
  | eprobe (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (e n : Nat) (pend : Option Handle) (d : Nat)
  | copy (g : Geo) (im : FImg) (tg : Std.HashMap Nat Nat)
  | mP (g : Geo) (im : FImg) (tg : Std.HashMap Nat Nat)
  | mQ (g : Geo) (im : FImg) (tg : Std.HashMap Nat Nat)
  | ret (g : Geo) (im : FImg) (ord : List Nat)

/-- The measure of the walk inside one expansion (VIS's free slots, then the roots and handles left, then the
probe). -/
def walkM (g : Geo) (w : WalkG) (np : Nat) : Nat :=
  (2 ^ g.vlg - w.vcnt) * 2 ^ 200 + (2 * w.rest.length + w.ws.length + np) * 2 ^ 100

/-- The measure of op `o`'s dependency `gi`'s DFS level. -/
def dfsB (og : OpG) : Nat := 2 ^ 500 + (15 - og.o) * 2 ^ 400 + (8 - og.gi) * 2 ^ 380 + 2 ^ 375

/-! ## Helpers of every region -/

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- Drop every part of a memory fact but the frame `R`. -/
macro "hgive_mem " h:ident : tactic =>
  `(tactic| (replace $h := any_frame $h; repeat (first | exact $h | replace $h := any_absorb $h)))

end ConLecheX86.Prove.F10.HoistC16

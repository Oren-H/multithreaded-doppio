import ConLecheX86.Prove.F10.HoistCutsC16
import ConLecheX86.Prove.F10.HoistPTC16
import ConLecheX86.Prove.F10.HoistPUC16
import ConLecheX86.Prove.F10.HoistPFC16
import ConLecheX86.Prove.F10.HoistPMC16
import ConLecheX86.Prove.F10.HoistPIXC16
import ConLecheX86.Prove.F10.HoistPSC16
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.HoistC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.HoistC16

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

/-- The name of the op at position `i`. -/
abbrev opC (x : HArgs hoistV) (i : Nat) : Name := opName (opkF x.st (xsOf x) i)

/-! ## The geometry of the hoist area -/

/-- The hoist area's size in bytes (the state word `S_HOISTIX_BYTES`). -/
abbrev hxOf (x : HArgs hoistV) : Nat := (hiOf x).hx

def r10Of (x : HArgs hoistV) (lg : Nat) : Nat := hxOf x - (8 * 2 ^ lg + 2 * r8Of x.o.m)

def R0Of (x : HArgs hoistV) (g : Geo) : Nat := (r10Of x g.lg - 8 * 2 ^ g.vlg) / 4

/-- IX's size bound: `2 (M + top / 4 + 1)`. -/
abbrev needOf (x : HArgs hoistV) : Nat := 2 * (x.o.m + x.d.top / 4 + 1)

abbrev eOff (x : HArgs hoistV) (g : Geo) : Nat := 8 * 2 ^ g.lg + 2 * r8Of x.o.m + 8 * 2 ^ g.vlg + 4 * R0Of x g

/-- The addresses of the carved parts. -/
abbrev aT (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (tOff g)
abbrev aO (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (oOff x.o.m g)
abbrev aV (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (vOff x.o.m g)
abbrev aS (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (sOff x.o.m g)
abbrev aE (x : HArgs hoistV) (g : Geo) : BitVec 64 := (hiOf x).hb + BitVec.ofNat 64 (eOff x g)

/-- IX's size: at least 1024 and `needOf`, at most `2^31` (the cap loop). -/
def GeoL (x : HArgs hoistV) (lg : Nat) : Prop := 10 ≤ lg ∧ lg ≤ 31 ∧ needOf x ≤ 2 ^ lg

/-- The carve's facts (the cap loop, the two size checks, the vcap loop). -/
def GeoOK (x : HArgs hoistV) (g : Geo) : Prop :=
  GeoL x g.lg ∧ 10 ≤ g.vlg ∧ g.vlg ≤ 26 ∧ 8 * 2 ^ g.lg + 2 * r8Of x.o.m + 8 * 2 ^ g.vlg ≤ hxOf x

/-! ## The images and the memory -/

/-- The images right after the carve: the area all zero, ORDER as at the call. -/
def im0 (x : HArgs hoistV) (g : Geo) (fw : List (BitVec 64)) : FImg :=
  ⟨fw, List.replicate (2 ^ g.lg) 0, List.replicate (r8Of x.o.m / 4) 0, List.replicate (r8Of x.o.m / 4) 0,
    List.replicate (2 ^ g.vlg) 0, List.replicate (R0Of x g) 0, x.o.cells⟩

/-- The carved hoist area (the right side of `area_split`). -/
def areaC (x : HArgs hoistV) (g : Geo) (im : FImg) : SepProp :=
  ((hiOf x).hb ↦₆₄* im.ixs) ∗ ((ConLecheX86.Prove.Store.pointsToWords32 (aT x g) im.ts) ∗
    ((ConLecheX86.Prove.Store.pointsToWords32 (aO x g) im.os) ∗ ((aV x g ↦₆₄* im.vs) ∗
    ((ConLecheX86.Prove.Store.pointsToWords32 (aS x g) im.sk) ∗ (aE x g ↦ₛ List.replicate (hxOf x - eOff x g) 0)))))

/-- The body after the carve (`S` = r14, `B` = r15): the contract's `pre` with ORDER's cells `im.cs` and the area
carved. -/
def bodyC (x : HArgs hoistV) (g : Geo) (S B : BitVec 64) (im : FImg) : SepProp :=
  StoreCells2 B S x.img ∗ (DeclCells S x.d ∗ (OrderCells S ⟨x.o.ob, x.o.m, im.cs⟩ ∗
    (((S + 1608#64) ↦₆₄ (hiOf x).hb) ∗ (((S + 2160#64) ↦₆₄ BitVec.ofNat 64 (hxOf x)) ∗
      (areaC x g im ∗ (depsA ↦ᵣ depsBytes))))))

/-- The body before the carve: the contract's `pre`. -/
def bodyU (x : HArgs hoistV) (S B : BitVec 64) : SepProp :=
  StoreCells2 B S x.img ∗ (DeclCells S x.d ∗ (OrderCells S x.o ∗ HCells S (hiOf x)))

/-! ## What the cuts know -/

/-- Every cut after the prologue: the frame, the constants of the call, the entry checks. -/
def Com (x : HArgs hoistV) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 664#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ RdOK s.regs.rsp.toBitVec 672 ∧ WrOK s.regs.rsp.toBitVec 672 ∧
  (hoistC hoistV).args x s ∧ (hoistC hoistV).acc x s ∧
  5 ≤ x.o.m ∧ x.o.m ≤ x.d.n ∧ x.d.n ≤ 2 ^ 28 ∧ x.d.top ≤ 2 ^ 30

theorem hx34_of (x : HArgs hoistV) : hxOf x ≤ 2 ^ 34 := (hiOf x).hx34

/-- The frame words the entry writes (offsets `8 j`: 0 M, 8 ORDER, 16 DECL, 24 BLOCK, 32 BTOP, 256 N). -/
def FixA (x : HArgs hoistV) (fw : List (BitVec 64)) : Prop :=
  fw.length = 79 ∧ fw.getD 0 0 = BitVec.ofNat 64 x.o.m ∧ fw.getD 1 0 = x.o.ob ∧ fw.getD 2 0 = x.d.db ∧
  fw.getD 3 0 = x.d.bb ∧ fw.getD 4 0 = BitVec.ofNat 64 x.d.top ∧ fw.getD 32 0 = BitVec.ofNat 64 x.d.n

def FixC (x : HArgs hoistV) (g : Geo) (fw : List (BitVec 64)) : Prop :=
  FixA x fw ∧ FixL g.lg fw ∧ fw.getD 5 0 = (hiOf x).hb ∧ fw.getD 10 0 = aV x g ∧
  fw.getD 11 0 = BitVec.ofNat 64 (2 ^ g.vlg - 1) ∧ fw.getD 12 0 = BitVec.ofNat 64 (64 - g.vlg) ∧
  fw.getD 13 0 = BitVec.ofNat 64 (2 ^ (g.vlg - 1)) ∧ fw.getD 14 0 = aT x g ∧ fw.getD 15 0 = aO x g ∧
  fw.getD 16 0 = aS x g ∧ fw.getD 78 0 = aE x g

/-- The lengths of the images after the carve. -/
def LenC (x : HArgs hoistV) (g : Geo) (im : FImg) : Prop :=
  im.ixs.length = 2 ^ g.lg ∧ im.ts.length = r8Of x.o.m / 4 ∧ im.os.length = r8Of x.o.m / 4 ∧
  im.vs.length = 2 ^ g.vlg ∧ im.sk.length = R0Of x g ∧ im.cs.length = x.o.cells.length

/-- During H1: T and VIS zero, ORDER as at the call, the H2 counters at their start (136 ROOM, 152 gen, 160 HAS,
168 DCNT, 176 WCNT). -/
def Z1 (x : HArgs hoistV) (g : Geo) (im : FImg) : Prop :=
  im.ts = List.replicate (r8Of x.o.m / 4) 0 ∧ im.vs = List.replicate (2 ^ g.vlg) 0 ∧ im.cs = x.o.cells ∧
  im.fw.getD 17 0 = BitVec.ofNat 64 (R0Of x g) ∧ im.fw.getD 19 0 = 0 ∧ im.fw.getD 20 0 = 0 ∧
  im.fw.getD 21 0 = 0 ∧ im.fw.getD 22 0 = 0

def IXAt (x : HArgs hoistV) (g : Geo) (im : FImg) (p : Nat) (nm : List Handle) : Prop :=
  ∃ cnt, im.fw.getD 8 0 = BitVec.ofNat 64 cnt ∧ cnt ≤ 2 ^ (g.lg - 1) ∧
    IXOK g.lg im.ixs (ixF (xsOf x) p nm) cnt ∧ IXNoZero (ixF (xsOf x) p nm)

def FPAt (x : HArgs hoistV) (fw : List (BitVec 64)) (p : Nat) (nm : List Handle) : Prop :=
  ∀ j < 15, fw.getD (33 + j) 0 = BitVec.ofNat 64 (enc (fpF x.st (xsOf x) p nm j))

/-- OPS (words 48 + j) and OPK (words 63 + j), their count (144), for the records `< q`. -/
def OpsAt (x : HArgs hoistV) (fw : List (BitVec 64)) (q : Nat) : Prop :=
  (opsF x.st (xsOf x) q).length ≤ 15 ∧ fw.getD 18 0 = BitVec.ofNat 64 (opsF x.st (xsOf x) q).length ∧
  ∀ j < (opsF x.st (xsOf x) q).length,
    fw.getD (48 + j) 0 = BitVec.ofNat 64 ((opsF x.st (xsOf x) q).getD j 0) ∧
    fw.getD (63 + j) 0 = BitVec.ofNat 64 (opkF x.st (xsOf x) ((opsF x.st (xsOf x) q).getD j 0))

/-- A BLOCK walk at word `q`: `rbp` = BLOCK + 8 q, `r8` = top - q, the members `ms` from `q`. -/
def MemAt (x : HArgs hoistV) (q : Nat) (ms : List CInfoH) (s : MachineData) : Prop :=
  s.regs.rbp.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * q) ∧ q ≤ x.d.top ∧
    s.regs.r8.toBitVec.toNat = x.d.top - q ∧ MembersAt x.d.bw x.d.top q ms

/-- H1 done: IX, FP, OPS of the whole order. -/
def H2T (x : HArgs hoistV) (g : Geo) (im : FImg) : Prop :=
  IXAt x g im x.o.m [] ∧ FPAt x im.fw x.o.m [] ∧ OpsAt x im.fw x.o.m

/-- The targets `tg` of the ops `< ob` (some in progress): T's cells, every target an op of `< ob` before its
position, HAS's bits (160), the generation (152) = the number of positions with a target. -/
def TgAt (x : HArgs hoistV) (im : FImg) (tg : Std.HashMap Nat Nat) (ob : Nat) : Prop :=
  (∀ q < x.o.m, im.ts.getD q 0 = BitVec.ofNat 32 (enc tg[q]?)) ∧
  (∀ q t : Nat, tg[q]? = some t → t < q ∧ q < x.o.m ∧ ∃ o', o' < ob ∧ o' < (opsL x).length ∧ opI x o' = t) ∧
  (∃ has, im.fw.getD 20 0 = BitVec.ofNat 64 has ∧
    ∀ o' : Nat, has.testBit o' = true ↔ (o' < (opsL x).length ∧ ∃ q : Nat, tg[q]? = some (opI x o'))) ∧
  im.fw.getD 19 0 = BitVec.ofNat 64 (genOf x.o.m tg)

/-- H2 between DFS runs: the stacks empty (168 DCNT, 176 WCNT), the room full (136). -/
def Idle (x : HArgs hoistV) (g : Geo) (im : FImg) : Prop :=
  im.fw.getD 17 0 = BitVec.ofNat 64 (R0Of x g) ∧ im.fw.getD 21 0 = 0 ∧ im.fw.getD 22 0 = 0

/-- The op in progress: `o` (240) below the op count, its dependency index `gi` (248). -/
def OpAt (x : HArgs hoistV) (im : FImg) (og : OpG) : Prop :=
  og.o < (opsL x).length ∧ im.fw.getD 30 0 = BitVec.ofNat 64 og.o ∧ im.fw.getD 31 0 = BitVec.ofNat 64 og.gi ∧
    og.gi ≤ (natOpDeps (opC x (opI x og.o))).length

/-- The goal of the DFS from `tg` and the stack `ds` (op `o`, the dependencies from `gi` on still to come): every
end of the model's DFS loop gives the model's targets. -/
def DfsGoal (x : HArgs hoistV) (og : OpG) (tg : Std.HashMap Nat Nat) (ds : Array Nat) : Prop :=
  ∀ r, DfsR (opI x og.o) (edgeFH x.st (xsOf x)) tg ds r →
    hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) (og.o + 1)
      (restDeps x.st (xsOf x) (opI x og.o) (opC x (opI x og.o)) og.gi r)

def dsCur (x : HArgs hoistV) (og : OpG) (w : WalkG) : List Nat :=
  (pushAll (opI x og.o) w.k w.ds0.toArray (w.acc.map ((idxH (xsOf x))[·]?))).toList

/-- The root state (words 24-29: 192 kind, 200 pointer, 208 count left, 216 rule index, 224 rule count, 232 BLOCK
words left) stands for the roots `rest` of position `k`'s record (DECL record `c` = ORDER[k]): QUOT none; AX, DEF,
THM, OPQ the u32 list at DECL word `4c + 2`; IND the members `ms` from BLOCK word `q`, the current one (a
recursor at rule index `j ≥ 1`) part done. -/
def RootSt (x : HArgs hoistV) (fw : List (BitVec 64)) (k : Nat) (rest : List Handle) : Prop :=
  (fw.getD 24 0 = 0 ∧ rest = []) ∨
  (fw.getD 24 0 = 1 ∧ (rootsH (xsOf x)[k]!).length ≤ 2 ∧ ∃ j, j ≤ (rootsH (xsOf x)[k]!).length ∧ rest = (rootsH (xsOf x)[k]!).drop j ∧
    fw.getD 25 0 = x.d.db + BitVec.ofNat 64 (8 * (4 * (x.o.cells.getD k 0).toNat + 2) + 4 * j) ∧
    fw.getD 26 0 = BitVec.ofNat 64 ((rootsH (xsOf x)[k]!).length - j) ∧
    ∀ i < (rootsH (xsOf x)[k]!).length,
      u32At x.d.dw (4 * (x.o.cells.getD k 0).toNat + 2) i = (rootsH (xsOf x)[k]!).getD i 0) ∨
  (fw.getD 24 0 = 2 ∧ ∃ q ms, q ≤ x.d.top ∧ fw.getD 25 0 = x.d.bb + BitVec.ofNat 64 (8 * q) ∧
    fw.getD 29 0 = BitVec.ofNat 64 (x.d.top - q) ∧ MembersAt x.d.bw x.d.top q ms ∧
    fw.getD 26 0 = BitVec.ofNat 64 ms.length ∧
    ((fw.getD 27 0 = 0 ∧ rest = ms.flatMap rootsCI) ∨
     (∃ j cv mj pre isK rules ms', ms = .recInfo cv mj pre isK rules :: ms' ∧ 1 ≤ j ∧ j ≤ rules.length ∧
        q + 4 + 2 * rules.length ≤ x.d.top ∧
        fw.getD 27 0 = BitVec.ofNat 64 j ∧ fw.getD 28 0 = BitVec.ofNat 64 rules.length ∧
        rest = (rules.drop (j - 1)).map (·.rhs) ++ ms'.flatMap rootsCI)))

/-- Every walk cut: op `o` at position `i`, the expansion of `k > i` (no target before; now `i`), the DFS goal
after the expansion, the two stacks in STK (`r12`, `r13`, 136 ROOM, 168 DCNT, 176 WCNT), VIS of the generation
for `seen`, the root state. -/
def WkAt (x : HArgs hoistV) (g : Geo) (im : FImg) (og : OpG) (w : WalkG) (s : MachineData) : Prop :=
  OpAt x im og ∧ 1 ≤ og.gi ∧ TgAt x im (og.tg.insert w.k (opI x og.o)) (og.o + 1) ∧
  w.k < x.o.m ∧ opI x og.o < w.k ∧ og.tg[w.k]? = none ∧ (∀ m ∈ w.ds0, opI x og.o < m ∧ m < x.o.m) ∧
  DfsGoal x og (og.tg.insert w.k (opI x og.o))
    (pushAll (opI x og.o) w.k w.ds0.toArray (edgeFH x.st (xsOf x) w.k)) ∧
  StkOK (R0Of x g) im.sk (dsCur x og w) w.ws ∧
  im.fw.getD 21 0 = BitVec.ofNat 64 (dsCur x og w).length ∧ im.fw.getD 22 0 = BitVec.ofNat 64 w.ws.length ∧
  im.fw.getD 17 0 = BitVec.ofNat 64 (R0Of x g - (dsCur x og w).length - w.ws.length) ∧
  s.regs.r12.toBitVec = aS x g + BitVec.ofNat 64 (4 * (dsCur x og w).length) ∧
  s.regs.r13.toBitVec = aS x g + BitVec.ofNat 64 (4 * (R0Of x g - w.ws.length)) ∧
  VISOK g.vlg im.vs (genOf x.o.m (og.tg.insert w.k (opI x og.o))) w.seen w.vcnt ∧
  im.fw.getD 23 0 = BitVec.ofNat 64 w.vcnt ∧ w.vcnt ≤ 2 ^ (g.vlg - 1) ∧
  RootSt x im.fw w.k w.rest ∧
  s.regs.rbx.toBitVec = BitVec.ofNat 64 (opI x og.o) ∧ s.regs.rbp.toBitVec = BitVec.ofNat 64 w.k ∧
  im.cs = x.o.cells

/-- The walk's equation: `usedH` of `k`'s record is the walk of the handles `L` from the seen set and the names
`acc`; every handle of `L` decodes. -/
def WalkEq (x : HArgs hoistV) (k : Nat) (seen : Std.HashSet Handle) (acc : Array Handle) (L : List Handle) :
    Prop :=
  usedH x.st (xsOf x)[k]! = (walkF x.st (seen, acc) L).2 ∧ ∀ h ∈ L, (x.st.decodeE h).isSome

/-- The phases after the carve share: the frame, the constants, the geometry, the lengths. -/
def Base (x : HArgs hoistV) (g : Geo) (im : FImg) (t s : MachineData) : Prop :=
  Com x t s ∧ FixC x g im.fw ∧ GeoOK x g ∧ LenC x g im

/-! ## The cut table -/

def cuts (x : HArgs hoistV) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "pr_hoist"
    | .cap _ => "pr_hoist__cap"
    | .vcap _ _ => "pr_hoist__vcap"
    | .fp0 _ _ => "pr_hoist__fp0"
    | .h1Rec _ _ => "pr_hoist__h1_rec"
    | .n1Probe _ _ _ _ => "pr_hoist__n1_probe"
    | .h1Mem _ _ _ _ => "pr_hoist__h1_mem"
    | .n2Probe _ _ _ _ _ _ => "pr_hoist__n2_probe"
    | .h2Op _ _ _ => "pr_hoist__h2_op"
    | .h2G _ _ _ => "pr_hoist__h2_g"
    | .dfs _ _ _ _ => "pr_hoist__dfs"
    | .dset _ _ _ _ _ => "pr_hoist__dfs_set"
    | .root _ _ _ _ => "pr_hoist__root"
    | .wl _ _ _ _ => "pr_hoist__wl"
    | .vprobe _ _ _ _ _ _ => "pr_hoist__vprobe"
    | .eprobe _ _ _ _ _ _ _ _ => "pr_hoist__eprobe"
    | .copy _ _ _ => "pr_hoist__copy"
    | .mP _ _ _ => "pr_hoist__m_p"
    | .mQ _ _ _ => "pr_hoist__m_q"
    | .ret _ _ _ => "pr_hoist__ret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (hoistC hoistV).args x s ∧ (hoistC hoistV).acc x s ∧
        StackAt 664 s.regs.rsp.toBitVec
    | .cap fw => fun s => Com x t s ∧ FixA x fw ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 x.o.m ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 (needOf x) ∧
        ∃ l, 10 ≤ l ∧ (l = 10 ∨ 2 ^ (l - 1) < needOf x) ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 (2 ^ l) ∧
          s.regs.rdi.toBitVec = BitVec.ofNat 64 l
    | .vcap lg fw => fun s => Com x t s ∧ FixA x fw ∧ FixL lg fw ∧ fw.getD 8 0 = 0 ∧ GeoL x lg ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 x.o.m ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 (8 * 2 ^ lg) ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 (r8Of x.o.m) ∧ 8 * 2 ^ lg + 2 * r8Of x.o.m ≤ hxOf x ∧
        16384 ≤ r10Of x lg ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (r10Of x lg) ∧
        ∃ v, 10 ≤ v ∧ v ≤ 26 ∧ (v = 10 ∨ 32 * 2 ^ (v - 1) ≤ r10Of x lg) ∧
          s.regs.rcx.toBitVec = BitVec.ofNat 64 (2 ^ v) ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 v
    | .fp0 g fw => fun s => Base x g (im0 x g fw) t s ∧ fw.getD 8 0 = 0 ∧ Z1 x g (im0 x g fw) ∧
        fw.getD 18 0 = 0 ∧ s.regs.rcx.toBitVec.toNat ≤ 15 ∧
        ∀ j < s.regs.rcx.toBitVec.toNat, fw.getD (33 + j) 0 = 0
    | .h1Rec g im => fun s => Base x g im t s ∧ Z1 x g im ∧ s.regs.rbx.toBitVec.toNat ≤ x.o.m ∧
        s.regs.r12.toBitVec = (hiOf x).hb ∧ IXAt x g im s.regs.rbx.toBitVec.toNat [] ∧
        FPAt x im.fw s.regs.rbx.toBitVec.toNat [] ∧ OpsAt x im.fw s.regs.rbx.toBitVec.toNat
    | .n1Probe g im n d => fun s => Base x g im t s ∧ Z1 x g im ∧ s.regs.rbx.toBitVec.toNat < x.o.m ∧
        s.regs.r12.toBitVec = (hiOf x).hb ∧ namesH (xsOf x)[s.regs.rbx.toBitVec.toNat]! = [n] ∧ n < 2 ^ 32 ∧
        IXAt x g im s.regs.rbx.toBitVec.toNat [] ∧ FPAt x im.fw s.regs.rbx.toBitVec.toNat [n] ∧
        OpsAt x im.fw (s.regs.rbx.toBitVec.toNat + 1) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 n ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (probeAt g.lg n d) ∧
        s.regs.r10.toBitVec = stepW n ∧ d < 2 ^ g.lg ∧ ∀ e < d, im.ixs.getD (probeAt g.lg n e) 0 ≠ 0 ∧ lo32 (im.ixs.getD (probeAt g.lg n e) 0) ≠ n
    | .h1Mem g im blk nm => fun s => Base x g im t s ∧ Z1 x g im ∧ s.regs.rbx.toBitVec.toNat < x.o.m ∧
        s.regs.r12.toBitVec = (hiOf x).hb ∧
        (∃ nP, (xsOf x)[s.regs.rbx.toBitVec.toNat]! = .indDecl blk nP) ∧
        nm = (blk.take nm.length).map (·.cv.name) ∧ nm.length ≤ blk.length ∧ blk.length < 2 ^ 18 ∧
        s.regs.r13.toBitVec.toNat = blk.length - nm.length ∧ (∃ q, MemAt x q (blk.drop nm.length) s) ∧
        IXAt x g im s.regs.rbx.toBitVec.toNat nm ∧ FPAt x im.fw s.regs.rbx.toBitVec.toNat nm ∧
        OpsAt x im.fw (s.regs.rbx.toBitVec.toNat + 1)
    | .n2Probe g im blk nm n d => fun s => Base x g im t s ∧ Z1 x g im ∧ s.regs.rbx.toBitVec.toNat < x.o.m ∧
        s.regs.r12.toBitVec = (hiOf x).hb ∧
        (∃ nP, (xsOf x)[s.regs.rbx.toBitVec.toNat]! = .indDecl blk nP) ∧
        nm = (blk.take nm.length).map (·.cv.name) ∧ nm.length < blk.length ∧ blk.length < 2 ^ 18 ∧
        n = (blk.getD nm.length default).cv.name ∧ n < 2 ^ 32 ∧
        s.regs.r13.toBitVec.toNat = blk.length - nm.length ∧ 4 ≤ s.regs.r8.toBitVec.toNat ∧
        (∃ q, MemAt x q (blk.drop nm.length) s) ∧
        IXAt x g im s.regs.rbx.toBitVec.toNat nm ∧ FPAt x im.fw s.regs.rbx.toBitVec.toNat (nm ++ [n]) ∧
        OpsAt x im.fw (s.regs.rbx.toBitVec.toNat + 1) ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 n ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (probeAt g.lg n d) ∧
        s.regs.r10.toBitVec = stepW n ∧ d < 2 ^ g.lg ∧ ∀ e < d, im.ixs.getD (probeAt g.lg n e) 0 ≠ 0 ∧ lo32 (im.ixs.getD (probeAt g.lg n e) 0) ≠ n
    | .h2Op g im og => fun s => Base x g im t s ∧ H2T x g im ∧ og.o ≤ (opsL x).length ∧
        im.fw.getD 30 0 = BitVec.ofNat 64 og.o ∧ TgAt x im og.tg og.o ∧
        VISPre g.vlg im.vs (genOf x.o.m og.tg) ∧ Idle x g im ∧ im.cs = x.o.cells ∧
        s.regs.r12.toBitVec = aS x g ∧
        hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) og.o og.tg
    | .h2G g im og => fun s => Base x g im t s ∧ H2T x g im ∧ OpAt x im og ∧ TgAt x im og.tg (og.o + 1) ∧
        VISPre g.vlg im.vs (genOf x.o.m og.tg) ∧ Idle x g im ∧ im.cs = x.o.cells ∧
        s.regs.r12.toBitVec = aS x g ∧ s.regs.rbx.toBitVec = BitVec.ofNat 64 (opI x og.o) ∧
        hoistTargetsH x.st (xsOf x) = restOps x.st (xsOf x) (og.o + 1)
          (restDeps x.st (xsOf x) (opI x og.o) (opC x (opI x og.o)) og.gi og.tg)
    | .dfs g im og ds => fun s => Base x g im t s ∧ H2T x g im ∧ OpAt x im og ∧ 1 ≤ og.gi ∧
        TgAt x im og.tg (og.o + 1) ∧ VISPre g.vlg im.vs (genOf x.o.m og.tg) ∧ im.cs = x.o.cells ∧
        s.regs.rbx.toBitVec = BitVec.ofNat 64 (opI x og.o) ∧ StkOK (R0Of x g) im.sk ds [] ∧
        im.fw.getD 21 0 = BitVec.ofNat 64 ds.length ∧ im.fw.getD 22 0 = 0 ∧
        im.fw.getD 17 0 = BitVec.ofNat 64 (R0Of x g - ds.length) ∧
        s.regs.r12.toBitVec = aS x g + BitVec.ofNat 64 (4 * ds.length) ∧
        (∀ m ∈ ds, opI x og.o < m ∧ m < x.o.m) ∧ DfsGoal x og og.tg ds.toArray
    | .dset g im og ds0 k => fun s => Base x g im t s ∧ H2T x g im ∧ OpAt x im og ∧ 1 ≤ og.gi ∧
        TgAt x im og.tg (og.o + 1) ∧ VISPre g.vlg im.vs (genOf x.o.m og.tg) ∧ im.cs = x.o.cells ∧
        s.regs.rbx.toBitVec = BitVec.ofNat 64 (opI x og.o) ∧ StkOK (R0Of x g) im.sk ds0 [] ∧
        im.fw.getD 21 0 = BitVec.ofNat 64 ds0.length ∧ im.fw.getD 22 0 = 0 ∧
        im.fw.getD 17 0 = BitVec.ofNat 64 (R0Of x g - ds0.length) ∧
        s.regs.r12.toBitVec = aS x g + BitVec.ofNat 64 (4 * ds0.length) ∧
        (∀ m ∈ ds0, opI x og.o < m ∧ m < x.o.m) ∧ DfsGoal x og og.tg (ds0 ++ [k]).toArray ∧
        opI x og.o < k ∧ k < x.o.m ∧ og.tg[k]? = none ∧
        s.regs.rbp.toBitVec = BitVec.ofNat 64 k ∧ s.regs.rcx.toBitVec = aT x g
    | .root g im og w => fun s => Base x g im t s ∧ H2T x g im ∧ WkAt x g im og w s ∧ w.ws = [] ∧
        WalkEq x w.k w.seen w.acc w.rest
    | .wl g im og w => fun s => Base x g im t s ∧ H2T x g im ∧ WkAt x g im og w s ∧
        WalkEq x w.k w.seen w.acc (w.ws ++ w.rest)
    | .vprobe g im og w e d => fun s => Base x g im t s ∧ H2T x g im ∧ WkAt x g im og w s ∧
        WalkEq x w.k w.seen w.acc (e :: (w.ws ++ w.rest)) ∧ e < 2 ^ 32 ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 e ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 (probeAt g.vlg e d) ∧
        s.regs.r10.toBitVec = stepW e ∧ s.regs.r8.toBitVec = aV x g ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 (genOf x.o.m (og.tg.insert w.k (opI x og.o))) ∧
        d < 2 ^ g.vlg ∧ ∀ d' < d, hi32 (im.vs.getD (probeAt g.vlg e d') 0) = genOf x.o.m (og.tg.insert w.k (opI x og.o)) ∧
          lo32 (im.vs.getD (probeAt g.vlg e d') 0) ≠ e
    | .eprobe g im og w e n pend d => fun s => Base x g im t s ∧ H2T x g im ∧ WkAt x g im og w s ∧
        w.seen.contains e = true ∧ WalkEq x w.k w.seen (w.acc.push n) (pend.toList ++ (w.ws ++ w.rest)) ∧
        n < 2 ^ 32 ∧ s.regs.rdx.toBitVec = BitVec.ofNat 64 n ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 (probeAt g.lg n d) ∧ s.regs.r10.toBitVec = stepW n ∧
        s.regs.r8.toBitVec = (hiOf x).hb ∧
        (match pend with
          | none => s.regs.r11.toBitVec.toNat % 2 ^ 32 = 0
          | some h => s.regs.r11.toBitVec.toNat % 2 ^ 32 = 1 ∧ s.regs.rdi.toBitVec = BitVec.ofNat 64 h ∧
              h < 2 ^ 32) ∧
        d < 2 ^ g.lg ∧ ∀ e' < d, im.ixs.getD (probeAt g.lg n e') 0 ≠ 0 ∧ lo32 (im.ixs.getD (probeAt g.lg n e') 0) ≠ n
    | .copy g im tg => fun s => Base x g im t s ∧ H2T x g im ∧ TgAt x im tg (opsL x).length ∧
        tg = hoistTargetsH x.st (xsOf x) ∧ im.cs = x.o.cells ∧
        s.regs.rcx.toBitVec.toNat ≤ x.o.m ∧ s.regs.rsi.toBitVec = x.o.ob ∧ s.regs.rdi.toBitVec = aO x g ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.o.m ∧
        im.os.take s.regs.rcx.toBitVec.toNat = x.o.cells.take s.regs.rcx.toBitVec.toNat
    | .mP g im tg => fun s => Base x g im t s ∧ H2T x g im ∧ TgAt x im tg (opsL x).length ∧
        tg = hoistTargetsH x.st (xsOf x) ∧ im.os.take x.o.m = x.o.cells.take x.o.m ∧
        s.regs.rbx.toBitVec.toNat ≤ x.o.m ∧
        s.regs.rbp.toBitVec.toNat = (preL x.o.m tg s.regs.rbx.toBitVec.toNat).length ∧
        s.regs.r12.toBitVec.toNat = (opsL x).countP (· < s.regs.rbx.toBitVec.toNat) ∧
        s.regs.r8.toBitVec = aT x g ∧ s.regs.rdi.toBitVec = aO x g ∧ s.regs.rsi.toBitVec = x.o.ob ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.o.m ∧
        im.cs = (preL x.o.m tg s.regs.rbx.toBitVec.toNat).map (x.o.cells.getD · 0) ++
          x.o.cells.drop (preL x.o.m tg s.regs.rbx.toBitVec.toNat).length
    | .mQ g im tg => fun s => Base x g im t s ∧ H2T x g im ∧ TgAt x im tg (opsL x).length ∧
        tg = hoistTargetsH x.st (xsOf x) ∧ im.os.take x.o.m = x.o.cells.take x.o.m ∧
        s.regs.rbx.toBitVec.toNat < x.o.m ∧ s.regs.rbx.toBitVec.toNat < s.regs.r9.toBitVec.toNat ∧
        s.regs.r9.toBitVec.toNat ≤ x.o.m ∧
        s.regs.r10.toBitVec = BitVec.ofNat 64 (s.regs.rbx.toBitVec.toNat + 1) ∧
        s.regs.rbp.toBitVec.toNat = (preL x.o.m tg s.regs.rbx.toBitVec.toNat ++
          filtL tg s.regs.rbx.toBitVec.toNat s.regs.r9.toBitVec.toNat).length ∧
        s.regs.r12.toBitVec.toNat = (opsL x).countP (· < s.regs.rbx.toBitVec.toNat + 1) ∧
        s.regs.r8.toBitVec = aT x g ∧ s.regs.rdi.toBitVec = aO x g ∧ s.regs.rsi.toBitVec = x.o.ob ∧
        s.regs.rdx.toBitVec = BitVec.ofNat 64 x.o.m ∧
        im.cs = (preL x.o.m tg s.regs.rbx.toBitVec.toNat ++
            filtL tg s.regs.rbx.toBitVec.toNat s.regs.r9.toBitVec.toNat).map (x.o.cells.getD · 0) ++
          x.o.cells.drop (preL x.o.m tg s.regs.rbx.toBitVec.toNat ++
            filtL tg s.regs.rbx.toBitVec.toNat s.regs.r9.toBitVec.toNat).length
    | .ret g im ord => fun s => Base x g im t s ∧ ord.length = x.o.m ∧ (∀ c ∈ ord, c < x.all.size) ∧
        ofOrder x.all ord = hoistH x.st (xsOf x) ∧
        im.cs = ord.map (BitVec.ofNat 32) ++ x.o.cells.drop x.o.m
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 664) 664 ∗ ((hoistC hoistV).pre x t.noMem ∗ R))
    | .cap fw => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec fw
        (bodyU x s.regs.r14.toBitVec s.regs.r15.toBitVec ∗ R))
    | .vcap _ fw => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec fw
        (bodyU x s.regs.r14.toBitVec s.regs.r15.toBitVec ∗ R))
    | .fp0 g fw => fun s => SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec fw
        (bodyC x g s.regs.r14.toBitVec s.regs.r15.toBitVec (im0 x g fw) ∗ R))
    | .h1Rec g im | .n1Probe g im _ _ | .h1Mem g im _ _ | .n2Probe g im _ _ _ _ | .h2Op g im _ | .h2G g im _
    | .dfs g im _ _ | .dset g im _ _ _ | .root g im _ _ | .wl g im _ _ | .vprobe g im _ _ _ _ | .eprobe g im _ _ _ _ _ _
    | .copy g im _ | .mP g im _ | .mQ g im _ | .ret g im _ => fun s =>
        SepProp.Satisfies (fr t ra s.regs.rsp.toBitVec im.fw
          (bodyC x g s.regs.r14.toBitVec s.regs.r15.toBitVec im ∗ R))
  meas
    | .entry => fun _ => 2 ^ 800
    | .cap _ => fun s => 2 ^ 720 + (100 - s.regs.rdi.toBitVec.toNat)
    | .vcap _ _ => fun s => 2 ^ 710 + (100 - s.regs.rdi.toBitVec.toNat)
    | .fp0 _ _ => fun s => 2 ^ 700 + (16 - s.regs.rcx.toBitVec.toNat)
    | .h1Rec _ _ => fun s => 2 ^ 600 + (x.o.m + 1 - s.regs.rbx.toBitVec.toNat) * 2 ^ 100
    | .n1Probe g _ _ d => fun s => 2 ^ 600 + (x.o.m - s.regs.rbx.toBitVec.toNat) * 2 ^ 100 + 2 ^ 90 + (2 ^ g.lg - d)
    | .h1Mem _ _ blk nm => fun s => 2 ^ 600 + (x.o.m - s.regs.rbx.toBitVec.toNat) * 2 ^ 100 +
        (blk.length - nm.length) * 2 ^ 40 + 2 ^ 39
    | .n2Probe g _ blk nm _ d => fun s => 2 ^ 600 + (x.o.m - s.regs.rbx.toBitVec.toNat) * 2 ^ 100 +
        (blk.length - nm.length) * 2 ^ 40 + (2 ^ g.lg - d)
    | .h2Op _ _ og => fun _ => 2 ^ 500 + (16 - og.o) * 2 ^ 400
    | .h2G _ _ og => fun _ => 2 ^ 500 + (15 - og.o) * 2 ^ 400 + (8 - og.gi) * 2 ^ 380 + 2 ^ 370
    | .dfs _ _ og ds => fun _ => dfsB og + (x.o.m - genOf x.o.m og.tg) * 2 ^ 300 + ds.length
    | .dset _ _ og ds0 _ => fun _ => dfsB og + (x.o.m - genOf x.o.m og.tg) * 2 ^ 300 + ds0.length
    | .root g _ og w => fun _ => dfsB og + (x.o.m - (genOf x.o.m og.tg + 1)) * 2 ^ 300 + (dsCur x og w).length +
        walkM g w 0 + 1
    | .wl g _ og w => fun _ => dfsB og + (x.o.m - (genOf x.o.m og.tg + 1)) * 2 ^ 300 + (dsCur x og w).length +
        walkM g w 0 + 2 ^ 98
    | .vprobe g _ og w _ d => fun _ => dfsB og + (x.o.m - (genOf x.o.m og.tg + 1)) * 2 ^ 300 +
        (dsCur x og w).length + walkM g w 0 + 2 ^ 99 + (2 ^ 40 - d)
    | .eprobe g _ og w _ _ pend d => fun _ => dfsB og + (x.o.m - (genOf x.o.m og.tg + 1)) * 2 ^ 300 +
        (dsCur x og w).length + walkM g w pend.toList.length + 2 ^ 99 + (2 ^ 40 - d)
    | .copy _ _ _ => fun s => 2 ^ 450 + (x.o.m + 1 - s.regs.rcx.toBitVec.toNat)
    | .mP _ _ _ => fun s => 2 ^ 440 + (x.o.m + 1 - s.regs.rbx.toBitVec.toNat) * 2 ^ 40
    | .mQ _ _ _ => fun s => 2 ^ 440 + (x.o.m - s.regs.rbx.toBitVec.toNat) * 2 ^ 40 +
        (x.o.m + 1 - s.regs.r9.toBitVec.toNat)
    | .ret _ _ _ => fun _ => 0

/-! ## Helpers of every region -/

end ConLecheX86.F2.Prove.F10.HoistC16

import ConLecheX86.Prove.F11.DgenSpec
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.G4.P1Spec
import ConLecheX86.Prove.F11.G4.P0bSpec
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.M4b.GenRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P7

open ConLecheX86.Prove.F11

/-! ## `ib_class_rule_check` -/

/-- The ghost of `ib_class_rule_check`: the CVG entry's address and its two words (`CVG_NAME | CVG_TYPE`,
`CVG_LPS`), the recursor constant `cvR` it stands for, the read-only chunks `R` that hold `cvR`'s counted
level-parameter list (at `CVG_LPS`), the telescope length `n`, the generated rule `gen`, the pushed recursors'
names `pushed` at `pL`. -/
structure RcA where
  cvA : BitVec 64
  cvw : List (BitVec 64)
  cvR : CValH
  R : RO
  n : Nat
  gen : Handle
  pL : BitVec 64
  pushed : List Handle

/-- `CVG_LPS` (word 1 of a CVG entry). -/
abbrev cvgLps (cvw : List (BitVec 64)) : BitVec 64 := cvw.getD 1 0#64

variable [XHost]

/-- `ib_class_rule_check(rdi cvG, rsi n, rdx gen, rcx pushed, r8 nR)`: nothing returned; the CVG entry (2 words),
the chunks with `cvR`'s level parameters at `CVG_LPS` and the pushed names (`HsRO`) handed over and back; `gen` a
live expression; fewer than `2^32` pushed names; `cvR`'s level
parameters decode as names; `need` = the frame
(56), a return slot (8) and the callees' `nd`. -/
def rcSig (nd : Nat) : ISig RcA Unit where
  regs σ x t := t.regs.rdi.toBitVec = x.cvA ∧ t.regs.rsi.toBitVec.toNat = x.n ∧
    t.regs.rdx.toBitVec.toNat = x.gen ∧ t.regs.rcx.toBitVec = x.pL ∧
    t.regs.r8.toBitVec.toNat = x.pushed.length ∧ x.cvw.length = 2 ∧ LpsIn x.R (cvgLps x.cvw) x.cvR.lps ∧
    LiveE σ.store x.gen ∧ x.pushed.length < 2 ^ 32 ∧ (σ.store.decNs x.cvR.lps).isSome
  res _ _ _ := True
  xcells x := (x.cvA ↦₆₄ᵣ* x.cvw) ∗ ROCells x.R ∗ HsRO x.pL x.pushed
  xacc x := RdOK x.cvA (8 * x.cvw.length) ∧ ROAcc x.R
  need := nd + 64

variable (T : TierI)

/-! ## `ib_class_rules_of` -/

/-- **The CVG array** (2 words per recursor: `name | type`, the LPS address) stands for `cvGs`, the level lists in the
chunks `R`. -/
def CvgOK (cvw : List (BitVec 64)) (cvGs : List CValH) (R : RO) : Prop :=
  cvw.length = 2 * cvGs.length ∧ ∀ j (hj : j < cvGs.length),
    (lo32 cvw (2 * j)).toNat = cvGs[j].name ∧ (hi32 cvw (2 * j)).toNat = cvGs[j].type ∧
      LpsIn R (cvw.getD (2 * j + 1) 0#64) cvGs[j].lps

/-- The ghost of `ib_class_rules_of(rdi G, rsi cA, rdx j, rcx c, r8 nA, r9 nR)`: the G, the CVG array, the
recursors `cvGs` (their names the u32 list at `nA`, which is also the pushed list), the chunks `R` of their level
lists, the recursor `j` (`cvR`), its class `c`. -/
structure RoA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  cA : BitVec 64
  cvw : List (BitVec 64)
  cvGs : List CValH
  R : RO
  nA : BitVec 64
  j : Nat
  cvR : CValH
  c : Nat

/-- Registers and store facts: the arguments; `cvR = cvGs[j]`; C1 for `c`; the counts `|cvGs|` (gen_rule's `rdx`)
and `|xs|` (the `4 |xs|` bytes of the answer) below `2^32`; gen_rule's store facts. -/
def RoA.regs (σ : RState) (x : RoA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec = x.cA ∧ t.regs.rdx.toBitVec.toNat = x.j ∧
    t.regs.rcx.toBitVec.toNat = x.c ∧ t.regs.r8.toBitVec = x.nA ∧ t.regs.r9.toBitVec.toNat = x.cvGs.length ∧
    x.cvGs[x.j]? = some x.cvR ∧ CvgOK x.cvw x.cvGs x.R ∧ x.c < x.g.cls.length ∧
    x.cvGs.length ≤ x.q.rd.recCls.length ∧ x.cvGs.length < 2 ^ 32 ∧ (x.g.ctors.getD x.c []).length < 2 ^ 32 ∧
    P2.GLive σ.store x.g ∧
    (∀ y ∈ x.g.ctors.getD x.c [], P2.CctLive σ.store y) ∧ (∀ cv ∈ x.cvGs, (σ.store.decodeN cv.name).isSome) ∧
    ∀ n ∈ x.cvR.lps, (σ.store.decodeN n).isSome

/-- **A u32 list made in the room by `ib_alloc`**: the list owned at `A` (`P1.HsOut`), the bytes from its end to its
8-byte rounding a region, the rounded bytes readable. `ib_alloc` hands out `round8 n` bytes (`ibAllocC`); a reader
of the list as 64-bit words reads the padding too. -/
def HsSeg (A : BitVec 64) (hs : List Handle) : SepProp :=
  ⌜RdOK A (round8 (4 * hs.length))⌝ ∗
    (P1.HsOut A hs ∗ memRegion (A + BitVec.ofNat 64 (4 * hs.length)) (round8 (4 * hs.length) - 4 * hs.length))

/-- `ib_class_rules_of`: `rax` = the u32 list of the class's generated rules (live expressions of the end store),
made first in the room; the G, the
CVG array, the level lists, the names and `recCls` read-only; `need`: frame 88, return slot 8, gen_rule's `nd + 224`. -/
def rulesOfSig (nd : Nat) : ISig RoA (List Handle) where
  regs := RoA.regs
  res v σ' _ := ∀ h ∈ v, LiveE σ'.store h
  xcells x := GRO x.G x.g x.q ∗ (x.cA ↦₆₄ᵣ* x.cvw) ∗ ROCells x.R ∗ HsRO x.nA (x.cvGs.map (·.name)) ∗
    HsRO x.q.RC x.q.rd.recCls
  xacc x := RdOK x.cA (8 * x.cvw.length) ∧ ROAcc x.R
  out _ v s rt rt' := ⌜s.regs.rax.toBitVec = rt⌝ ∗ RoomWith rt rt' rt (round8 (4 * v.length)) (HsSeg rt v)
  need := nd + 320

/-! ## `ib_class_rules_ok` -/

/-- The ghost of `ib_class_rules_ok(rdi G, rsi SHAPE, rdx cA, rcx nA)`: the G, the SHAPE's words (`OUT_N`-like count
`nR` at the low half of word 1), the CVG array, the recursors, their level lists' chunks, the names. -/
structure RkA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  pa : BitVec 64
  hdr : List (BitVec 64)
  cA : BitVec 64
  cvw : List (BitVec 64)
  cvGs : List CValH
  R : RO
  nA : BitVec 64

/-- An OUT record for `v` (`OUT_N`, then per recursor `name | type`, the LPS address, the TMAJ entry's address, the
rules' list address); the rules' lists are in the room behind it (not described here). -/
def OutOK (gw cvw : List (BitVec 64)) (rc : List Nat) (v : List (CValH × TargetMajor × List Handle))
    (ws : List (BitVec 64)) : Prop :=
  ws.length = 1 + 4 * v.length ∧ OutN v ws ∧ ∀ j, j < v.length →
    ws.getD (1 + 4 * j) 0#64 = cvw.getD (2 * j) 0#64 ∧ ws.getD (2 + 4 * j) 0#64 = cvw.getD (2 * j + 1) 0#64 ∧
      ws.getD (3 + 4 * j) 0#64 = gMS gw + BitVec.ofNat 64 (64 * rc.getD j 0)

def RkA.regs (σ : RState) (x : RkA) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec = x.pa ∧ t.regs.rdx.toBitVec = x.cA ∧ t.regs.rcx.toBitVec = x.nA ∧
    2 ≤ x.hdr.length ∧ (lo32 x.hdr 1).toNat = x.cvGs.length ∧ x.cvGs.length = x.q.rd.recCls.length ∧
    (∀ c ∈ x.q.rd.recCls, c < x.g.cls.length) ∧
    (∀ c ∈ x.q.rd.recCls, (x.g.ctors.getD c []).length < 2 ^ 32 ∧
      ∀ m ∈ x.g.cls[c]?, (x.g.ctors.getD c []).length = m.ctors.length) ∧
    CvgOK x.cvw x.cvGs x.R ∧ P2.GLive σ.store x.g ∧
    (∀ xs ∈ x.g.ctors, ∀ y ∈ xs, P2.CctLive σ.store y) ∧ (∀ cv ∈ x.cvGs, (σ.store.decodeN cv.name).isSome) ∧
    (∀ cv ∈ x.cvGs, ∀ n ∈ cv.lps, (σ.store.decodeN n).isSome) ∧ (∀ cv ∈ x.cvGs, G2.CVLiveN σ.store cv) ∧
    (∀ c ∈ x.q.rd.recCls, ∀ m ∈ x.g.cls[c]?, ConLecheX86.Prove.F11.Dgen.TmLiveG σ.store m)

/-- **The rules_of segments after the OUT record**, in call order: recursor `j`'s right-hand sides (u32, what its
`ib_class_rules_of` call handed out, `rulesOfSig.out`) at the address in OUT word `4 + 4j`, inside its own room
segment `[r, q)`; after the last one any bytes up to the room's top. -/
def rhsSegs (ws : List (BitVec 64)) : List (CValH × TargetMajor × List Handle) → Nat → BitVec 64 → BitVec 64 → SepProp
  | [], _, r, r' => ⌜r.toNat ≤ r'.toNat⌝ ∗ memRegion r (r'.toNat - r.toNat)
  | g :: gs, j, r, r' => ∃∗ q : BitVec 64, ⌜r.toNat ≤ q.toNat⌝ ∗
      RoomWith r q (ws.getD (4 + 4 * j) 0#64) (round8 (4 * g.2.2.length)) (HsSeg (ws.getD (4 + 4 * j) 0#64) g.2.2) ∗
      rhsSegs ws gs (j + 1) q r'

def rulesOkSig (nd : Nat) : ISig RkA (List (CValH × TargetMajor × List Handle)) where
  regs := RkA.regs
  res v σ' _ := ConLecheX86.Prove.F11.Dgen.GenRes σ'.store v
  xcells x := GRO x.G x.g x.q ∗ (x.pa ↦₆₄ᵣ* x.hdr) ∗ (x.cA ↦₆₄ᵣ* x.cvw) ∗ ROCells x.R ∗
    HsRO x.nA (x.cvGs.map (·.name)) ∗ HsRO x.q.RC x.q.rd.recCls
  xacc x := RdOK x.pa (8 * x.hdr.length) ∧ RdOK x.cA (8 * x.cvw.length) ∧ ROAcc x.R
  out x v s rt rt' := ⌜s.regs.rax.toBitVec = rt⌝ ∗ ∃∗ ws : List (BitVec 64),
    ⌜OutOK x.q.gw x.cvw x.q.rd.recCls v ws ∧
      (∀ j (hj : j < v.length), (v[j]).2.2.length = (v[j]).2.1.ctors.length) ∧
      rt.toNat + (8 + 32 * v.length) ≤ rt'.toNat ∧ RdOK rt (8 + 32 * v.length)⌝ ∗
      (rt ↦₆₄* ws) ∗ rhsSegs ws v 0 (rt + BitVec.ofNat 64 (8 + 32 * v.length)) rt'
  need := nd + 400

end ConLecheX86.Prove.F11.G4.P7

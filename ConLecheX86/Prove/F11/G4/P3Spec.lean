import ConLecheX86.Prove.F11.G4T.NSpec
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.TierCall
import ConLecheX86.M4b.GenRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T

/-! ## Records made by `ib_classes_nfs` -/

def NfsMade [XHost] (q : BitVec 64) (n : Nat) (T : BitVec 64) (es : List NestCtorNf) (tas : List (BitVec 64))
    (tbl : List NestCtorNf) : SepProp :=
  ∃∗ as' : List (BitVec 64), ⌜T.toNat = q.toNat + 8 * (n - es.length) ∧ as'.length = es.length ∧
    List.Sublist (as'.zip es) (tas.zip tbl)⌝ ∗
    memRegion q (8 * (n - es.length)) ∗ (T ↦₆₄* as')

/-- **The words of a TMAJ copy kept from the input's words `tm0`**: every word but
`TMAJ_NFS` (word 5) and word 7, and word 7's low half `TMAJ_NCTORS`; only `TMAJ_NFS` and `TMAJ_NNFS` (word 7's high
half) are the callee's. -/
def TmKept (tm0 tm : List (BitVec 64)) : Prop :=
  (∀ k, k ≠ 5 → k ≠ 7 → tm.getD k 0#64 = tm0.getD k 0#64) ∧ lo32 tm 7 = lo32 tm0 7

def TmajMade [XHost] (A : BitVec 64) (M : TargetMajor) (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat)
    (tas : List (BitVec 64)) (tbl : List NestCtorNf) : SepProp :=
  ∃∗ tm : List (BitVec 64), ⌜TmOK M tm ∧ TmKept tm0 tm⌝ ∗ (A ↦₆₄* tm) ∗ NfsMade q n (tmNfs tm) M.nfs tas tbl

def msMade [XHost] (tas : List (BitVec 64)) (tbl : List NestCtorNf) :
    BitVec 64 → BitVec 64 → Nat → List TargetMajor → List (List (BitVec 64)) → SepProp
  | _, _, _, [], _ => emp
  | A, q, n, M :: ms, tm0 :: msw =>
    TmajMade A M tm0 q n tas tbl ∗ msMade tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw
  | _, _, _, _ :: _, [] => ⌜False⌝

/-- **An MS read-only with its words**: TMAJ `i` at `a + 64 i` for `ms[i]`, its words `msw[i]`. -/
def msROw [XHost] : BitVec 64 → List TargetMajor → List (List (BitVec 64)) → SepProp
  | _, [], _ => emp
  | a, M :: ms, tm :: msw => TmajROw a M tm ∗ msROw (a + 64#64) ms msw
  | _, _ :: _, [] => ⌜False⌝

/-! ## `ib_classes_nfs` -/

namespace ClassesNfs

/-- The ghost of a call: the check mode, the block `p` and its SHAPE record (`SH_LVLS` = `lv`), the formers' types
(`SH_K` handles at `ftA`), the RD at `rdA` with its classes `ms` at `msA` (`RD_MS`), the table of NFS cells at `tA`
for the entries `es`; the classes' TMAJ words `msw`; the table's words `tas`. -/
structure Args where
  mode : ConLeche.CheckMode
  p : BlockShape
  lv : Handle
  pA : BitVec 64
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  ftA : BitVec 64
  fts : List Handle
  rdA : BitVec 64
  msA : BitVec 64
  ms : List TargetMajor
  tA : BitVec 64
  es : List NestCtorNf
  msw : List (List (BitVec 64))
  tas : List (BitVec 64)

variable [XHost]

/-- The argument records, read-only: SHAPE, the formers' types, the two RD fields read (`RD_NCLS`, `RD_MS`), the
classes, the table at its words `tas` with its cells (`NfsTblRO` with its words fixed, as `MajorNfs.cells`). -/
def cells (a : Args) : SepProp :=
  ShapeRO a.pA a.hdr a.mw ∗ HsRO a.ftA a.fts ∗ ((a.rdA + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 a.ms.length) ∗
    ((a.rdA + 24#64) ↦₆₄ᵣ a.msA) ∗ msROw a.msA a.ms a.msw ∗
    ⌜a.tas.length = a.es.length ∧ RdOK a.tA (8 * a.tas.length)⌝ ∗ (a.tA ↦₆₄ᵣ* a.tas) ∗ nfsCellsRO a.tas a.es

/-- The access facts of the two RD fields (the other views carry theirs). -/
def acc (a : Args) : Prop := RdOK (a.rdA + 4#64) 4 ∧ RdOK (a.rdA + 24#64) 8

/-- The registers (System V: `rdi` p, `rsi` formerTys, `rdx` tbl, `rcx` ntbl as a 64-bit count, `r8` RD), the
counts fit their u32 fields, and what `ib_target_major_nfs` asks for every class (`MajorNfs.regs`; each fact
survives the store's growth). -/
def regs (σ : RState) (a : Args) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec = a.pA ∧ t.regs.rsi.toBitVec = a.ftA ∧ t.regs.rdx.toBitVec = a.tA ∧
    t.regs.rcx.toBitVec.toNat = a.es.length ∧ t.regs.r8.toBitVec = a.rdA ∧
    a.ms.length < 2 ^ 32 ∧ a.es.length < 2 ^ 32 ∧ a.msw.length = a.ms.length ∧
    a.hdr.length = shWords ∧ ShK a.p a.hdr ∧ ShLvls a.lv a.hdr ∧ MsNames a.p a.mw ∧ a.fts.length = a.p.k ∧
    ParamLvlsAt σ.store a.p.lps a.lv ∧ AllLiveH σ.store a.fts ∧
    (∀ M ∈ a.ms, (σ.store.decodeLs M.lvls).isSome ∧ AllLiveH σ.store M.pfvs ∧ AllLiveH σ.store M.ds) ∧
    ∀ e ∈ a.es, (σ.store.decodeLs e.lvls).isSome ∧ AllLiveH σ.store e.ds

def out (a : Args) (v : List TargetMajor) (s : MachineData) (rt rt' : BitVec 64) : SepProp :=
  ⌜s.regs.rax.toBitVec = rt ∧ rt'.toNat = rt.toNat + 64 * a.ms.length + 8 * a.es.length * a.ms.length⌝ ∗
    msMade a.tas a.es rt (rt + BitVec.ofNat 64 (64 * a.ms.length)) a.es.length v a.msw

/-- The model: M4b's `classesNfs` at `T.I`. -/
def model (T : TierI) (a : Args) (fe : EnvV) : RM (List TargetMajor) :=
  @classesNfs RState T.I a.mode fe a.p a.fts a.es a.ms

/-- The signature: `need` = the frame (72 bytes below the return address), the callee's return slot and
`ib_target_major_nfs`'s `nd` (`ib_alloc` uses no stack). -/
def sig (nd : Nat) : ISig Args (List TargetMajor) where
  regs := regs
  res _ _ _ := True
  xcells := cells
  xacc := acc
  out := out
  need := nd + 80

def nfsC (T : TierI) (nd : Nat) : Contract (IArgs T Args) := ibC T (sig nd) (model T)

end ClassesNfs

end ConLecheX86.Prove.F11.G4.P3

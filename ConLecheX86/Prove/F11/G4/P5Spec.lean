import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.GenView
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.G4.P2Spec
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.M4b.GenRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G4.P5

/-! ## `ib_class_gen_rec_ty` -/

/-- The ghost arguments of `ib_class_gen_rec_ty`: G's address, the generator, G's ghost, the class. -/
structure GrtA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  c : Nat

variable [XHost]

def grtSig (nd : Nat) : ISig GrtA (Option Handle) where
  regs σ x t := t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec.toNat = x.c ∧ x.c < x.g.cls.length ∧
    P2.GLive σ.store x.g ∧ ∀ M, x.g.cls[x.c]? = some M → x.g.pre.length + M.nIdx + 1 < 2 ^ 32
  res := resOH
  xcells x := GRO x.G x.g x.q
  need := nd + 64

variable (T : TierI)

/-! ## `ib_class_rec_tys_ok` -/

/-- Entry `j` of the RS array holds the `j`-th recursor's major index and rule prefix (`RS_MI` byte 8, `RS_RP`
byte 12). -/
def RsMiRp (p : BlockShape) (rs : List (BitVec 64)) : Prop :=
  rs.length = 6 * p.recs.length ∧ ∀ j (hj : j < p.recs.length),
    (lo32 rs (6 * j + 1)).toNat = (p.recs[j]).mI ∧ (hi32 rs (6 * j + 1)).toNat = (p.recs[j]).rP

def CvgRep (v : List CValH) (rs : List (BitVec 64)) (cw : List (BitVec 64)) : Prop :=
  cw.length = 2 * v.length ∧ ∀ j (hj : j < v.length),
    (lo32 cw (2 * j)).toNat = (v[j]).name ∧ (hi32 cw (2 * j)).toNat = (v[j]).type ∧
      cw.getD (2 * j + 1) 0#64 = rs.getD (6 * j + 3) 0#64

/-- The ghost arguments of `ib_class_rec_tys_ok`: G (address, generator, ghost; its RD's recCls is `q.rd.recCls`
at `q.RC`), the block's shape, the SHAPE's address and words, the RS array's words, BLOCK. -/
structure RtoA where
  G : BitVec 64
  g : ClassGen
  q : GGhost
  p : BlockShape
  pa : BitVec 64
  hdr : List (BitVec 64)
  rs : List (BitVec 64)
  b : Blk

def rtoSig (nd : Nat) : ISig RtoA (List CValH) where
  regs σ x t := t.regs.rdi.toBitVec = x.G ∧ t.regs.rsi.toBitVec = x.pa ∧ x.hdr.length = shWords ∧
    ShK x.p x.hdr ∧ ShNR x.p x.hdr ∧ StreamRecs.RsCv x.p x.rs x.b ∧ RsTgt x.p x.rs ∧ RsMiRp x.p x.rs ∧
    x.q.rd.recCls.length = x.p.recs.length ∧ (∀ c ∈ x.q.rd.recCls, c < x.g.cls.length) ∧
    P2.GLive σ.store x.g ∧ (∀ rc ∈ x.p.recs, ConLecheX86.Prove.F11.G2.CVLiveN σ.store rc.cvR) ∧
    x.b.top ≤ x.b.bw.length ∧
    (∀ c ∈ x.q.rd.recCls, ∀ M, x.g.cls[c]? = some M → x.g.pre.length + M.nIdx + 1 < 2 ^ 32)
  res v σ' _ := ∀ cv ∈ v, ConLecheX86.Prove.F11.G2.CVLiveN σ'.store cv
  xcells x := GRO x.G x.g x.q ∗ HsRO x.q.RC x.q.rd.recCls ∗ (x.pa ↦₆₄ᵣ* x.hdr) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs) ∗
    x.b.cells
  xacc x := RdOK x.pa (8 * x.hdr.length) ∧ RdOK (shRecs x.hdr) (8 * x.rs.length) ∧ x.b.acc
  out x v s rt rt' := ∃∗ cw : List (BitVec 64),
    ⌜s.regs.rax.toBitVec = rt ∧ CvgRep v x.rs cw ∧ rt.toNat + 8 * cw.length ≤ rt'.toNat⌝ ∗ (rt ↦₆₄* cw) ∗
      memRegion (rt + BitVec.ofNat 64 (8 * cw.length)) (rt'.toNat - (rt.toNat + 8 * cw.length))
  need := nd + 144

end ConLecheX86.Prove.F11.G4.P5

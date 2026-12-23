import ConLecheX86.Prove.F11.RecKExp
import ConLecheX86.Prove.F11.StreamKCheckCode
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.StreamRec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F11.StreamKCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.RecK ConLecheX86.Model ConLecheX86.Model.Ind

/-- The block's recursors carry no rules exactly when SH_BITS (word 3 low) has SHB_FLAGS (bit 2) and not SHB_LARGE
(bit 0). -/
def ShNoRules (p : Ind.BlockShape) (shw : List (BitVec 64)) : Prop :=
  p.noRules = ((lo32 shw 3).getLsbD 2 && !(lo32 shw 3).getLsbD 0)

def KRecsIn (R : RO) (sh o : BitVec 64) (p : Ind.BlockShape) (rcs : List RecShape)
    (gs : List (CValH × TargetMajor × List Handle)) : Prop :=
  ∃ shw ow, InRO R sh shw ∧ shw.length = 9 ∧ (lo32 shw 1).toNat = rcs.length ∧ ShNoRules p shw ∧
    (∀ j (hj : j < rcs.length), ∃ e, InRO R (shw.getD 8 0#64 + BitVec.ofNat 64 (48 * j)) e ∧ e.length = rsWords ∧
      RsNRules rcs[j] e ∧ RsIsK rcs[j] e) ∧
    InRO R o ow ∧ ow.length = 1 + 4 * gs.length ∧ OutN gs ow ∧
    ∀ j (hj : j < gs.length), ∃ tw cw, InRO R (ow.getD (1 + 4 * j + 2) 0#64) tw ∧ tw.length = tmWords ∧
      TmMember gs[j].2.1 tw ∧ TmNCtors gs[j].2.1 tw ∧ InRO R (tmCtors tw) cw ∧ CsNF gs[j].2.1 cw

/-- `V`'s cells are a copy of part of the chunks. -/
def VIn (V : ShapeV) (R : RO) (p : Ind.BlockShape) (a : BitVec 64) : Prop :=
  (ROCells R ⊢ V.cells p a ∗ ROCells R) ∧ (V.cells p a ∗ ROCells R ⊢ ROCells R)

/-- **The model's answer on a return**: `streamKCheck` returns `()` and leaves the state, at every context. -/
def KOK (p : Ind.BlockShape) (rcs : List RecShape) (gs : List (CValH × TargetMajor × List Handle)) : Prop :=
  ∀ {σ : Type} [IndCtx σ] (s0 : σ), (streamKCheck p rcs gs).run s0 = .ok ((), s0)

/-- The ghost values. -/
structure KcArgs where
  R : RO
  p : Ind.BlockShape
  rcs : List RecShape
  gs : List (CValH × TargetMajor × List Handle)
  sh : BitVec 64
  o : BitVec 64
  lo : BitVec 64

variable [XHost]

/-- **The contract of `ib_stream_k_check`** (System V, reservation 0). -/
def kcC (V : ShapeV) : Contract KcArgs where
  pre x t := ROCells x.R ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  args x t := t.regs.rdi.toBitVec = x.sh ∧ t.regs.rsi.toBitVec = x.o ∧ KRecsIn x.R x.sh x.o x.p x.rcs x.gs ∧
    V.ok x.p x.sh ∧ VIn V x.R x.p x.sh ∧ x.lo.toNat + 64 + V.need ≤ t.regs.rsp.toBitVec.toNat
  post x t _ := ROCells x.R ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)
  res x _ _ := KOK x.p x.rcs x.gs
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := ROAcc x.R ∧ V.acc x.p x.sh ∧ StackArea x.lo t.regs.rsp.toBitVec

end ConLecheX86.Prove.F11.StreamKCheck

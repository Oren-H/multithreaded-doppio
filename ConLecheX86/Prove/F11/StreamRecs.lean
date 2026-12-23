import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86Text.F11Gen1
import ConLecheX86.M4b.GenRec
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.StreamRecs

open ConLecheX86.Prove.F11

def b0 : Program := ⸨prog|
ib_class_stream_recs:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movq 64(%rdi), %rbx
  movl 8(%rdi), %ebp⸩

def b2 : Program := ⸨prog|
ib_class_stream_recs__done:
  addq $8, %rsp
  popq %rbp
  popq %rbx
  retq⸩

/-! ## The RS entries' common data -/

/-- **Entry `j` of the RS array stands for the `j`-th recursor's common data** (rows `RS_NAME` 0, `RS_TYPE` 4,
`RS_LPS` 24): the name, the type, the address of its level-parameter list in BLOCK. -/
def RsCv (p : BlockShape) (rs : List (BitVec 64)) (b : Blk) : Prop :=
  rs.length = 6 * p.recs.length ∧ ∀ j (hj : j < p.recs.length),
    (lo32 rs (6 * j)).toNat = (p.recs[j]).cvR.name ∧ (hi32 rs (6 * j)).toNat = (p.recs[j]).cvR.type ∧
    b.LpsL (rs.getD (6 * j + 3) 0#64) (p.recs[j]).cvR.lps

/-! ## The contract -/

/-- The ghost arguments: the block's shape, the SHAPE's address and words, the RS array's words, BLOCK. -/
structure SRA where
  p : BlockShape
  pa : BitVec 64
  hdr : List (BitVec 64)
  rs : List (BitVec 64)
  b : Blk

variable [XHost]

/-- `ib_class_stream_recs(rdi p)`: nothing returned; the SHAPE, the RS array and BLOCK handed over and back; every
recursor's common data live, its name and level parameters decoding as names; `need` = its frame (24), the call's return slot (8) and `check_constant_val`'s `nc`. -/
def srSig (nc : Nat) : ISig SRA (List CValH) where
  regs σ x t := t.regs.rdi.toBitVec = x.pa ∧ x.hdr.length = shWords ∧ ShNR x.p x.hdr ∧ RsCv x.p x.rs x.b ∧
    (∀ rc ∈ x.p.recs, G2.CVLiveN σ.store rc.cvR) ∧ x.b.top ≤ x.b.bw.length
  res _ _ _ := True
  xcells x := (x.pa ↦₆₄ᵣ* x.hdr) ∗ (shRecs x.hdr ↦₆₄ᵣ* x.rs) ∗ x.b.cells
  xacc x := RdOK x.pa (8 * x.hdr.length) ∧ RdOK (shRecs x.hdr) (8 * x.rs.length) ∧ x.b.acc
  need := nc + 32

variable (T : TierI)

/-! ## The model, one recursor at a time -/

omit [XHost] in
theorem csr_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape) (rcs : List RecShape) :
    @classStreamRecs RState I mode fe (rc :: rcs) = (do
      I.checkConstantVal fe rc.cvR false false false
      let cvs ← @classStreamRecs RState I mode fe rcs
      pure (rc.cvR :: cvs)) := rfl

/-- What the loop has done after `i` recursors: every continuation of the model from the state `σi` on the rest is
a run of the whole model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (rcs : List RecShape) (σ0 : RState) (i : Nat)
    (σi : RState) : Prop :=
  ∀ v σ', @classStreamRecs RState I mode fe (rcs.drop i) σi = .ok (v, σ') →
    @classStreamRecs RState I mode fe rcs σ0 = .ok ((rcs.take i).map (·.cvR) ++ v, σ')

omit [XHost] in
theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (rcs : List RecShape) (σ0 : RState) :
    Done I mode fe rcs σ0 0 σ0 := by
  intro v σ' h; simpa using h

omit [XHost] in
theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {rcs : List RecShape} {σ0 σi σj : RState}
    {i : Nat} (hi : i < rcs.length) (hd : Done I mode fe rcs σ0 i σi)
    (hc : I.checkConstantVal fe (rcs[i]).cvR false false false σi = .ok ((), σj)) :
    Done I mode fe rcs σ0 (i + 1) σj := by
  intro v σ' h
  have e : rcs.drop i = rcs[i] :: rcs.drop (i + 1) := (List.drop_eq_getElem_cons hi)
  have h2 : @classStreamRecs RState I mode fe (rcs.drop i) σi = .ok (rcs[i].cvR :: v, σ') := by
    rw [e, csr_cons]
    show (do let p ← I.checkConstantVal fe (rcs[i]).cvR false false false σi; _) = _
    rw [hc]
    show (do let p ← @classStreamRecs RState I mode fe (rcs.drop (i + 1)) σj; _) = _
    rw [h]; rfl
  rw [hd _ _ h2]
  have ht : (rcs.take (i + 1)).map (·.cvR) = (rcs.take i).map (·.cvR) ++ [(rcs[i]).cvR] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]; rfl
  rw [ht, List.append_assoc]; rfl

omit [XHost] in
theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {rcs : List RecShape} {σ0 σn : RState}
    (hd : Done I mode fe rcs σ0 rcs.length σn) :
    @classStreamRecs RState I mode fe rcs σ0 = .ok (rcs.map (·.cvR), σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-! ## The cuts -/

end ConLecheX86.Prove.F11.StreamRecs

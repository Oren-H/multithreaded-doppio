import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import ConLecheX86.Prove.Store.WordsSub
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P3Nfs

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof
open_if_ns ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3

open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfs
open ConLecheX86.Prove.F11.G4.P3.ClassesNfs (Args cells acc regs out sig)

theorem code_eq_text : ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.code = ConLecheX86.Text.F2.fn.ib_classes_nfs := by rfl

/-! ## The model, one class at a time -/

theorem cn_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (es : List NestCtorNf) (M : TargetMajor) (ms : List TargetMajor) :
    @classesNfsF2 RState I mode fe p fts es (M :: ms) = (do
      let e ← @targetMajorNfsF2 RState I mode fe p fts M.pfvs M.lvls M.ds M.ctors es
      let rest ← @classesNfsF2 RState I mode fe p fts es ms
      pure ({ M with nfs := e } :: rest)) := rfl

/-- What the loop has done after `i` classes, `vs` the classes made: every continuation of the model from `σi` on
the rest is a run of the whole model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (es : List NestCtorNf) (ms : List TargetMajor) (σ0 : RState) (i : Nat) (σi : RState) (vs : List TargetMajor) :
    Prop :=
  ∀ v σ', @classesNfsF2 RState I mode fe p fts es (ms.drop i) σi = .ok (v, σ') →
    @classesNfsF2 RState I mode fe p fts es ms σ0 = .ok (vs ++ v, σ')

theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (es : List NestCtorNf) (ms : List TargetMajor) (σ0 : RState) : Done I mode fe p fts es ms σ0 0 σ0 [] := by
  intro v σ' h; simpa using h

theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {es : List NestCtorNf} {ms : List TargetMajor} {σ0 σi σj : RState} {i : Nat}
    {vs : List TargetMajor} {e : List NestCtorNf} (hi : i < ms.length) (hd : Done I mode fe p fts es ms σ0 i σi vs)
    (hc : @targetMajorNfsF2 RState I mode fe p fts (ms[i]).pfvs (ms[i]).lvls (ms[i]).ds (ms[i]).ctors es σi =
      .ok (e, σj)) :
    Done I mode fe p fts es ms σ0 (i + 1) σj (vs ++ [{ ms[i] with nfs := e }]) := by
  intro v σ' h
  have ed : ms.drop i = ms[i] :: ms.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h2 : @classesNfsF2 RState I mode fe p fts es (ms.drop i) σi = .ok ({ ms[i] with nfs := e } :: v, σ') := by
    rw [ed, cn_cons]
    show (do let q ← @targetMajorNfsF2 RState I mode fe p fts (ms[i]).pfvs (ms[i]).lvls (ms[i]).ds (ms[i]).ctors es σi; _) = _
    rw [hc]
    show (do let q ← @classesNfsF2 RState I mode fe p fts es (ms.drop (i + 1)) σj; _) = _
    rw [h]; rfl
  rw [hd _ _ h2, List.append_assoc]; rfl

theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {es : List NestCtorNf} {ms : List TargetMajor} {σ0 σn : RState} {vs : List TargetMajor}
    (hd : Done I mode fe p fts es ms σ0 ms.length σn vs) :
    @classesNfsF2 RState I mode fe p fts es ms σ0 = .ok (vs, σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-- `targetMajorNfs` keeps a sublist of the table: no more entries than the table. -/
theorem tmn_length (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (fts pfvs : List Handle) (us : Handle) (ds : List Handle) (ctors : List (CValH × Nat)) :
    ∀ (es : List NestCtorNf) (σ σ' : RState) (v : List NestCtorNf),
      @targetMajorNfsF2 RState I mode fe p fts pfvs us ds ctors es σ = .ok (v, σ') → v.length ≤ es.length
  | [], σ, σ', v, h => by
    have : (Except.ok ([], σ) : Except Exit (List NestCtorNf × RState)) = .ok (v, σ') := h
    cases this; simp
  | e :: es, σ, σ', v, h => by
    obtain ⟨rest, σ1, h1, h2⟩ := ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.am_bind_ok h
    have ih := tmn_length I mode fe p fts pfvs us ds ctors es σ σ1 rest h1
    split at h2
    · obtain ⟨b, σ2, -, h3⟩ := ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.am_bind_ok h2
      split at h3
      · cases h3; simp; omega
      · cases h3; simp; omega
    · cases h2; simp; omega

/-! ## The memory: read-only copies, the MS split, the frame -/

variable [XHost]

/-! ## The call of `ib_alloc` -/

/-! ## The cuts -/

variable (T : TierI)

/-- The ghost of the class loop head after `i` classes: the model state, the image, the fuel word, the classes
made. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  vs : List TargetMajor

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The room's top after the MS' and `i` calls of `ib_target_major_nfs`. -/
def rtAt (a : IArgs T Args) (i : Nat) : BitVec 64 :=
  a.rt + BitVec.ofNat 64 (64 * a.a.ms.length + 8 * a.a.es.length * i)

/-- The facts of the class loop head (registers and ghost) after `g.i` classes. -/
def LoopRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
    s.regs.rbx.toBitVec = a.a.msA + BitVec.ofNat 64 (64 * g.i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.ms.length - g.i ∧ g.i ≤ a.a.ms.length ∧
    s.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (64 * g.i) ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (nfsC T nd).args a s0 ∧ (nfsC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    Done T.I a.a.mode a.fe a.a.p a.a.fts a.a.es a.a.ms a.σ g.i g.σ g.vs ∧ g.vs.length = g.i ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (rtAt T a g.i).toNat = a.rt.toNat + 64 * a.a.ms.length + 8 * a.a.es.length * g.i ∧
    IbRoomOK a.rb (rtAt T a g.i) a.rl

end ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof

import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.U5
import ConLecheX86.Prove.F7.Knot
import ConLecheX86.Prove.F7.Whnf
import ConLecheX86.Prove.F7.Infer.Entry
import ConLecheX86.Prove.F7.G7eCode
import ConLecheX86.Prove.F7.ProofIrrel
import ConLecheX86.Prove.View.Whole
import ConLecheX86.M4a.Real
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F7.KnotWc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.KnotWc

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The knot view -/

section View

variable [XHost]

end View

section Slots

variable (L2 : Lim2) (mkB : EnvV → Bodies)

/-- `whnf_core`'s `hKC` for `theKnot L2 mkB`, when `mkB`'s whnfCore body is the one of the lazy projection
(`whnfCoreBodyPF2`). -/
theorem wc_slot (hB : ∀ fe, (mkB fe).whnfCore = fun eager k c =>
      ConLecheX86.Hand.Model.ProjLazy.whnfCoreBodyPF2 L2 fe eager k c) :
    ∀ fe f e c d i, (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe (f + 1) e).whnfCore c d i =
      ConLecheX86.Hand.Model.ProjLazy.whnfCoreLoopPF2 L2 fe e (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe f e) d c
        whnfCoreLoopFuel [] i := by
  intro fe f e c d i
  have h1 : (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe (f + 1) e).whnfCore c d i =
      (mkB fe).whnfCore e (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe f e) c d i := rfl
  rw [h1, hB fe]
  rfl

/-- `whnf`'s `hK` for `theKnot L2 mkB`, when `mkB`'s whnf body is M3c's. -/
theorem whnf_slot (hB : ∀ fe, (mkB fe).whnf = M3c.whnfBodyHF2 fe) :
    ∀ fe f e d i, (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe (f + 1) e).whnf d i =
      ConLecheX86.Prove.F7.Whnf.slotH (probeU fe e .whnf) (putUMF2 L2 fe e .whnf)
        (fun i => M3c.whnfLoopHF2 (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe f e) fe d whnfLoopFuel i) i :=
  fun fe f e d i => ConLecheX86.F2.Prove.F7.Whnf.today_slot L2 fe (mkB fe) (hB fe) f e d i

theorem defeq_slot (hB : ∀ fe, (mkB fe).defeq =
      M3c.defeqBodyBGF2 (fun _ k => M3c.propIrrelSHF2 k fe) (fun e k => M3c.lazyDeltaStepFHF2 e k fe) fe) :
    ∀ fe f e d a b, (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe (f + 1) e).defeq d a b =
      memoB fe e (fun d a b => M3c.defeqBodyBGF2 (fun _ k => M3c.propIrrelSHF2 k fe)
        (fun e k => M3c.lazyDeltaStepFHF2 e k fe) fe e (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe f e) d a b) d a b := by
  intro fe f e d a b
  have h1 : (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe (f + 1) e).defeq d a b =
      memoB fe e ((mkB fe).defeq e (ConLecheX86.F2.Prove.F7.theKnot L2 mkB fe f e)) d a b := rfl
  rw [h1, hB fe]

end Slots

section M3

variable (L2 : Lim2)

theorem m3_wc_slot : ∀ fe f e c d i, (ConLecheX86.F2.Prove.F7.theKnot L2 (m3BodiesU5F2 L2) fe (f + 1) e).whnfCore c d i =
    ConLecheX86.Hand.Model.ProjLazy.whnfCoreLoopPF2 L2 fe e (ConLecheX86.F2.Prove.F7.theKnot L2 (m3BodiesU5F2 L2) fe f e)
      d c whnfCoreLoopFuel [] i :=
  wc_slot L2 (m3BodiesU5F2 L2) (fun _ => rfl)

theorem m3_whnf_slot : ∀ fe f e d i, (ConLecheX86.F2.Prove.F7.theKnot L2 (m3BodiesU5F2 L2) fe (f + 1) e).whnf d i =
    ConLecheX86.Prove.F7.Whnf.slotH (probeU fe e .whnf) (putUMF2 L2 fe e .whnf)
      (fun i => M3c.whnfLoopHF2 (ConLecheX86.F2.Prove.F7.theKnot L2 (m3BodiesU5F2 L2) fe f e) fe d whnfLoopFuel i) i :=
  whnf_slot L2 (m3BodiesU5F2 L2) (fun _ => rfl)

theorem m3_infer_bodies : ∀ fe, (m3BodiesU5F2 L2 fe).infer = inferSBF2 fe ∧
    (m3BodiesU5F2 L2 fe).inferIO = inferIOBF2 fe :=
  fun _ => ⟨rfl, rfl⟩

theorem m3_defeq_slot : ∀ fe f e d a b, (ConLecheX86.F2.Prove.F7.theKnot L2 (m3BodiesU5F2 L2) fe (f + 1) e).defeq d a b =
    memoB fe e (fun d a b => M3c.defeqBodyBGF2 (fun _ k => M3c.propIrrelSHF2 k fe)
      (fun e k => M3c.lazyDeltaStepFHF2 e k fe) fe e (ConLecheX86.F2.Prove.F7.theKnot L2 (m3BodiesU5F2 L2) fe f e) d a b)
      d a b :=
  defeq_slot L2 (m3BodiesU5F2 L2) (fun _ => rfl)

end M3

/-! ## `KnotMeets` at `Wc` and the model's knot -/

section Entries

variable [XHost] {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

noncomputable abbrev Km (L2 : Lim2) : EnvV → Nat → Bool → KnotH := ConLecheX86.F2.Prove.F7.theKnot L2 (m3BodiesU5F2 L2)

end Entries

end ConLecheX86.F2.Prove.F7.KnotWc

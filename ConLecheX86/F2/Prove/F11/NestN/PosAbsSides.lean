import ConLecheX86.F2.Prove.F11.NestN.RootShape
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestN.RootFlat
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.NestN.PosAbsSides

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.NestN.PosAbs
open_if_ns ConLecheX86.Prove.F11.NestN.PosAbs
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The group shapes -/

section Model

variable {σ : Type} [IndCtx σ]

/-- **The group shapes `AbsA.regs` asks**, from a run of `nestRoot` from the accumulator `[]`. -/
theorem abs_shapes_of_root {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {holes : List Handle}
    {css : List (List (CValH × Nat))} {ns ns' : NestState} {outs : List (List (List NestFieldKind × Handle))}
    {s s' : σ} (h : nestRootF2 mode fe ctx holes css ns [] s = .ok ((outs, ns'), s')) :
    css.length = outs.length ∧
      ∀ i (h1 : i < css.length) (h2 : i < outs.length), (css[i]).length = (outs[i]).length := by
  obtain ⟨hm, hl⟩ := nestRoot_shape mode fe ctx holes css ns ns' outs s s' h
  refine ⟨hl.symm, fun i h1 h2 => ?_⟩
  have := congrArg (fun l => l[i]?) hm
  simp [h1, h2] at this
  first | exact this.symm | exact this | omega

/-- The same from a run of `nestRoot` from `[]`: the outputs flat are as long as the constructors flat. -/
theorem flatten_len_of_root {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {holes : List Handle}
    {css : List (List (CValH × Nat))} {ns ns' : NestState} {outs : List (List (List NestFieldKind × Handle))}
    {s s' : σ} (h : nestRootF2 mode fe ctx holes css ns [] s = .ok ((outs, ns'), s')) :
    css.flatten.length = outs.flatten.length :=
  let ⟨hl, hg⟩ := abs_shapes_of_root h
  ConLecheX86.Prove.F11.NestN.PosAbs.flatten_len_of_shapes hl hg

end Model

/-! ## The CS array's entries as read-only records -/

variable [XHost]

/-! ## Both families for an `AbsA` ghost -/

omit [XHost] in
/-- **The two side families of `AbsA.regs`**: the group shapes from the root's model run, and every flat CS entry a
run of the ghost's chunks, given the chunk `(x.cs, cw)` of the CS words is in `x.R`. -/
theorem abs_sides {σ : Type} [IndCtx σ] (x : G2.AbsA) {cw : List (BitVec 64)} (hR : (x.cs, cw) ∈ x.R)
    (hrep : CsRep x.css.flatten cw) {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx}
    {holes : List Handle} {ns ns' : NestState} {s s' : σ}
    (hroot : nestRootF2 mode fe ctx holes x.css ns [] s = .ok ((x.oss, ns'), s')) :
    (x.css.length = x.oss.length ∧ ∀ i (h1 : i < x.css.length) (h2 : i < x.oss.length),
        (x.css[i]).length = (x.oss[i]).length) ∧
      (∀ j (hj : j < x.css.flatten.length), ∃ rec, InRO x.R (x.cs + BitVec.ofNat 64 (24 * j)) rec ∧
        rec.length = 3 ∧ (lo32 rec 1).toNat = (x.css.flatten[j]).2) :=
  ⟨abs_shapes_of_root hroot, ConLecheX86.Prove.F11.NestN.PosAbs.cs_inRO hR hrep⟩

end ConLecheX86.F2.Prove.F11.NestN.PosAbs

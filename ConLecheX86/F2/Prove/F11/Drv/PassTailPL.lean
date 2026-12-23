import ConLecheX86.Prove.F11.Drv.CheckBlockPassR4
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR5
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR6
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR7
import ConLecheX86.Prove.F11.Drv.CheckBlockPass
import ConLecheX86.Prove.F11.Drv.CheckBlockPassR10
import ConLecheX86.Prove.F11.Drv.PassMonoPL
import ConLecheX86.Prove.F11.Drv.TailLocal
import ConLecheX86.Prove.F11.Blk.RecsNodup
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockPassMeets
import ConLecheX86.F2.Prove.F11.Drv.PassMonoPL
import ConLecheX86.F2.Prove.F11.Blk.RecsNodup
import ConLecheX86.F2.Prove.F11.Blk.PassElim110

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv
open_if_ns ConLecheX86.F2.Prove.F11.Drv.Pass

open ConLecheX86.Prove.F11.Drv.Pass

variable [XHost]

/-- **The model lemma the pass's step to `TailPL` asks**, at the pass's proved `PassLive` `PL` (a fact about
`checkBlockPass`'s run, no code): from the entry's knot representation and the pass's shape view `PS` at the entry
store, an `ok` run leaves `Dgen.GenLiveQ` of the answer's fields at the answer's store, given the knot representation
at the exit, the answer's `ShapeLive` and `PL`
there (what the pass's post carries). The facts the pass's CALLEES' posts give and the model does not enter through `PL`: `TailStoreP`, `TailStoreX`. -/
def PassGenQ (T : TierI) (PS : PassShapeB) (PL : PassLive) : Prop :=
  ∀ (a : IArgs T PassA) (q : BlockPass) (σ' : RState),
    KRep T.V a.fe a.x a.σ → PS a.σ.store a.a.R a.a.b a.a.block a.a.pa a.a.p →
    @ConLecheX86.Model.Ind.checkBlockPassOnceF2 RState T.I a.a.mode a.fe a.a.p a.a.isRec a.σ = .ok (q, σ') →
      a.σ.store.Ext σ'.store →
    ∀ x' : KImg T.V, KRep T.V q.env1 x' σ' → G2.ShapeLive σ'.store q.p → PL σ'.store q →
    Dgen.GenLiveQ σ'.store q.p q.params q.tbl q.rd q.cls

omit [XHost] in
/-- `TailStore` and `GenLiveQ` give `TailPL`. -/
theorem tailPL_of_tailStore {st : Store} {q : BlockPass} (h : TailStore st q)
    (hq : Dgen.GenLiveQ st q.p q.params q.tbl q.rd q.cls) : TailPL st q :=
  ⟨h.1, Option.isSome_iff_exists.1 h.2.1, h.2.2, hq⟩

/-- **The pass at `TailPL` from the pass at any `PL` that gives `TailStore`**, and the model lemma `PassGenQ` at
that `PL`. -/
theorem passICE_tailPL_of (T : TierI) (L : Leaf.EnvLink T.V) {PR : PassViewE} {PL : PassLive} {PS : PassShapeB}
    {nd : Nat} (hPL : ∀ st q, PL st q → TailStore st q) (hgen : PassGenQ T PS PL) {l : Int64}
    (h : (passICE T L PR PL PS nd).Meets 0 l) : (passICE T L PR TailPL PS nd).Meets 0 l :=
  passICE_mono_PL T L
    (fun a _ q σ' hargs hm hx x' hkr hsl hpl =>
      tailPL_of_tailStore (hPL _ _ hpl) (hgen a q σ' hargs.1.2.2.2.1 hargs.1.2.2.1.2 hm hx x' hkr hsl hpl)) h

theorem passGenQ_X (T : TierI) (FA : FlagsView) : PassGenQ T (PassPS FA) TailStoreX := by
  intro a q σ' _ hPS hm hx _ _ hS hPL
  have hN : PassNames σ'.store a.a.p := PassNames.ext hx hPS.1.2.2
  have hrecs : q.p.recs = a.a.p.recs :=
    @Blk.RecsNodup.checkBlockPass_recs RState T.I _ _ _ _ _ _ _ hm
  have helim : q.p.elim = a.a.p.elim :=
    @Blk.PassElim.checkBlockPass_elim RState T.I _ _ _ _ _ _ _ hm
  refine Dgen.genLiveQ_of_passNames hS hPL.1 ⟨?_, ?_⟩ hPL.2.1 hPL.2.2.1 hPL.2.2.2.1 hPL.2.2.2.2
  · rw [hrecs]; exact hN.1
  · rw [helim]; exact hN.2

/-- **The pass at `TailPL`**, under the tier's laws: `ib_check_block_pass_meets_X` by `passICE_tailPL_of` and
`passGenQ_X`. The callee contracts and the two size hypotheses are `ib_check_block_pass_meets_E`'s. At `TailStoreX`
the parameters', the table's, the classes' and the slots' liveness are the regions'; the recursors' names and the eliminator are
the entry SHAPE's (`PassPS`). -/
theorem ib_check_block_pass_meets_TailPL (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_block_pass k)
    (nd ni nc nn nk np ns na : Nat)
    (hle : 48 + ni ≤ nd ∧ 64 + (96 + nc) ≤ nd ∧ 48 + nn ≤ nd ∧ nk + 144 ≤ nd ∧ 48 + np ≤ nd ∧ ns + 112 ≤ nd ∧
      na ≤ nd)
    (FA : FlagsView) (hFA : FACopy FA) (L : Leaf.EnvLink T.V)
    (hci : (ciIC T FA ni).Meets 0 (Kraken.Labels.label! "ib_check_inds"))
    (hct : (G2.ctorsC T nc).Meets 0 (Kraken.Labels.label! "ib_check_ctors"))
    (hnx : (NestN.Nctx.ctxC T FA nn).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx"))
    (hcl : (G4.P4.cbcXC T L nk).Meets 0 (Kraken.Labels.label! "ib_check_block_classes"))
    (hpo : (NestN.Nctx.posC T np).Meets 0 (Kraken.Labels.label! "ib_check_positivity"))
    (hcs : (G4.P3.ClassSeeds.seedsC T L ns).Meets 0 (Kraken.Labels.label! "ib_class_seeds"))
    (hns : (Nest.seedsKC T).Meets 0 (Kraken.Labels.label! "ib_nest_seeds"))
    (htb : (NestSt.tblKC T).Meets 0 (Kraken.Labels.label! "ib_nest_tbl"))
    (hal : (G2.allocIC T na).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsz : ∀ (a : IArgs T PassA) (t : MachineData), PassSizeQ T FA nd a t)
    (hcz : ∀ (a : IArgs T PassA) (t : MachineData), PassCtorSizeQ T FA nd a t)
    (hL : PassLaws T) :
    (passICE T L (PassRecG FA) TailPL (PassPS FA) nd).Meets 0 (Kraken.Labels.label! "ib_check_block_pass") :=
  passICE_tailPL_of T L (PL := TailStoreX) (fun _ _ h => And.left h) (passGenQ_X T FA)
    (Pass.ib_check_block_pass_meets_X T hk nd ni nc nn nk np ns na hle FA hFA L hci hct hnx hcl hpo hcs hns htb hal
      hsz hcz hL)

end ConLecheX86.F2.Prove.F11.Drv

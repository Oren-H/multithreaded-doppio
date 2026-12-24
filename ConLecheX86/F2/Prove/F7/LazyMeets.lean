import ConLecheX86Text.Version26
import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.Hand.Prove.F7.LazyInHead
import ConLecheX86.Hand.Prove.F7.LazyInHeadB
import ConLecheX86.Hand.Prove.F7.LazyFindA
import ConLecheX86.Hand.Prove.F7.LazyFindB
import ConLecheX86.Hand.Prove.F7.LazyInDisp
import ConLecheX86.Hand.Prove.F7.LazyInUnf
import ConLecheX86.Hand.Prove.F7.LazyInQuick
import ConLecheX86.Hand.Prove.F7.LazyLim
import ConLecheX86.Hand.Prove.F7.LazySame
import ConLecheX86.Hand.Prove.F7.LazyArms441
import ConLecheX86.Hand.Prove.F7.LazyLoop441
import ConLecheX86.Hand.Prove.F7.LazyFold
import ConLecheX86.Hand.Prove.F7.LazyCalls
import ConLecheX86Text.F2
import ConLecheX86.Hand.Prove.F7.LazyInCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop

variable [XHost] (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-- **`lazy_delta` meets its contract** on the blocks, placed anywhere in any host program, relative to its callees'
contracts at rank `n`: the composition of all the regions. -/
theorem lazy_delta_meets_code (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat}
    (hnu : nu + 112 ≤ cStackSlack) (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (hS : ConLecheX86.F2.Prove.F7.Arm.HSlots (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have h0 : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ emp ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
  rw [BitVec.sub_zero, memRegion_zero, emp_sepConj, emp_sepConj] at h0
  exact (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n x R ra t).runs_label
    (fun
      | .entry => r_entry _ K UW hk x R ra t
      | .iter g => r_iter _ K UW hk hc hS x R ra t g
      | .folda g => r_folda _ K UW hk hRn x R ra t g
      | .raCall g => r_raCall _ K UW hk hc x R ra t g
      | .foldb g => r_foldb _ K UW hk hRn x R ra t g
      | .rbCall g => r_rbCall _ K UW hk hc x R ra t g
      | .step g => r_step _ K UW hk x R ra t g
      | .s y g w u (.ha sl cur) => s_ha K UW W hk hnu hc x R ra t y g w u sl cur
      | .s y g w u (.haDone sl cur) => s_haDone K UW W hk hnu hc x R ra t y g w u sl cur
      | .s y g w u (.efA sl cur nm us c φc) => s_efA K UW W hk hnu hc x R ra t y g w u sl cur nm us c φc
      | .s y g w u (.hbS sl ua hintA hA φc) => s_hbS K UW W hk hnu hc x R ra t y g w u sl ua hintA hA φc
      | .s y g w u (.hb sl ua hintA hA φc cur) => s_hb K UW W hk hnu hc x R ra t y g w u sl ua hintA hA φc cur
      | .s y g w u (.hbDone sl ua hintA hA φc cur) =>
          s_hbDone K UW W hk hnu hc x R ra t y g w u sl ua hintA hA φc cur
      | .s y g w u (.efB sl ua hintA hA φc cur nm us c) =>
          s_efB K UW W hk hnu hc x R ra t y g w u sl ua hintA hA φc cur nm us c
      | .s y g w u (.disp sl ua hintA hA ub hintB hB φc) =>
          s_disp K UW W hk hnu hc (ConLecheX86.F2.Prove.F7.Step.viewFindStable_withEnv W) x R ra t y g w u sl ua hintA hA ub
            hintB hB φc
      | .s y g w u (.rkA sl hintB φc) => s_rkA K UW W hk x R ra t y g w u sl hintB φc
      | .s y g w u (.rkB sl hintA φc) => s_rkB K UW W hk x R ra t y g w u sl hintA φc
      | .s y g w u (.limA sl σc xc φc r) => s_limA K UW W hk hS x R ra t y g w u sl σc xc φc r
      | .s y g w u (.limB sl σc xc φc r) => s_limB K UW W hk hS x R ra t y g w u sl σc xc φc r
      | .s y g w u (.unfA sl σc xc φc lim) => s_unfA _ K UW hk hnu hc x R ra t y g w u sl σc xc φc lim
      | .s y g w u (.unfB sl σc xc φc lim) => s_unfB _ K UW hk hnu hc x R ra t y g w u sl σc xc φc lim
      | .s y g w u (.same sl σc xc φc) => s_same K UW W hk hc (ConLecheX86.F2.Prove.F7.Step.viewFindStable_withEnv W) x R ra t y g w u sl σc xc φc
      | .s y g w u (.sameU sl σc xc φc) => s_sameU _ K UW hk hnu hc (ConLecheX86.F2.Prove.F7.Step.viewFindStable_withEnv W) x R ra t y g w u sl σc xc φc
      | .s y g w u (.quick sl σc xc φc p q j) => s_quick _ K UW hk hnu hc x R ra t y g w u sl σc xc φc p q j
      | .s y g w u (.out sl σc xc φc v) => r_sout _ K UW hk x R ra t y g w u sl σc xc φc v)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ h0

/-- **`lazy_delta` (the text) meets its contract** `lazyLC` at `V := KView.withEnv W` (any `W`): the loop that unfolds one side several times over the
unfolding `UW`, in the knot form at rank `n`, relative to `defeq`, `defeq_offset` and `reduce_nat` at rank `n` and the step's callees (`whnf_core`,
`defeq_spine`, `quick_defeq` and `proj_field` at rank `n`, `env_find`, `str_of_list_expand`, `unfold_whnf_c` with a limit and `nu` bytes of stack), the view's
handle slots (`HSlots`) and its name slots and flag bytes (`RnView`). -/
theorem lazy_delta_meets (W : KView) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.lazy_delta k) {nu n : Nat}
    (hnu : nu + 112 ≤ cStackSlack) (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW nu n)
    (hS : ConLecheX86.F2.Prove.F7.Arm.HSlots (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (lazyLC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K UW n).Meets 0 (Kraken.Labels.label! "lazy_delta") :=
  lazy_delta_meets_code K UW W (code_eq_text ▸ hk) hnu hc hS hRn

end ConLecheX86.F2.Prove.F7.Lazy

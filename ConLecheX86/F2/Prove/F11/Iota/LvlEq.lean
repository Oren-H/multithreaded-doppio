import ConLecheX86.F2.Prove.F11.Iota.LvlEqTop
import ConLecheX86.F2.Prove.F11.Iota.LvlEqBin
import ConLecheX86.F2.Prove.F11.Iota.LvlEqLet
import ConLecheX86.F2.Prove.F11.Iota.LvlEqProj
import ConLecheX86.F2.Prove.F11.Iota.LvlEqSort
import ConLecheX86.F2.Prove.F11.Iota.LvlEqConst
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.LvlEqCuts
import ConLecheX86.Prove.F11.Iota.LvlEqSort
import ConLecheX86.Prove.F11.Iota.LvlEqConst

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove.F11.Iota.LvlEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

theorem meets_below [I : IndCtx RState] (hI : ILaw I) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n : Nat)
    (heq : (F2.Prove.Lvl.Equiv.equivK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (heqL : (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    ∀ N, (lvlEqB V n N).Meets 0 (Kraken.Labels.label! "ib_lvl_eq")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2.2.1.2 (Nat.not_lt_zero _)
  | N + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hI hk n heq heqL N
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    refine (cuts2 V n (N + 1) x R ra t).runs_label
      (fun
        | .entry => r_entry V hk n (N + 1) x R ra t
        | .top a b F σc xc φc => r_top V hI hk n N x R ra t a b F σc xc φc
        | .bin a b f y g y' F σc xc φc => r_bin V hI hk n N hrec x R ra t a b f y g y' F σc xc φc
        | .let_ a b t1 v y t' v' y' F σc xc φc => r_let V hI hk n N hrec x R ra t a b t1 v y t' v' y' F σc xc φc
        | .proj a b sn i e sn' i' e' F σc xc φc => r_proj V hI hk n N x R ra t a b sn i e sn' i' e' F σc xc φc
        | .sort a b u v F σc xc φc => r_sort V hI hk n N heq x R ra t a b u v F σc xc φc
        | .const a b nm us nm' vs F σc xc φc => r_const V hI hk n N heqL x R ra t a b nm us nm' vs F σc xc φc)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
    simp only [cuts2]
    simp only [lvlEqB, ConLecheX86.F2.Prove.F7.rmC, KnotWords, LimitCell, FuelCell, TowerCell, memRegion_zero] at hmem
    xsep hmem

/-- **`ib_lvl_eq`'s code meets `lvlEqC V n`**, relative to `lvl_equiv` and `lvl_equiv_list` at rank `n`. -/
theorem lvlEq_meets_code [I : IndCtx RState] (hI : ILaw I) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.LvlEq.code k) (n : Nat)
    (heq : (F2.Prove.Lvl.Equiv.equivK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (heqL : (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    (lvlEqC V n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq") := by
  intro x R ra t hcall hargs hacc hstk
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hargs
  exact meets_below V hI hk n heq heqL (x.a.F + 1) x R ra t hcall
    ⟨h1, h2, ⟨h3, Nat.lt_succ_self _⟩, h4, h5, h6, h7, h8⟩ hacc hstk

theorem code_eq_text2 : ConLecheX86.F2.Prove.F11.Iota.LvlEq.code = ConLecheX86.Text.F2.fn.ib_lvl_eq := by rfl

theorem ib_lvl_eq_meets [I : IndCtx RState] (hI : ILaw I) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_lvl_eq k) (n : Nat)
    (heq : (F2.Prove.Lvl.Equiv.equivK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (heqL : (F2.Prove.Lvl.Equiv.equivListK V n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    (lvlEqC V n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq") :=
  lvlEq_meets_code V hI (code_eq_text2 ▸ hk) n heq heqL

end ConLecheX86.F2.Prove.F11.Iota.LvlEq

import ConLecheX86.F2.Prove.F11.Iota.AnnEqTop
import ConLecheX86.F2.Prove.F11.Iota.AnnEqCall
import ConLecheX86.F2.Prove.F11.Iota.AnnEqTwo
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

namespace ConLecheX86.F2.Prove.F11.Iota.AnnEq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (V : ConLecheX86.F2.Prove.F7.KView)

/-- **`ib_ann_eq`'s code meets `annEqC V nd n`**, relative to `ib_lvl_eq` and `ib_ann_ident` at rank `n`. -/
theorem annEq_meets_code [I : IndCtx RState] (hI : ILaw I) (hH : HNames V) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.AnnEq.code k)
    (nd n : Nat) (hlv : (lvlEqC V n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq"))
    (hai : (annIdentC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_ident")) :
    (annEqC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_eq") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  refine (cuts2 V nd n x R ra t).runs_label
    (fun
      | .entry => r_entry V hk nd n x R ra t
      | .top c F σc xc φc => r_top V hI hH hk nd n hlv x R ra t c F σc xc φc
      | .one c f y nm F σc xc φc => r_one V hk nd n hai x R ra t c f y nm F σc xc φc
      | .two c f y g a nm F σc xc φc => r_two V hk nd n hai x R ra t c f y g a nm F σc xc φc
      | .twoS c f y g a F σ0 σc xc φc => r_twoS V hI hH hk nd n x R ra t c f y g a F σ0 σc xc φc
      | .no σc xc φc => r_no V hk nd n x R ra t σc xc φc)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ ?_
  simp only [cuts2]
  simp only [annEqC, ConLecheX86.F2.Prove.F7.rmC, KnotWords, LimitCell, FuelCell, TowerCell, memRegion_zero] at hmem
  xsep hmem

theorem code_eq_text2 : ConLecheX86.F2.Prove.F11.Iota.AnnEq.code = ConLecheX86.Text.F2.fn.ib_ann_eq := by rfl

/-- **`ib_ann_eq` meets its contract.** The code the reader reads from the pinned text of `ib_ann_eq`, placed anywhere in any host program, meets `annEqC V nd n` (M4b's
`annEq fe F s c` at any instance `I` with `ILaw I`), given `ib_lvl_eq` meets `lvlEqC V n`, `ib_ann_ident` meets
`annIdentC V nd n`, and the four annotation names are store hits with their handles in the H slots 61..64
(`HNames V`). -/
theorem ib_ann_eq_meets [I : IndCtx RState] (hI : ILaw I) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ann_eq k) (nd n : Nat) (hH : HNames V)
    (hlv : (lvlEqC V n).Meets 0 (Kraken.Labels.label! "ib_lvl_eq"))
    (hai : (annIdentC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_ident")) :
    (annEqC V nd n).Meets 0 (Kraken.Labels.label! "ib_ann_eq") :=
  annEq_meets_code V hI hH (code_eq_text2 ▸ hk) nd n hlv hai

end ConLecheX86.F2.Prove.F11.Iota.AnnEq

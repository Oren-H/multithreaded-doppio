import ConLecheX86.F2.Prove.F11.NestState.CtorNfKEntry
import ConLecheX86.F2.Prove.F11.NestState.CtorNfKLoop
import ConLecheX86.F2.Prove.F11.NestState.CtorNfKTy
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.NestState.CtorNfKC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.NestState.KeyIn

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc nsOut)
open ConLecheX86.Prove.F11.NestState.Code
open ConLecheX86.F2.Prove.F11.G4T.K53Erase (mapM_take_succ mapM_take_zero ibList_snoc round8_le le_round8 round8_mod
  words64_region hsRO_intro wpS_sepExists wpS_pureL region40)

variable (T : TierI) [XHost]

theorem nf_meets_codeK {k : Nat} (hk : XInfixAt nfCode k) {nd ndr : Nat} (hnd : 96 + ndr ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hr : (rfvK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) :
    (ctorNfKC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entryK T hk (by omega) ha x R ra t
      | .loop vs σi xi φi fw dsw => r_loopK T hk hnd hr x R ra t vs σi xi φi fw dsw
      | .ty vs σi xi φi fw dsw => r_tyK T hk hnd hr x R ra t vs σi xi φi fw dsw)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

/-- **`ib_nest_ctor_nf` meets its KEEP-ENV contract.** The code the reader reads from the pinned text
`ib_nest_state.s`, placed anywhere in any host program, meets `ctorNfKC T nd`
(`ctorNfC T nd` whose post also keeps the environment's image), relative to `ibAllocC` at
`ib_alloc` and `rfvK T ndr` at `ib_replace_fvars`, with
`96 + ndr ≤ nd`. -/
theorem ib_nest_ctor_nf_meets_keep {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k) (T : TierI)
    {nd ndr : Nat} (hnd : 96 + ndr ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hr : (rfvK T ndr).Meets 0 (Kraken.Labels.label! "ib_replace_fvars")) :
    (ctorNfKC T nd).Meets 0 (Kraken.Labels.label! "ib_nest_ctor_nf") := by
  have h : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k := ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk
  rw [code_split] at h
  exact nf_meets_codeK T h.append_right.append_left hnd ha hr

end ConLecheX86.F2.Prove.F11.NestSt.CtorNf

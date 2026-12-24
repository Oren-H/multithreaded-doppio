import ConLecheX86.F2.Prove.F11.NestN.NctxRgE
import ConLecheX86.F2.Prove.F11.NestN.NctxRgL
import ConLecheX86.F2.Prove.F11.NestN.NctxRgT
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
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
import ConLecheX86.F2.Prove.F11.NestN.NctxJoin
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.F11.NestN.NctxModel
import ConLecheX86.F2.Prove.F11.NestN.NctxRegion
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.NestN.NctxCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive ShapeHdr MsIn AlA FlA shMembers shCtors)
open ConLecheX86.F2.Prove.F11.G2 (allocIC flagsAtG)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)
open ConLecheX86.F2.Prove.F11.NestN.NctxCode (code b0 b1 b2)

variable [XHost]

set_option maxRecDepth 20000

/-! ## The function -/

section Stated

variable (T : TierI)

/-- **`ib_block_nest_ctx` meets `ctxC`** on every host that holds the reader's code, at every placement. -/
theorem ib_block_nest_ctx_meets_code {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (n0 n1 n2 n3 n4 : Nat) (hn2 : n2 + 64 ≤ cStackSlack)
    (hn3 : n3 + 64 ≤ cStackSlack)
    (hal : (allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hop : (openPisIC T n1).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpl : (paramLevelsG T n2).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hfl : (flagsAtG T FA n3).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hho : (ConLecheX86.F2.Prove.F11.Nest.holesC T n4).Meets 0 (Kraken.Labels.label! "ib_nest_holes")) :
    (ctxC T FA (max n0 (max n1 (max n2 (max n3 n4))))).Meets 0
      (Kraken.Labels.label! "ib_block_nest_ctx") := by
  intro a R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hali, hdf, -⟩ := hcall
  exact (cuts2 T FA _ a R ra t).runs_label
    (fun
      | .entry => r_entry T hk FA n0 n1 n2 n3 n4 hal a R ra t
      | .lists g => r_lists T hk FA n0 n1 n2 n3 n4 a R ra t g
      | .listed g => r_listed T hk FA n0 n1 n2 n3 n4 hn2 hn3 hop hpl hfl hho a R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hali, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- **`ib_block_nest_ctx`, the pinned text**: the code the reader reads from
it, placed anywhere in any host program, meets `ctxC`. -/
theorem ib_block_nest_ctx_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_block_nest_ctx k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (n0 n1 n2 n3 n4 : Nat) (hn2 : n2 + 64 ≤ cStackSlack)
    (hn3 : n3 + 64 ≤ cStackSlack)
    (hal : (allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hop : (openPisIC T n1).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpl : (paramLevelsG T n2).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hfl : (flagsAtG T FA n3).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hho : (ConLecheX86.F2.Prove.F11.Nest.holesC T n4).Meets 0 (Kraken.Labels.label! "ib_nest_holes")) :
    (ctxC T FA (max n0 (max n1 (max n2 (max n3 n4))))).Meets 0
      (Kraken.Labels.label! "ib_block_nest_ctx") :=
  ib_block_nest_ctx_meets_code T (ConLecheX86.F2.Prove.F11.NestN.NctxCode.code_eq_text ▸ hk) FA n0 n1 n2 n3 n4 hn2 hn3 hal hop hpl hfl
    hho

theorem ctxC_mono_need (FA : RO → BitVec 64 → BlockShape → Prop) {nd nd' : Nat} {entry : Int64}
    (hle : nd ≤ nd') (h : (ctxC T FA nd).Meets 0 entry) : (ctxC T FA nd').Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩ := hargs
  refine h a R ra t hcall ⟨h14, h15, hregs, hrep, hφ, hlim, ?_, hroom⟩ hacc hstk
  show a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat
  have : a.lo.toNat + (48 + nd') ≤ t.regs.rsp.toBitVec.toNat := hneed
  omega

theorem ib_block_nest_ctx_meets_room {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_block_nest_ctx k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd n0 n1 n2 n3 n4 : Nat)
    (hjoin : max n0 (max n1 (max n2 (max n3 n4))) ≤ nd)
    (hn2 : n2 + 64 ≤ cStackSlack) (hn3 : n3 + 64 ≤ cStackSlack)
    (hal : (allocIC T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hop : (openPisIC T n1).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpl : (paramLevelsG T n2).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hfl : (flagsAtG T FA n3).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hho : (ConLecheX86.F2.Prove.F11.Nest.holesC T n4).Meets 0 (Kraken.Labels.label! "ib_nest_holes")) :
    (ctxC T FA nd).Meets 0 (Kraken.Labels.label! "ib_block_nest_ctx") :=
  ctxC_mono_need T FA hjoin
    (ib_block_nest_ctx_meets T hk FA n0 n1 n2 n3 n4 hn2 hn3 hal hop hpl hfl hho)

end Stated

end ConLecheX86.F2.Prove.F11.NestN.Nctx

import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F11.DreadSlotsEntry
import ConLecheX86.F2.Prove.F11.DreadSlotsLoop
import ConLecheX86.F2.Prove.F11.DreadSlotsPr
import ConLecheX86.F2.Prove.F11.DreadSlotsMs
import ConLecheX86.F2.Prove.F11.DreadSlotsFill
import ConLecheX86.F2.Prove.F11.DreadSlotsNext
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Code.IbClassReadSlots
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DreadSlotsEntry
import ConLecheX86.Prove.F11.DreadSlotsLoop
import ConLecheX86.Prove.F11.DreadSlotsPr
import ConLecheX86.Prove.F11.DreadSlotsMs
import ConLecheX86.Prove.F11.DreadSlotsFill
import ConLecheX86.Prove.F11.DreadSlotsNext

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove.F11.Dread.SlotsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread

variable (T : TierI) [XHost]

/-- **`ib_class_read_slots` meets `slotsC T nd`**, when its callees meet their contracts: the code the reader
reads from the pinned text of `ib_class_read_minor.s`, placed anywhere in any host program. -/
theorem ib_class_read_slots_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.ib_class_read_slots k)
    (L : F2.Prove.F11.Leaf.EnvLink T.V)
    {nm ni nf nd : Nat} (hnm : nm + 144 ≤ nd) (hni : ni + 144 ≤ nd) (hnf : nf + 144 ≤ nd)
    (hmi : (minorC T nm).Meets 0 (Kraken.Labels.label! "ib_class_read_minor"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hef : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hmf : (F2.Prove.F11.Leaf.mkFVarIK T nf).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hin : (inst1C T ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc")) :
    (slotsC T nd).Meets 0 (Kraken.Labels.label! "ib_class_read_slots") := by
  have hc := F2.Prove.F11.Code.IbClassReadSlots.code_eq_text ▸ hk
  have hnd : 144 ≤ nd := by omega
  intro a R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨h16, hdf, _⟩ := hcall
  exact (cuts T nd a R ra t).runs_label
    (fun
      | .entry => r_entry T hc hnd hal a R ra t
      | .loop i g => r_loop T hc hnd a R ra t i g
      | .pr i dom body h g => r_pr T hc hnd hnm hmi a R ra t i dom body h g
      | .lb i dom body h g => r_lb T hc hnd hsl a R ra t i dom body h g
      | .ms i dom body mdom nm' us q g => r_ms T hc hnd L hef a R ra t i dom body mdom nm' us q g
      | .npc i dom body mdom nm' us npc g => r_npc T hc hnd hal hsf a R ra t i dom body mdom nm' us npc g
      | .filled i dom body mdom nm' us npc g => r_filled T hc hnd a R ra t i dom body mdom nm' us npc g
      | .next i dom body g => r_next T hc hnd hnf hni hmf hin a R ra t i dom body g
      | .none σ x φ top g => r_none T hc hnd a R ra t σ x φ top g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, h16, hargs, hacc, hstk⟩ hmem

end ConLecheX86.F2.Prove.F11.Dread.SlotsProof

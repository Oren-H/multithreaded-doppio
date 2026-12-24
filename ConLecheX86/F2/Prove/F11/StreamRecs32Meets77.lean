import ConLecheX86.F2.Prove.F11.StreamRecs3277
import ConLecheX86.F2.Prove.F11.StreamRecs32Loop92
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.StreamRecsCheckText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecs32Meets
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.StreamRecsCheckCode (code code_eq_text)
open ConLecheX86.F2.Prove.F11.StreamRecs3277 (recs32_meets_of_loop oldArgs)

variable [XHost] (T : TierI) (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)

/-- **`ib_stream_recs_check` meets its contract at the u32 chunks.** The code read from the pinned text of
`ib_stream_recs_check`, placed anywhere in any host program, meets `recsCheckIC32 T FR32 nd`
whenever the code at `ib_stream_rules_shape`, `ib_stream_nested_ok`, `ib_rec_ty_check` and
`ib_stream_rules_check` meets `StreamRulesShape.rsC`, `nestedOkIC32 T FR32 nn`, `recTyIC T nt` and
`rulesCheckIC T nr`, and `FR32` is kept when the store grows. -/
theorem ib_stream_recs_check_meets32 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_stream_recs_check k) (nd nn nt nr : Nat)
    (hnd : 64 + nn ≤ nd ∧ 64 + nt ≤ nd ∧ 64 + nr ≤ nd)
    (hS : StreamRulesShape.rsC.Meets 0 (Kraken.Labels.label! "ib_stream_rules_shape"))
    (hN : (nestedOkIC32 T FR32 nn).Meets 0 (Kraken.Labels.label! "ib_stream_nested_ok"))
    (hT : (recTyIC T nt).Meets 0 (Kraken.Labels.label! "ib_rec_ty_check"))
    (hR : (rulesCheckIC T nr).Meets 0 (Kraken.Labels.label! "ib_stream_rules_check"))
    (hFR : ∀ st st' R R32 m M n, st.Ext st' → FR32 st R R32 m M n → FR32 st' R R32 m M n) :
    (recsCheckIC32 T FR32 nd).Meets 0 (Kraken.Labels.label! "ib_stream_recs_check") :=
  have hk2 : XInfixAt code k := by
    rw [code_eq_text, ← ConLecheX86.F2.Prove.F11.StreamRecsCheck.code_f2]; exact hk
  recs32_meets_of_loop T FR32 hk2 nd nr ⟨by have := hnd.1; omega, hnd.2.2⟩ hR
    (fun x shw ow hrin hro R ra t g =>
      ConLecheX86.F2.Prove.F11.StreamRecs32Loop.r_loop32 T FR32 hk2 nd nn nt ⟨hnd.1, hnd.2.1⟩ hS hN hT hFR shw ow
        (oldArgs T x) hrin x.a.R32 hro R ra t g)

end ConLecheX86.F2.Prove.F11.StreamRecs32Meets

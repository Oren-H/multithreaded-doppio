import ConLecheX86Text.Version26
import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Placed3.Tied
import ConLecheX86.F2.Compose.TierF11M
import ConLecheX86.F2.Prove.F11.G0.Alloc
import ConLecheX86.F2.Prove.F11.Nest.GrowGroupKC
import ConLecheX86.Hand.F2.Compose.TierF11MR

open Kraken.X64

open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Closed.NestHggC3M

theorem nest_hgg_c3M {ro : Program}
    (ib_nest_grow_group_meetsK : ∀ [XHost] {k : Nat}
      (_hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_group k) (T : ConLecheX86.F2.Prove.F11.TierI)
      (mode : ConLeche.CheckMode) (nd dI : Nat) (_hnd : 112 + dI ≤ nd)
      (_hal : ConLecheX86.Prove.F11.ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
      (_hit : (ConLecheX86.F2.Prove.F11.Nest.instTypeKC T mode dI).Meets 0
        (Kraken.Labels.label! "ib_nest_inst_type")),
      (ConLecheX86.F2.Prove.F11.Nest.growGroupKC T mode nd).Meets 0
        (Kraken.Labels.label! "ib_nest_grow_group"))
    [XHost] [HostOf ConLecheX86.Text.Version26.code ro] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    (V : ConLecheX86.F2.Compose.Views)
    (nd dI : Nat) (hnd : 112 + dI ≤ nd)
    (hit : ∀ m : ConLeche.CheckMode,
      (ConLecheX86.F2.Prove.F11.Nest.instTypeKC (ConLecheX86.F2.Compose.TierM.tierOfMR M V) m dI).Meets 0
        (Kraken.Labels.label! "ib_nest_inst_type")) :
    ∀ m : ConLeche.CheckMode,
      (ConLecheX86.F2.Prove.F11.Nest.growGroupKC
        (ConLecheX86.F2.Compose.TierM.tierOfMR M V) m nd).Meets 0
        (Kraken.Labels.label! "ib_nest_grow_group") := by
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11Nest2_ib_nest_group
  obtain ⟨_, ha⟩ := HostOf.placed (ro := ro) ConLecheX86.F2.Compose.Placed3.inf3t_F11G0_1_ib_alloc
  exact fun m => ib_nest_grow_group_meetsK hk
    (ConLecheX86.F2.Compose.TierM.tierOfMR M V) m nd dI hnd
    (ConLecheX86.F2.Prove.F11.G0.Alloc.ib_alloc_meets_f2 ha) (hit m)

end ConLecheX86.F2.Compose.Closed.NestHggC3M

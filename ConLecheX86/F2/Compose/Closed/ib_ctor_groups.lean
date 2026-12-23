import ConLecheX86Text.F2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Compose.Closed.ib_alloc
import ConLecheX86.F2.Compose.Closed.ib_strip_pis_body
import ConLecheX86.F2.Prove.F11.Blk.CtorGroups

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Closed

theorem ib_ctor_groups_closed [XHost] {code ro : Program} [ConLecheX86.Compose.HostOf code ro]
    (P_ib_alloc : ConLecheX86.Text.F2.fn.ib_alloc <:+: code)
    (P_ib_strip_pis : ConLecheX86.Text.F2.fn.ib_strip_pis <:+: code) (σ : Type)
    [ConLecheX86.Model.Ind.IndCtx σ] {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_ctor_groups k) :
    (ConLecheX86.F2.Prove.F11.Blk.ctorGroupsC σ).Meets 0 (Kraken.Labels.label! "ib_ctor_groups") := by
  obtain ⟨_, h_al⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_ib_alloc
  exact ConLecheX86.F2.Prove.F11.Blk.ib_ctor_groups_meets (σ := σ) hk (ib_alloc_closed h_al)
    (ib_strip_pis_body_closed (ro := ro) P_ib_strip_pis σ)

end ConLecheX86.F2.Compose.Closed

import ConLecheX86.Compose.BelowTop.HCB
import ConLecheX86.Compose.BelowTop.TailX
import ConLecheX86.Prove.F11.BelowKeep.Drv.StreamRecCheckDeclKeep

open Kraken.X64

set_option autoImplicit false

open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.DKA

namespace ConLecheX86.Compose.BelowTop.DeclStep

section
variable [XHost]

/-- **The block check extends the store at `T0`**, with no hypothesis. -/
theorem hCB :
    ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (block : List CInfoH) (p : BlockShape),
      DKX (@checkBlockDelta RState (T0).I mode fe block p) :=
  hCB_t (fun mode block q Q =>
    ConLecheX86.Compose.BelowTop.TailX.dkx_checkBlockTail_sr T0 hT0
      (fun mode fe rc g => ConLecheX86.Prove.F11.BelowKeep.Drv.StreamRecKeep.dkx_streamRecCheck T0 hT0 mode fe rc g)
      mode block q Q)

theorem declStep_below_stOK
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} {r : (ConLecheX86.Model.theCheckerM3R rd room cap preB).Rec}
    {s s' : ConLecheX86.Prove.F9.IfaceWhole.St} (hok : StOK s.rs.store)
    (h : ConLecheX86.Model.declStep (ConLecheX86.Model.theCheckerM3R rd room cap preB) r s = .ok ((), s')) :
    StOK s'.rs.store ∧ (∀ g : Handle, g < s.rs.store.top → s'.rs.store.nodes[g]? = s.rs.store.nodes[g]?) ∧
      s.rs.store.top ≤ s'.rs.store.top :=
  declStep_below_stOK_cb hCB hok h

end

end ConLecheX86.Compose.BelowTop.DeclStep

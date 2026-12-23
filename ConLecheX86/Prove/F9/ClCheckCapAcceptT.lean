import ConLecheX86.Prove.F9.ClCheckCapSmall
import ConLecheX86.Prove.F9.FoldFLink
import ConLecheX86.Prove.F9.RetopLink

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Link
open ConLecheX86.Prove.F9.IfaceWhole (St Outer IfaceWholeLaws)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F9.Decl.Cap16Fold (ViewKeep LvStep FlushKeep acceptT_of_links)

namespace ConLecheX86.Prove.F9.ClCheckCap

/-- The working model's boundary invariant at a whole-view state (`theViews`' `Inv`). -/
abbrev InvW (σ : St) : Prop := ∃ P, BInv (knotCore m3Bodies) KOKL σ P

/-- The environment a whole-view state's table decodes to (`theViews`' `envOf`). -/
abbrev envW (σ : St) : Env := (σ.env.decode σ.core.store).getD Env.empty

/-- **The semantic part of the flush relation**: from the
boundary invariant, the state after has the boundary invariant, the same environment decode and the same pins. -/
def FlSemW (σ σ' : St) : Prop := InvW σ → InvW σ' ∧ envW σ' = envW σ ∧ σ'.pins = σ.pins

section
variable [XHost] (M : LMap) (O : Outer) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
  {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)

variable {M O L}

end

end ConLecheX86.Prove.F9.ClCheckCap

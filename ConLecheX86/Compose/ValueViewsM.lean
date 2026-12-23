import ConLecheX86.Compose.Views
import ConLecheX86.Compose.OuterCap
import ConLecheX86.Compose.OuterF11
import ConLecheX86.Compose.OuterF11M
import ConLecheX86.Compose.OuterFront
import ConLecheX86.Compose.ValuePrelude
import ConLecheX86.Prove.View.WholeLaws
import ConLecheX86.Prove.F1.Lines
import ConLecheX86.M1.Layout
import ConLecheX86.Prove.F9.ClPartsELM
import ConLecheX86.Prove.F0.LayoutFactsM
import ConLecheX86.Prove.F9.IfaceWholeM

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F0.LayoutMap (LMap full ofL full_is)
open ConLecheX86.Prove.F9.ClCheck (Lof)
open ConLecheX86.Prove.F9.ClCheck.ELM (mapOf ElOK mapOf_is mapOf_full)

namespace ConLecheX86.Compose.ValueM

/-! ## At a map -/

def outerAt [XHost] (M : LMap) (Lw : Nat) : ConLecheX86.Prove.F9.IfaceWhole.Outer :=
  ConLecheX86.Compose.OuterCap.theOuterCM (ConLecheX86.Compose.OuterF11M.outer M)
    ConLecheX86.Compose.OuterFront.outer M Lw

/-- **The composition's views at a map** (a DEFINITION; every field has a value): `theViews`' reader, room test,
prelude bytes and laws, with the map's room and the outer part with the cap words. -/
noncomputable def viewsAt (M : LMap) (Lw : Nat) (hM : M.Is Lw) : Views where
  rd := ConLecheX86.Prove.F1.Lines.rdSpec
  room := fun _ _ => true
  cap := M.arenaLimit
  preB := ⟨⟨ConLecheX86.Prove.F1.bytesU ConLecheX86.Compose.Value.prelude3⟩⟩
  hrd := ConLecheX86.Prove.F1.Lines.rdSpec_sound
  hcap1 := hM.limit_range.1
  hcap2 := hM.limit_range.2
  WL := ConLecheX86.Prove.View.wholeLaws
  O := outerAt M Lw

/-- **The declaration interface at a map**: `IfaceWholeM.ifaceWhole` at the map, the view's outer part and its
model laws. -/
noncomputable def imAt [XHost] (M : LMap) (Lw : Nat) (hM : M.Is Lw) : ConLecheX86.Prove.F9.Decl.Iface :=
  ConLecheX86.Prove.F9.IfaceWholeM.ifaceWhole M (viewsAt M Lw hM).O (viewsAt M Lw hM).L

/-! ## Per call -/

/-! ## At the full map, for no call -/

end ConLecheX86.Compose.ValueM

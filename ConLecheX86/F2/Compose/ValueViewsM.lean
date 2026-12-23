import ConLecheX86.F2.Compose.ValuePrelude
import ConLecheX86.Compose.ValueViewsM
import ConLecheX86.F2.Compose.Views
import ConLecheX86.F2.Compose.OuterCap
import ConLecheX86.F2.Compose.OuterF11M
import ConLecheX86.F2.Compose.OuterFront
import ConLecheX86.F2.Prove.F0.LayoutFactsM
import ConLecheX86.F2.Prove.F9.ClPartsELM
import ConLecheX86.F2.Prove.F9.IfaceWholeM
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.F0.LayoutSpecM
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeMR

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full ofL full_is)
open ConLecheX86.Prove.F9.ClCheck (Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf ElOK mapOf_is mapOf_full)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.ValueM

/-- **The outer part at a map**, at side-table limits `L2`. -/
def outerAt [XHost] (L2 : Lim2) (M : LMap) (Lw : Nat) : ConLecheX86.F2.Prove.F9.IfaceWhole.Outer L2 :=
  ConLecheX86.F2.Compose.OuterCap.theOuterCM (L2 := L2) (ConLecheX86.F2.Compose.OuterF11M.outer M)
    ConLecheX86.F2.Compose.OuterFront.outer M Lw

/-- **The composition's views at a map and an input length.** -/
noncomputable def viewsAt (M : LMap) (Lw : Nat) (hM : M.Is Lw) (n : Nat) : ConLecheX86.F2.Compose.Views where
  L2 := M.lim2 n
  rd := ConLecheX86.Link.Renum.rdRen
  room := fun _ _ => true
  cap := M.arenaLimit
  preB := ⟨⟨ConLecheX86.Prove.F1.bytesU ConLecheX86.F2.Compose.Value.prelude3⟩⟩
  hrd := ConLecheX86.Link.Renum.rdRen_links
  hcap1 := hM.limit_range.1
  hcap2 := hM.limit_range.2
  WL := ConLecheX86.F2.Prove.View.wholeLaws (M.lim2 n)
  O := outerAt (M.lim2 n) M Lw

/-- **The declaration interface at a map and an input length.** -/
noncomputable def imAt [XHost] (M : LMap) (Lw : Nat) (hM : M.Is Lw) (n : Nat) : ConLecheX86.Prove.F9.Decl.Iface :=
  ConLecheX86.F2.Prove.F9.IfaceWholeM.ifaceWholeR M (viewsAt M Lw hM n).O (viewsAt M Lw hM n).LR

end ConLecheX86.F2.Compose.ValueM

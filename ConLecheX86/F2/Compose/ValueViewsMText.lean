import ConLecheX86.F2.Compose.ValueViewsM
import ConLecheX86.F2.Compose.ValuePreludeText

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap full ofL full_is)
open ConLecheX86.Prove.F9.ClCheck (Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf ElOK mapOf_is)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Compose.ValueM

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

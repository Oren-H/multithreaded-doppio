import ConLecheX86.F2.Prove.F0.LayoutJoinM
import ConLecheX86Text.Version26

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.F2.Model.Layout
open ConLecheX86.Prove.F0.Layout (at' nb xOf logOf cellsAt hotLimit)
open ConLecheX86.F2.Prove.F0.LayoutMap
open ConLecheX86.F2.Prove.F0.LayoutM (lgT2M lgT1M limOf)
open ConLecheX86.Prove.F0.LayoutM (lgAppM)
open ConLecheX86.F2.Prove.F0.LayoutCapM
open ConLecheX86.Hand.Prove.F0.MemoLayout (lgInstM)
open ConLecheX86.F2.Prove.F0.TappLimit (tappLimit)
open ConLecheX86.Hand.Prove.F0.LxLayout (lxWordsM)
open ConLecheX86.Hand.Prove.F0.BindIdx (bindWordsM)
open ConLecheX86.Hand.Prove.F0.PwmWords (pwmWordsM)
open ConLecheX86.Hand.Prove.F0.AskWords (askWordsM)

namespace ConLecheX86.F2.Prove.F0.LayoutJoinM

/-- **The row's real obligation**: the text's `entry_layout` meets the contract. -/
def EntryLayoutJoinMeets [XHost] : Prop :=
  ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version26.fn.entry_layout k →
    entryLayoutJoinC.Meets 0 (Kraken.Labels.label! "entry_layout")

end ConLecheX86.F2.Prove.F0.LayoutJoinM

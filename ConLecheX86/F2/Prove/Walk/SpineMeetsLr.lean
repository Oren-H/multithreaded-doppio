import ConLecheX86.F2.Prove.Walk.LrB
import ConLecheX86.F2.Prove.Walk.LrQt
import ConLecheX86.F2.Prove.Walk.LrQs
import ConLecheX86.F2.Prove.Walk.SpinePlaced
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable {V : Tables2} {Λ : LvSide} [XHost]

theorem B.silentS_of {dm : Nat} (cal : B.CalleesL V Λ dm) (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm) : B.SilentS V Λ dm :=
  let ⟨_, hs⟩ := cal.spine
  let ⟨_, _, _, _, p⟩ := SpineCode.placed hs
  fun _ hb => B.S.lrGoS_meets_at p.s cal hsl hb

theorem silentT_of {dm : Nat} (cal : CalleesL V Λ dm) (calB : B.CalleesL V Λ dm) (hsl : ConLecheX86.Prove.F7.cStackSlack ≤ 48 + dm)
    (hb : ∀ dd, Whole.MeetsW (B.lrGoBC V Λ dm dd) (lrX dd) dd (Kraken.Labels.label! "inst_lr_go_b")) : SilentT V Λ dm :=
  let ⟨_, hs⟩ := cal.spine
  let ⟨_, _, _, _, p⟩ := SpineCode.placed hs
  fun dd hl => T.lrGoT_meets_at p.t cal hsl hl (B.silentS_of calB hsl dd fun dd' _ => hb dd')

end ConLecheX86.F2.Prove.Walk.Lr

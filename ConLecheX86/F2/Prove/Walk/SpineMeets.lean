import ConLecheX86.F2.Prove.Walk.WnG
import ConLecheX86.F2.Prove.Walk.WnQ
import ConLecheX86.F2.Prove.Walk.SpinePlaced
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

theorem silentR_of {V : Tables2} {m : Nat} (cal : CalleesM V m) : B.SilentR V m :=
  let ⟨_, hs⟩ := cal.spine
  let ⟨_, _, _, _, p⟩ := SpineCode.placed hs
  fun _ hb => B.R.goR_meets cal hb p.r

theorem silentQ_of {V : Tables2} {m : Nat} (cal : CalleesM V m) (hlt : classRoom m < 2 ^ 64)
    (hb : ∀ dd, ConLecheX86.F2.Prove.Walk.Whole.MeetsW (B.goBC V m dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_b")) : SilentQ V (classRoom m) :=
  let ⟨_, hs⟩ := cal.spine
  let ⟨_, _, _, _, p⟩ := SpineCode.placed hs
  fun dd hn => Q.goQ_meets (Nat.le_refl _) (callees_up cal (by unfold classRoom; lia) hlt) hn (silentR_of cal dd fun dd' _ => hb dd') p.q

end ConLecheX86.F2.Prove.Walk.GoN

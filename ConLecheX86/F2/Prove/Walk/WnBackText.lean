import ConLecheX86.F2.Prove.Walk.WnGText
import ConLecheX86.F2.Prove.Walk.WnClear
import ConLecheX86.F2.Prove.Walk.WkClear
import ConLecheX86.F2.Prove.Walk.WkBackN

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Hand.Kept.WkTab (doorT)
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN

variable [XHost]

theorem wkClear_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) :
    ConLecheX86.F2.Prove.Walk.Wn.clearC.Meets 16 (Kraken.Labels.label! "wk_clear") :=
  let ⟨_, _, _, _, _, hkz⟩ := wn_infix hk
  let ⟨_, hw⟩ := cal.wk
  let ⟨_, _, _, _, _, _, q⟩ := WkCode.placed hw
  ConLecheX86.F2.Prove.Walk.Wn.turn_meets q.clear (ConLecheX86.F2.Prove.Walk.Wn.clear_meets hkz cal.zero)

theorem walkN_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (en : BitVec 32) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Wn.goDC (doorT V en) en (classRoom m) dd).Meets dd (Kraken.Labels.label! "wk_walk_n") :=
  let ⟨_, hb⟩ := cal.back
  walkN_meets_text cal hk dd (ConLecheX86.F2.Prove.Walk.Wn.wkBackN_meets hb (wkClear_text cal hk) (by have := cal.dm_ge; unfold classRoom; lia) (wasN_meets_text cal hk) en dd)

end ConLecheX86.F2.Prove.Walk.GoN

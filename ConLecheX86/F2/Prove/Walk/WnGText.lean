import ConLecheX86.F2.Prove.Walk.WnG
import ConLecheX86.F2.Prove.Walk.GoText
import ConLecheX86.F2.Prove.Walk.WkWalk
import ConLecheX86.Hand.Memo.WkLook
import ConLecheX86.F2.Prove.Walk.SpineMeets
import ConLecheX86.Hand.Memo.WkAsk
import ConLecheX86.F2.Prove.Walk.WasN

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Hand.Kept.WkTab (doorT)
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- **`inst_rev_go_b` at every placement of `inst_rev_m.s`**: `inst_lr_go_b` calls it. -/
theorem goBC_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (dd : Nat) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (B.goBC V m dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_b") := by
  obtain ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
  obtain ⟨_, hw⟩ := cal.wk
  obtain ⟨_, _, _, _, _, _, q⟩ := WkCode.placed hw
  exact B.goB_meets cal (older cal cal.dm_ge h.old h.m h.p) (silentR_of cal) (Wn.Look.look_runs q.look) h.b q.b dd

/-- **`inst_rev_go_n` at every placement of `inst_rev_m.s`**: the makers' room `m` and 14 levels of `inst_rev_go_b` below it. -/
theorem goRC_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (dd : Nat) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (goRC V (classRoom m) dd) (Back dd) dd (Kraken.Labels.label! "inst_rev_go_n") := by
  rcases Nat.lt_or_ge (classRoom m) (2 ^ 64) with hlt | hlt
  · obtain ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
    obtain ⟨_, hw⟩ := cal.wk
    obtain ⟨_, _, _, _, _, _, q⟩ := WkCode.placed hw
    obtain ⟨_, hd⟩ := cal.deep
    obtain ⟨_, _, _, _, _, _, _, r⟩ := WkDeepCode.placed hd
    exact goRC_meets cal (silentQ_of cal hlt fun dd' => goBC_meets_text cal hk dd') (silentR_of cal) (Wn.Look.look_runs q.look) (Wn.Look.Ask.ask_looks r.ask) (Nat.le_refl _) hlt h.n h.b h.old h.m h.p q.n q.b r.goD r.point dd
  · intro x _ _ _ _ hargs
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩, -⟩ := hargs
    have := x.lim.isLt
    lia

/-- **The same in the caller's shape.** -/
theorem goNC_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (dd : Nat) :
    ConLecheX86.F2.Prove.Walk.Whole.MeetsW (ConLecheX86.F2.Prove.Walk.Wn.goNC V (classRoom m) dd) (BackN dd) dd (Kraken.Labels.label! "inst_rev_go_n") := goNC_of (goRC_meets_text cal hk dd)

theorem goRCWas_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (dd : Nat) :
    (Was.goRC V (classRoom m) dd).Meets dd (Kraken.Labels.label! "inst_rev_was_n") := by
  rcases Nat.lt_or_ge (classRoom m) (2 ^ 64) with hlt | hlt
  · obtain ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
    obtain ⟨_, hw⟩ := cal.was
    obtain ⟨_, _, _, _, _, _, q⟩ := WasCode.placed hw
    exact Was.goRC_meets cal (Nat.le_refl _) hlt q.goN q.goB h.old h.m h.p dd
  · intro x _ _ _ _ hargs
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩, -⟩ := hargs
    have := x.lim.isLt
    lia

theorem goBCWas_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (dd : Nat) :
    (Was.B.goBC V m dd).Meets dd (Kraken.Labels.label! "inst_rev_was_b") := by
  obtain ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
  obtain ⟨_, hw⟩ := cal.was
  obtain ⟨_, _, _, _, _, _, q⟩ := WasCode.placed hw
  exact Was.B.goB_meets cal (older cal cal.dm_ge h.old h.m h.p) q.goB dd

theorem wasN_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Wn.goWC V (classRoom m) dd).Meets dd (Kraken.Labels.label! "inst_rev_was_n") := Was.goWC_of (goRCWas_meets_text cal hk dd)

theorem walkN_meets_text {V : Tables2} {en : BitVec 32} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version37.fn.inst_rev_m k) (dd : Nat)
    (hback : ConLecheX86.F2.Prove.Walk.Wn.WkBackN V en (classRoom m) dd) :
    (ConLecheX86.F2.Prove.Walk.Wn.goDC (doorT V en) en (classRoom m) dd).Meets dd (Kraken.Labels.label! "wk_walk_n") :=
  let ⟨_, hd⟩ := cal.deep
  let ⟨_, _, _, _, _, _, _, q⟩ := WkDeepCode.placed hd
  ConLecheX86.F2.Prove.Walk.Wn.walkN_meets q.walkN (goNC_meets_text cal hk dd) (wasN_meets_text cal hk dd) hback

end ConLecheX86.F2.Prove.Walk.GoN

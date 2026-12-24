import ConLecheX86.F2.Prove.Walk.WnG
import ConLecheX86.F2.Prove.Walk.GoText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

/-- **`inst_rev_go_n` at every placement of `inst_rev_m.s`**: the makers' room `m` and 14 levels of `inst_rev_go_b` below it. -/
theorem goRC_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k) (dd : Nat) :
    (goRC V (classRoom m) dd).Meets dd (Kraken.Labels.label! "inst_rev_go_n") := by
  rcases Nat.lt_or_ge (classRoom m) (2 ^ 64) with hlt | hlt
  · obtain ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
    exact goRC_meets cal (Nat.le_refl _) hlt h.n h.b h.old h.m h.p dd
  · intro x _ _ _ _ hargs
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩, -⟩ := hargs
    have := x.lim.isLt
    omega

/-- **`inst_rev_go_b` at every placement of `inst_rev_m.s`**: `inst_lr_go_b` calls it. -/
theorem goBC_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k) (dd : Nat) :
    (B.goBC V m dd).Meets dd (Kraken.Labels.label! "inst_rev_go_b") := by
  obtain ⟨_, _, _, _, _, _, h⟩ := walks_placed hk
  exact B.goB_meets cal (older cal cal.dm_ge h.old h.m h.p) h.b dd

/-- **The same in the caller's shape.** -/
theorem goNC_meets_text {V : Tables2} {m : Nat} (cal : CalleesM V m) {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version26.fn.inst_rev_m k) (dd : Nat) :
    (ConLecheX86.F2.Prove.Walk.Wn.goNC V (classRoom m) dd).Meets dd (Kraken.Labels.label! "inst_rev_go_n") := goNC_of (goRC_meets_text cal hk dd)

end ConLecheX86.F2.Prove.Walk.GoN

import ConLecheX86.F2.Prove.Head.RunC
import ConLecheX86.F2.Prove.Head.RoundLow

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}

/-- **Fewer than 262,144 units**: the contract at every such bound. -/
theorem wm_run_low (wm : WMem (KView.withEnv W)) {k : Nat} (hk : XInfixAt code_wm_run k) {n m1 : Nat} (hm : m1 ≤ n + 1) (h1 : m1 < 262144) (hroom : RoomOK hs C) (nr : Nat) :
    (wmRunC L W K C nr n m1).Meets 0 (Kraken.Labels.label! "wm_run") :=
  wm_run_entry (wm := wm) hk (m := n) (Nat.le_refl n) hm
    (fun _ _ _ _ _ _ _ _ _ hend _ hφ _ _ h hmem => round_low hk hend h hmem (Nat.lt_of_le_of_lt (Nat.le_trans h.fuel hφ) h1)) hroom nr

/-- **The start**: no units at all. -/
theorem wm_run_base (wm : WMem (KView.withEnv W)) {k : Nat} (hk : XInfixAt code_wm_run k) {n : Nat} (hroom : RoomOK hs C) :
    (wmRunC L W K C 0 n 0).Meets 0 (Kraken.Labels.label! "wm_run") :=
  wm_run_low wm hk (Nat.zero_le _) (by decide) hroom 0

end ConLecheX86.F2.Prove.Head

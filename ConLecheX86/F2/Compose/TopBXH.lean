import ConLecheX86.F2.Compose.RetryDFA
import ConLecheX86.Hand.F2.Prove.F9.DeclStepCurR
import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.Compose.Supply.ArenaAt
import ConLecheX86.F2.Compose.TopBXP
import ConLecheX86.F2.FlushCone.Cap16.HtFrontAtGArms
import ConLecheX86.F2.Compose.Supply.TwinApplySmall
import ConLecheX86.F2.Compose.Supply.HtFullAt
import ConLecheX86.F2.Compose.Supply.AcceptIdAt
import ConLecheX86.F2.Compose.ValueFamilyFlushM
import ConLecheX86.F2.Prove.F0.EntryLayoutJoin
import ConLecheX86.Hand.Own.Top
import ConLecheX86.Hand.Own.PreludeBytes
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.F2.Prove.F0.EntryLayoutXText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK GrantAcc)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOutE)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F9.ClCheckCap (frontPure)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.F2.Compose.C (PartsF2 KeepCells)
open ConLecheX86.F2.Compose.Supply.HclImcMAt
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2 DeclFacts2At)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt capAt_range arenaWords_le)
open ConLecheX86.F2.Compose.Supply.TwinApply (LAt smallLawAtL fullLawAtL)
open ConLecheX86.F2.Compose.Supply.S5LawsAt (tiCMAt tiAtF)

namespace ConLecheX86.F2.Compose.TopB

open ConLecheX86.F2.Compose.Supply (FrSideM Hfr2M partsInOfDFA)

theorem twoStepF2_DFA_of
    (DF : ∀ [XHost] (a : CallArgs), DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : ∀ [XHost] (a : CallArgs), DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (hEL : ∀ [XHost], ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets)
    (fold : ∀ [XHost] [HostOf C R] (a : CallArgs),
      (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (LAt (fun a => DFA a) a)).Meets 0
        (Kraken.Labels.label! "drv_fold"))
    (F : ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 → FrSideM k0 k1)
    (hfr2 : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1), Hfr2M k0 k1 (F k0 k1 hc hr))
    (hretry : ConLecheX86.F2.Again.RetryS (fun k0 k1 _ _ _ hc hr =>
      (partsInOfDFA (fun a => DF a) (fun a => DFA a) hEL (fun a => fold a) (F k0 k1 hc hr) (hfr2 k0 k1 hc hr)).parts)) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_PIn (fun k0 k1 _ _ _ hc hr =>
    partsInOfDFA (fun a => DF a) (fun a => DFA a) hEL (fun a => fold a) (F k0 k1 hc hr) (hfr2 k0 k1 hc hr)) hretry

theorem twoStepF2_DFA
    (DF : ∀ [XHost] (a : CallArgs), DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : ∀ [XHost] (a : CallArgs), DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (hEL : ∀ [XHost], ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets)
    (fold : ∀ [XHost] [HostOf C R] (a : CallArgs),
      (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (LAt (fun a => DFA a) a)).Meets 0
        (Kraken.Labels.label! "drv_fold"))
    (F : ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 → FrSideM k0 k1)
    (hfr2 : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0) (hr : Code R k1), Hfr2M k0 k1 (F k0 k1 hc hr)) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_DFA_of DF DFA hEL fold F hfr2 (retry_DFA DF DFA hEL fold F hfr2)

/-- **B's instance from a proof under the 64-bit premise**: every two-step clause of B assumes
`System.Platform.numBits = 64`; without it they hold vacuously (closed text and labels as in `twoStepF2_of_links`). -/
theorem twoStepF2_of_imp64 (h : System.Platform.numBits = 64 → ConLecheX86.Hand.Own.Top.TwoStepF2Own) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own := by
  by_cases h64 : System.Platform.numBits = 64
  · exact h h64
  · exact ConLecheX86.Hand.Own.Top.twoStepOwn_of_G ConLecheX86.F2.Compose.f2_closed
      parse_entry_mem fold_entry_mem (fun h64' => absurd h64' h64)

theorem twoStepF2_E
    (DF : System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs), DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs),
      DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (fold : ∀ (h64 : System.Platform.numBits = 64) [XHost] [HostOf C R] (a : CallArgs),
      (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (LAt (fun a => DFA h64 a) a)).Meets 0
        (Kraken.Labels.label! "drv_fold"))
    (F : System.Platform.numBits = 64 → ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 →
      FrSideM k0 k1)
    (hfr2 : ∀ (h64 : System.Platform.numBits = 64) (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0)
      (hr : Code R k1), Hfr2M k0 k1 (F h64 k0 k1 hc hr)) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_of_imp64 fun h64 =>
    twoStepF2_DFA (DF h64) (DFA h64) @ConLecheX86.F2.Prove.F0.EntryLayoutX.entry_layout_x_join_meets (fold h64)
      (F h64) (hfr2 h64)

end ConLecheX86.F2.Compose.TopB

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

namespace ConLecheX86.F2.Compose.Supply

abbrev FrSideM [XHost] [HostOf C R] (k0 k1 : Nat) :=
  ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE C R (fun a => MMi a) ConLecheX86.F2.Compose.PinsM.ERec2
    k0 k1 (fun a => XtM a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))

def Hfr2M [XHost] [HostOf C R] (k0 k1 : Nat) (F : FrSideM k0 k1) : Prop :=
  ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc C R k0 k1 a → F.side.frC.res (F.side.frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    F.side.frC.post (F.side.frx a) e e' ∗ F.side.FrF a ⊢
      SupportedIn (RegionCell C R k0 k1 a)
          (FrontOutE (MMi a).I (ConLecheX86.F2.Compose.PinsM.ERec2 a) a.b a.pb (Wof a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
            XtM a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) ∗
        KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        anyHeap

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms in
noncomputable def partsInOfDFA [XHost] [HostOf C R] {k0 k1 : Nat}
    (DF : ∀ a : CallArgs, DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (DFA : ∀ a : CallArgs, DeclFacts2At (mapAtOf a).M ((mapAtOf a).M.lim2 a.b.size))
    (hEL : ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets)
    (fold : ∀ a : CallArgs,
      (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (LAt DFA a)).Meets 0
        (Kraken.Labels.label! "drv_fold"))
    (F : FrSideM k0 k1) (hfr2 : Hfr2M k0 k1 F) : PartsInM k0 k1 where
  hEL := hEL
  L := LAt DFA
  fold := fold
  F := F
  tier := armTierAt
  TierOk := armOkAt
  acceptT := fun a σ rs g0 σn gn hf hok hl hfold => by
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armTierAt_full h] at hl hfold
      exact ConLecheX86.F2.Compose.Supply.AcceptIdAt.acceptT_fullAt DF DFA a h σ rs g0 σn gn hf hl hfold
    · rw [armOkAt_small h] at hok
      rw [armTierAt_small h] at hl hfold
      exact ConLecheX86.Hand.Own.Claim.accPins_of_accOwnB ConLecheX86.Hand.Own.PreludeBytes.preludeText_bytes
        (ConLecheX86.F2.Prove.F9.FlushInst.acceptTAt_theFlushCMAt (mapAtOf a).M
        (ConLecheX86.F2.Compose.OuterF11M.outer (mapAtOf a).M) ConLecheX86.F2.Compose.OuterFront.outer
        (mapAtOf a).Lw (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR (DF a) (DFA a)
        ConLecheX86.Link.Renum.rdRen_links (capAt_range a).1 (capAt_range a).2 (arenaWords_le a)
        (ConLecheX86.F2.Link.initAt_store_eq ((mapAtOf a).M.lim2 a.b.size)
          (knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M)
        (ConLecheX86.F2.Link.initAt_initOKL ((mapAtOf a).M.lim2 a.b.size)
          (knotBodiesF2 ((mapAtOf a).M.lim2 a.b.size)) (mapAtOf a).M)
        a.b a.pb σ rs g0 σn gn hf hok hl hfold)
  TI := armTIAt tiCMAt tiAtF
  XtO := ConLecheX86.F2.Compose.Supply.S5LawsAt.roomZAt
  AI := ConLecheX86.F2.Compose.Supply.ArenaAt.armArenaAt
  hE := fun a σ g g1 rs hf hs hE => by
    rw [ConLecheX86.F2.Compose.Supply.ArenaAt.armArenaAt_Same a] at hs
    exact ConLecheX86.F2.Compose.Supply.ArenaAt.eRec2_same hf hs hE
  hAcc := fun a h hW => by
    rw [ConLecheX86.F2.Compose.Supply.ArenaAt.armArenaAt_n a]
    exact ConLecheX86.F2.Compose.Supply.ArenaAt.arena_wr h hW
  TL := armLawAt (LAt DFA) tiCMAt tiAtF (smallLawAtL DFA) (fullLawAtL DFA)
  hT := fun a q hq hE g' hg' => by
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armLawAt_GtR, armGtRAt_full (LAt DFA) tiCMAt tiAtF (smallLawAtL DFA) (fullLawAtL DFA) h] at hg'
      rw [armTierAt_full h]
      exact hT_fullAt (LAt DFA) (fun _ _ _ _ _ => rfl) a h q.σ0 g'
    · rw [armLawAt_GtR, armGtRAt_small (LAt DFA) tiCMAt tiAtF (smallLawAtL DFA) (fullLawAtL DFA) h] at hg'
      rw [armTierAt_small h]
      exact ConLecheX86.F2.Prove.Cap16.HtFrontAtGArms.hT_smallAt (LAt DFA) tiCMAt (smallLawAtL DFA)
        (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h) a h q hq hE.1.1 g' hg'
  hFp := fun a q hq hE => by
    rw [armLawAt_Fp]
    by_cases h : ConLecheX86.F2.Model.Layout.W_END ≤ (mapAtOf a).Lw
    · rw [armFpAt_full (LAt DFA) tiCMAt tiAtF (smallLawAtL DFA) (fullLawAtL DFA) h]
      exact trivial
    · rw [armFpAt_small (LAt DFA) tiCMAt tiAtF (smallLawAtL DFA) (fullLawAtL DFA) h]
      exact ConLecheX86.F2.Compose.FrPost.FrontEnvE.E_pads hE.1.1 (Nat.lt_of_not_le h) q.σ0 q.rs hq.1
  hfr2 := hfr2

end ConLecheX86.F2.Compose.Supply

namespace ConLecheX86.F2.Compose.TopB

open ConLecheX86.F2.Compose.Supply (FrSideM Hfr2M partsInOfDFA)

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
  twoStepF2_PIn (fun k0 k1 _ _ hc hr =>
    partsInOfDFA (fun a => DF a) (fun a => DFA a) hEL (fun a => fold a) (F k0 k1 hc hr) (hfr2 k0 k1 hc hr))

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
    twoStepF2_DFA (DF h64) (DFA h64) @ConLecheX86.F2.Prove.F0.LayoutJoin.entry_layout_join_meets (fold h64)
      (F h64) (hfr2 h64)

end ConLecheX86.F2.Compose.TopB

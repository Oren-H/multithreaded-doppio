import ConLecheX86.F2.Compose.TopBX
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.Hand.Own.Top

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
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)

namespace ConLecheX86.F2.Compose.Supply

/-- **The inputs of `partsF2M` at one host and placement**. -/
structure PartsInM [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] [HostOf C R] (k0 k1 : Nat) where
  hEL : ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets
  L : ∀ a, FlushI (MMi a).I
  fold : ∀ a, (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (L a)).Meets 0
    (Kraken.Labels.label! "drv_fold")
  F : ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE C R (fun a => MMi a) ConLecheX86.F2.Compose.PinsM.ERec2
    k0 k1 (fun a => XtM a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
  tier : ∀ a, (MMi a).I.P.St → (MMi a).I.P.St
  TierOk : ∀ a, (MMi a).I.P.St → Prop
  acceptT : ∀ a σ rs g0 σn gn, (MMi a).I.P.front a.b a.pb = .ok (σ, rs) → TierOk a σ →
    (∀ r ∈ rs, (L a).LiveF (tier a σ) g0 r) →
    ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (MMi a).I (L a).Fl (tier a σ) g0 rs σn gn → ConLecheX86.Hand.Own.Claim.AccPins a.b a.pb
  TI : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.TierI (MMi a).I
  XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (MMi a).I.P.St → (MMi a).I.G → SepProp
  AI : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.ArenaI (MMi a).I (TI a) (XtM a) (XtO a)
  hE : ∀ a σ g g1 rs, (MMi a).I.P.front a.b a.pb = .ok (σ, rs) → (AI a).Same σ g g1 →
    ConLecheX86.F2.Compose.PinsM.ERec2 a g → ConLecheX86.F2.Compose.PinsM.ERec2 a g1
  hAcc : ∀ a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a) →
    WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (AI a).n)
  TL : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.TierLaw (MMi a).I (TI a) (tier a) (TierOk a) (L a).LiveF
    (XtO a)
  hT : ∀ (a : CallArgs) (q : FrontGhost (MMi a).I),
    frontPure (MMi a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → ConLecheX86.F2.Compose.PinsM.ERec2 a q.g0 →
    ∀ g', (TL a).GtR (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.σ0 q.g0 g' →
    (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g' ⊢
      ⌜((L a).bnd (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g').small = 0 ∨
        (L a).Tiled (tier a q.σ0) g'⌝ ∗
        (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g'
  /-- the state that the fold starts from has the cursor at the arena's first node -/
  hcur : ∀ (a : CallArgs) σ rs, (MMi a).I.P.front a.b a.pb = .ok (σ, rs) → (MMi a).I.cur (tier a σ) = 2 ∧ ∀ g, (MMi a).I.CurOK (tier a σ) g
  hFp : ∀ (a : CallArgs) (q : FrontGhost (MMi a).I),
    frontPure (MMi a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
      (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → ConLecheX86.F2.Compose.PinsM.ERec2 a q.g0 →
    (TL a).Fp q.σ0 q.g0
  hfr2 : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc C R k0 k1 a → F.side.frC.res (F.side.frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    F.side.frC.post (F.side.frx a) e e' ∗ F.side.FrF a ⊢
      SupportedIn (RegionCell C R k0 k1 a)
          (ConLecheX86.F2.Entries.FrontOutQ (MMi a).I (ConLecheX86.F2.Compose.PinsM.ERec2Q a) a.b a.pb (Wof a)
            (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
            XtM a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) ∗
        KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
        anyHeap
  /-- the frame around `fr_main` holds the areas that are zero -/
  hz : ∀ a, F.side.FrF a ⊢ ConLecheX86.F2.Compose.FrPost.AreasZero.AreasZ a ∗ anyHeap
  /-- and the word 0 behind the copy's place -/
  hoff : ∀ a, F.side.FrF a ⊢ ((Wof a + 57741312#64) ↦₆₄ 0#64) ∗ anyHeap

/-- `partsF2M` at a bundle of its inputs. -/
noncomputable def PartsInM.parts [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] [HostOf C R] {k0 k1 : Nat} (p : PartsInM k0 k1) : PartsF2 C R k0 k1 :=
  partsF2M p.hEL k0 k1 p.L p.fold p.F p.tier p.TierOk p.acceptT p.TI p.XtO p.AI p.hE p.hAcc p.TL p.hT p.hcur p.hFp p.hfr2 p.hz p.hoff

end ConLecheX86.F2.Compose.Supply

namespace ConLecheX86.F2.Compose.TopB

theorem twoStepF2_PIn
    (Pin : ∀ (k0 k1 : Nat) [XHost] [HostOf C R] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code C k0 → Code R k1 →
      ConLecheX86.F2.Compose.Supply.PartsInM k0 k1)
    (hretry : ConLecheX86.F2.Again.RetryS fun k0 k1 _ _ _ hc hr => (Pin k0 k1 hc hr).parts) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_rec2S (fun k0 k1 _ _ _ hc hr => (Pin k0 k1 hc hr).parts)
    (fun _ _ _ _ _ _ _ => rfl) hretry

end ConLecheX86.F2.Compose.TopB

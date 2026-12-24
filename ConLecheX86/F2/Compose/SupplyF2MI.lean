import ConLecheX86.F2.Compose.Placed
import ConLecheX86.F2.Compose.SupplyF2
import ConLecheX86.F2.Compose.SupplyF2M
import ConLecheX86.Hand.Own.Claim

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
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

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

def XtM (a : CallArgs) (W B : BitVec 64) : SepProp :=
  ConLecheX86.F2.Prove.F9.ClCheckCap.topRoom (mapAtOf a).M W B

noncomputable def partsF2M (hEL : ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets) [HostOf C R]
    (k0 k1 : Nat)
    (L : ∀ a, FlushI (MMi a).I)
    (fold : ∀ a, (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (L a)).Meets 0
      (Kraken.Labels.label! "drv_fold"))
    (F : ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE C R (fun a => MMi a) ConLecheX86.F2.Compose.PinsM.ERec2
      k0 k1 (fun a => XtM a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)))
    (tier : ∀ a, (MMi a).I.P.St → (MMi a).I.P.St)
    (TierOk : ∀ a, (MMi a).I.P.St → Prop)
    (acceptT : ∀ a σ rs g0 σn gn, (MMi a).I.P.front a.b a.pb = .ok (σ, rs) → TierOk a σ →
      (∀ r ∈ rs, (L a).LiveF (tier a σ) g0 r) →
      ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (MMi a).I (L a).Fl (tier a σ) g0 rs σn gn → ConLecheX86.Hand.Own.Claim.AccPins a.b a.pb)
    (TI : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.TierI (MMi a).I)
    (XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (MMi a).I.P.St → (MMi a).I.G → SepProp)
    (AI : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.ArenaI (MMi a).I (TI a) (XtM a) (XtO a))
    (hE : ∀ a σ g g1 rs, (MMi a).I.P.front a.b a.pb = .ok (σ, rs) → (AI a).Same σ g g1 →
      ConLecheX86.F2.Compose.PinsM.ERec2 a g → ConLecheX86.F2.Compose.PinsM.ERec2 a g1)
    (hAcc : ∀ a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a) →
      WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (AI a).n))
    (TL : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.TierLaw (MMi a).I (TI a) (tier a) (TierOk a) (L a).LiveF
      (XtO a))
    (hT : ∀ (a : CallArgs) (q : FrontGhost (MMi a).I),
      frontPure (MMi a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → ConLecheX86.F2.Compose.PinsM.ERec2 a q.g0 →
      ∀ g', (TL a).GtR (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.σ0 q.g0 g' →
      (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g' ⊢
        ⌜((L a).bnd (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g').small = 0 ∨
          (L a).Tiled (tier a q.σ0) g'⌝ ∗
          (MMi a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g')
    (hcur : ∀ (a : CallArgs) σ rs, (MMi a).I.P.front a.b a.pb = .ok (σ, rs) → (MMi a).I.cur (tier a σ) = 2 ∧ ∀ g, (MMi a).I.CurOK (tier a σ) g)
    (hFp : ∀ (a : CallArgs) (q : FrontGhost (MMi a).I),
      frontPure (MMi a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → ConLecheX86.F2.Compose.PinsM.ERec2 a q.g0 →
      (TL a).Fp q.σ0 q.g0)
    (hfr2 : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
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
          anyHeap)
    (hz : ∀ a, F.side.FrF a ⊢ ConLecheX86.F2.Compose.FrPost.AreasZero.AreasZ a ∗ anyHeap)
    (hoff : ∀ a, F.side.FrF a ⊢ ((Wof a + 57741312#64) ↦₆₄ 0#64) ∗ anyHeap) :
    PartsF2 C R k0 k1 :=
  partsF2 hEL k0 k1 (fun a => MMi a) L ConLecheX86.F2.Compose.PinsM.ERec2 fold XtM F tier TierOk acceptT
    TI XtO AI hE hAcc TL
    (fun a q hq he g' hg => entails_trans (hT a q hq he g' hg) (pure_elim fun h =>
      Entails.pure_right ⟨h, (hcur a q.σ0 q.rs hq.1).1, (hcur a q.σ0 q.rs hq.1).2 g'⟩ (Entails.refl _)))
    hFp (fun a => ConLecheX86.F2.Compose.PinsM.ERec2Q a) (fun _ _ h => h.1) hfr2 hz hoff

end ConLecheX86.F2.Compose.Supply

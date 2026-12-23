import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F9.ClCheckJoinAssemble
import ConLecheX86.Prove.F9.PartFrontOutE
import ConLecheX86.F2.Prove.F9.ClPartsELJE
import ConLecheX86.F2.Prove.F9.TiersDE
import ConLecheX86.Hand.Own.Claim

open Kraken.X64

open Kraken.X64.Parser X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts)
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOut FrontOutE)
open ConLecheX86.Prove.F9.ClCheck (Wof BootOK RO3 GrantAcc zbytes)
open ConLecheX86.Prove.F9.Flush (FlushI)

open ConLecheX86.Prove.F9.ClCheckCap (frontPure)
open ConLecheX86.F2.Prove.F9.ClCheckCap (TierI TierLaw ArenaI tiersCDE tiersCDE_meets tiersDE_pre tiersDE_args tiersDE_acc
  tiersDE_ends tiersDE_post)
open ConLecheX86.F2.Flush.Tiers (CapTiersZMeets)
open ConLecheX86.F2.Prove.F0.LayoutJoinM (EntryLayoutJoinMeets)

namespace ConLecheX86.F2.Prove.F9.ClCheckJoin

variable [XHost]

/-- **The frame side at the joined `entry_layout` with a tier's input returned**: an `FrSideJ` and, for its
contract, the post that also hands back `TI a` as cells. -/
structure FrSideTJE (code ro : Program) (M : CallArgs → TopModel) (E : ∀ a, (M a).I.G → Prop) (k0 k1 : Nat) (TI : CallArgs → SepProp) where
  /-- The frame side (its `fr_post` is `fr_postT` with `TI a` dropped into `anyHeap`). -/
  side : FrSideJ code ro M k0 k1
  /-- The post with the tier's input returned as cells. -/
  fr_postT : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
    e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
    e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
    ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
    a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
    GrantAcc code ro k0 k1 a → side.frC.res (side.frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
    side.frC.post (side.frx a) e e' ∗ side.FrF a ⊢
      (FrontOutE (M a).I (E a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗ TI a) ∗ anyHeap

/-- The state block is writable when the work region from `W'` on is. -/
theorem wof_4096 {a : CallArgs} (h : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hW : WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a)) : WrOK (Wof a) 4096 := by
  have hL : 4096 ≤ ConLecheX86.Prove.F9.ClCheck.Lof a :=
    Nat.le_trans (by decide : 4096 ≤ ConLecheX86.F2.Model.Layout.W_SMALL_MIN) h
  have h0 := hW.sub 0 4096 (by omega)
  rwa [BitVec.add_zero] at h0

def partsJ_ofTE {code ro : Program} {k0 k1 : Nat} {k : Nat}
    (hEL : EntryLayoutJoinMeets) (hk : XInfixAt ConLecheX86.Text.Version14.fn.entry_layout k)
    (M : CallArgs → TopModel) (L : ∀ a, FlushI (M a).I) (E : ∀ a, (M a).I.G → Prop)
    (fold : ∀ a, (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (M a).I (L a)).Meets 0
      (Kraken.Labels.label! "drv_fold"))
    (Xt : ∀ _ : CallArgs, BitVec 64 → BitVec 64 → SepProp)
    (F : FrSideTJE code ro M E k0 k1 (fun a => Xt a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)))
    (tier : ∀ a, (M a).I.P.St → (M a).I.P.St)
    (TierOk : ∀ a, (M a).I.P.St → Prop)
    (acceptT : ∀ a σ rs g0 σn gn, (M a).I.P.front a.b a.pb = .ok (σ, rs) → TierOk a σ →
      (∀ r ∈ rs, (L a).LiveF (tier a σ) g0 r) →
      ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (M a).I (L a).Fl (tier a σ) g0 rs σn gn → ConLecheX86.Hand.Own.Claim.AccPins a.b a.pb)
    (TI : ∀ a, TierI (M a).I)
    (XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (M a).I.P.St → (M a).I.G → SepProp)
    (AI : ∀ a, ArenaI (M a).I (TI a) (Xt a) (XtO a))
    (hE : ∀ a σ g g1 rs, (M a).I.P.front a.b a.pb = .ok (σ, rs) → (AI a).Same σ g g1 → E a g → E a g1)
    (hAcc : ∀ a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a) →
      WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (AI a).n))
    (TL : ∀ a, TierLaw (M a).I (TI a) (tier a) (TierOk a) (L a).LiveF (XtO a))
    (hct : CapTiersZMeets)
    (hT : ∀ (a : CallArgs) (q : FrontGhost (M a).I),
      frontPure (M a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → E a q.g0 →
      ∀ g', (TL a).GtR (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.σ0 q.g0 g' →
      (M a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g' ⊢
        ⌜((L a).bnd (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g').small = 0 ∨
          (L a).Tiled (tier a q.σ0) g'⌝ ∗ (M a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g')
    (hFp : ∀ (a : CallArgs) (q : FrontGhost (M a).I),
      frontPure (M a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → E a q.g0 → (TL a).Fp q.σ0 q.g0) :
    ConLecheX86.F2.Prove.F9.ClCheckCap.PartsCE code ro k0 k1 :=
  ConLecheX86.F2.Prove.F9.ClCheck.ELJ.mkPartsE hEL hk M L E fold F.side.FA F.side.frC F.side.fr F.side.frx F.side.FrF
    F.side.fr_pre F.side.fr_args F.side.fr_acc F.side.fr_ends
    (fun a => Xt a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a))
    (fun a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      F.fr_postT a e e' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    tier TierOk acceptT CallArgs
    (tiersCDE M TI AI ConLecheX86.F2.Prove.F9.ClCheck.ELM.B ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo E)
    (tiersCDE_meets M TI AI _ _ _ hct) (fun a => a)
    (fun _ => SepProp.emp)
    (fun a e hS hB _ _ _ _ => tiersDE_pre M TI AI _ _ _ a e hS hB)
    (fun a e _ _ _ _ _ _ => tiersDE_args M TI AI _ _ _ a e)
    (fun a e hS hB _ hEl _ _ hW _ => tiersDE_acc M TI AI _ _ _ a e hS hB (wof_4096 hEl hW) (hAcc a hEl hW))
    (fun a e a' s h => tiersDE_ends M TI AI _ _ _ a e a' s h)
    (fun a e e' hS hB _ _ _ _ _ _ => tiersDE_post M TI AI _ _ _ tier TierOk (fun a => (L a).LiveF) TL
      (fun a σ g => ((L a).bnd (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ g).small = 0 ∨ (L a).Tiled σ g)
      a (hE a) (hT a) (hFp a) e e' hS hB)

end ConLecheX86.F2.Prove.F9.ClCheckJoin

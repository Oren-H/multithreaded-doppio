import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F9.ClCheckJoinAssembleTE
import ConLecheX86.F2.Flush.Tiers2Pin
import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Compose.FrPost.AreasJunction
import ConLecheX86.Hand.Own.Claim
import ConLecheX86.F2.Prove.F9.ClCheckJoinAssembleTEText
import ConLecheX86.F2.Compose.SketchBText
import ConLecheX86.F2.Prove.Kept.X2EndsText
import ConLecheX86.F2.Prove.F0.WkEntryText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs SliceOk PureAccepts Code)
open ConLecheX86.Check.V2 (InBlock)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK GrantAcc padOf)
open ConLecheX86.Prove.F9.Top (TopModel FrontGhost FrontOutE)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.Prove.F9.ClCheckCap (frontPure)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Entries.BridgeProof
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.F2.Compose.C (PartsF2 KeepCells)

namespace ConLecheX86.F2.Compose.Supply

set_option maxRecDepth 100000 in
theorem f2_entry_layout_infix : ConLecheX86.Text.Version37.fn.entry_layout <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  infix_tree

theorem ret_in_elm (a : CallArgs) (hB : BootOK a) (hE : ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a)
    (hS : SliceOk a.work a.wlen) : ∀ j, j < 8 →
    InBlock a.work a.wlen (((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64).toNat + j) % 2 ^ 64) := by
  intro j hj
  obtain ⟨_, h8, hlt, _⟩ := ConLecheX86.F2.Prove.F9.ClCheck.ELM.stack_facts hE
  have hp := ConLecheX86.Prove.F9.ClCheck.padOf_lt a.work
  have hB' : (padOf a.work).toNat + 2097152 ≤ a.wlen := hB
  have hS' : a.work.toNat + a.wlen ≤ 2 ^ 64 := hS
  have hL : Lof a = a.wlen - (padOf a.work).toNat := rfl
  have hw := a.work.isLt
  refine ⟨(padOf a.work).toNat + (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf a).stackHi - 8 + j, by lia, ?_⟩
  unfold ConLecheX86.F2.Prove.F9.ClCheck.ELM.top
  simp only [Wof, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun]

noncomputable def partsF2 (hEL : ConLecheX86.F2.Prove.F0.LayoutJoinM.EntryLayoutJoinMeets) [HostOf C R]
    (k0 k1 : Nat)
    (M : CallArgs → TopModel) (L : ∀ a, FlushI (M a).I) (E : ∀ a, (M a).I.G → Prop)
    (fold : ∀ a, (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (M a).I (L a)).Meets 0
      (Kraken.Labels.label! "drv_fold"))
    (Xt : ∀ _ : CallArgs, BitVec 64 → BitVec 64 → SepProp)
    (F : ConLecheX86.F2.Prove.F9.ClCheckJoin.FrSideTJE C R M E k0 k1
      (fun a => Xt a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)))
    (tier : ∀ a, (M a).I.P.St → (M a).I.P.St)
    (TierOk : ∀ a, (M a).I.P.St → Prop)
    (acceptT : ∀ a σ rs g0 σn gn, (M a).I.P.front a.b a.pb = .ok (σ, rs) → TierOk a σ →
      (∀ r ∈ rs, (L a).LiveF (tier a σ) g0 r) →
      ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF (M a).I (L a).Fl (tier a σ) g0 rs σn gn → ConLecheX86.Hand.Own.Claim.AccPins a.b a.pb)
    (TI : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.TierI (M a).I)
    (XtO : ∀ a : CallArgs, BitVec 64 → BitVec 64 → (M a).I.P.St → (M a).I.G → SepProp)
    (AI : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.ArenaI (M a).I (TI a) (Xt a) (XtO a))
    (hE : ∀ a σ g g1 rs, (M a).I.P.front a.b a.pb = .ok (σ, rs) → (AI a).Same σ g g1 → E a g → E a g1)
    (hAcc : ∀ a, ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → WrOK (Wof a) (ConLecheX86.Prove.F9.ClCheck.Lof a) →
      WrOK (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (4 * (AI a).n))
    (TL : ∀ a, ConLecheX86.F2.Prove.F9.ClCheckCap.TierLaw (M a).I (TI a) (tier a) (TierOk a) (L a).LiveF (XtO a))
    (hT : ∀ (a : CallArgs) (q : FrontGhost (M a).I),
      frontPure (M a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → E a q.g0 →
      ∀ g', (TL a).GtR (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) q.σ0 q.g0 g' →
      (M a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g' ⊢
        ⌜ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldStart (M a).I (L a) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g'⌝ ∗ (M a).I.V (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (tier a q.σ0) g')
    (hFp : ∀ (a : CallArgs) (q : FrontGhost (M a).I),
      frontPure (M a).I a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
        (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) q → E a q.g0 → (TL a).Fp q.σ0 q.g0)
    (Q : ∀ a, FrontGhost (M a).I → Prop) (hQE : ∀ a q, Q a q → E a q.g0)
    (hfr2 : ∀ a (e e' : MachineData), e.regs.r14.toBitVec = Wof a →
      e.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a →
      e.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a - 8#64 →
      ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK a → BootOK a → SliceOk a.inp a.b.size →
      a.pb.size < 2 ^ 64 → SliceOk a.work a.wlen → a.b.size < 2 ^ 64 → a.pb.size < 2 ^ 64 →
      GrantAcc C R k0 k1 a → F.side.frC.res (F.side.frx a) e e' → ConLecheX86.Hand.Own.PinCells.PinsAt a →
      F.side.frC.post (F.side.frx a) e e' ∗ F.side.FrF a ⊢
        SupportedIn (RegionCell C R k0 k1 a)
            (ConLecheX86.F2.Entries.FrontOutQ (M a).I (Q a) a.b a.pb (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)
              (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo a) e ∗
              Xt a (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a)) ∗
          KeepCells a (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) ∗
          anyHeap)
    (hz : ∀ a, F.side.FrF a ⊢ ConLecheX86.F2.Compose.FrPost.AreasZero.AreasZ a ∗ anyHeap)
    (hoff : ∀ a, F.side.FrF a ⊢ ((Wof a + 57741312#64) ↦₆₄ 0#64) ∗ anyHeap) :
    PartsF2 C R k0 k1 :=
  let hk := (HostOf.placed (code := C) (ro := R) f2_entry_layout_infix).choose_spec
  let hk2 := (ConLecheX86.F2.Prove.Kept.X2Ends.entry_layout_x_placed (ro := R)).choose_spec
  let hk3 := (ConLecheX86.F2.Prove.F0.WkEntry.wk_entry_placed (ro := R)).choose_spec
  let hct := ConLecheX86.F2.Flush.Tiers2Pin.cap_tiers_meets_f2 (ro := R)
  { toPartsCE := ConLecheX86.F2.Prove.F9.ClCheckJoin.partsJ_ofTE hEL hk hk2 hk3 M L E fold Xt F tier TierOk acceptT
      TI XtO AI hE hAcc TL hct hT hFp
    Q := Q
    Q_E := hQE
    fr_post2 := fun a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hpa =>
      ConLecheX86.F2.Compose.FrPost.AreasJunction.front_areas hok hb hw (hfr2 a e e' h14 h15 hsp hok hb hi hp hw hbs hpbs hg hres hpa)
        (ConLecheX86.F2.Compose.FrPost.AreasZero.sep_drop (hz a))
    fr_off := hoff
    again_in := fun _ h => Nat.le_trans (by decide) h
    ret_in := ret_in_elm
    ct_acc2 := fun a e hS hB _ hEl _ _ hW =>
      ConLecheX86.F2.Prove.F9.ClCheckCap.tiersDE_acc M TI AI _ _ _ a e hS hB
        (ConLecheX86.F2.Prove.F9.ClCheckJoin.wof_4096 hEl hW) (hAcc a hEl hW)
    ct_post2 := fun a e e' hS hB _ _ _ _ _ =>
      ConLecheX86.F2.Prove.F9.ClCheckCap.tiersDE_post M TI AI _ _ _ tier TierOk (fun a => (L a).LiveF) TL
        (fun a σ g => ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldStart (M a).I (L a) (Wof a) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) σ g)
        a (hE a) (hT a) (hFp a) e e' hS hB }

end ConLecheX86.F2.Compose.Supply

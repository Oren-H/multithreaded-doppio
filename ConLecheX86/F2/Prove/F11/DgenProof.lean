import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.DgenMade
import ConLecheX86.F2.Prove.F11.DgenREntry
import ConLecheX86.Prove.F11.StreamRecs
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DgenRAgf
import ConLecheX86.F2.Prove.F11.DgenRMcCc
import ConLecheX86.F2.Prove.F11.DgenRFc
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.DgenV8Wire
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.F2.Prove.F11.DpinsModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorNfsESpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI)

/-- **The assembly**: if every region holds, the code at `ib_gen_rec_check` meets the contract. -/
theorem grc_meets_of_regions (P : Ph T)
    (hE : ∀ a R ra t, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) .entry)
    (hA : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.any g))
    (hG : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.guard g))
    (hF : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.formers g))
    (hT : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.ft g))
    (hM : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.mc g))
    (hC : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.cc g))
    (hK : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.fc g))
    (hD : ∀ a R ra t g, (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.ed g)) :
    (C T P).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T P x R ra t).runs_label
    (fun
      | .entry => hE x R ra t
      | .any g => hA x R ra t g
      | .guard g => hG x R ra t g
      | .formers g => hF x R ra t g
      | .ft g => hT x R ra t g
      | .mc g => hM x R ra t g
      | .cc g => hC x R ra t g
      | .fc g => hK x R ra t g
      | .ed g => hD x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_gen_rec_check` meets v8's `genRecC T L nd` if every region holds** at `P0 T nd made` (any `made`), at the
arguments the entry has (`EntOK`) with v8's entry fact `L.img a.x.env = a.a.E` (`genRecC`'s `xargs` at the ghost
`a` of the cuts: `a.x` and `a.a.E` are the entry's). -/
theorem ib_gen_rec_check_meets_of_regionsE (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (made : K → IArgs T GA → G T → SepProp)
    (hR : ∀ a : IArgs T GA, EntOK T (P0 T nd made) a → L.img a.x.env = a.a.E → ∀ R ra t (c : Cut T),
      (cuts T (P0 T nd made) a R ra t).Region ((C T (P0 T nd made)).Outcome 0 a R ra t) c) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") := by
  refine genRecC_of_C1 T L nd ?_
  intro y R ra t hcall hargsE hacc _
  obtain ⟨hargs, hE⟩ := hargsE
  obtain ⟨mA, msA, sA, hW⟩ := gaw_of y.a hargs.2.2.1.2.2.2.2.2.2.1
  have hargs' : (C T (P0 T nd made)).args (liftI T y mA msA sA) t.noMem :=
    ⟨hargs.1, hargs.2.1, ⟨hargs.2.2.1, hW⟩, hargs.2.2.2⟩
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T (P0 T nd made) (liftI T y mA msA sA) R ra t).runs_label
    (hR (liftI T y mA msA sA) ⟨t.noMem, hargs', hacc⟩ hE R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs', hacc⟩ hmem

/-! ## A callee's contract at one ghost (the form `r_entry` calls it in) -/

/-- The signature `s` with `x = x0` added to `regs`. -/
def sigAt {α β : Type} (s : ISig α β) (x0 : α) : ISig α β :=
  { s with regs := fun σ x t => s.regs σ x t ∧ x = x0 }

/-- **An `ibEC` callee's contract at one ghost** (`ibC_meets_at` for `ibEC` with no entry fact). -/
theorem ibEC_meets_at {α β : Type} {s : ISig α β} {m : α → EnvV → RM β} {L : Int64}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} (x0 : α)
    (h : (ibEC T s m (fun _ => True) xpost).Meets 0 L) :
    (ibEC T (sigAt s x0) (fun _ fe => m x0 fe) (fun _ => True) xpost).Meets 0 L := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨S, B, fe, x, σ, φ, lo, lim, rb, rt, rl, a⟩ := y
  obtain ⟨⟨h14, h15, ⟨hr, hx⟩, hrest⟩, hxa⟩ := hargs
  subst hx
  exact h _ R ra t hcall ⟨⟨h14, h15, hr, hrest⟩, hxa⟩ hacc hstk

/-! ## The assembly at the records made `madeC`, from the regions that are built -/

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)

/-- **The region of every cut at `P0C T nd`** at one argument `a`, from the BUILT regions (as in
`ib_gen_rec_check_meets_of_laws`), the callees' contracts, the regions' laws at `a`, and the regions `ft`, `ed` at
`a`. -/
theorem regions_P0C (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (pA : IArgs T GA → Pins.PinsA) (hpA : ∀ a, (pA a).p = a.a.p ∧ (pA a).block = a.a.block)
    (sA : IArgs T GA → StreamRecs.SRA) (hsA : ∀ a, (sA a).p = a.a.p)
    (a : IArgs T GA)
    (hLE : LawsE T (P0C T nd) a (sigAt (Pins.pinsSig ndP) (pA a)) (pA a) (sigAt (StreamRecs.srSig nc) (sA a))
      (sA a))
    (hLA : RAgf.Laws T (P0C T nd) a)
    (hLM : RMcCc.Laws T (P0C T nd) a)
    (hLK : RFc.Laws T (P0C T nd) a (G4T.FSpec.fySig nB nF nI).need nP nZ)
    (hT : ∀ R ra t g, (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ft g))
    (hD : ∀ R ra t g, (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ed g)) :
    ∀ R ra t (c : Cut T), (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) c := by
  intro R ra t c
  have hP : (ibEC T (sigAt (Pins.pinsSig ndP) (pA a))
      (fun _ _ => @targetRecPinsMkF2 RState T.I a.a.p a.a.block) (fun _ => True)
      (fun y _ _ x' => x'.env = y.x.env)).Meets 0 (Kraken.Labels.label! "ib_target_pins") := by
    have := ibEC_meets_at T (pA a) hpins
    rwa [(hpA a).1, (hpA a).2] at this
  have hS : (ibEC T (sigAt (StreamRecs.srSig nc) (sA a))
      (fun _ fe => @classStreamRecs RState T.I a.a.mode fe a.a.p.recs) (fun _ => True)
      (fun y _ _ x' => x'.env = y.x.env)).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs") := by
    have := ibEC_meets_at T (sA a) (hsr a.a.mode)
    rwa [hsA a] at this
  match c with
  | .entry => exact r_entry T hk (P0C T nd) a R ra t _ (pA a) _ (sA a) hLE hP hS
  | .any g => exact RAgf.r_any T hk (P0C T nd) a R ra t g hLA
  | .guard g => exact RAgf.r_guard T hk hle (P0C T nd) a R ra t g hLA
  | .formers g => exact RAgf.r_formers T hk hia (P0C T nd) a R ra t g hLA
  | .ft g => exact hT R ra t g
  | .mc g => exact RMcCc.r_mc T hk (P0C T nd) a R ra t g hLM
  | .cc g => exact RMcCc.r_cc T hk (P0C T nd) a R ra t g hia hLM
  | .fc g => exact RFc.r_fc T hk (P0C T nd) a R ra t g nB nF nI nP nZ (hfy a.a.mode) hlp hlz hLK
  | .ed g => exact hD R ra t g

theorem ib_gen_rec_check_meets_of_lawsE (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (pA : IArgs T GA → Pins.PinsA) (hpA : ∀ a, (pA a).p = a.a.p ∧ (pA a).block = a.a.block)
    (sA : IArgs T GA → StreamRecs.SRA) (hsA : ∀ a, (sA a).p = a.a.p)
    (hLE : ∀ a, EntOK T (P0C T nd) a →
      LawsE T (P0C T nd) a (sigAt (Pins.pinsSig ndP) (pA a)) (pA a) (sigAt (StreamRecs.srSig nc) (sA a))
        (sA a))
    (hLA : ∀ a, EntOK T (P0C T nd) a → RAgf.Laws T (P0C T nd) a)
    (hLM : ∀ a, EntOK T (P0C T nd) a → RMcCc.Laws T (P0C T nd) a)
    (hLK : ∀ a, EntOK T (P0C T nd) a → RFc.Laws T (P0C T nd) a (G4T.FSpec.fySig nB nF nI).need nP nZ)
    (hT : ∀ a, EntOK T (P0C T nd) a → L.img a.x.env = a.a.E → ∀ R ra t g,
      (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ft g))
    (hD : ∀ a, EntOK T (P0C T nd) a → ∀ R ra t g,
      (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ed g)) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") :=
  ib_gen_rec_check_meets_of_regionsE T L nd (madeC T) fun a ha hE =>
    regions_P0C T nd hk ndP nc hpins hsr hle hia nB nF nI nP nZ hfy hlp hlz pA hpA sA hsA a (hLE a ha) (hLA a ha)
      (hLM a ha) (hLK a ha) (hT a ha hE) (hD a ha)

end ConLecheX86.F2.Prove.F11.Dgen

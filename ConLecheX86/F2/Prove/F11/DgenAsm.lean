import ConLecheX86.F2.Prove.F11.DgenP0Laws
import ConLecheX86.F2.Prove.F11.DgenRFt
import ConLecheX86.F2.Prove.F11.DgenRFcMade
import ConLecheX86.F2.Prove.F11.DgenREdA
import ConLecheX86.F2.Prove.F11.DgenRFtMadeC
import ConLecheX86.F2.Prove.F11.DgenRFtMadeOC
import ConLecheX86.F2.Prove.F11.DgenMcCcMade
import ConLecheX86.F2.Prove.F11.DgenREdDFull
import ConLecheX86.F2.Prove.F11.DgenLaws110N
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenPopLaw
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.DpinsLemmas
import ConLecheX86.F2.Prove.F11.DpinsModel
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.G4.P3NfsE
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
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
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.StreamRecsEC
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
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

variable (T : TierI) [XHost]

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code) in
/-- **`ib_gen_rec_check` meets `genRecC`**, the region `ft` built. -/
theorem ib_gen_rec_check_meets_ft (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat) (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    {αN αC : Type} {sN : ISig αN (List TargetMajor)} {mN : αN → EnvV → RM (List TargetMajor)}
    {sC : ISig αC (List (List ClassCtor))} {mC : αC → EnvV → RM (List (List ClassCtor))} {ζN ζC : Type}
    {xaC : IArgs T αC → Prop}
    {xpC : IArgs T αC → List (List ClassCtor) → MachineData → KImg T.V → Prop}
    (hnfs : (ibEC T sN mN (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs"))
    (hctors : (ibEC T sC mC xaC xpC).Meets 0 (Kraken.Labels.label! "ib_classes_ctors"))
    (hLA : ∀ a, EntOK T (P0C T nd) a → RAgf.Laws T (P0C T nd) a)
    (hLT : ∀ a, EntOK T (P0C T nd) a → L.img a.x.env = a.a.E → RFt.Laws T (P0C T nd) a sN mN sC mC ζN ζC xaC)
    (hLM : ∀ a, EntOK T (P0C T nd) a → RMcCc.Laws T (P0C T nd) a)
    (hLK : ∀ a, EntOK T (P0C T nd) a → RFc.Laws T (P0C T nd) a (G4T.FSpec.fySig nB nF nI).need nP nZ)
    (hD : ∀ a, EntOK T (P0C T nd) a → ∀ R ra t g,
      (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ed g)) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") :=
  ib_gen_rec_check_meets_P0CE T L nd hk ndP nc hnP hnS hpins hsr hle hia nB nF nI nP nZ hfy hlp hlz hLA hLM hLK
    (fun a ha hE R ra t g => RFt.r_ft T hk (P0C T nd) a R ra t g hnfs hctors (hLT a ha hE)) hD

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code) in
theorem ib_gen_rec_check_meets_fc (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat) (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat) (hnFy : (G4T.FSpec.fySig nB nF nI).need ≤ nd) (hnP' : nP ≤ nd) (hnZ : nZ ≤ nd)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    {αN αC : Type} {sN : ISig αN (List TargetMajor)} {mN : αN → EnvV → RM (List TargetMajor)}
    {sC : ISig αC (List (List ClassCtor))} {mC : αC → EnvV → RM (List (List ClassCtor))} {ζN ζC : Type}
    {xaC : IArgs T αC → Prop}
    {xpC : IArgs T αC → List (List ClassCtor) → MachineData → KImg T.V → Prop}
    (hnfs : (ibEC T sN mN (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs"))
    (hctors : (ibEC T sC mC xaC xpC).Meets 0 (Kraken.Labels.label! "ib_classes_ctors"))
    (hLA : ∀ a, EntOK T (P0C T nd) a → RAgf.Laws T (P0C T nd) a)
    (hLT : ∀ a, EntOK T (P0C T nd) a → L.img a.x.env = a.a.E → RFt.Laws T (P0C T nd) a sN mN sC mC ζN ζC xaC)
    (hLM : ∀ a, EntOK T (P0C T nd) a → RMcCc.Laws T (P0C T nd) a)
    (hD : ∀ a, EntOK T (P0C T nd) a → ∀ R ra t g,
      (cuts T (P0C T nd) a R ra t).Region ((C T (P0C T nd)).Outcome 0 a R ra t) (.ed g)) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") :=
  ib_gen_rec_check_meets_ft T L nd hk ndP nc hnP hnS hpins hsr hle hia nB nF nI nP nZ hfy hlp hlz hnfs hctors
    hLA hLT hLM (fun a _ => RFc.laws_P0C T nd a _ nP nZ ⟨by omega, by omega, by omega⟩) hD

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code) in
theorem ib_gen_rec_check_meets_ed (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat) (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat) (hnFy : (G4T.FSpec.fySig nB nF nI).need ≤ nd) (hnP' : nP ≤ nd) (hnZ : nZ ≤ nd)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    {αN αC : Type} {sN : ISig αN (List TargetMajor)} {mN : αN → EnvV → RM (List TargetMajor)}
    {sC : ISig αC (List (List ClassCtor))} {mC : αC → EnvV → RM (List (List ClassCtor))} {ζN ζC : Type}
    {xaC : IArgs T αC → Prop}
    {xpC : IArgs T αC → List (List ClassCtor) → MachineData → KImg T.V → Prop}
    (hnfs : (ibEC T sN mN (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs"))
    (hctors : (ibEC T sC mC xaC xpC).Meets 0 (Kraken.Labels.label! "ib_classes_ctors"))
    (nds : REd.Nds)
    (hpb : (ConLecheX86.F2.Prove.F11.G4.P6.pbC T nds.pb).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders"))
    (hrto : ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nds.rto).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (hLA : ∀ a, EntOK T (P0C T nd) a → RAgf.Laws T (P0C T nd) a)
    (hLT : ∀ a, EntOK T (P0C T nd) a → L.img a.x.env = a.a.E → RFt.Laws T (P0C T nd) a sN mN sC mC ζN ζC xaC)
    (hLM : ∀ a, EntOK T (P0C T nd) a → RMcCc.Laws T (P0C T nd) a)
    (LF : ∀ a, EntOK T (P0C T nd) a → REd.LawsEd T (P0C T nd) a nds)
    (hSD : ∀ a, EntOK T (P0C T nd) a → ∀ R ra t g (L : REd.LawsEd T (P0C T nd) a nds) (sp : BitVec 64),
      REd.EdInv T (P0C T nd) a t g nds L sp → ∀ (z : List (List (BitVec 64))) (Q : MachineData → Prop),
      REd.StageD T (P0C T nd) a R ra t g z nds L sp Q) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") :=
  ib_gen_rec_check_meets_fc T L nd hk ndP nc hnP hnS hpins hsr hle hia nB nF nI nP nZ hnFy hnP' hnZ hfy hlp hlz
    hnfs hctors hLA hLT hLM
    (fun a ha R ra t g => REd.r_ed_of_D T hk (P0C T nd) a R ra t g nds hia hpb (hrto a.a.mode) (LF a)
      (hSD a ha R ra t g))

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code) in
/-- **`ib_gen_rec_check` meets `genRecC`**, as `ib_gen_rec_check_meets_ed` with agf's laws at `madeC` built in
(`agfLaws_P0C_full`: `xcells` in the copy form by `agf_xcells_P0C`). -/
theorem ib_gen_rec_check_meets_agf (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat) (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat) (hnFy : (G4T.FSpec.fySig nB nF nI).need ≤ nd) (hnP' : nP ≤ nd) (hnZ : nZ ≤ nd)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    {αN αC : Type} {sN : ISig αN (List TargetMajor)} {mN : αN → EnvV → RM (List TargetMajor)}
    {sC : ISig αC (List (List ClassCtor))} {mC : αC → EnvV → RM (List (List ClassCtor))} {ζN ζC : Type}
    {xaC : IArgs T αC → Prop}
    {xpC : IArgs T αC → List (List ClassCtor) → MachineData → KImg T.V → Prop}
    (hnfs : (ibEC T sN mN (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)).Meets 0
      (Kraken.Labels.label! "ib_classes_nfs"))
    (hctors : (ibEC T sC mC xaC xpC).Meets 0 (Kraken.Labels.label! "ib_classes_ctors"))
    (nds : REd.Nds)
    (hpb : (ConLecheX86.F2.Prove.F11.G4.P6.pbC T nds.pb).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders"))
    (hrto : ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nds.rto).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (hLT : ∀ a, EntOK T (P0C T nd) a → L.img a.x.env = a.a.E → RFt.Laws T (P0C T nd) a sN mN sC mC ζN ζC xaC)
    (hLM : ∀ a, EntOK T (P0C T nd) a → RMcCc.Laws T (P0C T nd) a)
    (LF : ∀ a, EntOK T (P0C T nd) a → REd.LawsEd T (P0C T nd) a nds)
    (hSD : ∀ a, EntOK T (P0C T nd) a → ∀ R ra t g (L : REd.LawsEd T (P0C T nd) a nds) (sp : BitVec 64),
      REd.EdInv T (P0C T nd) a t g nds L sp → ∀ (z : List (List (BitVec 64))) (Q : MachineData → Prop),
      REd.StageD T (P0C T nd) a R ra t g z nds L sp Q) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") :=
  ib_gen_rec_check_meets_ed T L nd hk ndP nc hnP hnS hpins hsr hle hia nB nF nI nP nZ hnFy hnP' hnZ hfy hlp hlz
    hnfs hctors nds hpb hrto (fun a ha => agfLaws_P0C_full T nd a ha (by omega)) hLT hLM LF hSD

end ConLecheX86.F2.Prove.F11.Dgen

namespace ConLecheX86.F2.Prove.F11.Dgen.RFt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen

variable [XHost] (T : TierI)

end ConLecheX86.F2.Prove.F11.Dgen.RFt

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

variable (T : TierI) [XHost]

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code) in
theorem ib_gen_rec_check_meets_asm (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {k : Nat} (hk : XInfixAt code k)
    (ndP nc : Nat) (hnP : ndP + 80 ≤ nd) (hnS : nc + 32 ≤ nd)
    (hpins : (ConLecheX86.F2.Prove.F11.Pins.EC.pinsEC T ndP).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hsr : ∀ mode, (ConLecheX86.F2.Prove.F11.StreamRecs.EC.srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs"))
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (nB nF nI nP nZ : Nat) (hnFy : (G4T.FSpec.fySig nB nF nI).need ≤ nd) (hnP' : nP ≤ nd) (hnZ : nZ ≤ nd)
    (hfy : ∀ mode, (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (nN nC : Nat) (hnN : nN + 80 ≤ nd) (hnC : nC ≤ nd)
    {xaC : IArgs T G4T.ClassesCtors.Cc → Prop}
    {xpC : IArgs T G4T.ClassesCtors.Cc → List (List ClassCtor) → MachineData → KImg T.V → Prop}
    (hnfs : (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE.nfsEC T nN).Meets 0 (Kraken.Labels.label! "ib_classes_nfs"))
    (hctors : (ibEC T (G4T.ClassesCtors.ccSig nC)
      (fun (y : G4T.ClassesCtors.Cc) (fe : EnvV) => @classesCtorsF2 RState T.I y.mode fe y.p y.formerTys y.rd y.ms 0 y.ms)
      xaC xpC).Meets 0 (Kraken.Labels.label! "ib_classes_ctors"))
    (nds : REd.Nds)
    (hpb : (ConLecheX86.F2.Prove.F11.G4.P6.pbC T nds.pb).Meets 0 (Kraken.Labels.label! "ib_class_prefix_binders"))
    (hrto : ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P5.rtoC T mode nds.rto).Meets 0 (Kraken.Labels.label! "ib_class_rec_tys_ok"))
    (hfe : (ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR.feRC T nds.fe).Meets 0 (Kraken.Labels.label! "ib_class_fe_r"))
    (hru : ∀ mode, (ConLecheX86.F2.Prove.F11.G4.P7.rulesOkC T mode nds.ru).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok"))
    (hpop : (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN T nds.pop).Meets 0 (Kraken.Labels.label! "ovl_pop_to")) (hPL : PopLookup T)
    (hxa : ∀ (a : IArgs T GA), L.img a.x.env = a.a.E → ∀ (W : GlW T a) (g : G T) (v : List TargetMajor)
      (σ1 : RState) (x1 : KImg T.V)
      (φ1 : Nat) (rt1 A : BitVec 64), g.j = kM T a → EntOK T (P0C T nd) a →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      KRep T.V a.fe x1 σ1 → IGeom T a.x x1 → g.x.env = a.x.env →
      x1.env = g.x.env →
      xaC ⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl, gl_xC W (g.w.getD 4 0#64) v A⟩)
    (hlive : ∀ a, ∀ (σ0 σ1 σ2 : RState) (x0 : KImg T.V) (v : List TargetMajor) (u : List (List ClassCtor)),
      EntOK T (P0C T nd) a → a.σ.store.Ext σ0.store → KRep T.V a.fe x0 σ0 →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms σ0 = .ok (v, σ1) →
      @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2) →
      a.σ.store.Ext σ2.store → (∀ xs ∈ u, ∀ y ∈ xs, LiveE σ2.store y.tyD) →
      ∀ xs ∈ u, ∀ y ∈ xs, G4.P2.CctLive σ2.store y)
    (hLE : ∀ a, EntOK T (P0C T nd) a → REd.LawsEd T (P0C T nd) a nds) :
    (genRecC T L nd).Meets 0 (Kraken.Labels.label! "ib_gen_rec_check") :=
  ib_gen_rec_check_meets_agf T L nd hk ndP nc hnP hnS hpins hsr hle hia nB nF nI nP nZ hnFy hnP' hnZ hfy hlp hlz
    (sN := gl_sN nN (G4.P3.ClassesNfs.sig nN).out) hnfs hctors nds hpb hrto
    (fun a ha hE => gl_lawsFt_P0C_out T nd nN nC hnN hnC a ha (Classical.choice (gl_W_ne T ha)) xaC
      (noRO_out nN) (hxa a hE _) (hlive a))
    (fun a ha => RMcCc.laws_P0C T nd a (fun h => gl_mccc_xcells (T := T) nd (madeC T) a h)) hLE
    (fun a _ R ra t g => DgenREdDFull.stage_D_all T hk (P0C T nd) a R ra t g nds hfe (hru a.a.mode) hpop hPL)

end ConLecheX86.F2.Prove.F11.Dgen

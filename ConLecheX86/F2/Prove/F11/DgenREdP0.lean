import ConLecheX86.F2.Prove.F11.DgenREdHelp
import ConLecheX86.F2.Prove.F11.DgenMade
import ConLecheX86.F2.Prove.F11.DgenLaws110
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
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
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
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
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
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

namespace ConLecheX86.F2.Prove.F11.DgenREdP0
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.Prove.F11.Dgen ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove.F11.G4.P3
open_if_ns ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)

variable [XHost] (T : TierI)

/-! ## What `EntOK` gives -/

/-- A record of the chunks is readable. -/
theorem inRO_rdok {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (hacc : ROAcc R) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by omega)
    · exact ih ⟨c', hc', o, rfl, hl, hr⟩ hacc.2

/-- A record of the chunks stays a record when a chunk is put in front (`lps_in` asks for the level lists in
`(b.bb, b.bw) :: R`). -/
theorem inRO_cons {R : RO} {c : BitVec 64 × List (BitVec 64)} {a : BitVec 64} {rec : List (BitVec 64)}
    (h : InRO R a rec) : InRO (c :: R) a rec := by
  obtain ⟨c', hc', o, he, hl, hr⟩ := h
  exact ⟨c', List.mem_cons_of_mem _ hc', o, he, hl, hr⟩

/-- `LpsIn` likewise. -/
theorem lpsIn_cons {R : RO} {c : BitVec 64 × List (BitVec 64)} {L : BitVec 64} {lps : List Handle}
    (h : LpsIn R L lps) : LpsIn (c :: R) L lps := by
  obtain ⟨lw, hIn, hAt⟩ := h
  exact ⟨lw, inRO_cons hIn, hAt⟩

/-- **What `EntOK` gives at `P0C`**: `genSig`'s records (`GenIn`), the store facts (`GenLive`), the chunks'
access (`ROAcc`) and the three words of `GA` (`GAW`). -/
theorem entry_facts {nd : Nat} {a : IArgs T GA} (h : EntOK T (P0C T nd) a) :
    GenIn a.a.toGenA ∧ GenLive a.σ.store a.a.toGenA ∧ ROAcc a.a.R ∧ ROAcc32 a.a.R32 ∧ GAW a.a := by
  obtain ⟨s0, hargs, hacc⟩ := h
  exact ⟨hargs.2.2.1.1.2.2.2.2.2.2.1, hargs.2.2.1.1.2.2.2.2.2.2.2, hacc.2.2.1.1, hacc.2.2.1.2.1,
    hargs.2.2.1.2⟩

abbrev W4 := List (BitVec 64) × List (BitVec 64) × List (BitVec 64) × List (BitVec 64)

/-- **The SHAPE's words**, chosen. `LawsEd` is a structure with the header and the RS
words as DATA fields, so they are picked, not destructured out of `GenIn`'s existential. -/
noncomputable def shOf (x : GA) : W4 :=
  Classical.epsilon fun q : W4 => GShape x.R x.b x.pa x.p x.lv x.block q.1 q.2.1 q.2.2.1 q.2.2.2

theorem shOf_spec {x : GA} (h : GenIn x.toGenA) :
    GShape x.R x.b x.pa x.p x.lv x.block (shOf x).1 (shOf x).2.1 (shOf x).2.2.1 (shOf x).2.2.2 := by
  obtain ⟨hdr, mw, cw, rw, hS⟩ := h.1
  exact Classical.epsilon_spec (p := fun q : W4 =>
    GShape x.R x.b x.pa x.p x.lv x.block q.1 q.2.1 q.2.2.1 q.2.2.2) ⟨(hdr, mw, cw, rw), hS⟩

/-- The SHAPE's words chosen, at an `EntOK` argument. -/
theorem shape_of {nd : Nat} {a : IArgs T GA} (h : EntOK T (P0C T nd) a) :
    GShape a.a.R a.a.b a.a.pa a.a.p a.a.lv a.a.block (shOf a.a).1 (shOf a.a).2.1 (shOf a.a).2.2.1
      (shOf a.a).2.2.2 :=
  shOf_spec (entry_facts T h).1

/-! ## The pure fields of the RS array -/

/-- `rscv`: the RS entries' common data, from `GShape`'s `recs` (`GRec.name`, `GRec.type`, `GRec.lps`'s BLOCK
reading). -/
theorem rscv_of {R : RO} {b : Blk} {A : BitVec 64} {rw : List (BitVec 64)} {p : BlockShape}
    (hlen : rw.length = 6 * p.recs.length) (hrec : ∀ j (hj : j < p.recs.length), GRec R b A rw j p.recs[j]) :
    StreamRecs.RsCv p rw b :=
  ⟨hlen, fun j hj => ⟨(hrec j hj).name, (hrec j hj).type, (hrec j hj).lps.1⟩⟩

/-- `rstgt`: `RS_TGT` of every entry. -/
theorem rstgt_of {R : RO} {b : Blk} {A : BitVec 64} {rw : List (BitVec 64)} {p : BlockShape}
    (hlen : rw.length = 6 * p.recs.length) (hrec : ∀ j (hj : j < p.recs.length), GRec R b A rw j p.recs[j]) :
    RsTgt p rw :=
  ⟨hlen, fun j hj => (hrec j hj).tgt⟩

/-- `rsmirp`: `RS_MI` and `RS_RP` of every entry. -/
theorem rsmirp_of {R : RO} {b : Blk} {A : BitVec 64} {rw : List (BitVec 64)} {p : BlockShape}
    (hlen : rw.length = 6 * p.recs.length) (hrec : ∀ j (hj : j < p.recs.length), GRec R b A rw j p.recs[j]) :
    G4.P5.RsMiRp p rw :=
  ⟨hlen, fun j hj => ⟨(hrec j hj).mi, (hrec j hj).rp⟩⟩

abbrev tmOf (e : List (BitVec 64)) : List (BitVec 64) := e.take tmWords
/-- The kept NFS cells' addresses, read out of a ghost entry. -/
abbrev asOf (e : List (BitVec 64)) : List (BitVec 64) := e.drop tmWords

omit [XHost] in
theorem tmOf_app {tm as' : List (BitVec 64)} (h : tm.length = tmWords) : tmOf (tm ++ as') = tm := by
  rw [tmOf, ← h, List.take_left]

omit [XHost] in
theorem asOf_app {tm as' : List (BitVec 64)} (h : tm.length = tmWords) : asOf (tm ++ as') = as' := by
  rw [asOf, ← h, List.drop_left]

def tmajOwned (A : BitVec 64) (M : TargetMajor) (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat)
    (e : List (BitVec 64)) : SepProp :=
  ⌜TmOK M (tmOf e) ∧ TmKept tm0 (tmOf e) ∧
    (tmNfs (tmOf e)).toNat = q.toNat + 8 * (n - M.nfs.length) ∧ (asOf e).length = M.nfs.length⌝ ∗
    (A ↦₆₄* tmOf e) ∗ memRegion q (8 * (n - M.nfs.length)) ∗ ((tmNfs (tmOf e)) ↦₆₄* asOf e)

/-- The READ-ONLY half of `TmajMadeR A M tm0 q n` at the class's ghost entry: the ds and pfvs lists, the CS array
and the NFS cells, all at addresses read out of the entry. -/
def tmajROPart (A : BitVec 64) (M : TargetMajor) (e : List (BitVec 64)) : SepProp :=
  HsRO (tmDs (tmOf e)) M.ds ∗ HsRO (tmPfvs (tmOf e)) M.pfvs ∗ CsRO (tmCtors (tmOf e)) M.ctors ∗
    nfsCellsRO (asOf e) M.nfs

def TmPinned (R : RO) (R32 : RO32) (M : TargetMajor) (e : List (BitVec 64)) : Prop :=
  U32In R32 (tmDs (tmOf e)) M.ds ∧ U32In R32 (tmPfvs (tmOf e)) M.pfvs ∧
    (∃ cw, InRO R (tmCtors (tmOf e)) cw ∧ CsRep M.ctors cw) ∧
    gl_InDom R R32 (nfsCellsRO (asOf e) M.nfs)

def TmPins (R : RO) (R32 : RO32) (M : TargetMajor) (tm0 : List (BitVec 64)) : Prop :=
  U32In R32 (tmDs tm0) M.ds ∧ U32In R32 (tmPfvs tm0) M.pfvs ∧
    ∃ cw, InRO R (tmCtors tm0) cw ∧ CsRep M.ctors cw

omit [XHost] in
/-- A sublist of zips gives, at every index of the short pair, an index of the long pair with the same address
and the same entry. -/
theorem zip_sub_index {α β : Type} {as as0 : List α} {es tbl : List β}
    (hl : as.length = es.length) (hsub : (as.zip es).Sublist (as0.zip tbl))
    (i : Nat) (hi : i < es.length) :
    ∃ j, ∃ hj1 : j < as0.length, ∃ hj2 : j < tbl.length,
      as0[j] = as[i]'(by omega) ∧ tbl[j] = es[i] := by
  have hias : i < as.length := by omega
  have hz : i < (as.zip es).length := by rw [List.length_zip]; omega
  have he : (as.zip es)[i] = (as[i]'hias, es[i]) := by rw [List.getElem_zip]
  have hmem : (as[i]'hias, es[i]) ∈ as0.zip tbl := hsub.mem (he ▸ List.getElem_mem hz)
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
  rw [List.length_zip] at hj
  have hj1 : j < as0.length := by omega
  have hj2 : j < tbl.length := by omega
  rw [List.getElem_zip] at hje
  exact ⟨j, hj1, hj2, congrArg Prod.fst hje, congrArg Prod.snd hje⟩

omit [XHost] in
/-- The same, read with `getD`, which is how `GTbl` and `nfsCellsRO` index their address lists. -/
theorem zip_sub_getD {β : Type} {as as0 : List (BitVec 64)} {es tbl : List β}
    (hl : as.length = es.length) (hsub : (as.zip es).Sublist (as0.zip tbl))
    (i : Nat) (hi : i < es.length) :
    ∃ j, ∃ hj2 : j < tbl.length, as0.getD j 0#64 = as.getD i 0#64 ∧ tbl[j] = es[i] := by
  obtain ⟨j, hj1, hj2, h1, h2⟩ := zip_sub_index hl hsub i hi
  have hias : i < as.length := by omega
  refine ⟨j, hj2, ?_, h2⟩
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hias]
  exact congrArg (fun x => Option.getD (some x) 0#64) h1

theorem gl_InDom_nfsCells_sub {R : RO} {R32 : RO32} {Tb : BitVec 64} {as0 : List (BitVec 64)}
    {tbl : List NestCtorNf} (htbl : GTbl R R32 Tb as0 tbl) {as : List (BitVec 64)}
    {es : List NestCtorNf} (hl : as.length = es.length)
    (hsub : (as.zip es).Sublist (as0.zip tbl)) : gl_InDom R R32 (nfsCellsRO as es) := by
  obtain ⟨-, -, hg⟩ := htbl
  refine gl_InDom_nfsCells as es hl fun i hi => ?_
  obtain ⟨j, hj2, h1, h2⟩ := zip_sub_getD hl hsub i hi
  rw [← h1, ← h2]
  exact hg j hj2

/-- One class: pinned words put the read-only half's cells in the chunks. -/
theorem gl_InDom_tmajROPart {R : RO} {R32 : RO32} {A : BitVec 64} {M : TargetMajor}
    {e : List (BitVec 64)} (h : TmPinned R R32 M e) : gl_InDom R R32 (tmajROPart A M e) := by
  obtain ⟨hds, hpf, ⟨cw, hcw, hrep⟩, hnfs⟩ := h
  unfold tmajROPart
  exact gl_InDom_sep (gl_InDom_hs hds)
    (gl_InDom_sep (gl_InDom_hs hpf) (gl_InDom_sep (gl_InDom_cs _ hcw hrep) hnfs))

theorem tmajMade_split {R : RO} {R32 : RO32} {Tb : BitVec 64} (A : BitVec 64) (M : TargetMajor)
    (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat) (tas : List (BitVec 64)) (tbl : List NestCtorNf)
    (htbl : GTbl R R32 Tb tas tbl) (hpin : TmPins R R32 M tm0) :
    TmajMadeR A M tm0 q n tas tbl ⊢
      ∃∗ e : List (BitVec 64), ⌜TmPinned R R32 M e⌝ ∗ (tmajOwned A M tm0 q n e ∗ tmajROPart A M e) := by
  unfold TmajMadeR
  refine sepExists_elim fun tm => ?_
  refine Entails.pure_left fun hp => ?_
  simp only [NfsMadeR, sepConj_sepExists]
  refine sepExists_elim fun as' => ?_
  refine entails_trans (Entails.of_eq (show
      ((A ↦₆₄* tm) ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗
        ⌜(tmNfs tm).toNat = q.toNat + 8 * (n - M.nfs.length) ∧ as'.length = M.nfs.length ∧
            List.Sublist (as'.zip M.nfs) (tas.zip tbl)⌝ ∗
          memRegion q (8 * (n - M.nfs.length)) ∗ ((tmNfs tm) ↦₆₄* as') ∗ nfsCellsRO as' M.nfs)
      = ⌜(tmNfs tm).toNat = q.toNat + 8 * (n - M.nfs.length) ∧ as'.length = M.nfs.length ∧
            List.Sublist (as'.zip M.nfs) (tas.zip tbl)⌝ ∗
          ((A ↦₆₄* tm) ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗
            memRegion q (8 * (n - M.nfs.length)) ∗ ((tmNfs tm) ↦₆₄* as') ∗ nfsCellsRO as' M.nfs)
      from by ac_rfl)) ?_
  refine Entails.pure_left fun hq => ?_
  have hlen : tm.length = tmWords := hp.1.len
  have h3 : tmDs tm = tmDs tm0 := hp.2.1 3 (by decide) (by decide)
  have h4 : tmCtors tm = tmCtors tm0 := hp.2.1 4 (by decide) (by decide)
  have h6 : tmPfvs tm = tmPfvs tm0 := hp.2.1 6 (by decide) (by decide)
  refine entails_trans ?_ (sepExists_intro
    (P := fun y : List (BitVec 64) =>
      ⌜TmPinned R R32 M y⌝ ∗ (tmajOwned A M tm0 q n y ∗ tmajROPart A M y)) (tm ++ as'))
  have hpinned : TmPinned R R32 M (tm ++ as') := by
    unfold TmPinned
    rw [tmOf_app hlen, asOf_app hlen, h3, h6, h4]
    exact ⟨hpin.1, hpin.2.1, hpin.2.2, gl_InDom_nfsCells_sub htbl hq.2.1 hq.2.2⟩
  unfold tmajOwned tmajROPart
  rw [tmOf_app hlen, asOf_app hlen]
  refine entails_trans (pure_intro (φ := TmOK M tm ∧ TmKept tm0 tm ∧
    (tmNfs tm).toNat = q.toNat + 8 * (n - M.nfs.length) ∧ as'.length = M.nfs.length)
    ⟨hp.1, hp.2, hq.1, hq.2.1⟩) ?_
  exact Entails.pure_right hpinned (Entails.of_eq (by ac_rfl))

def msOwned : BitVec 64 → BitVec 64 → Nat → List TargetMajor → List (List (BitVec 64)) →
    List (List (BitVec 64)) → SepProp
  | _, _, _, [], _, _ => emp
  | A, q, n, M :: ms, tm0 :: msw, z =>
    tmajOwned A M tm0 q n (z.headD []) ∗
      msOwned (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw z.tail
  | _, _, _, _ :: _, [], _ => ⌜False⌝

/-- The READ-ONLY half of an MS made, class `i` at `z`'s `i`-th entry. -/
def msROPart : BitVec 64 → List TargetMajor → List (List (BitVec 64)) → SepProp
  | _, [], _ => emp
  | A, M :: ms, z => tmajROPart A M (z.headD []) ∗ msROPart (A + 64#64) ms z.tail

/-- Every class of the cut's MS' pinned, read with `getD` as `msROPart`'s lifting needs it. -/
def MsPinnedAll (R : RO) (R32 : RO32) (ms : List TargetMajor) (z : List (List (BitVec 64))) : Prop :=
  ∀ i (hi : i < ms.length), TmPinned R R32 ms[i] (z.getD i [])

/-- `TmPins` for every class the two lists have in common. Where the input words run out `msMadeR` is `⌜False⌝`,
so nothing is owed there. -/
def MsPins (R : RO) (R32 : RO32) : List TargetMajor → List (List (BitVec 64)) → Prop
  | [], _ => True
  | M :: ms, tm0 :: msw => TmPins R R32 M tm0 ∧ MsPins R R32 ms msw
  | _ :: _, [] => True

omit [XHost] in
/-- `MsLink` indexes its pins with `getD`; the split's recursion walks the two lists. -/
theorem msPins_of_index {R : RO} {R32 : RO32} :
    ∀ (ms : List TargetMajor) (msw : List (List (BitVec 64))),
      (∀ i (h1 : i < ms.length), i < msw.length → TmPins R R32 ms[i] (msw.getD i [])) →
      MsPins R R32 ms msw
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | M :: ms, tm0 :: msw, h => by
    refine ⟨h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), msPins_of_index ms msw fun i h1 h2 => ?_⟩
    exact h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)

theorem getD_zero_headD (z : List (List (BitVec 64))) : z.getD 0 [] = z.headD [] := by cases z <;> rfl

theorem getD_succ_tail (z : List (List (BitVec 64))) (i : Nat) :
    z.getD (i + 1) [] = z.tail.getD i [] := by cases z <;> rfl

/-- The read-only half of the whole MS' lies in the chunks when every class is pinned. -/
theorem gl_InDom_msROPart {R : RO} {R32 : RO32} :
    ∀ (A : BitVec 64) (ms : List TargetMajor) (z : List (List (BitVec 64))),
      MsPinnedAll R R32 ms z → gl_InDom R R32 (msROPart A ms z)
  | _, [], _, _ => gl_InDom_emp R R32
  | A, M :: ms, z, h => by
    have h0 : TmPinned R R32 M (z.headD []) := by
      rw [← getD_zero_headD]
      exact h 0 (Nat.zero_lt_succ _)
    have ht : MsPinnedAll R R32 ms z.tail := fun i hi => by
      rw [← getD_succ_tail]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    show gl_InDom R R32 (tmajROPart A M (z.headD []) ∗ msROPart (A + 64#64) ms z.tail)
    exact gl_InDom_sep (gl_InDom_tmajROPart h0) (gl_InDom_msROPart _ ms _ ht)

/-- The OWNED half of `msPart`: its pure facts (which say nothing about cells), the input words `msw` with
`MsLink` as `msPart` itself carries them, and `msOwned` in place of `msMadeR`. -/
def msPartOwned (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  ⌜msEnd T a g < 2 ^ 64 ∧ WrOK (slotW T g 5) (msEnd T a g - (slotW T g 5).toNat) ∧
    ∀ M ∈ g.ms2, M.nfs.length ≤ a.a.tbl.length⌝ ∗
    ∃∗ msw : List (List (BitVec 64)), ⌜MsLink T a g.ms2 msw⌝ ∗
      msOwned (slotW T g 5) (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length g.ms2 msw z

/-- The OWNED half of `callsPart`: `ctRest` is kept WHOLE (its `CtorsAt` fact is what `m_views` must read the
CCTLs out of; replacing it by a bare remainder would lose them). -/
def callsPartOwned (a : IArgs T GA) (g : G T) (hi : BitVec 64) (as : List (BitVec 64))
    (z : List (List (BitVec 64))) : SepProp :=
  ftPart T a g (kM T a) (slotW T g 5) ∗ msPartOwned T a g z ∗ ctRest T a g hi as

/-- **The owned part of `madeC .ed`** (`MO` of the instance): `madeC .ed` with the MS' read-only inner lists
taken out, and nothing else changed. -/
def edOwned (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  ccMade T a g (fun as => callsPartOwned T a g (slotW T g 7) as z) ∗ fcPart T a g (nCls T a)

def edROPart (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  ⌜MsPinnedAll a.a.R a.a.R32 g.ms2 z⌝ ∗ msROPart (slotW T g 5) g.ms2 z

def tmajLent (A : BitVec 64) (M : TargetMajor) (e : List (BitVec 64)) : SepProp :=
  ⌜TmOK M (tmOf e) ∧ RdOK A 64 ∧ (asOf e).length = M.nfs.length ∧
    RdOK (tmNfs (tmOf e)) (8 * (asOf e).length)⌝ ∗
    (A ↦₆₄ᵣ* tmOf e) ∗ ((tmNfs (tmOf e)) ↦₆₄ᵣ* asOf e)

/-- The read-only image of `msOwned`. -/
def msLent : BitVec 64 → List TargetMajor → List (List (BitVec 64)) → SepProp
  | _, [], _ => emp
  | A, M :: ms, z => tmajLent A M (z.headD []) ∗ msLent (A + 64#64) ms z.tail

/-- **The read-only view of the owned part** (`MV` of the instance): the cells of `MO` taken read-only. The
CTORS and formerTys components are the finished views the callees ask for, so that `m_views` has to assemble
only the MS' half; see `cctlNsRO` for why nothing weaker than `CtorsRO` can serve here. -/
def edLent (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  CtorsRO (slotW T g 6) g.ctors ∗ HsRO (slotW T g 7) g.ftc ∗ msLent (slotW T g 5) g.ms2 z

/-- **The split of an MS made**, class by class. -/
theorem msMade_split {R : RO} {R32 : RO32} {Tb : BitVec 64} (tas : List (BitVec 64))
    (tbl : List NestCtorNf) (htbl : GTbl R R32 Tb tas tbl) :
    ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor) (msw : List (List (BitVec 64))),
      MsPins R R32 ms msw →
      msMadeR tas tbl A q n ms msw ⊢ ∃∗ z : List (List (BitVec 64)),
        msOwned A q n ms msw z ∗ (⌜MsPinnedAll R R32 ms z⌝ ∗ msROPart A ms z)
  | A, q, n, [], msw, _ => by
    rw [msMadeR_nil]
    refine entails_trans ?_ (sepExists_intro
      (P := fun z : List (List (BitVec 64)) =>
        msOwned A q n [] msw z ∗ (⌜MsPinnedAll R R32 [] z⌝ ∗ msROPart A [] z)) [])
    have h0 : MsPinnedAll R R32 ([] : List TargetMajor) ([] : List (List (BitVec 64))) :=
      fun i hi => absurd hi (Nat.not_lt_zero i)
    show (emp : SepProp) ⊢ emp ∗ (⌜MsPinnedAll R R32 [] []⌝ ∗ emp)
    rw [sepConj_emp, emp_sepConj]
    exact entails_trans (pure_intro h0) (Entails.of_eq (sepConj_emp _))
  | A, q, n, M :: ms, [], _ => by
    show (⌜False⌝ : SepProp) ⊢ _
    exact fun _ hh => absurd hh.2 not_false
  | A, q, n, M :: ms, tm0 :: msw, hp => by
    show TmajMadeR A M tm0 q n tas tbl ∗
      msMadeR tas tbl (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw ⊢ _
    refine entails_trans (sepConj_mono (tmajMade_split A M tm0 q n tas tbl htbl hp.1)
      (msMade_split tas tbl htbl _ _ _ ms msw hp.2)) ?_
    simp only [sepExists_sepConj, sepConj_sepExists]
    refine sepExists_elim fun z => sepExists_elim fun e => ?_
    refine entails_trans (Entails.of_eq (show
        (⌜TmPinned R R32 M e⌝ ∗ (tmajOwned A M tm0 q n e ∗ tmajROPart A M e)) ∗
          (msOwned (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw z ∗
            (⌜MsPinnedAll R R32 ms z⌝ ∗ msROPart (A + 64#64) ms z))
        = ⌜TmPinned R R32 M e⌝ ∗ ⌜MsPinnedAll R R32 ms z⌝ ∗
            ((tmajOwned A M tm0 q n e ∗ msOwned (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw z) ∗
              (tmajROPart A M e ∗ msROPart (A + 64#64) ms z))
        from by ac_rfl)) ?_
    refine pure_elim fun hpe => pure_elim fun hpz => ?_
    have hall : MsPinnedAll R R32 (M :: ms) (e :: z) := by
      intro i hi
      cases i with
      | zero => exact hpe
      | succ i => exact hpz i (Nat.lt_of_succ_lt_succ hi)
    refine entails_trans ?_ (sepExists_intro
      (P := fun y : List (List (BitVec 64)) =>
        msOwned A q n (M :: ms) (tm0 :: msw) y ∗
          (⌜MsPinnedAll R R32 (M :: ms) y⌝ ∗ msROPart A (M :: ms) y)) (e :: z))
    show (tmajOwned A M tm0 q n e ∗ msOwned (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw z) ∗
      (tmajROPart A M e ∗ msROPart (A + 64#64) ms z) ⊢
      (tmajOwned A M tm0 q n e ∗ msOwned (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw z) ∗
        (⌜MsPinnedAll R R32 (M :: ms) (e :: z)⌝ ∗ (tmajROPart A M e ∗ msROPart (A + 64#64) ms z))
    exact entails_trans (pure_intro hall) (Entails.of_eq (by ac_rfl))

/-- **`msPart` split**: its pure facts and its `MsLink`'d input words stay, `msMadeR` becomes `msOwned` beside the
read-only lists and NFS cells. -/
theorem msPart_split {Tb : BitVec 64} (a : IArgs T GA) (g : G T)
    (htbl : GTbl a.a.R a.a.R32 Tb a.a.as a.a.tbl) :
    msPart T a g ⊢ ∃∗ z : List (List (BitVec 64)), msPartOwned T a g z ∗ edROPart T a g z := by
  unfold msPart
  refine pure_elim fun hP => ?_
  refine Entails.sepExists_elim fun msw => ?_
  refine pure_elim fun hlk => ?_
  have hpins : MsPins a.a.R a.a.R32 g.ms2 msw :=
    msPins_of_index _ _ fun i h1 h2 => (hlk.2 i (hlk.1 ▸ h2)).2.2 h1
  refine entails_trans (msMade_split a.a.as a.a.tbl htbl _ _ _ _ msw hpins) ?_
  refine Entails.sepExists_elim fun z => ?_
  refine Entails.sepExists_right z ?_
  unfold msPartOwned edROPart
  refine sepConj_mono_left ?_
  exact Entails.pure_right hP (Entails.sepExists_right msw (Entails.pure_right hlk (entails_refl _)))

theorem callsPart_split {Tb : BitVec 64} (a : IArgs T GA) (g : G T)
    (htbl : GTbl a.a.R a.a.R32 Tb a.a.as a.a.tbl) (hi : BitVec 64) (as : List (BitVec 64)) :
    callsPart T a g hi as ⊢
      ∃∗ z : List (List (BitVec 64)), callsPartOwned T a g hi as z ∗ edROPart T a g z := by
  unfold callsPart
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (msPart_split T a g htbl))) ?_
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun z => ?_
  refine entails_trans ?_ (sepExists_intro
    (P := fun y : List (List (BitVec 64)) =>
      callsPartOwned T a g hi as y ∗ edROPart T a g y) z)
  unfold callsPartOwned
  exact Entails.of_eq (by ac_rfl)

/-- A read-only part independent of the CTORS addresses floats out of `ccMade`, carrying its ghost with it. -/
theorem ccMade_split (a : IArgs T GA) (g : G T) (Q : List (BitVec 64) → SepProp)
    (Q' : List (BitVec 64) → List (List (BitVec 64)) → SepProp)
    (Z : List (List (BitVec 64)) → SepProp)
    (h : ∀ as, Q as ⊢ ∃∗ z : List (List (BitVec 64)), Q' as z ∗ Z z) :
    ccMade T a g Q ⊢ ∃∗ z : List (List (BitVec 64)), ccMade T a g (fun as => Q' as z) ∗ Z z := by
  unfold ccMade
  refine sepExists_elim fun as => ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (h as)))) ?_
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun z => ?_
  refine entails_trans (Entails.of_eq (by ac_rfl)) (entails_trans
    (sepExists_intro (P := fun y : List (BitVec 64) =>
      (⌜y.length = g.ctors.length ∧ RdOK (slotW T g 6) (8 * y.length) ∧ ∀ c ∈ y, RdOK c 8⌝ ∗
        ((slotW T g 6) ↦₆₄* y) ∗ RMcCc.cctlNs y g.ctors ∗ Q' y z) ∗ Z z) as)
    (sepExists_intro (P := fun w : List (List (BitVec 64)) => ∃∗ y : List (BitVec 64),
      (⌜y.length = g.ctors.length ∧ RdOK (slotW T g 6) (8 * y.length) ∧ ∀ c ∈ y, RdOK c 8⌝ ∗
        ((slotW T g 6) ↦₆₄* y) ∗ RMcCc.cctlNs y g.ctors ∗ Q' y w) ∗ Z w) z))

/-- **`made_in` at `madeC`**: `madeC .ed` re-arranged into the owned part and the read-only part at one shared
ghost `z`, which is the MS' own TMAJ words and comes out of `msMade`'s own existential. Only a re-association:
`MemImp` follows from a plain entailment (`MemImp.of_entails`), and no read-only cell of `madeC .ed` becomes an
owned cell of `MO`. -/
theorem made_in_C (nd : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a) (g : G T) :
    MemImp ((P0C T nd).made .ed a g)
      (∃∗ z : List (List (BitVec 64)), edOwned T a g z ∗ edROPart T a g z) := by
  have htbl : GTbl a.a.R a.a.R32 a.a.wT a.a.as a.a.tbl := (entry_facts T ha).1.2.2.2.1
  refine MemImp.of_entails ?_
  show ccMade T a g (callsPart T a g (slotW T g 7)) ∗ fcPart T a g (nCls T a) ⊢ _
  refine entails_trans (sepConj_mono_left
    (ccMade_split T a g _ _ _ (callsPart_split T a g htbl (slotW T g 7)))) ?_
  simp only [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun z => ?_
  refine entails_trans ?_ (sepExists_intro
    (P := fun y : List (List (BitVec 64)) => edOwned T a g y ∗ edROPart T a g y) z)
  unfold edOwned edROPart
  exact Entails.of_eq (by ac_rfl)

/-! ## `mr_ro`: the read-only part is read-only cells only -/

/-- A CS array read-only is read-only cells only. -/
theorem roPlain_CsRO (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) := by
  unfold CsRO
  exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

/-- An NFS cell read-only is read-only cells only. -/
theorem roPlain_NfsRO (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) := by
  unfold NfsRO
  exact ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_HsRO _ _))

theorem roPlain_nfsCellsRO : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | a :: as, e :: es => by
    show ROPlain (NfsRO a e ∗ nfsCellsRO as es)
    exact (roPlain_NfsRO _ _).sepConj (roPlain_nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp

theorem roPlain_tmajROPart (A : BitVec 64) (M : TargetMajor) (e : List (BitVec 64)) :
    ROPlain (tmajROPart A M e) := by
  unfold tmajROPart
  exact (roPlain_HsRO _ _).sepConj ((roPlain_HsRO _ _).sepConj
    ((roPlain_CsRO _ _ _).sepConj (roPlain_nfsCellsRO _ _)))

theorem roPlain_msROPart : ∀ (A : BitVec 64) (ms : List TargetMajor) (z : List (List (BitVec 64))),
    ROPlain (msROPart A ms z)
  | _, [], _ => ROPlain.emp
  | A, M :: ms, z => by
    show ROPlain (tmajROPart A M (z.headD []) ∗ msROPart (A + 64#64) ms z.tail)
    exact (roPlain_tmajROPart _ _ _).sepConj (roPlain_msROPart _ ms _)

/-- **`mr_ro` at `madeC`**: the read-only part of the cut's records is read-only byte cells only, so the caller
and each callee may hold a copy of it. -/
theorem mr_ro_C (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) : ROPlain (edROPart T a g z) :=
  (ROPlain.pure _).sepConj (roPlain_msROPart _ _ _)

theorem tmaj_views (A : BitVec 64) (M : TargetMajor) (e : List (BitVec 64)) :
    tmajLent A M e ∗ tmajROPart A M e ⊢ TmajRO A M := by
  refine entails_trans ?_ (sepExists_intro (P := fun t : List (BitVec 64) => TmajROw A M t) (tmOf e))
  unfold tmajLent tmajROPart
  rw [sepConj_assoc]
  refine pure_elim fun hp => ?_
  have hnfs : ((tmNfs (tmOf e)) ↦₆₄ᵣ* asOf e) ∗ nfsCellsRO (asOf e) M.nfs ⊢
      NfsTblRO (tmNfs (tmOf e)) M.nfs := by
    unfold NfsTblRO
    exact Entails.sepExists_right (asOf e) (Entails.pure_right ⟨hp.2.2.1, hp.2.2.2⟩ (entails_refl _))
  unfold TmajROw
  refine entails_trans (Entails.of_eq (show
      ((A ↦₆₄ᵣ* tmOf e) ∗ ((tmNfs (tmOf e)) ↦₆₄ᵣ* asOf e)) ∗
        (HsRO (tmDs (tmOf e)) M.ds ∗ HsRO (tmPfvs (tmOf e)) M.pfvs ∗
          CsRO (tmCtors (tmOf e)) M.ctors ∗ nfsCellsRO (asOf e) M.nfs)
      = (A ↦₆₄ᵣ* tmOf e) ∗ HsRO (tmDs (tmOf e)) M.ds ∗ HsRO (tmPfvs (tmOf e)) M.pfvs ∗
          CsRO (tmCtors (tmOf e)) M.ctors ∗
          (((tmNfs (tmOf e)) ↦₆₄ᵣ* asOf e) ∗ nfsCellsRO (asOf e) M.nfs) from by ac_rfl)) ?_
  exact Entails.pure_right ⟨hp.1, hp.2.1⟩
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hnfs))))

/-- The MS' half, class by class. -/
theorem ms_views : ∀ (A : BitVec 64) (ms : List TargetMajor) (z : List (List (BitVec 64))),
    msLent A ms z ∗ msROPart A ms z ⊢ msRO A ms
  | _, [], _ => by
    show (emp : SepProp) ∗ emp ⊢ emp
    rw [sepConj_emp]
    exact entails_refl _
  | A, M :: ms, z => by
    show (tmajLent A M (z.headD []) ∗ msLent (A + 64#64) ms z.tail) ∗
      (tmajROPart A M (z.headD []) ∗ msROPart (A + 64#64) ms z.tail) ⊢
      TmajRO A M ∗ msRO (A + 64#64) ms
    exact entails_trans (Entails.of_eq (by ac_rfl))
      (sepConj_mono (tmaj_views A M (z.headD [])) (ms_views _ ms _))

theorem m_views_C (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) :
    edLent T a g z ∗ edROPart T a g z ⊢
      msRO (slotW T g 5) g.ms2 ∗ HsRO (slotW T g 7) g.ftc ∗ CtorsRO (slotW T g 6) g.ctors := by
  have key : (msLent (slotW T g 5) g.ms2 z ∗ msROPart (slotW T g 5) g.ms2 z) ∗
      (HsRO (slotW T g 7) g.ftc ∗ CtorsRO (slotW T g 6) g.ctors) ⊢
      msRO (slotW T g 5) g.ms2 ∗ HsRO (slotW T g 7) g.ftc ∗ CtorsRO (slotW T g 6) g.ctors :=
    sepConj_mono_left (ms_views (slotW T g 5) g.ms2 z)
  show (CtorsRO (slotW T g 6) g.ctors ∗ HsRO (slotW T g 7) g.ftc ∗ msLent (slotW T g 5) g.ms2 z) ∗
    (⌜MsPinnedAll a.a.R a.a.R32 g.ms2 z⌝ ∗ msROPart (slotW T g 5) g.ms2 z) ⊢ _
  refine entails_trans (Entails.of_eq (show
      (CtorsRO (slotW T g 6) g.ctors ∗ HsRO (slotW T g 7) g.ftc ∗ msLent (slotW T g 5) g.ms2 z) ∗
        (⌜MsPinnedAll a.a.R a.a.R32 g.ms2 z⌝ ∗ msROPart (slotW T g 5) g.ms2 z)
      = ⌜MsPinnedAll a.a.R a.a.R32 g.ms2 z⌝ ∗
          ((msLent (slotW T g 5) g.ms2 z ∗ msROPart (slotW T g 5) g.ms2 z) ∗
            (HsRO (slotW T g 7) g.ftc ∗ CtorsRO (slotW T g 6) g.ctors))
      from by ac_rfl)) ?_
  exact pure_elim fun _ => key

/-- **One generated constant keeps its recursor's level parameters.** -/
theorem recTyOk_lps {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {g : ClassGen} {k : Nat}
    {rc : RecShape} {cvRi : CValH} {c : Nat} {σ σ' : RState} {x : CValH}
    (h : @classRecTyOkF2 RState I mode fe g k rc cvRi c σ = .ok (x, σ')) : x.lps = rc.cvR.lps := by
  rw [classRecTyOkF2] at h
  cases h1 : @targetMajorAtF2 RState I g.cls c σ with
  | error e => rw [RM.bind_err h1] at h; cases h
  | ok q =>
    obtain ⟨ciF2, σ1⟩ := q
    rw [RM.bind_ok h1] at h
    simp only at h
    split at h
    case _ =>
      split at h
      case _ =>
        cases h2 : @classGenRecTyF2 RState I g c σ1 with
        | error e => rw [RM.bind_err h2] at h; cases h
        | ok r =>
          obtain ⟨gty?, σ2⟩ := r
          rw [RM.bind_ok h2] at h
          cases gty? with
          | none => cases h
          | some gty =>
            dsimp only at h
            cases h3 : @classRecTyCheckF2 RState I mode fe cvRi ⟨rc.cvR.name, rc.cvR.levelParams, gty⟩ σ2 with
            | error e => rw [RM.bind_err h3] at h; cases h
            | ok u =>
              rw [RM.bind_ok h3] at h
              have h' : (Except.ok (⟨rc.cvR.name, rc.cvR.levelParams, gty⟩, u.2) :
                Except Stop (CValH × RState)) = .ok (x, σ') := h
              cases h'
              rfl
      case _ => cases h
    case _ => cases h

/-- **`rto_lps`'s core**: every answered constant's level parameters are its recursor's. -/
theorem rto_lps_of (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (g : ClassGen) (k : Nat) :
    ∀ (rcs : List RecShape) (cvs : List CValH) (cs : List Nat) (σ σ' : RState) (v : List CValH),
      @classRecTysOkF2 RState I mode fe g k rcs cvs cs σ = .ok (v, σ') →
        ∀ j (hj : j < v.length) (hj' : j < rcs.length), (v[j]).lps = (rcs[j]).cvR.lps
  | [], cvs, cs, σ, σ', v, h => by
    have h' : (Except.ok ([], σ) : Except Stop (List CValH × RState)) = .ok (v, σ') := by
      rw [← h]; cases cvs <;> cases cs <;> rfl
    cases h'
    intro j hj; simp at hj
  | rc :: rcs, [], cs, σ, σ', v, h => by
    have h' : (@classRecTysOkF2 RState I mode fe g k (rc :: rcs) [] cs σ) =
        (fail (.internal "generated recursor: recursor list") : RM (List CValH)) σ := by
      cases cs <;> rfl
    rw [h'] at h; cases h
  | rc :: rcs, cvF2 :: cvs, [], σ, σ', v, h => by cases h
  | rc :: rcs, cvF2 :: cvs, c :: cs, σ, σ', v, h => by
    have e : @classRecTysOkF2 RState I mode fe g k (rc :: rcs) (cvF2 :: cvs) (c :: cs) = (do
        let x ← @classRecTyOkF2 RState I mode fe g k rc cvF2 c
        let xs ← @classRecTysOkF2 RState I mode fe g k rcs cvs cs
        pure (x :: xs)) := rfl
    rw [e] at h
    cases h1 : @classRecTyOkF2 RState I mode fe g k rc cvF2 c σ with
    | error e => rw [RM.bind_err h1] at h; cases h
    | ok q =>
      obtain ⟨x, σ1⟩ := q
      rw [RM.bind_ok h1] at h
      cases h2 : @classRecTysOkF2 RState I mode fe g k rcs cvs cs σ1 with
      | error e => rw [RM.bind_err h2] at h; cases h
      | ok r =>
        obtain ⟨xs, σ2⟩ := r
        rw [RM.bind_ok h2] at h
        have h' : (Except.ok (x :: xs, σ2) : Except Stop (List CValH × RState)) = .ok (v, σ') := h
        cases h'
        intro j hj hj'
        match j with
        | 0 => exact recTyOk_lps h1
        | n + 1 =>
          simp only [List.getElem_cons_succ]
          exact rto_lps_of I mode fe g k rcs cvs cs σ1 _ xs h2 n (by simpa using hj) (by simpa using hj')

noncomputable def xPick (nd : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a) :
    {q : BitVec 64 × BitVec 64 × List (BitVec 64) × SepProp //
      ((P0C T nd).sig.xcells a.a ⊢ (a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗
        (shRecs (shOf a.a).1 ↦₆₄ᵣ* (shOf a.a).2.2.2) ∗ a.a.b.cells ∗ ROCells a.a.R ∗
        ROCells32 a.a.R32 ∗
        RdRO a.a.rdA a.a.rd (nCls T a) q.1 q.2.1 q.2.2.1 ∗ HsRO q.2.1 a.a.rd.recCls ∗
        HsRO a.a.pL a.a.params ∗ q.2.2.2) ∧
      ((a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗
        (shRecs (shOf a.a).1 ↦₆₄ᵣ* (shOf a.a).2.2.2) ∗ a.a.b.cells ∗ ROCells a.a.R ∗
        ROCells32 a.a.R32 ∗
        RdRO a.a.rdA a.a.rd (nCls T a) q.1 q.2.1 q.2.2.1 ∗ HsRO q.2.1 a.a.rd.recCls ∗
        HsRO a.a.pL a.a.params ∗ q.2.2.2 ⊢ (P0C T nd).sig.xcells a.a) ∧
      RdFits a.a.rd q.2.2.1 ∧ RdOK q.1 (24 * a.a.rd.slots.length)} :=
  Classical.indefiniteDescription _ (by
    have hS := shape_of T ha
    obtain ⟨hIn, -, hacc, hacc32, -⟩ := entry_facts T ha
    obtain ⟨rw, hrw, hrwl, hrdS, hrdC, hslots, hrec, -⟩ := hIn.2.1
    obtain ⟨sw, hswIn, hswl, hswf, hswrd⟩ := gl_gslots hslots hacc
    obtain ⟨-, -, -, -, hlt, hfit⟩ := gl_rdFits hslots (gl_nslots_lt hIn)
    refine ⟨(rw.getD 1 0#64, rw.getD 2 0#64, gl_Ps sw a.a.rd.slots.length,
      ((a.a.wR + 24#64) ↦₆₄ᵣ rw.getD 3 0#64)), ?_, ?_,
      ⟨by simp [gl_Ps], hlt, hfit⟩, hswrd⟩
    · have hcp : gl_Cp a.a.R a.a.R32 ((a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗
          (shRecs (shOf a.a).1 ↦₆₄ᵣ* (shOf a.a).2.2.2) ∗ HsRO (rw.getD 2 0#64) a.a.rd.recCls ∗
          HsRO a.a.pL a.a.params) :=
        gl_Cp_sep (gl_Cp_words hS.hdrIn) (gl_Cp_sep (gl_Cp_words hS.rwIn)
          (gl_Cp_sep (gl_Cp_hs hrec hacc32) (gl_Cp_hs hIn.2.2.1 hacc32)))
      refine entails_trans
        (Entails.of_eq (gl_xc_rdro (x := a.a.toGenA) nd hrw hrwl hrdS hrdC hswIn hswl hswf)) ?_
      refine entails_trans (sepConj_mono_right (sepConj_mono_right
        (entails_trans (Entails.of_eq (show
              (ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells)
              = (ROCells a.a.R ∗ ROCells32 a.a.R32) ∗ a.a.b.cells from by ac_rfl))
          (sepConj_mono_left hcp)))) ?_
      exact Entails.of_eq (by dsimp only; ac_rfl)
    · have h4 : 8 * rw.length = 32 := by rw [hrwl]
      have hr32 : gl_InRange a.a.R a.a.R32 a.a.wR (24 + 8) :=
        gl_InRange_mono (by omega) (h4 ▸ gl_InRange_of_InRO hrw)
      have hdom : gl_InDom a.a.R a.a.R32
          ((a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗ ((shRecs (shOf a.a).1 ↦₆₄ᵣ* (shOf a.a).2.2.2) ∗
            (RdRO a.a.rdA a.a.rd (nCls T a) (rw.getD 1 0#64) (rw.getD 2 0#64)
                (gl_Ps sw a.a.rd.slots.length) ∗
              (HsRO (rw.getD 2 0#64) a.a.rd.recCls ∗
                (HsRO a.a.pL a.a.params ∗ ((a.a.wR + 24#64) ↦₆₄ᵣ rw.getD 3 0#64)))))) :=
        gl_InDom_sep (gl_InDom_words64 _ _ (gl_InRange_of_InRO hS.hdrIn))
          (gl_InDom_sep (gl_InDom_words64 _ _ (gl_InRange_of_InRO hS.rwIn))
            (gl_InDom_sep (gl_InDom_rdRO (x := a.a.toGenA) hrw hrwl hswIn hswl hswf (nCls T a))
              (gl_InDom_sep (gl_InDom_hs hrec)
                (gl_InDom_sep (gl_InDom_hs hIn.2.2.1)
                  (gl_InDom_ro64 (gl_InRange_shift (d := 24) hr32))))))
      refine entails_trans (Entails.of_eq (show
          ((a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗
            (shRecs (shOf a.a).1 ↦₆₄ᵣ* (shOf a.a).2.2.2) ∗ a.a.b.cells ∗ ROCells a.a.R ∗
            ROCells32 a.a.R32 ∗
            RdRO a.a.rdA a.a.rd (nCls T a) (rw.getD 1 0#64) (rw.getD 2 0#64)
                (gl_Ps sw a.a.rd.slots.length) ∗
            HsRO (rw.getD 2 0#64) a.a.rd.recCls ∗
            HsRO a.a.pL a.a.params ∗ ((a.a.wR + 24#64) ↦₆₄ᵣ rw.getD 3 0#64))
          = (((a.a.pa ↦₆₄ᵣ* (shOf a.a).1) ∗ ((shRecs (shOf a.a).1 ↦₆₄ᵣ* (shOf a.a).2.2.2) ∗
                (RdRO a.a.rdA a.a.rd (nCls T a) (rw.getD 1 0#64) (rw.getD 2 0#64)
                    (gl_Ps sw a.a.rd.slots.length) ∗
                  (HsRO (rw.getD 2 0#64) a.a.rd.recCls ∗
                    (HsRO a.a.pL a.a.params ∗ ((a.a.wR + 24#64) ↦₆₄ᵣ rw.getD 3 0#64))))))
              ∗ (ROCells a.a.R ∗ ROCells32 a.a.R32)) ∗ a.a.b.cells from by ac_rfl)) ?_
      exact entails_trans (sepConj_mono_left (gl_absorb hdom))
        (Entails.of_eq (show (ROCells a.a.R ∗ ROCells32 a.a.R32) ∗ a.a.b.cells
          = (ROCells a.a.R ∗ ROCells32 a.a.R32 ∗ a.a.b.cells) from by ac_rfl)))

theorem xacc_C (nd : Nat) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a) :
    (P0C T nd).sig.xacc a.a → RdOK a.a.pa (8 * (shOf a.a).1.length) ∧
      RdOK (shRecs (shOf a.a).1) (8 * (shOf a.a).2.2.2.length) ∧ a.a.b.acc ∧ ROAcc a.a.R ∧
      RdOK a.a.rdA 24 ∧ RdOK (xPick T nd a ha).1.1 (24 * a.a.rd.slots.length) := by
  rintro ⟨hRA, -, hBA⟩
  have hS := shape_of T ha
  obtain ⟨hIn, -, hacc, -, -⟩ := entry_facts T ha
  obtain ⟨rw, hrw, hrwlen, -⟩ := hIn.2.1
  have hrw' : InRO a.a.R a.a.rdA rw := hrw
  have hrd : RdOK a.a.rdA (8 * rw.length) := inRO_rdok hrw' hacc
  rw [hrwlen] at hrd
  exact ⟨inRO_rdok hS.hdrIn hacc, inRO_rdok hS.rwIn hacc, hBA, hRA,
    fun j hj => hrd j (by omega), (xPick T nd a ha).2.2.2.2⟩

/-! ## `xcells_close` with the read-only part of the records coming back with it -/

/-- One factor beside `ROCells R` is absorbed into it when its cells are cells of `R`. -/
theorem ro_absorb_mid {R : RO} {R32 : RO32} (A B : SepProp) (h : gl_InDom R R32 B) :
    (A ∗ (ROCells R ∗ ROCells32 R32)) ∗ B ⊢ A ∗ (ROCells R ∗ ROCells32 R32) :=
  entails_trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_right (gl_absorb h))

theorem close_with_mr {R : RO} {R32 : RO32} (A1 A2 A3 A6 A7 A8 A9 B Xc : SepProp)
    (hclose : A1 ∗ A2 ∗ A3 ∗ ROCells R ∗ ROCells32 R32 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ⊢ Xc)
    (h : gl_InDom R R32 B) :
    A1 ∗ A2 ∗ A3 ∗ ROCells R ∗ ROCells32 R32 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ B ⊢ Xc :=
  entails_trans (Entails.of_eq (by ac_rfl))
    (entails_trans (ro_absorb_mid (A1 ∗ A2 ∗ A3 ∗ A6 ∗ A7 ∗ A8 ∗ A9) B h)
      (entails_trans (Entails.of_eq (by ac_rfl)) hclose))

theorem edMRDom_C (a : IArgs T GA) (g : G T) (z : List (List (BitVec 64))) :
    gl_InDom a.a.R a.a.R32 (edROPart T a g z) := by
  unfold edROPart
  exact gl_InDom_dep (gl_InDom_pure _ _ _) fun _ _ hp _ _ => gl_InDom_msROPart _ _ _ hp.2

end ConLecheX86.F2.Prove.F11.DgenREdP0

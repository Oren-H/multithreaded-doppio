import ConLecheX86.F2.Prove.F9.FlushInstTheMAt
import DoppioParModel.Record

/-!
# One worker on the working model of the binary

The release's proof about its bytes reads the model `theCheckerM3RAtU5R` (`ConLecheX86/Hand/F2`), with the views
`viewsM3RAt` and the links `linksM3RAt`. Here the general theorems of `Range.lean` and `Record.lean` are put on it:

* `recordLawM3RAt`: the recording function keeps the views, with the property `StoredResT`;
* `workerFold_claim`: the end of a worker's fold, from the state that the release's fold starts from, is the worker's
  claim about the records that con-leche's own parser and prelude give for the file;
* `accOwnB_of_ranges`: when the claims of the ranges `0` to `n` all hold, with the ranges of the loop in
  `checker/par/start/_start.s`, con-leche accepts the file, in the very words of the release (`AccOwnB`).

This is about the model. That the instructions of `checker/par/asm/` do what `RangeFold` says is step 5 of
`PLAN-parallel.md`, proved in `par/DoppioParAsm/`; nothing here speaks of processes.
-/

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLawsR GrowsW)
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (ifaceWholeAtR ifaceWholeMapAtR initOf)
open ConLecheX86.F2.Prove.F9.AcceptTAtAt (viewsM3RAt linksM3RAt FlushKeepFAt flushKeep_at)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace Doppio.Par

section
variable {C : CoreI} {KOK : Env → Env → EnvV → C.CS → Prop} (K : ColdI C) (indArm : List CInfoH → Nat → AM C Unit)
  (front : ByteArray → ByteArray → Except Exit (DS C × List DeclH))

/-- **The law of the recording function**, over any core and any arms of the release's parts, with the property
`StoredResT`: a string literal in a recorded constant comes behind `Char.ofNat`. -/
theorem recordLawRF2 (hC : CoreSpec C KOK) (hK : ColdSpec C KOK K)
    (L : Links (thePartsRF2 C K indArm front) (theViewsRF2 C K indArm front KOK)) :
    RecordLaw (thePartsRF2 C K indArm front) (theViewsRF2 C K indArm front KOK)
      (recordM C (kindPartsHRF2 C K indArm).kind) Kept.StoredResT := by
  refine recordLaw_of L ?_ ?_
  · intro σ σ' x E' hI _ hx h hb hf hpure hJ
    obtain ⟨P, hB⟩ := hI
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hx
    have hbd : basisNamesOk d = true := (hK.basisNamesOkH (hC.wf hB.kok) hd hb).symm
    simp only [theViewsRF2, hd, hB.dec, Option.getD_some] at hpure
    rcases recordM_link hC hB hd h hbd hf hpure hJ with ⟨hB', hpins, -, hxt⟩ | hfull
    · refine .inl ⟨⟨E', hB'⟩, hpins, by simp only [theViewsRF2, hB'.dec, Option.getD_some], fun y hy => ?_⟩
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hy
      have he' := Kept.decD_ext hxt he
      exact ⟨by simp only [theViewsRF2, he', Option.isSome_some], by simp only [theViewsRF2, he, he']⟩
    · exact .inr hfull
  · rintro σ ⟨P, hB⟩
    simp only [theViewsRF2, hB.dec, Option.getD_some]
    exact hB.facts.res

end

/-- **What a worker of the binary's model does with a record before its range.** -/
noncomputable abbrev recordM3R (L2 : Lim2) : DeclH → AM (knotCoreF2 L2 (knotBodiesF2 L2)) Unit :=
  recordM (knotCoreF2 L2 (knotBodiesF2 L2))
    (kindPartsHRF2 (knotCoreF2 L2 (knotBodiesF2 L2))
      (theColdF2 (knotCoreF2 L2 (knotBodiesF2 L2)) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2))))
      (indArmHRF2 (knotCoreF2 L2 (knotBodiesF2 L2))
        (theColdF2 (knotCoreF2 L2 (knotBodiesF2 L2)) (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2)))))).kind

/-- **The law at the binary's model.** -/
theorem recordLawM3RAt (L2 : Lim2) {rd : ConLecheX86.Model.Parse.LineReader}
    (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32)
    {init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS}
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (init n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) init) :
    RecordLaw (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB init) (viewsM3RAt L2 rd room cap preB init)
      (recordM3R L2) Kept.StoredResT := by
  have hC := knotCore_specF2 L2 (b := false) (ConLecheX86.F2.Prove.Head.knotBodies_ok L2)
    (fun _ => ConLecheX86.F2.Prove.Head.knotLaw L2)
  have hK := theCold_spec'F2 (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false)
    (thePinArmsF2 (knotCoreF2 L2 (knotBodiesF2 L2))) (thePinArms_specF2 hC)
  exact recordLawRF2 _ _ _ hC hK (linksM3RAt L2 hrd hcap1 hcap2 hinitS hinit)

section
variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} {M : LMap} {O : Outer L2} {L : IfaceWholeLawsR L2 rd room cap preB}
  {init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS}

/-- **A worker's fold has ended**: the release's front returned the state `σ` and the records `rs` for the file `b` and
the pins `pb`; from the state behind the front (`retopSt`, as in the release's `AcceptTAtAtOwn`) the fold with the range
that starts at `lo` went over the first `hi` records, with the release's flush, and gave up at none. -/
def WorkerFold (M : LMap) (O : Outer L2) (L : IfaceWholeLawsR L2 rd room cap preB)
    (init : Nat → Store → (knotCoreF2 L2 (knotBodiesF2 L2)).CS)
    (F : ConLecheX86.Prove.F9.Flush.FlushI (ifaceWholeAtR M O L init)) (b pb : ByteArray) (lo hi : Nat) : Prop :=
  ∃ (σ : (ifaceWholeAtR M O L init).P.St) (rs : List (ifaceWholeAtR M O L init).P.Rec)
    (g0 : (ifaceWholeAtR M O L init).G) (σn : (ifaceWholeAtR M O L init).P.St) (gn : (ifaceWholeAtR M O L init).G),
    (ifaceWholeAtR M O L init).P.front b pb = .ok (σ, rs) ∧
    ConLecheX86.F2.Flush.Tiers.scrBase (σ : St L2).core.store.top ≤ M.arenaWords ∧
    (∀ r ∈ rs, F.LiveF (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ) g0 r) ∧
    RangeFold (ifaceWholeAtR M O L init).P (recordM3R L2) (ifaceWholeAtR M O L init).Grows F.Fl lo
      (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ) g0 (rs.take hi) σn gn

/-- **What one worker's yes says of a file**, in con-leche's words alone: con-leche parses the prelude text and the file,
and the worker's claim (`WorkerClaimJ`) holds for the places `lo ≤ k < hi` of the declarations that they give. -/
def RangeClaim (preB b pb : ByteArray) (lo hi : Nat) : Prop :=
  PinsNoStr (ConLecheX86.Model.Pins.pinsOfBuf pb) → ∃ (r1 r : Frontend.ParseResultD),
    Frontend.parseChunks [preB] = .ok r1 ∧ Frontend.parseChunks [b] = .ok r ∧
      WorkerClaimJ (ConLecheX86.Model.Pins.pinsOfBuf pb) Kept.StoredResT
        (Frontend.preparePrelude ⟨r1.decls⟩ r.decls).toList (fun k => lo ≤ k ∧ k < hi)

/-- **The end of a worker's fold is its claim**, about the records of con-leche's own parser and prelude. `hLs` (every
record stays live over a recorded one) is a fact of the layout; `liveStep_flushWAt` gives it for the release's flush. -/
theorem workerFold_claim (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)
    (hW : M.arenaWords ≤ 2 ^ 32)
    (hinitS : ∀ n st, (knotCoreF2 L2 (knotBodiesF2 L2)).store (init n st) = st)
    (hinit : InitOK (knotCoreF2 L2 (knotBodiesF2 L2)) (KOKB false) init)
    (F : ConLecheX86.Prove.F9.Flush.FlushI (ifaceWholeAtR M O L init)) (hK : FlushKeepFAt M O L init F)
    (hLs : LiveStep (ifaceWholeAtR M O L init).P (recordM3R L2) (ifaceWholeAtR M O L init).Grows F.LiveF)
    {b pb : ByteArray} {lo hi : Nat} (h : WorkerFold M O L init F b pb lo hi) : RangeClaim preB b pb lo hi := by
  intro hs
  obtain ⟨σ, rs, g0, σn, gn, hfront, hscr, hlive, hfold⟩ := h
  obtain ⟨r1, r, hpre, hparse, hprep, hpins⟩ := ConLecheX86.Hand.Own.OwnF2.ownFrontM3RAt L2 hrd h1 h2 hinitS hfront
  have hL := linksM3RAt L2 hrd (room := room) (preB := preB) h1 h2 hinitS hinit
  obtain ⟨hI, henv, hrs, -⟩ := hL.front hfront
  obtain ⟨hIt, henvt, hdec⟩ := ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt_keep hW hscr hI
  have hclaim := rangeFold_claim (V := viewsM3RAt L2 rd room cap preB init) hL
    (recordLawM3RAt L2 hrd h1 h2 hinitS hinit) hLs
    (fun σ g σ' g' hI hfl =>
      let k := flushKeep_at hK σ g σ' g' hI hfl
      ⟨k.inv, k.env, k.pins, k.recs⟩)
    hfold hIt (hpins.symm ▸ hs) (henvt.trans henv)
    (fun x hx => ⟨hlive x hx, (F.liveF_live _ g0 x (hlive x hx)).1⟩)
  have hmap : rs.map ((viewsM3RAt L2 rd room cap preB init).declOf
      (ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt M.arenaWords σ)) =
      rs.map ((viewsM3RAt L2 rd room cap preB init).declOf σ) := List.map_congr_left fun y _ => hdec y
  refine ⟨r1, r, hpre, hparse, ?_⟩
  rw [← hprep, ← hmap, ← hpins]
  exact hclaim

end

section
variable [XHost] {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
  {preB : ByteArray} {M : LMap} {O : Outer L2} {L : IfaceWholeLawsR L2 rd room cap preB}

/-- **Every record stays live over a worker's step, at the release's flush interface**: what keeps a record live is the
growth of the layout alone, whatever the step wrote. -/
theorem liveStep_flushWAt (DFA : ConLecheX86.F2.Prove.F9.FlushInst.DeclFacts2At M L2)
    (Cv : ConLecheX86.F2.Prove.F9.FlushInst.CapView O)
    (V : ConLecheX86.Prove.F9.FlushInst.BndSplit (ifaceWholeMapAtR M O L))
    (Fl : St L2 → DG O → St L2 → DG O → Prop)
    (hFl : ∀ σ g σ' g', Fl σ g σ' g' → ConLecheX86.F2.Prove.F9.FlushInst.FlMoveW Cv σ g σ' g') :
    LiveStep (ifaceWholeMapAtR M O L).P (recordM3R L2) (ifaceWholeMapAtR M O L).Grows
      (ConLecheX86.F2.Prove.F9.FlushInst.flushWAt M O L DFA Cv V Fl hFl).LiveF := by
  intro before _ σ g σ' g' y x hl _ hg
  change ConLecheX86.F2.Prove.F9.FlushInst.LiveFW Cv σ' g' y
  refine ⟨(ifaceWholeMapAtR M O L).live_kind σ g σ' g' y hl.1 hg, ?_⟩
  have hpt := Cv.pt_grows _ _ _ _ (ConLecheX86.F2.Prove.F9.FlushInst.growsW_o hg)
  exact hpt.symm ▸ hl.2

end

/-- **With a range that starts at 0 the worker's fold is the release's** (`FoldF`): the definition of `RangeFold` adds
nothing to it but the recording. -/
theorem foldF_iff_rangeFold {I : ConLecheX86.Prove.F9.Decl.Iface} {Fl : I.P.St → I.G → I.P.St → I.G → Prop}
    {rec : I.P.Rec → WM I.P.St Unit} {σ0 σ : I.P.St} {g0 g : I.G} {rs : List I.P.Rec} :
    ConLecheX86.Prove.F9.Decl.Cap16Fold.FoldF I Fl σ0 g0 rs σ g ↔ RangeFold I.P rec I.Grows Fl 0 σ0 g0 rs σ g := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | step r _ hs hg ih => exact .step r ih (by rw [rangeStep, ite_eq_right (Nat.not_lt_zero _)]; exact hs) hg
    | flush _ hf ih => exact .flush ih hf
  · intro h
    induction h with
    | nil => exact .nil
    | step r _ hs hg ih => exact .step r ih (by rw [rangeStep, ite_eq_right (Nat.not_lt_zero _)] at hs; exact hs) hg
    | flush _ hf ih => exact .flush ih hf

/-- **ALL WORKERS TOGETHER, IN THE MODEL**: the ranges `0` to `n` of the loop in `checker/par/start/_start.s` (the first
starts at 0, each ends where the next one starts, the last at 2^64-1). When every range's claim holds, con-leche's plain
checking function accepts the file: `AccOwnB`, which the release's fold gives for one process. The workers have nothing
else in common: each may have its own memory map and its own flushes. -/
theorem accOwnB_of_ranges {preB b pb : ByteArray} (n : Nat) (lo : Nat → Nat) (h0 : lo 0 = 0)
    (hlen : ∀ (r1 r : Frontend.ParseResultD), Frontend.parseChunks [preB] = .ok r1 → Frontend.parseChunks [b] = .ok r →
      (Frontend.preparePrelude ⟨r1.decls⟩ r.decls).toList.length ≤ 2 ^ 64 - 1)
    (h : ∀ i, i ≤ n → RangeClaim preB b pb (lo i) (if i = n then 2 ^ 64 - 1 else lo (i + 1))) :
    ConLecheX86.Hand.Own.Claim.AccOwnB preB b pb := by
  intro hs
  obtain ⟨r1, r, hpre, hparse, -⟩ := h 0 (Nat.zero_le n) hs
  refine ⟨r1, r, _, hpre, hparse, recombine_loopJ storedResT_empty n lo h0 (hlen r1 r hpre hparse) fun i hi => ?_⟩
  obtain ⟨r1', r', hpre', hparse', hc⟩ := h i hi hs
  obtain rfl : r1 = r1' := Except.ok.inj (hpre.symm.trans hpre')
  obtain rfl : r = r' := Except.ok.inj (hparse.symm.trans hparse')
  exact hc

end Doppio.Par

#print axioms Doppio.Par.recordLawM3RAt
#print axioms Doppio.Par.workerFold_claim
#print axioms Doppio.Par.accOwnB_of_ranges
#print axioms Doppio.Par.liveStep_flushWAt
#print axioms Doppio.Par.foldF_iff_rangeFold

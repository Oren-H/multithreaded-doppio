import DoppioParAsm.Release.LowLeg
import DoppioParAsm.Release.ViewFree

/-!
# The two tries of `rg_cl_fold`

`tries_of` proves `Tries`, the hypothesis of `fold_range` about the first and the later tries: from the release's cycle of tries
(`Cycle.lean`), the exchange of the two words that hold the number of records (`LowTurn.lean`), the loop over the later tries
(`LowRounds.lean`) and one later fold (`LowLeg.lean`). What stays a hypothesis are facts of the parts: at the host itself (`P`) and
at the hosts that let the folds write to certain places only (`PN`).
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (WM)
open ConLecheX86.Check (CallArgs SliceOk)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK wr_from)
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.Exit (Saved)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.PinsM (ERec2 ERec2Q)
open ConLecheX86.Isa
open ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)
open ConLecheX86.F2.Again ConLecheX86.F2.Again.Narrow
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)

namespace Doppio.Par.Second

open Doppio.Par.EntryR (disj_swap sub_heap word_at word_same set_same some_pair Pair AtPair SameBut exact_frame savedOf Marked Lowered Ended Tries TryAt)

theorem one_eq {A : SepProp} (hA : One A) {K : Heap} (h : A.holds K) : exactly K = A :=
  SepProp.Entails.antisymm (exactly_of h) fun g hg => hA g K hg h

theorem set_get {ws : List (BitVec 64)} {i : Nat} (h : i < ws.length) (u : BitVec 64) : (ws.set i u).getD i 0#64 = u := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h]; rfl

/-! ## The heaps with the front's own number -/

section

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}

/-- **The entry's heaps with the front's own number `M`** in place of the lowered one: they are what the release's `cl_fold` has
behind its copy (`Marked1`). `K`: the heap without that word. -/
theorem marked_raise {P : PartsF2 code ro k0 k1} {x : CallArgs} {lo hi : BitVec 64} {w : Saved} {hT hE : Heap} {ws : List (BitVec 64)} (hM : Marked P x lo hi w hT hE ws) :
    ∃ (hW K : Heap) (M : Nat), M < 2 ^ 32 ∧ exactly hW = (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 M) ∗ exactly K ∧ exactly hT = (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 (min hi.toNat M)) ∗ exactly K ∧
      (exactly K ⊢ CntCell (Wof x) lo ∗ anyHeap) ∧ ws.getD 150 0#64 = BitVec.ofNat 64 (min hi.toNat M) ∧ Marked1 P x w hW hE (ws.set 150 (BitVec.ofNat 64 M)) := by
  obtain ⟨hW, hR, M, hwh, hlt, e1, e2⟩ := hM.low.full
  have hA : One (((Wof x + 2560#64) ↦₆₄ lo) ∗ exactly hR) := (one_word _ _).sep (one_exactly _)
  unfold EntryR.Two at e1 e2
  rw [sepConj_assoc] at e1 e2
  obtain ⟨c, K, hd, eT, hc, hK⟩ : (((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 (min hi.toNat M)) ∗ (((Wof x + 2560#64) ↦₆₄ lo) ∗ exactly hR)).holds hT := by rw [← e2]; exact rfl
  obtain ⟨c', K', hd', eW, hc', hK'⟩ : (((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 M) ∗ (((Wof x + 2560#64) ↦₆₄ lo) ∗ exactly hR)).holds hW := by rw [← e1]; exact rfl
  obtain rfl : K' = K := hA _ _ hK' hK
  rw [← one_eq hA hK] at e1 e2
  have hdE := hM.disj
  rw [eT, Heap.disjoint_union_left hd] at hdE
  have hdW : hW.Disjoint hE := by
    rw [eW, Heap.disjoint_union_left hd']
    exact ⟨disj_swap (Loose.owns_word64 _ _) (Loose.owns_word64 _ _) hdE.1 hc hc', hdE.2⟩
  have hu : exactly (K'.union hE) = exactly K' ∗ exactly hE := exactly_union hdE.2
  have f1 : exactly (hT.union hE) = ((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 (min hi.toNat M)) ∗ exactly (K'.union hE) := by rw [exactly_union hM.disj, e2, hu, sepConj_assoc]
  have f2 : exactly (hW.union hE) = ((Wof x + 1200#64) ↦₆₄ BitVec.ofNat 64 M) ∗ exactly (K'.union hE) := by rw [exactly_union hdW, e1, hu, sepConj_assoc]
  obtain ⟨Z, hZ⟩ := word_at 150 (Wof x) ws (by rw [hM.len]; decide)
  have hb := hM.block _ rfl
  have hZ0 := hZ (ws.getD 150 0#64)
  rw [set_same _ (by rw [hM.len]; decide)] at hZ0
  rw [hZ0, sepConj_assoc] at hb
  obtain ⟨e, hZK⟩ := word_same (a := Wof x + 1200#64) (by rw [← f1]; exact rfl) hb
  refine ⟨hW, K', M, hlt, e1, e2, entails_trans (exactly_of hK) (sepConj_mono_right (entails_anyHeap _)), e.symm,
    ⟨⟨hwh.el, hwh.view, hwh.areas, hwh.own, hwh.reg, hwh.inside⟩, hM.boot, hM.words, hdW, by rw [List.length_set]; exact hM.len, ?_⟩⟩
  rw [f2, hZ, sepConj_assoc]
  exact sepConj_mono_right (exactly_of hZK)

/-- What the first try needs of the parts at its host. -/
structure FirstAt (P : PartsF2 code ro k0 k1) (x : CallArgs) (lo hi : BitVec 64) (Claim : Prop) where
  reads : Reads P x
  T : CutTiers P hi.toNat
  ok : CutOK P T x
  record : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit
  fold : (withTbl (rangeFoldC (P.M x).I record (P.L x))).Meets 0 (Kraken.Labels.label! "rg_drv_fold")
  claim : RangeEnd P x record lo.toNat hi.toNat → Claim

/-- **The first try's view of the lowered heap.** `g0`: the part of the heap with the front's view, which has no read-write cell at
2560. -/
theorem first_view {P : PartsF2 code ro k0 k1} {x : CallArgs} (hR : Reads P x) {hT hW K g0 g1 : Heap} {M n : Nat} {lo : BitVec 64} (hM : M < 2 ^ 32)
    (e1 : exactly hW = (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 M) ∗ exactly K) (e2 : exactly hT = (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 (min n M)) ∗ exactly K)
    (hc : exactly K ⊢ CntCell (Wof x) lo ∗ anyHeap) (hd : g0.Disjoint g1) (hu : hW = g0.union g1) (hs : exactly g0 ⊢ StartAt x ∗ anyHeap)
    (hf : ∀ y c, g0.phys y = some c → InRegion (Wof x + 2560#64) 8 y → ∃ b, c = .ro b) :
    exactly hT ⊢ CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (CntCell (Wof x) lo ∗ anyHeap)) := by
  have h1 : exactly g1 ⊢ CntCell (Wof x) lo ∗ anyHeap := by
    obtain ⟨c, r, hdc, ec, hc1, -⟩ : (CntCell (Wof x) lo ∗ (anyHeap ∗ (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 M))).holds hW := by
      refine entails_trans (entails_trans (Entails.of_eq e1) (sepConj_mono_right hc)) (Entails.of_eq (by ac_rfl)) _ rfl
    have o := (Loose.owns_word64 (Wof x + 2560#64) lo) c hc1
    refine sub_heap hc1 o.2.2 fun y z hz => ?_
    have hy : InRegion (Wof x + 2560#64) 8 y := (o.1 y).mpr (by rw [hz]; exact Option.some_ne_none _)
    have hw : (g0.phys y).or (g1.phys y) = some z := by
      have e : (hW.phys y) = some z := by rw [ec]; show (c.phys y).or _ = _; rw [hz]; rfl
      rw [hu] at e; exact e
    have hrw : ∃ b, z = .rw b := by
      cases z with
      | rw b => exact ⟨b, rfl⟩
      | ro b => exact absurd hz (o.2.1 y b)
    refine ⟨hrw, ?_⟩
    cases h0 : g0.phys y with
    | none => rwa [h0, Option.none_or] at hw
    | some c' =>
      rw [h0] at hw
      obtain rfl : c' = z := Option.some.inj hw
      obtain ⟨b, rfl⟩ := hrw
      obtain ⟨b', hb'⟩ := hf y _ h0 hy
      cases hb'
  have hv : (ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (CntCell (Wof x) lo ∗ anyHeap))).holds hW := by
    have h2 : exactly hW ⊢ (StartAt x ∗ anyHeap) ∗ (CntCell (Wof x) lo ∗ anyHeap) := by
      rw [hu, exactly_union hd]; exact sepConj_mono hs h1
    rw [← hR.start] at h2
    unfold FoldView at h2
    refine entails_trans h2 (entails_trans (Entails.of_eq (by ac_rfl : _ = ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗
      (P.TierIn x ∗ (CntCell (Wof x) lo ∗ (anyHeap ∗ anyHeap))))) ?_) _ rfl
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _)))
  have h3 := heap_cut (P.M x).I (P.E x) hM (by rw [← e1]; exact rfl) hv n
  rw [e2]
  refine entails_trans h3 (sepConj_mono_right ?_)
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = P.TierIn x ∗ (CntCell (Wof x) lo ∗ (anyHeap ∗ anyHeap)))) ?_
  exact sepConj_mono_right (sepConj_mono_right (entails_anyHeap _))

/-- The first try, as `Tries` wants it. -/
def FirstAt.toTry {P : PartsF2 code ro k0 k1} {x : CallArgs} {lo hi base top : BitVec 64} {Claim : Prop} (F : FirstAt P x lo hi Claim) (hB : base = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)
    (ht : top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x) {hT : Heap}
    (hv : exactly hT ⊢ CutView (P.M x).I (P.E x) hi.toNat x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (CntCell (Wof x) lo ∗ anyHeap))) :
    TryAt code ro k0 k1 x lo hi base top (fun h => h = hT) Claim :=
  ⟨P, F.T, fun _ _ _ => F.ok, F.reads.B.trans hB.symm, F.reads.top.trans ht.symm, fun _ h => h ▸ hv, F.record, F.fold, F.claim⟩

/-- `first_view` at the parts of the first try. -/
theorem FirstAt.view {P : PartsF2 code ro k0 k1} {x : CallArgs} {lo hi : BitVec 64} {Claim : Prop} (F : FirstAt P x lo hi Claim) {hT hW K g0 g1 : Heap} {M : Nat} (hM : M < 2 ^ 32)
    (e1 : exactly hW = (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 M) ∗ exactly K) (e2 : exactly hT = (cntAt (Wof x) ↦₆₄ BitVec.ofNat 64 (min hi.toNat M)) ∗ exactly K)
    (hc : exactly K ⊢ CntCell (Wof x) lo ∗ anyHeap) (hd : g0.Disjoint g1) (hu : hW = g0.union g1) (hs : exactly g0 ⊢ StartAt x ∗ anyHeap)
    (hf : ∀ y c, g0.phys y = some c → InRegion (Wof x + 2560#64) 8 y → ∃ b, c = .ro b) :
    exactly hT ⊢ CutView (P.M x).I (P.E x) hi.toNat x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (CntCell (Wof x) lo ∗ anyHeap)) :=
  first_view F.reads hM e1 e2 hc hd hu hs hf

end

/-! ## The two tries -/

theorem ac_raise (a b K r t f : SepProp) : ((a ∗ K) ∗ r ∗ t) ∗ (b ∗ f) = (a ∗ b) ∗ ((K ∗ r ∗ t) ∗ f) := by ac_rfl

set_option maxHeartbeats 2000000 in
/-- **`Tries` holds.** The hypotheses:
`hR`, `hread`: the parts `P` at the host itself read as the release's, and the front's facts give what `cl_again` reads;
`hF`, `hs`, `hw`, `hre`, `hbs`: the access facts of the call, and the work region holds bytes at the call;
`A`: the release's routines and exits stand in the program, and `cap_restart` meets its contract;
`hfirst`, `hlater`: what the first and a later fold need of the parts `PN` at the host that may write only to `part X x q`, for a front's
witness `q` (`Known`). -/
theorem tries_of (X : XHost) {code ro : Program} {k0 k1 : Nat} (P : @PartsF2 (sign false) X code ro k0 k1) (PN : ∀ (Q : Nat → Prop) (b : Bool), @PartsF2 (sign b) (X.narrow Q) code ro k0 k1)
    {x : CallArgs} {lo hi : BitVec 64} {Claim : Nat → Nat → Prop} (hR : @Reads X (sign false) code ro k0 k1 P x) (hread : ∀ q : FrontGhost (@MMi X x).I, @ERec2Q X x q → @AtReadingQ X x q)
    (hF : @FoldHostOK X.toHost X code ro k0 k1 x) (hs : SliceOk x.work x.wlen) (hw : @WrOK X x.work x.wlen) (A : @Around X)
    (hfirst : ∀ q, Known X x q → BootOK x → ElOK x → @FirstAt (X.narrow (@part X x q)) (sign false) _ _ _ _ (PN (@part X x q) false) x lo hi (Claim lo.toNat hi.toNat))
    (hlater : ∀ q, Known X x q → BootOK x → ElOK x → ∀ b, @LaterAt (X.narrow (@part X x q)) (sign b) _ _ _ _ (PN (@part X x q) b) x hi.toNat (Claim 0 hi.toNat))
    {R : SepProp} {ra : Int64} {t : MachineData} (hre : @RdOK X (EntryR.savedOf t).ersp 8) (hbs : ∃ (bs : List (BitVec 8)) (F0 : SepProp), bs.length = x.wlen ∧ t.dmem ⊨ (x.work ↦ₛ bs) ∗ F0) :
    @Tries X (sign false) code ro k0 k1 P Claim x lo hi R ra t := by
  letI : ConLecheX86.F2.Flush.Tiers.SecondRun := sign false
  intro hT hE hF0 ws m0 hM hk0 hf hm
  obtain ⟨bs, F0, hbl, hbm⟩ := hbs
  have hel : ElOK x := by rw [← hR.el]; exact hM.low.el
  obtain ⟨hW, K, M, hlt, eW, eT, hK, hl, hM1⟩ := marked_raise hM
  -- the memory with the front's own number
  obtain ⟨f, ef, hfl⟩ := frame_split hM.len hf
  rw [hl] at ef
  have hm1 := hm
  rw [eT, ef, ac_raise] at hm1
  obtain ⟨n0, hb0, hn0⟩ := some_pair (show m0 ⊨ Pair (Wof x) _ _ ∗ _ from hm1) (BitVec.ofNat 64 M) (BitVec.ofNat 64 M)
  have hn1 : n0 ⊨ (exactly hW ∗ memRegion (P.top x - 8#64) 8 ∗ NatOpTblCells) ∗ ((cpyAt (Wof x) ↦₆₄ BitVec.ofNat 64 M) ∗ exactly f) := by
    rw [eW, ac_raise]; exact hn0
  obtain ⟨hFp, hfp, hn2⟩ := exact_frame hn1
  have h150 : 150 < ws.length := by rw [hM.len]; decide
  have g150 : (ws.set 150 (BitVec.ofNat 64 M)).getD 150 0#64 = BitVec.ofNat 64 M := set_get h150 _
  have g273 : (ws.set 150 (BitVec.ofNat 64 M)).getD 273 0#64 = ws.getD 273 0#64 := getD_other (by decide) _
  have hfp1 : (FirstFrame code ro k0 k1 x (EntryR.savedOf t) ra.toBitVec ((ws.set 150 (BitVec.ofNat 64 M)).getD 273 0#64) hE (ws.set 150 (BitVec.ofNat 64 M)) R).holds hFp := by
    rw [g273]; exact hfl _ _ hfp
  obtain ⟨q, hkn, hseen, hwS, hR0, St, hown, hfr0, hst, hturn⟩ := cycle_of X P hR hread hF hs hw hre hM1 hfp1 (fun y => (hb0.keys y).trans (hk0 y)) hbl hbm hn2
  have hl2 : (ws.set 150 (BitVec.ofNat 64 M)).length = 512 := hM1.len
  obtain ⟨g0, g1, hd, hu, hpure, hg0, hst0⟩ := hseen
  refine ⟨@part X x q, ⟨?_⟩, ?_⟩
  · exact @FirstAt.toTry (X.narrow (@part X x q)) (sign false) _ _ _ _ _ _ _ _ _ _ _ (hfirst q hkn hM.boot hel) hR.B hR.top _
      (@FirstAt.view (X.narrow (@part X x q)) (sign false) _ _ _ _ _ _ _ _ _ (hfirst q hkn hM.boot hel) _ _ _ _ _ _ hlt eW eT hK hd hu hst0 fun y c hc hy =>
        (ViewCells.frontBody_free hs hel q hkn.2.1 hpure.2.1 hpure.2.2.1 g0 hg0).1 y c hc hy)
  -- the later tries
  intro s hv h14 h15 hdf hks hos hms
  have hb' : (padOf x.work).toNat + 2097152 ≤ x.wlen := hM.boot
  have hwF : @WrOK X (Wof x) (Lof x) := wr_from x.work hw (by lia)
  have hrS : @RdOK X (Wof x) 56 := RdOK.of_wr (hwF.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; show 0 + 56 ≤ x.wlen - (padOf x.work).toNat; lia))
  have hfl2 : @RdOK X (Wof x + 57741312#64) 8 := RdOK.of_wr hM.flag
  have hT1 : ∀ v m, LowSt St (Wof x) ((ws.set 150 (BitVec.ofNat 64 M)).getD 150 0#64) (BitVec.ofNat 64 (min hi.toNat M)) v m →
      LowTurn X code ro k0 k1 x (EntryR.savedOf t) ra.toBitVec R hE hR0 (ws.set 150 (BitVec.ofNat 64 M)) (@part X x q) St (BitVec.ofNat 64 (min hi.toNat M)) v m := fun v m h => low_turn X hl2 hturn h
  have hs0 : LowSt St (Wof x) ((ws.set 150 (BitVec.ofNat 64 M)).getD 150 0#64) (BitVec.ofNat 64 (min hi.toNat M)) (ws.getD 273 0#64) m0 := by
    rw [g150, ← g273]
    exact ⟨n0, hb0, hst, Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hm1, Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hn0⟩
  obtain ⟨kc, hkc⟩ := A.again
  have hleg : @Leg (X.narrow (@part X x q)) x ((ws.set 150 (BitVec.ofNat 64 M)).getD 150 0#64) (BitVec.ofNat 64 (min hi.toNat M)) (EntryR.savedOf t) ra.toBitVec (Claim 0 hi.toNat) := by
    rw [g150]
    exact @low_leg (X.narrow (@part X x q)) _ _ _ _ _ hkc (PN (@part X x q)) x _ _ (hlater q hkn hM.boot hel) _ hlt _ _ hre
  have hwt : (EntryR.savedOf t).Of t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrounds := low_rounds X A hT1 hM.words (exactly_of hown) hwt hre hrS hwS hfl2 hleg
  obtain ⟨f', hfr', hlow, -, hup⟩ := hT1 _ _ hs0
  -- the frame of that turn is the heap that the first try has left alone
  have hsame : exactly hF0 ⊢ (cpyAt (Wof x) ↦₆₄ BitVec.ofNat 64 (min hi.toNat M)) ∗ exactly f' := by
    obtain ⟨f1, ef1, hfl1⟩ := frame_split hl2 hfr0
    have h1 := word_same (a := cpyAt (Wof x)) (by rw [← ef1]; exact rfl) hfp
    have hf1 : f1 = f := h1.2
    subst hf1
    have h2 := hfl1 (BitVec.ofNat 64 (min hi.toNat M)) hF0 (by rw [← ef]; exact rfl)
    rw [g273] at h2
    obtain ⟨g, hg⟩ : ∃ g, ((cpyAt (Wof x) ↦₆₄ BitVec.ofNat 64 (min hi.toNat M)) ∗ exactly f').holds g := by
      obtain ⟨K', -, _, ⟨_, _, -, -, -, _, g, -, -, -, hg⟩, -⟩ := hlow
      exact ⟨g, hg⟩
    have h3 := hfr' g hg
    obtain rfl := one_frame _ _ _ _ _ _ _ _ _ _ _ _ _ h2 h3
    exact exactly_of hg
  have hgo := low_again X A hT1 hM.words hwt hwS hfl2 hv (fun v' _ => hrounds v') (hup hv s.dmem hks hos (Satisfies.mono (sepConj_mono_right hsame) hms)) h14 (h15.trans hR.B) hdf rfl
  refine hgo.mono ?_
  rintro st (h | ⟨h, hc⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h, 0, Nat.zero_le _, hc⟩

end Doppio.Par.Second

#print axioms Doppio.Par.Second.tries_of

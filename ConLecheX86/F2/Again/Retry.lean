import ConLecheX86.F2.Again.Twice
import ConLecheX86.F2.Again.RetryBack
import ConLecheX86.F2.Again.Wider
import ConLecheX86.F2.Again.NarrowStart
import ConLecheX86.F2.Compose.Placed

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs Code SliceOk bytesOf textImage)
open ConLecheX86.Compose (HostOf hostOf_narrow)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Prove.F9.ClCheckCap (topRoom)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.PinsM (ERec2 ERec2Q)
open ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace ConLecheX86.F2.Again
open Narrow

/-- **The parts read as the text's.** -/
structure Reads [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) : Prop where
  top : P.top x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x
  B : P.B x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x
  el : P.ElOK x = ElOK x
  view : View P x = ∃∗ q, ViewAt x (ERec2Q x) q
  start : FoldView P x = StartAt x

/-- The second call's work region, out of its memory. -/
theorem sat_bytes [XHost] {code ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop} {x : CallArgs} {m : DataMem} (h : m ⊨ callPreFold code ro k0 k1 Inv x ∗ anyHeap) :
    ∃ (bs : List (BitVec 8)) (F : SepProp), bs.length = x.wlen ∧ m ⊨ (x.work ↦ₛ bs) ∗ F := by
  unfold callPreFold at h
  have h1 : m ⊨ ∃∗ w : List (BitVec 8), ⌜w.length = x.wlen ∧ Inv x w⌝ ∗ ((x.work ↦ₛ w) ∗ (pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ∗ anyHeap)) := by
    refine Satisfies.mono ?_ h
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = (∃∗ w : List (BitVec 8), ⌜w.length = x.wlen ∧ Inv x w⌝ ∗ (x.work ↦ₛ w)) ∗ (pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ∗ anyHeap))) ?_
    rw [sepExists_sepConj]
    exact sepExists_elim fun w g hg => ⟨w, by dsimp only; rwa [← sepConj_assoc]⟩
  obtain ⟨g, ⟨w, hg⟩, hm⟩ := h1
  dsimp only at hg
  rw [pure_sepConj] at hg
  exact ⟨w, _, hg.1.1, g, hg.2, hm⟩

/-- The narrow host's view at a witness is a fold's start. -/
theorem start_at [XHost] {x : CallArgs} (q : FrontGhost (MMi x).I) : ViewAt x (fun q => ERec2 x q.g0) q ⊢ StartAt x := by
  unfold ViewAt StartAt
  exact sepConj_mono_left (fun _ hh => ⟨q, hh⟩)

/-- What the narrow host's witness is chosen for: the junction's fact at one given witness. -/
theorem ac_view (A T : SepProp) : (A ∗ T) ∗ anyHeap = A ∗ (T ∗ anyHeap) := by ac_rfl

set_option maxHeartbeats 1000000 in
/-- **The memory between the two folds.** -/
theorem retry_of (X : XHost) {code ro : Program} {k0 k1 : Nat} [hX : HostOf code ro] (P : AllParts code ro k0 k1) (hc : Code code k0) (hr : Code ro k1) {x : CallArgs}
    (hR : ∀ s : ConLecheX86.F2.Flush.Tiers.SecondRun, @Reads X s code ro k0 k1 (@P X hX s hc hr) x)
    (hRN : ∀ (Q : Nat → Prop) (hY : @HostOf code ro (X.narrow Q)), @Reads (X.narrow Q) (sign false) code ro k0 k1 (@P (X.narrow Q) hY (sign false) hc hr) x)
    (hread : ∀ q : FrontGhost (@MMi X x).I, @ERec2Q X x q → @AtReadingQ X x q)
    (hgo : ∀ q : FrontGhost (@MMi X x).I, (@MMi X x).I.P.front x.b x.pb = .ok (q.σ0, q.rs) → @ERec2Q X x q → StoreImgOK2 (@stOf X x q.σ0) (@viewImg X x q.g0).img → BootOK x → ElOK x →
      @GoOK (X.narrow (@part X x q)) (sign false) _ _ _ _ (@P (X.narrow (@part X x q)) (@hostOf_narrow code ro X hX (@part X x q)) (sign false) hc hr) x)
    (hF : @FoldHostOK X.toHost X code ro k0 k1 x) (hs : SliceOk x.work x.wlen) (hw : @WrOK X x.work x.wlen)
    (htbl : @RdOK X ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length))
    {w : Saved} {ra : BitVec 64} {R : SepProp} {hT hE hFr : Heap} {ws : List (BitVec 64)} {m m0 : DataMem} {Inv : CallArgs → List (BitVec 8) → Prop} (hre : @RdOK X w.ersp 8)
    (hM : @Marked1 X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x w hT hE ws) (hf : (FirstFrame code ro k0 k1 x w ra hE ws R).holds hFr) (hk0 : SameKeys m m0)
    (hm : m ⊨ callPreFold code ro k0 k1 Inv x ∗ anyHeap)
    (h0 : m0 ⊨ (exactly hT ∗ memRegion (@topOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hFr) :
    Retry X P hc hr x w ra R hT hE hFr ws m0 := by
  obtain ⟨t1, b1, l1, -, s1⟩ := hR (sign true)
  letI : ConLecheX86.F2.Flush.Tiers.SecondRun := sign false
  have hX0 := hR (sign false)
  have hel : ElOK x := by rw [← hX0.el]; exact hM.whole.el
  have hv0 := hM.whole.view hT rfl
  rw [hX0.view, sepExists_sepConj] at hv0
  obtain ⟨q, hv0⟩ := hv0
  dsimp only at hv0
  have hv1 : (⌜ERec2Q x q⌝ ∗ (ViewAt x (fun q => ERec2 x q.g0) q ∗ anyHeap)).holds hT := by
    unfold ViewAt FrontAtQ at hv0 ⊢
    rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at hv0
    rw [pure_sepConj, sepConj_assoc, sepConj_assoc, pure_sepConj]
    exact ⟨hv0.1.2, ⟨hv0.1.1, hv0.1.2.1⟩, hv0.2⟩
  rw [pure_sepConj] at hv1
  obtain ⟨hEQ, hv2⟩ := hv1
  obtain ⟨q', hfr, ⟨hq', heq⟩, hI, hV⟩ := narrow_view (X1 := X) hF hel hs hM.whole.reg (E1 := fun p => ERec2Q x p ∧ p = q) (E2 := fun Y p => @ERec2 Y x p.g0) (fun p h => h.1.1) (fun p h => h.1.2.1)
    (fun p h => h.1.1) (by
      rintro g rfl
      rw [sepExists_sepConj]
      refine ⟨q, ?_⟩
      dsimp only
      unfold ViewAt FrontAtQ at hv0 ⊢
      rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at hv0 ⊢
      exact ⟨⟨hv0.1.1, hv0.1.2, rfl⟩, hv0.2⟩)
  subst heq
  obtain ⟨tN, bN, -, -, sN⟩ := hRN (part x q') (hostOf_narrow (part x q'))
  have hwr := wr_block hM.boot hw
  have hL57 : 57741312 + 8 ≤ Lof x := by
    have h1 := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hel).small_le_endB
    have h2 := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hel).ok.endB_le
    have h3 : 57741312 + 8 ≤ ConLecheX86.F2.Model.Layout.W_SMALL_MIN := by decide
    lia
  have hgoX := @goOK_wide X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) _ hM.boot hM.whole.el hs hw htbl
  refine ⟨part x q', hostOf_narrow (part x q'), ?_, hgo q' hfr hq' hI hM.boot hel, RdOK.of_wr (hwr.sub 57741312 8 hL57), hgoX.saves, bN.trans hX0.B.symm, tN.trans hX0.top.symm, fun hv mg hkeys hout hmg => ?_⟩
  · rw [sN]
    exact entails_trans hV (sepConj_mono_left (@start_at (X.narrow (part x q')) x _))
  obtain ⟨bs, F0, hl, hbs⟩ := sat_bytes hm
  have hWit : Wit x (topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)) hT q' := by
    refine ⟨?_, hq'.2.2.1, hread q' hq', hq'.2.1⟩
    unfold ViewAt at hv2
    rw [ac_view] at hv2
    exact hv2
  obtain ⟨h, F, e1, e2, e3, e4, h5, h6, h7, h8⟩ := @retry_back X (sign false) code ro k0 k1 (@P X hX (sign false) hc hr) x w ra R _ F0 hT hE hFr ws m m0 mg q' bs hM hf h0 hX0.top hX0.B hel hs hl hbs hk0 hw hre
    hWit (fun _ => rfl) hv hkeys (fun y hy => hout y fun h => hy h.2) hmg
  refine ⟨h, F, e1, e2, fun s h14 h15 hdf => h5 s h14 (h15.trans hX0.B) hdf, h6, h7, fun m1 s hk1 hm1 => ⟨_, entails_refl _, ?_, e4.trans t1.symm, e3.trans b1.symm,
    @goOK_wide X (sign true) _ _ _ _ (@P X hX (sign true) hc hr) _ hM.boot (by rw [l1]; exact hel) hs hw htbl, fun hk _ _ hs hm _ hT => @wide_go X (sign true) _ _ _ _ _ hk (@P X hX (sign true) hc hr) x s1 (by have h := hwr.sub 0 4096 (by lia); simpa using h) _ _ hs hm _ hT⟩⟩
  refine Satisfies.mono (sepConj_mono_left ?_) (h8 m1 s hk1 hm1)
  have e : @GoMem X (sign true) _ _ _ _ (@P X hX (sign true) hc hr) x = @FoldView X (sign true) _ _ _ _ (@P X hX (sign true) hc hr) x ∗ memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗
      ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap := by
    unfold GoMem FoldView
    rw [t1, sepConj_assoc]
  rw [e, s1]
  exact entails_refl _

end ConLecheX86.F2.Again

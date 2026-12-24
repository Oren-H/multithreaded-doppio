import ConLecheX86.F2.Again.Twice
import ConLecheX86.F2.Again.RetryBack
import ConLecheX86.F2.Again.RunStart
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
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.PinsM (ERec2 ERec2Q)
open ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace ConLecheX86.F2.Again
open Narrow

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

/-- What the narrow host's witness is chosen for: the junction's fact at one given witness. -/
theorem ac_view (A T : SepProp) : (A ∗ T) ∗ anyHeap = A ∗ (T ∗ anyHeap) := by ac_rfl

theorem ac_start (T b t F : SepProp) : ((T ∗ anyHeap) ∗ (b ∗ (t ∗ anyHeap))) ∗ F = (T ∗ (b ∗ (t ∗ (anyHeap ∗ anyHeap)))) ∗ F := by ac_rfl

theorem narrow_block {X1 : XHost} {code ro : Program} {k0 k1 : Nat} {a : CallArgs} (hX1 : FoldHostOK X1 code ro k0 k1 a) (hok : ElOK a) (hS : SliceOk a.work a.wlen) {q : FrontGhost (@MMi X1 a).I}
    (hI : ConLecheX86.Prove.Store.StoreImgOK2 (@stOf X1 a q.σ0) (@viewImg X1 a q.g0).img)
    (hP : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length (@viewImg X1 a q.g0).img.us.length (@viewImg X1 a q.g0).hs.length) :
    @WrOK (X1.narrow (@part X1 a q)) (Wof a) 4096 := by
  have hX2 : FoldHostQ (X1.narrow (@part X1 a q)) (@part X1 a q) code ro k0 k1 a := hX1.narrow
  have hfl : (@viewImg X1 a q.g0).img.top ≤ (@viewImg X1 a q.g0).img.us.length := by rw [hI.top, hI.arena.len]; exact hI.wf2.top_le
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := free_apart hok (0, 4096) (by unfold freeRanges; exact List.mem_cons_self)
  have h := wrOK_wof_offQ hX2 z0 (@firstW_block X1 a hS hok q _ (@stOf X1 a q.σ0) hP hfl 0 4096 ⟨z0, z1, z2, z3, z4, z5⟩)
  rwa [show Wof a + BitVec.ofNat 64 0 = Wof a by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]] at h

set_option maxHeartbeats 1000000 in
theorem retry_of (X : XHost) {code ro : Program} {k0 k1 : Nat} [hX : HostOf code ro] (P : AllParts code ro k0 k1) (hc : Code code k0) (hr : Code ro k1) {x : CallArgs}
    (hR : @Reads X (sign false) code ro k0 k1 (@P X hX (sign false) hc hr) x)
    (hRN : ∀ (Q : Nat → Prop) (hY : @HostOf code ro (X.narrow Q)) (b : Bool), @Reads (X.narrow Q) (sign b) code ro k0 k1 (@P (X.narrow Q) hY (sign b) hc hr) x)
    (hread : ∀ q : FrontGhost (@MMi X x).I, @ERec2Q X x q → @AtReadingQ X x q)
    (hgo : ∀ (b : Bool) (q : FrontGhost (@MMi X x).I), (@MMi X x).I.P.front x.b x.pb = .ok (q.σ0, q.rs) → @ERec2Q X x q → StoreImgOK2 (@stOf X x q.σ0) (@viewImg X x q.g0).img → BootOK x → ElOK x →
      @GoOK (X.narrow (@part X x q)) (sign b) _ _ _ _ (@P (X.narrow (@part X x q)) (@hostOf_narrow code ro X hX (@part X x q)) (sign b) hc hr) x)
    (hF : @FoldHostOK X.toHost X code ro k0 k1 x) (hs : SliceOk x.work x.wlen) (hw : @WrOK X x.work x.wlen)
    (htbl : @RdOK X ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length))
    {w : Saved} {ra : BitVec 64} {R : SepProp} {hT hE hFr : Heap} {ws : List (BitVec 64)} {m m0 : DataMem} {Inv : CallArgs → List (BitVec 8) → Prop} (hre : @RdOK X w.ersp 8)
    (hM : @Marked1 X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x w hT hE ws) (hf : (FirstFrame code ro k0 k1 x w ra (ws.getD 273 0#64) hE ws R).holds hFr) (hk0 : SameKeys m m0)
    (hm : m ⊨ callPreFold code ro k0 k1 Inv x ∗ anyHeap)
    (h0 : m0 ⊨ (exactly hT ∗ memRegion (@topOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hFr) :
    @Reads X (sign false) code ro k0 k1 (@P X hX (sign false) hc hr) x ∧ Rounds X P hc hr x w ra R (ws.getD 273 0#64) m0 := by
  letI : ConLecheX86.F2.Flush.Tiers.SecondRun := sign false
  refine ⟨hR, ?_⟩
  have hel : ElOK x := by rw [← hR.el]; exact hM.whole.el
  have hv0 := hM.whole.view hT rfl
  rw [hR.view, sepExists_sepConj] at hv0
  obtain ⟨q, hv0⟩ := hv0
  dsimp only at hv0
  have hv1 : (⌜ERec2Q x q⌝ ∗ (ViewAt x (fun q => ERec2 x q.g0) q ∗ anyHeap)).holds hT := by
    unfold ViewAt FrontAtQ at hv0 ⊢
    rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at hv0
    rw [pure_sepConj, sepConj_assoc, sepConj_assoc, pure_sepConj]
    exact ⟨hv0.1.2, ⟨hv0.1.1, hv0.1.2.1⟩, hv0.2⟩
  rw [pure_sepConj] at hv1
  obtain ⟨hEQ, hv2⟩ := hv1
  obtain ⟨q', hfr, ⟨hq', heq⟩, hI, -⟩ := narrow_view (X1 := X) hF hel hs hM.whole.reg (E1 := fun p => ERec2Q x p ∧ p = q) (E2 := fun Y p => @ERec2 Y x p.g0) (fun p h => h.1.1) (fun p h => h.1.2.1)
    (fun p h => h.1.1) (by
      rintro g rfl
      rw [sepExists_sepConj]
      refine ⟨q, ?_⟩
      dsimp only
      unfold ViewAt FrontAtQ at hv0 ⊢
      rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at hv0 ⊢
      exact ⟨⟨hv0.1.1, hv0.1.2, rfl⟩, hv0.2⟩)
  subst heq
  have hwr := wr_block hM.boot hw
  have hL57 : 57741312 + 8 ≤ Lof x := by
    have h1 := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hel).small_le_endB
    have h2 := (ConLecheX86.F2.Prove.F9.ClCheck.ELM.mapOf_is hel).ok.endB_le
    have h3 : 57741312 + 8 ≤ ConLecheX86.F2.Model.Layout.W_SMALL_MIN := by decide
    lia
  have hgoX := @goOK_wide X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) _ hM.boot hM.whole.el hs hw htbl
  obtain ⟨bs, F0, hl, hbs⟩ := sat_bytes hm
  have hWit : Wit x (topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)) hT q' := by
    refine ⟨?_, hq'.2.2.1, hread q' hq', hq'.2.1⟩
    unfold ViewAt at hv2
    rw [ac_view] at hv2
    exact hv2
  obtain ⟨hR0, hown, -, hfirst, hstep⟩ := retry_step hM hf h0 hR.top hR.B hel hs hl hbs hk0 hw hre hWit rfl
  have conv : ∀ {v : BitVec 64} {m' : DataMem}, LaterStart code ro k0 k1 x w ra hE ws hR0 q' m0 v m' → SameKeys m0 m' ∧ SameOut (FirstMay x q') m0 m' ∧
      ∃ hF : Heap, (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR0)).holds hF ∧ m' ⊨ @StartMem (X.narrow (part x q')) x ∗ exactly hF := by
    rintro v m' ⟨h1, h2, q2, hT2, hF2, hsw, hp2, hE2, -, hb2, hreg2, hf2, hm2⟩
    refine ⟨h1, h2, hF2, hf2, Satisfies.mono ?_ hm2⟩
    refine entails_trans (sepConj_mono_left (sepConj_mono_left (start_narrow hF hel hs hsw hI hq'.2.1 hp2 hE2 hb2 hreg2))) ?_
    rw [ac_start]
    unfold StartMem
    exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _))))
  refine ⟨part x q', hostOf_narrow (part x q'), fun v m' => (v ≠ 0#64 → ws.getD 273 0#64 ≠ 0#64) ∧ SameKeys m0 m' ∧ SameOut (FirstMay x q') m0 m' ∧
      ∃ hF : Heap, (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR0)).holds hF ∧ m' ⊨ @StartMem (X.narrow (part x q')) x ∗ exactly hF, ⟨id, conv hfirst⟩,
    fun b => hgo b q' hfr hq' hI hM.boot hel, fun b => hRN _ _ b, narrow_block hF hel hs hI hq'.2.1, RdOK.of_wr (hwr.sub 57741312 8 hL57), hgoX.saves, ?_⟩
  rintro v m1 ⟨hv0, h1, h2, hF1, hf1, hm1⟩
  have hout : ∀ {m' : DataMem}, SameOut (fun y => X.wr y ∧ part x q' y) m1 m' → SameOut (FirstMay x q') m0 m' := fun h y hy => (h y fun h => hy h.2).trans (h2 y hy)
  have hkey : ∀ {m' : DataMem}, SameKeys m1 m' → SameKeys m0 m' := fun h a => (h a).trans (h1 a)
  refine ⟨exactly hF1, ?_, hm1, fun m' hk ho hm' => ⟨hv0, hkey hk, hout ho, hF1, hf1, hm'⟩, fun hv mg hk ho hmg => ?_⟩
  · refine entails_trans (frame_exits hM.words hf1) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (exactly_of hown))))
  obtain ⟨h, F, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hstep (hv0 hv) v hF1 mg hf1 (hkey hk) (hout ho) hmg
  exact ⟨h, F, e1, e2, e5, e3, e4, e6, e7, e8, fun v' m2 s hk2 hm2 => ⟨fun _ => hv0 hv, conv (e9 v' m2 s hk2 hm2)⟩⟩

end ConLecheX86.F2.Again

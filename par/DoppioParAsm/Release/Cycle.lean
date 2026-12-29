import ConLecheX86.F2.Again.Retry

/-!
# The release's cycle of tries, with its frame named

`retry_of` (`ConLecheX86/F2/Again/Retry.lean`) says that each give-up of a fold leaves what the restart needs, and that the restart
leaves a start again. It does not say what the frame of a start is. A worker's argument needs that, because the copy of the state
block, which holds a second count, is in the frame. `cycle_of` is the same statement with the frame named (`FirstFrame`); its proof
is that of `retry_of`, over the same lemmas.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs Code SliceOk)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof BootOK)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK)
open ConLecheX86.F2.Prove.F9.ClCheckCap (topRoom)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT ConLecheX86.F2.Compose.HostT2
open ConLecheX86.F2.Compose.PinsM (ERec2 ERec2Q)
open ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)
open ConLecheX86.F2.Again ConLecheX86.F2.Again.Narrow

namespace Doppio.Par.Second

/-! ## The frame is one heap -/

/-- At most one heap satisfies `A`. -/
def One (A : SepProp) : Prop := ∀ h h', A.holds h → A.holds h' → h = h'

theorem One.sep {A B : SepProp} (hA : One A) (hB : One B) : One (A ∗ B) := by
  rintro _ _ ⟨a1, a2, _, rfl, p1, q1⟩ ⟨b1, b2, _, rfl, p2, q2⟩
  rw [hA _ _ p1 p2, hB _ _ q1 q2]

theorem one_exactly (h : Heap) : One (exactly h) := fun _ _ h1 h2 => h1.trans h2.symm

theorem one_words (a : BitVec 64) (ws : List (BitVec 64)) : One (a ↦₆₄* ws) := fun _ _ h1 h2 => by
  rw [pointsToWords64_eq_pointsToBytes] at h1 h2
  exact (pointsToBytes_holds.mp h1).2.trans (pointsToBytes_holds.mp h2).2.symm

theorem one_word (a v : BitVec 64) : One (a ↦₆₄ v) := by
  have e : (a ↦₆₄ v) = (a ↦₆₄* [v]) := by rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [e]; exact one_words a [v]

theorem one_ro (a : BitVec 64) (bs : List (BitVec 8)) : One (pointsToBytesRO a bs) := by
  induction bs generalizing a with
  | nil => rw [pointsToBytesRO_nil]; exact fun _ _ h1 h2 => h1.trans h2.symm
  | cons b bs ih => rw [pointsToBytesRO_cons]; exact One.sep (fun _ _ h1 h2 => h1.trans h2.symm) (ih _)

theorem one_image [Kraken.Labels] (addr : Nat → Int64) : ∀ (ds : List Directive) (i : Nat), One (ConLecheX86.Check.imageFrom addr ds i)
  | [], _ => fun _ _ h1 h2 => h1.trans h2.symm
  | _ :: ds, i => One.sep (one_ro _ _) (one_image addr ds (i + 1))

theorem one_frame [XHost] (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra v : BitVec 64) (hE : Heap) (ws : List (BitVec 64)) (hR : Heap) :
    One (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR)) := by
  unfold FirstFrame ConLecheX86.F2.Compose.B.RO2 ConLecheX86.Check.textImage
  exact (one_exactly _).sep ((one_words _ _).sep ((one_word _ _).sep (((one_ro _ _).sep ((one_image _ _ _).sep (one_image _ _ _))).sep ((one_word _ _).sep (one_exactly _)))))

/-- **One start of the cycle** with the flag `v`: its frame, what may change without the fold's hurting it, and what a give-up gives
the restart. `St v m`: the memory `m` is a start with the flag `v`; `Q`: where the fold may write. -/
def Turn (X : XHost) (code ro : Program) (k0 k1 : Nat) (x : CallArgs) (w : Saved) (ra : BitVec 64) (R : SepProp) (hE hR0 : Heap) (ws : List (BitVec 64)) (Q : Nat → Prop)
    (St : BitVec 64 → DataMem → Prop) (v : BitVec 64) (m : DataMem) : Prop :=
  ∃ hF : Heap, (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR0)).holds hF ∧ m ⊨ @StartMem (X.narrow Q) x ∗ exactly hF ∧
    (∀ m', SameKeys m m' → SameOut (fun y => X.wr y ∧ Q y) m m' → m' ⊨ @StartMem (X.narrow Q) x ∗ exactly hF → St v m') ∧
    (v ≠ 0#64 → ∀ mg : DataMem, SameKeys m mg → SameOut (fun y => X.wr y ∧ Q y) m mg → mg ⊨ anyHeap ∗ exactly hF →
      ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧ h.v = v ∧ h.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ h.top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧
        (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → s.df = false → @HeadArgs.OK X h s) ∧
        (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra) ∗ F) ∧
        ∀ (v' : BitVec 64) (m1 : DataMem) (s : MachineData), SameKeys mg m1 →
          m1 ⊨ (@capRestartC X).post h.toRsArgs s s ∗ (Flag h.S v' ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra) ∗ F))) → St v' m1)

/-- What is known of the front's witness `q`, for which the places are chosen where the folds may write. -/
def Known (X : XHost) (x : CallArgs) (q : FrontGhost (@MMi X x).I) : Prop :=
  (@MMi X x).I.P.front x.b x.pb = .ok (q.σ0, q.rs) ∧ @ERec2Q X x q ∧ StoreImgOK2 (@stOf X x q.σ0) (@viewImg X x q.g0).img

/-- **The heap `hT` holds the body at the witness `q`**, which is a start at the host that may write only to `part x q`. -/
def Seen (X : XHost) (x : CallArgs) (q : FrontGhost (@MMi X x).I) (hT : Heap) : Prop :=
  ∃ g0 g1 : Heap, g0.Disjoint g1 ∧ hT = g0.union g1 ∧ @ConLecheX86.Prove.F9.ClCheckCap.frontPure X (MMi x).I x.b x.pb (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) q ∧
    (@frontBody X x q (ConLecheX86.F2.Prove.F9.ClCheck.ELM.lo x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64)).holds g0 ∧ (exactly g0 ⊢ @StartAt (X.narrow (@part X x q)) x ∗ anyHeap)

set_option maxHeartbeats 1000000 in
/-- **The cycle**, from the memory `m0` where the first fold starts. The hypotheses are those of `retry_of`; `hbs`: `m` is the memory
at the call, whose work region holds any bytes. -/
theorem cycle_of (X : XHost) {code ro : Program} {k0 k1 : Nat} (P : @PartsF2 (sign false) X code ro k0 k1) {x : CallArgs}
    (hR : @Reads X (sign false) code ro k0 k1 P x) (hread : ∀ q : FrontGhost (@MMi X x).I, @ERec2Q X x q → @AtReadingQ X x q)
    (hF : @FoldHostOK X.toHost X code ro k0 k1 x) (hs : SliceOk x.work x.wlen) (hw : @WrOK X x.work x.wlen)
    {w : Saved} {ra : BitVec 64} {R F0 : SepProp} {hT hE hFr : Heap} {ws : List (BitVec 64)} {m m0 : DataMem} {bs : List (BitVec 8)} (hre : @RdOK X w.ersp 8)
    (hM : @Marked1 X (sign false) _ _ _ _ P x w hT hE ws) (hf : (FirstFrame code ro k0 k1 x w ra (ws.getD 273 0#64) hE ws R).holds hFr) (hk0 : SameKeys m m0)
    (hl : bs.length = x.wlen) (hbs : m ⊨ (x.work ↦ₛ bs) ∗ F0)
    (h0 : m0 ⊨ (exactly hT ∗ memRegion (@topOf X (sign false) _ _ _ _ P x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hFr) :
    ∃ q : FrontGhost (@MMi X x).I, Known X x q ∧ @Seen X x q hT ∧ @WrOK (X.narrow (@part X x q)) (Wof x) 4096 ∧
      ∃ (hR0 : Heap) (St : BitVec 64 → DataMem → Prop), R.holds hR0 ∧ (FirstFrame code ro k0 k1 x w ra (ws.getD 273 0#64) hE ws (exactly hR0)).holds hFr ∧ St (ws.getD 273 0#64) m0 ∧
        ∀ v m, St v m → Turn X code ro k0 k1 x w ra R hE hR0 ws (@part X x q) St v m := by
  letI : ConLecheX86.F2.Flush.Tiers.SecondRun := sign false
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
  have hWit : Wit x (topRoom (mapAtOf x).M (Wof x) (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x)) hT q' := by
    refine ⟨?_, hq'.2.2.1, hread q' hq', hq'.2.1⟩
    unfold ViewAt at hv2
    rw [ac_view] at hv2
    exact hv2
  obtain ⟨hR0, hown, hfr0, hfirst, hstep⟩ := retry_step hM hf h0 hR.top hR.B hel hs hl hbs hk0 hw hre hWit rfl
  have conv : ∀ {v : BitVec 64} {m' : DataMem}, LaterStart code ro k0 k1 x w ra hE ws hR0 q' m0 v m' → SameKeys m0 m' ∧ SameOut (FirstMay x q') m0 m' ∧
      ∃ hF : Heap, (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR0)).holds hF ∧ m' ⊨ @StartMem (X.narrow (part x q')) x ∗ exactly hF := by
    rintro v m' ⟨h1, h2, q2, hT2, hF2, hsw, hp2, hE2, -, hb2, hreg2, hf2, hm2⟩
    refine ⟨h1, h2, hF2, hf2, Satisfies.mono ?_ hm2⟩
    refine entails_trans (sepConj_mono_left (sepConj_mono_left (start_narrow hF hel hs hsw hI hq'.2.1 hp2 hE2 hb2 hreg2))) ?_
    rw [ac_start]
    unfold StartMem
    exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _))))
  refine ⟨q', ⟨hfr, hq', hI⟩, ?_, narrow_block hF hel hs hI hq'.2.1, hR0, fun v m' => (v ≠ 0#64 → ws.getD 273 0#64 ≠ 0#64) ∧ SameKeys m0 m' ∧ SameOut (FirstMay x q') m0 m' ∧
      ∃ hF : Heap, (FirstFrame code ro k0 k1 x w ra v hE ws (exactly hR0)).holds hF ∧ m' ⊨ @StartMem (X.narrow (part x q')) x ∗ exactly hF, hown, hfr0, ⟨id, conv hfirst⟩, ?_⟩
  · obtain ⟨⟨hpure, hE2⟩, hbody⟩ := wit_body hWit
    obtain ⟨g0, g1, hd01, hTu, hg0, -⟩ := hbody
    have hreg0 : ∀ y c, g0.phys y = some c → RegionCell code ro k0 k1 x y c := fun y c hc => hM.whole.reg y c (by rw [hTu]; show (g0.phys y).or (g1.phys y) = _; rw [hc]; rfl)
    have h1 := start_narrow hF hel hs (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : SameWitness q' q') hI hq'.2.1 hpure hE2 hg0 hreg0
    exact ⟨g0, g1, hd01, hTu, hpure, hg0, h1⟩
  rintro v m1 ⟨hv0, h1, h2, hF1, hf1, hm1⟩
  have hout : ∀ {m' : DataMem}, SameOut (fun y => X.wr y ∧ part x q' y) m1 m' → SameOut (FirstMay x q') m0 m' := fun h y hy => (h y fun h => hy h.2).trans (h2 y hy)
  have hkey : ∀ {m' : DataMem}, SameKeys m1 m' → SameKeys m0 m' := fun h a => (h a).trans (h1 a)
  refine ⟨hF1, hf1, hm1, fun m' hk ho hm' => ⟨hv0, hkey hk, hout ho, hF1, hf1, hm'⟩, fun hv mg hk ho hmg => ?_⟩
  obtain ⟨h, F, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hstep (hv0 hv) v hF1 mg hf1 (hkey hk) (hout ho) hmg
  exact ⟨h, F, e1, e2, e5, e3, e4, e6, e7, e8, fun v' m2 s hk2 hm2 => ⟨fun _ => hv0 hv, conv (e9 v' m2 s hk2 hm2)⟩⟩

end Doppio.Par.Second

#print axioms Doppio.Par.Second.cycle_of

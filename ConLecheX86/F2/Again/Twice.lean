import ConLecheX86.F2.Again.FoldHead
import ConLecheX86.F2.Again.Head
import ConLecheX86.Isa.OutKeep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs bytesOf textImage SliceOk Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt Saved ExitCells ExitPost rejectCode declineCode)
open ConLecheX86.Isa ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)

namespace ConLecheX86.F2.Again

/-- The sign of a fold: `false` the first, `true` the second. -/
abbrev sign (b : Bool) : ConLecheX86.F2.Flush.Tiers.SecondRun := ⟨b⟩

/-- The parts of the fold, at every host that has the text at its place, and for both signs. -/
abbrev AllParts (code ro : Program) (k0 k1 : Nat) : Type 1 := ∀ [XHost] [HostOf code ro] [ConLecheX86.F2.Flush.Tiers.SecondRun], Code code k0 → Code ro k1 → PartsF2 code ro k0 k1

section At

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}

/-- The arena's base, by the parts. -/
abbrev baseOf (P : PartsF2 code ro k0 k1) (x : CallArgs) : BitVec 64 := P.B x

/-- The stack's top, by the parts. -/
abbrev topOf (P : PartsF2 code ro k0 k1) (x : CallArgs) : BitVec 64 := P.top x

end At

def WideStep [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) : Prop :=
  ∀ {k : Nat}, XInfixAt moreWide k → ∀ {s : MachineData} {Fr : SepProp}, GoRegs P x s → s.dmem ⊨ GoMem P x ∗ Fr → ∀ {T : MachineState → Prop},
    (∀ s', GoRegs P x s' → s'.dmem ⊨ GoMem P x ∗ Fr → Runs (Kraken.Labels.label! "cl_again__go") s' T) → Runs (Kraken.Labels.label! "cl_again_more__wide") s T

/-- What the frame of the first fold holds, but for the caller's own: for the exits. -/
def FrameExits (x : CallArgs) (w : Saved) (ra v : BitVec 64) (R : SepProp) (F : SepProp) : Prop :=
  F ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ (Flag (Wof x) v ∗ (anyHeap ∗ R)))

/-- **What is true of the memory between the two folds.** -/
def Retry (X : XHost) {code ro : Program} {k0 k1 : Nat} [hX : HostOf code ro] (P : AllParts code ro k0 k1) (hc : Code code k0) (hr : Code ro k1) (x : CallArgs) (w : Saved) (ra : BitVec 64) (R : SepProp)
    (hT hE hF : Heap) (ws : List (BitVec 64)) (m0 : DataMem) : Prop :=
  ∃ Q : Nat → Prop, ∃ hH : @HostOf code ro (X.narrow Q),
    (exactly hT ⊢ @FoldView (X.narrow Q) (sign false) _ _ _ _ (@P (X.narrow Q) hH (sign false) hc hr) x ∗ anyHeap) ∧
    @GoOK (X.narrow Q) (sign false) _ _ _ _ (@P (X.narrow Q) hH (sign false) hc hr) x ∧ @RdOK X (Wof x + 57741312#64) 8 ∧ @RdOK X (Wof x) 56 ∧
    @baseOf (X.narrow Q) (sign false) _ _ _ _ (@P (X.narrow Q) hH (sign false) hc hr) x = @baseOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x ∧ @topOf (X.narrow Q) (sign false) _ _ _ _ (@P (X.narrow Q) hH (sign false) hc hr) x = @topOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x ∧
    (ws.getD 273 0#64 ≠ 0#64 → ∀ mg : DataMem, SameKeys m0 mg → SameOut (fun y => X.wr y ∧ Q y) m0 mg → mg ⊨ anyHeap ∗ exactly hF →
      ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧
        (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = @baseOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x → s.df = false → @HeadArgs.OK X h s) ∧
        (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra) ∗ F) ∧
        ∀ (m1 : DataMem) (s : MachineData), SameKeys mg m1 → m1 ⊨ (@capRestartC X).post h.toRsArgs s s ∗ (Flag h.S 0#64 ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra) ∗ F))) →
          ∃ Fr : SepProp, FrameExits x w ra 0#64 R Fr ∧ m1 ⊨ @GoMem X (sign true) _ _ _ _ (@P X _ (sign true) hc hr) x ∗ Fr ∧ h.top = @topOf X (sign true) _ _ _ _ (@P X hX (sign true) hc hr) x ∧ h.B = @baseOf X (sign true) _ _ _ _ (@P X hX (sign true) hc hr) x ∧
            @GoOK X (sign true) _ _ _ _ (@P X _ (sign true) hc hr) x ∧ @WideStep X (sign true) _ _ _ _ (@P X hX (sign true) hc hr) x)

/-! ## The fold once more, from its label -/

inductive GCut | entry

/-- The one cut of the second fold's block. -/
def gcuts [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) (Fr : SepProp) : Cuts GCut where
  lab _ := "cl_again__go"
  pre _ s := GoRegs P x s
  mem _ _ m := m ⊨ GoMem P x ∗ Fr
  meas _ _ := 0

/-- **The second fold, from `cl_again__go`.** -/
theorem second_runs [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} [HostOf code ro] {k : Nat} (hk : XInfixAt againGo k) (P : PartsF2 code ro k0 k1)
    (hon : ConLecheX86.F2.Flush.Tiers.SecondRun.on = true) {x : CallArgs} (H : GoOK P x) {w : Saved} {ra : BitVec 64} {Fr F : SepProp}
    (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {s : MachineData} (hs : GoRegs P x s) (hm : s.dmem ⊨ GoMem P x ∗ Fr) :
    Runs (Kraken.Labels.label! "cl_again__go") s (GoEnd x (P.B x) w ra F Fr) := by
  refine (gcuts P x Fr).runs_label (fun .entry => ?_) .entry rfl hs hm
  xenter hk
  obtain ⟨h14, h15, hsp, hdf⟩ := hpre
  have hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers_2" := by unfold ConLecheX86.F2.Flush.Tiers.tiersLab; rw [hon]; rfl
  xrun hk
  refine wpS_call_at (F := ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap ∗ Fr)
    ?_ (by rw [hsp]; exact H.cell) (by rw [hsp]; exact H.al) hdf ?_
  · rw [hsp]; unfold GoMem; exact Entails.of_eq (by ac_rfl)
  · intro j hj m hm
    rw [← hlab]
    refine Runs.mono (fold_runs hj P H hFr hrR ?_ ?_) fun st h => Or.inl h
    · exact ⟨h14, h15, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdf⟩
    · refine Satisfies.mono ?_ hm
      rw [hsp]; unfold GoMemAt; exact Entails.of_eq (by ac_rfl)

/-- The first fold's memory out of its view, the return address on the stack and the table. -/
theorem goMemAt_of_view [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) (A : SepProp) (top rb : BitVec 64)
    (h : A ⊢ FoldView P x ∗ anyHeap) (ht : top = topOf P x) :
    A ∗ ((top - 8#64) ↦₆₄ rb) ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ⊢ GoMemAt P x rb := by
  subst ht
  refine entails_trans (sepConj_mono_left h) (Entails.of_eq ?_)
  unfold FoldView GoMemAt topOf
  generalize ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE _ _ _ _ _ _ _ _ = V
  generalize (_ ↦₆₄ rb) = M
  generalize ConLecheX86.Prove.F9.PinsC.NatOpTblCells = T
  ac_rfl

/-! ## The ends as outcomes of `cl_fold`'s contract -/

section Ends

variable [XHost] {code ro : Program} {k0 k1 : Nat} {Inv : CallArgs → List (BitVec 8) → Prop} {x : CallArgs} {R F : SepProp} {ra : Int64} {t : MachineData} {w : Saved}

/-- The return with the claim. -/
theorem back_out (hw : w.Of t) (hF : F ⊢ anyHeap ∗ R) {st : MachineState} (h : GoBack x w ra.toBitVec F st.pc st.data) : (clFoldC code ro k0 k1 Inv).Outcome 0 x R ra t st := by
  obtain ⟨hpc, hax, hsp, hbx, hbp, h12, h13, h14, h15, hdf, hacc, hm⟩ := h
  obtain ⟨wsp, wbx, wbp, w12, w13, w14, w15⟩ := hw
  rw [Int64.ofBitVec_toBitVec] at hpc
  refine Or.inl ⟨hpc, ⟨by rw [hsp, wsp]; rfl, hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, Kept.intro, ?_, ?_⟩
  · exact ConLecheX86.Prove.Exit.u64_eq (hbx.trans wbx)
  · exact ConLecheX86.Prove.Exit.u64_eq (hbp.trans wbp)
  · exact ConLecheX86.Prove.Exit.u64_eq (h12.trans w12)
  · exact ConLecheX86.Prove.Exit.u64_eq (h13.trans w13)
  · exact ConLecheX86.Prove.Exit.u64_eq (h14.trans w14)
  · exact ConLecheX86.Prove.Exit.u64_eq (h15.trans w15)
  · apply sysv_ret_mem (by lia)
    rw [memRegion_zero, emp_sepConj]
    rw [wsp] at hm
    refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) ?_) hm
    refine entails_trans (sepConj_mono_right hF) ?_
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)
  · show st.data.regs.rax.toBitVec.toNat < 4
    rw [hax]; decide
  · intro _; exact hacc

/-- An exit's end. -/
theorem exit_out (hw : w.Of t) (hF : F ⊢ anyHeap ∗ R) {S : BitVec 64} {s : MachineData} (hdf : s.df = false) {st : MachineState}
    (h : ∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ ExitPost v S w ra.toBitVec F s st) : (clFoldC code ro k0 k1 Inv).Outcome 0 x R ra t st := by
  obtain ⟨v, hv, hp⟩ := h
  obtain ⟨hpc, hret, hk, hax⟩ := ConLecheX86.Prove.Exit.ExitPost.ret hp hw hdf Kept.intro (Q := anyHeap ∗ R) (by
    refine entails_trans (sepConj_mono_right hF) ?_
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _))
  rw [Int64.ofBitVec_toBitVec] at hpc hret
  have hc := ConLecheX86.Hand.Own.Claim.exit_claimOwn x hv
  rw [← hax] at hc
  exact Or.inl ⟨hpc, hret, hk, hc.1, hc.2⟩

/-- A give-up that is not for want of room leaves, whatever the flag. -/
theorem leave_other {kr kd : Nat} (hkr : XInfixAt rejectCode kr) (hkd : XInfixAt declineCode kd) {a : Int64} {s : MachineData} {S : BitVec 64} {ra : BitVec 64}
    (ha : a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject") (h14 : s.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F) : Runs a s (fun st => ∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ ExitPost v S w ra F s st) := by
  rcases ha with rfl | rfl
  · exact ((ConLecheX86.Prove.Exit.cuts "cl_decline" S w ra F s).runs_label (fun .entry => ConLecheX86.Prove.Exit.r_decline hkd S w ra F s) .entry rfl
      ⟨h14, rfl, ConLecheX86.Prove.Exit.kept_refl s, hrS, hrR⟩ hm).mono fun st hp => ⟨2#64, Or.inr (Or.inl rfl), hp⟩
  · exact ((ConLecheX86.Prove.Exit.cuts "cl_reject" S w ra F s).runs_label (fun .entry => ConLecheX86.Prove.Exit.r_reject hkr S w ra F s) .entry rfl
      ⟨h14, rfl, ConLecheX86.Prove.Exit.kept_refl s, hrS, hrR⟩ hm).mono fun st hp => ⟨1#64, Or.inl rfl, hp⟩

end Ends

/-! ## The composition -/

/-- The right part of an assertion as an exact heap. -/
theorem sat_exact_right {m : DataMem} {A B : SepProp} (h : m ⊨ A ∗ B) : ∃ hB : Heap, B.holds hB ∧ hB.KMatches m ∧ m ⊨ A ∗ exactly hB := by
  obtain ⟨_, ⟨h1, h2, hd, rfl, ha, hb⟩, hm⟩ := h
  exact ⟨h2, hb, Heap.KMatches.union_right hd hm, _, ⟨h1, h2, hd, rfl, ha, rfl⟩, hm⟩

/-- The routines and exits that `cl_fold` stands on, placed and met. -/
structure Around [XHost] : Prop where
  fold : ∃ k, XInfixAt codeFold k
  again : ∃ k, XInfixAt codeAgain k
  more : ∃ k, XInfixAt codeMore k
  reject : ∃ k, XInfixAt rejectCode k
  decline : ∃ k, XInfixAt declineCode k
  exhausted : ∃ k, XInfixAt exhaustedCode k
  leave : ∃ k, XInfixAt leaveCode k
  mark : ∃ k, XInfixAt codeMark k
  restart : capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart")

theorem frame_exits {code ro : Program} {k0 k1 : Nat} {x : CallArgs} {w : Saved} {ra : BitVec 64} {hE hF : Heap} {ws : List (BitVec 64)} {R : SepProp} {top B : BitVec 64}
    [XHost] (hw : (BlockWords x w top B).holds hE) (hf : (FirstFrame code ro k0 k1 x w ra hE ws R).holds hF) :
    FrameExits x w ra (ws.getD 273 0#64) R (exactly hF) := by
  refine entails_trans (exactly_of hf) ?_
  unfold FirstFrame
  refine entails_trans (sepConj_mono_left (exactly_of hw)) ?_
  unfold BlockWords
  generalize Flag (Wof x) (ws.getD 273 0#64) = G
  generalize ((Wof x + 57737216#64) ↦₆₄* ws) = C
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ (G ∗ ((((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗
    ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 512#64) ↦₆₄ Wof x) ∗ ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗ ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
    C ∗ RO2 code ro k0 k1 x) ∗ R))))) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))

set_option maxHeartbeats 1000000 in
/-- **`cl_fold`, with a second try where the first one gives up for want of room, meets its contract**, given the memory's part (`Retry`) at every start of the first fold. -/
theorem fold_twice [X : XHost] {code ro : Program} {k0 k1 : Nat} [hX : HostOf code ro] (P : AllParts code ro k0 k1) (hc : Code code k0) (hr : Code ro k1) (A : Around) (Inv : CallArgs → List (BitVec 8) → Prop)
    (hI : ∀ x w s, CallAccFold code ro k0 k1 x s → Inv x w →
      pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ @JAgain X (sign false) _ _ _ _ (@P X _ (sign false) hc hr) x ∗ anyHeap)
    (htbl : ∀ a, RO2 code ro k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 a)
    (hretry : ∀ (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hT hE hF : Heap) (ws : List (BitVec 64)) (m0 : DataMem),
      (clFoldC code ro k0 k1 Inv).args x t → (clFoldC code ro k0 k1 Inv).acc x t → @Marked1 X (sign false) _ _ _ _ (@P X _ (sign false) hc hr) x (savedOf t) hT hE ws →
      (FirstFrame code ro k0 k1 x (savedOf t) ra.toBitVec hE ws R).holds hF → SameKeys t.dmem m0 → t.dmem ⊨ callPreFold code ro k0 k1 Inv x ∗ anyHeap →
      m0 ⊨ (exactly hT ∗ memRegion (@topOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hF →
      Retry X P hc hr x (savedOf t) ra.toBitVec R hT hE hF ws m0) :
    GoalFold code ro k0 k1 Inv := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide : 0 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨kf, hkf⟩ := A.fold
  obtain ⟨ka, hka⟩ := A.again
  obtain ⟨kn, hkn⟩ := A.more
  obtain ⟨kr, hkr⟩ := A.reject
  obtain ⟨kd, hkd⟩ := A.decline
  obtain ⟨ke, hke⟩ := A.exhausted
  obtain ⟨kl, hkl⟩ := A.leave
  obtain ⟨km, hkm⟩ := A.mark
  have hwt : (savedOf t).Of t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H1 := (@fcuts X (sign false) _ _ _ _ (@P X _ (sign false) hc hr) Inv x R ra t).runs_label
    (fun | .entry => @fr_entry X (sign false) kf hkf _ _ _ _ (@P X _ (sign false) hc hr) Inv hI htbl km hkm x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem
  refine eventually_trans _ _ _ _ (eventually_keeps (Loose.sameKeys_closed _ t.dmem) (fun _ => Iff.rfl) H1) ?_
  rintro ⟨d, pc⟩ ⟨hout | ⟨hpc, hregs, kg, hkg, hT, hE, ws, hM, hm⟩, hkeys⟩
  · exact Eventually.done _ hout
  subst hpc
  obtain ⟨hF, hf, hFm, hm0⟩ := sat_exact_right hm
  have hm1 := Satisfies.mono (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm0
  obtain ⟨Q, hH, hview, hok, hfl, hrS, hBe, hte, hagain⟩ := hretry x R ra t hT hE hF ws d.dmem hargs hacc hM hf hkeys (by
    refine Satisfies.mono ?_ hmem
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = callPreFold code ro k0 k1 Inv x ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ R))) ?_
    exact sepConj_mono_right (entails_anyHeap _)) hm1
  have hexit := frame_exits (code := code) (ro := ro) (k0 := k0) (k1 := k1) (@Marked1.words X (sign false) _ _ _ _ _ _ _ _ _ _ hM) hf
  have hrR : RdOK (savedOf t).ersp 8 := hacc.2.2.2.1
  have R1 : @Runs (X.narrow Q) (Kraken.Labels.label! "cap_tiers") d
      (GoEnd x (@baseOf (X.narrow Q) (sign false) _ _ _ _ (@P (X.narrow Q) hH (sign false) hc hr) x) (savedOf t) ra.toBitVec (Flag (Wof x) (ws.getD 273 0#64) ∗ (anyHeap ∗ R)) (exactly hF)) := by
    exact @fold_runs (X.narrow Q) (sign false) _ _ _ _ hH _ hkg (@P (X.narrow Q) hH (sign false) hc hr) x hok (savedOf t) ra.toBitVec (exactly hF) _ hexit hrR d
      ⟨hregs.1, hregs.2.1.trans hBe.symm, hregs.2.2.1.trans (congrArg (· - 8#64) hte.symm), hregs.2.2.2⟩
      (Satisfies.mono (sepConj_mono_left (@goMemAt_of_view (X.narrow Q) (sign false) _ _ _ _ _ x _ _ _ hview hte.symm)) hm0)
  have R2 := @eventually_keeps _ (X.narrow Q) (Loose.sameKeys_closed _ d.dmem) _ _ (fun _ => Iff.rfl) R1
  have R3 := @eventually_sameOut (X.narrow Q) _ _ R2
  refine eventually_trans _ _ _ _ (eventually_widen X Q R3) ?_
  rintro st ⟨⟨hb | hu, hkg'⟩, hog⟩
  · exact Eventually.done _ (back_out hwt (by
      rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)) hb)
  obtain ⟨hg, u14, u15, udf, um⟩ := hu
  obtain ⟨st, pc⟩ := st
  dsimp only at hg u14 u15 udf um hkg' hog
  have um' : st.dmem ⊨ ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) (ws.getD 273 0#64) ∗ (anyHeap ∗ R)) := by
    refine Satisfies.mono ?_ um
    refine entails_trans (sepConj_mono_right hexit) ?_
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) (ws.getD 273 0#64) ∗ ((anyHeap ∗ anyHeap) ∗ R)))) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))
  have hFR : ∀ v : BitVec 64, Flag (Wof x) v ∗ (anyHeap ∗ R) ⊢ anyHeap ∗ R := fun v => by
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  rcases hg with rfl | rfl | rfl
  · exact (leave_other hkr hkd (Or.inl rfl) u14 hrS hrR um').mono fun st' h => exit_out hwt (hFR _) udf h
  · exact (leave_other hkr hkd (Or.inr rfl) u14 hrS hrR um').mono fun st' h => exit_out hwt (hFR _) udf h
  by_cases hv : ws.getD 273 0#64 = 0#64
  · rw [hv] at um'
    exact (exhausted_off hke hkl u14 hrS hfl hrR um').mono fun st' h => exit_out hwt (hFR _) udf ⟨3#64, Or.inr (Or.inr rfl), h⟩
  refine eventually_trans _ _ _ _ (exhausted_on X hke u14 hfl hv (Satisfies.mono ?_ um')) ?_
  · refine entails_trans (Entails.of_eq (by ac_rfl : _ = Flag (Wof x) (ws.getD 273 0#64) ∗ (ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ R)))) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  rintro ⟨st2, pc2⟩ ⟨hpc2, hr2, hd2, hm2⟩
  dsimp only at hpc2 hr2 hd2 hm2
  subst hpc2
  obtain ⟨h, F, hhw, hhS, hOK, hhF, hmg, hnext⟩ := hagain hv st.dmem hkg' hog um
  have G1 := again_runs hka hkn hkl A.restart (x := h) (F := F) (ra := ra.toBitVec) (s := st2) (hOK st2 (by rw [hr2]; exact u14) (by rw [hr2]; exact u15.trans hBe) (by rw [hd2]; exact udf))
    (by rw [hm2, hhw]; exact hmg)
  refine eventually_trans _ _ _ _ (eventually_keeps (Loose.sameKeys_closed _ st.dmem) (by show SameKeys st.dmem st2.dmem; rw [hm2]; exact fun _ => Iff.rfl) G1) ?_
  rintro ⟨st3, pc3⟩ ⟨⟨s0, hp, hd0⟩ | ⟨hpc3, g14, g15, gsp, gdf, gm⟩, hk3⟩
  · rw [hhw] at hp
    refine Eventually.done _ (exit_out hwt (F := anyHeap ∗ F) ?_ hd0 ⟨3#64, Or.inr (Or.inr rfl), hp⟩)
    refine entails_trans (sepConj_mono_right hhF) ?_
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  dsimp only at hpc3 g14 g15 gsp gdf gm hk3
  subst hpc3
  rw [hhw] at gm
  obtain ⟨Fr, hFrE, hm3, htop, hB, hok2, hwide⟩ := hnext st3.dmem st3 hk3 gm
  have hkgo : XInfixAt againGo (ka + againHead.length) := by
    have h := hka; unfold codeAgain at h; exact h.append_right
  have hkw : XInfixAt moreWide (kn + moreCall.length) := by
    have h := hkn; unfold codeMore at h; exact h.append_right
  have S := hwide hkw (s := st3) (Fr := Fr) ⟨g14.trans hhS, g15.trans hB, gsp.trans htop, gdf⟩ hm3 fun s' hs' hm' =>
    @second_runs X (sign true) _ _ _ _ _ _ hkgo (@P X _ (sign true) hc hr) rfl x hok2 (savedOf t) ra.toBitVec Fr _ hFrE hrR s' hs' hm'
  refine eventually_trans _ _ _ _ S ?_
  rintro ⟨st4, pc4⟩ (hb | hu)
  · exact Eventually.done _ (back_out hwt (hFR _) hb)
  obtain ⟨hg, v14, v15, vdf, vm⟩ := hu
  dsimp only at hg v14 v15 vdf vm
  have vm' : st4.dmem ⊨ ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) 0#64 ∗ (anyHeap ∗ R)) := by
    refine Satisfies.mono ?_ vm
    refine entails_trans (sepConj_mono_right hFrE) ?_
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) (savedOf t) ∗ ((savedOf t).ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) 0#64 ∗ ((anyHeap ∗ anyHeap) ∗ R)))) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))
  exact (runs_off hkr hkd hke hkl (t := st4) (s := st4) (a := pc4) ⟨hg, rfl, rfl, vdf, Kept.intro⟩ v14 hrS hfl hrR vm').mono fun st' h => exit_out hwt (hFR _) vdf h

end ConLecheX86.F2.Again

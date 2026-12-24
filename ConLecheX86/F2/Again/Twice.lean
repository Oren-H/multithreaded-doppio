import ConLecheX86.F2.Again.FoldHead
import ConLecheX86.F2.Again.Head
import ConLecheX86.F2.Again.StartStep
import ConLecheX86.F2.Again.NarrowStart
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
open Narrow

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

/-- **The parts read as the text's.** -/
structure Reads [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) : Prop where
  top : P.top x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x
  B : P.B x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x
  el : P.ElOK x = ConLecheX86.F2.Prove.F9.ClCheck.ELM.ElOK x
  view : View P x = ∃∗ q, ViewAt x (ConLecheX86.F2.Compose.PinsM.ERec2Q x) q
  start : FoldView P x = StartAt x

theorem Reads.regs [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} (h : Reads P x) {s : MachineData} (hs : StartRegs x s) : GoRegs P x s :=
  ⟨hs.1, hs.2.1.trans h.B.symm, hs.2.2.1.trans h.top.symm, hs.2.2.2⟩

theorem Reads.mem [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} {P : PartsF2 code ro k0 k1} {x : CallArgs} (h : Reads P x) : GoMem P x = StartMem x := by
  have e : GoMem P x = FoldView P x ∗ memRegion (P.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap := by
    unfold GoMem FoldView
    rw [sepConj_assoc]
  rw [e, h.start, h.top]
  rfl

/-- What the frame of the first fold holds, but for the caller's own: for the exits. -/
def FrameExits (x : CallArgs) (w : Saved) (ra v : BitVec 64) (R : SepProp) (F : SepProp) : Prop :=
  F ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ (Flag (Wof x) v ∗ (anyHeap ∗ R)))

def Rounds (X : XHost) {code ro : Program} {k0 k1 : Nat} [hX : HostOf code ro] (P : AllParts code ro k0 k1) (hc : Code code k0) (hr : Code ro k1) (x : CallArgs) (w : Saved) (ra : BitVec 64) (R : SepProp)
    (v0 : BitVec 64) (m0 : DataMem) : Prop :=
  ∃ (Q : Nat → Prop) (hH : @HostOf code ro (X.narrow Q)) (A : BitVec 64 → DataMem → Prop),
    A v0 m0 ∧
    (∀ b, @GoOK (X.narrow Q) (sign b) _ _ _ _ (@P (X.narrow Q) hH (sign b) hc hr) x) ∧ (∀ b, @Reads (X.narrow Q) (sign b) _ _ _ _ (@P (X.narrow Q) hH (sign b) hc hr) x) ∧
    @WrOK (X.narrow Q) (Wof x) 4096 ∧ @RdOK X (Wof x + 57741312#64) 8 ∧ @RdOK X (Wof x) 56 ∧
    ∀ v m, A v m → ∃ Fr : SepProp, FrameExits x w ra v R Fr ∧ m ⊨ @StartMem (X.narrow Q) x ∗ Fr ∧
      (∀ m', SameKeys m m' → SameOut (fun y => X.wr y ∧ Q y) m m' → m' ⊨ @StartMem (X.narrow Q) x ∗ Fr → A v m') ∧
      (v ≠ 0#64 → ∀ mg : DataMem, SameKeys m mg → SameOut (fun y => X.wr y ∧ Q y) m mg → mg ⊨ anyHeap ∗ Fr →
        ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧ h.v = v ∧ h.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ h.top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧
          (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → s.df = false → @HeadArgs.OK X h s) ∧
          (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra) ∗ F) ∧
          ∀ (v' : BitVec 64) (m1 : DataMem) (s : MachineData), SameKeys mg m1 →
            m1 ⊨ (@capRestartC X).post h.toRsArgs s s ∗ (Flag h.S v' ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra) ∗ F))) → A v' m1)

/-! ## The fold once more, from its label -/

inductive GCut | entry

def gcuts [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} (P : PartsF2 code ro k0 k1) (x : CallArgs) (Fr : SepProp) : Cuts GCut where
  lab _ := "cl_again__go"
  pre _ s := GoRegs P x s
  mem _ _ m := m ⊨ GoMem P x ∗ Fr
  meas _ _ := 0

theorem call_runs [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat} [HostOf code ro] {tl : Program} (hTl : TailOK tl) (P : PartsF2 code ro k0 k1) {x : CallArgs} (H : GoOK P x)
    {w : Saved} {ra : BitVec 64} {Fr F : SepProp} (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {s : MachineData} (hs : GoRegs P x s) {Q : MachineData → Prop}
    {T : MachineState → Prop} (hT : ∀ st, GoEnd x (P.B x) w ra F Fr st → T st) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label ConLecheX86.F2.Flush.Tiers.tiersLab) .after_current_instruction)))) :: (drvCall ++ tl)) Q (fun a s' => Runs a s' T) s (Satisfies (GoMem P x ∗ Fr)) := by
  obtain ⟨h14, h15, hsp, hdf⟩ := hs
  refine wpS_call_at (F := ConLecheX86.Prove.F9.ClCheckCap.FrontOutRE (P.M x).I (P.E x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap ∗ Fr)
    ?_ (by rw [hsp]; exact H.cell) (by rw [hsp]; exact H.al) hdf ?_
  · rw [hsp]; unfold GoMem; exact Entails.of_eq (by ac_rfl)
  · intro j hj m hm
    refine Runs.mono (fold_runs hTl hj P H hFr hrR ?_ ?_) hT
    · exact ⟨h14, h15, by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdf⟩
    · refine Satisfies.mono ?_ hm
      rw [hsp]; unfold GoMemAt; exact Entails.of_eq (by ac_rfl)

theorem go_runs [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] (hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers_2") {code ro : Program} {k0 k1 : Nat} [HostOf code ro] {k : Nat} (hk : XInfixAt againGo k)
    (P : PartsF2 code ro k0 k1) {x : CallArgs} (H : GoOK P x) {w : Saved} {ra : BitVec 64} {Fr F : SepProp} (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8)
    {s : MachineData} (hs : GoRegs P x s) (hm : s.dmem ⊨ GoMem P x ∗ Fr) : Runs (Kraken.Labels.label! "cl_again__go") s (GoEnd x (P.B x) w ra F Fr) := by
  refine (gcuts P x Fr).runs_label (fun .entry => ?_) .entry rfl hs hm
  xenter hk
  have h := fun Q => call_runs (Q := Q) againTail_ok P H hFr hrR hpre (T := (gcuts P x Fr).Tgt (GoEnd x (P.B x) w ra F Fr) 0) fun st h => Or.inl h
  simp only [hlab] at h
  xstep 1
  exact h _

theorem was_runs [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] (hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers") {code ro : Program} {k0 k1 : Nat} [HostOf code ro] {k : Nat} (hk : XInfixAt againGo k)
    (P : PartsF2 code ro k0 k1) {x : CallArgs} (H : GoOK P x) {w : Saved} {ra : BitVec 64} {Fr F : SepProp} (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8)
    {k' : Nat} (hk' : XInfixAt wasCall k') {s : MachineData} (hs : GoRegs P x s) (hm : s.dmem ⊨ GoMem P x ∗ Fr) : Runs (Host.addrOf k') s (GoEnd x (P.B x) w ra F Fr) := by
  have hout : ∃ j, XInfixAt againTail j := ⟨_, by have h := hk; rw [againGo_eq] at h; exact h.append_right.append_right⟩
  refine runs_of_wpS_cont hk' (s := s) (M := Satisfies (GoMem P x ∗ Fr)) hm ?_
  have h := call_runs (Q := fun s' => Runs (Host.addrOf (k' + wasCall.length)) s' (GoEnd x (P.B x) w ra F Fr)) (wasTail_ok hout) P H hFr hrR hs (T := GoEnd x (P.B x) w ra F Fr) fun st h => h
  rw [hlab] at h
  exact h

theorem second_runs [XHost] {code ro : Program} {k0 k1 : Nat} [HostOf code ro] {k : Nat} (hk : XInfixAt codeAgain k) (b : Bool) (P : letI := sign b; PartsF2 code ro k0 k1)
    {x : CallArgs} (H : @GoOK _ (sign b) _ _ _ _ P x) {w : Saved} {ra : BitVec 64} {Fr F : SepProp}
    (hFr : Fr ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) (hrR : RdOK w.ersp 8) {st : MachineState} (hat : AtCall b st) (hs : @GoRegs _ (sign b) _ _ _ _ P x st.data)
    (hm : st.data.dmem ⊨ @GoMem _ (sign b) _ _ _ _ P x ∗ Fr) :
    Runs st.pc st.data (GoEnd x (@baseOf _ (sign b) _ _ _ _ P x) w ra F Fr) := by
  have hgo : XInfixAt againGo (k + (againHead ++ againGap).length) := by
    have h := hk; unfold codeAgain at h; exact h.append_right
  cases b with
  | true =>
    rw [show st.pc = _ from hat]
    exact @go_runs _ (sign true) rfl _ _ _ _ _ _ hgo P x H w ra Fr F hFr hrR _ hs hm
  | false =>
    obtain ⟨k', hk', hpc⟩ := hat
    rw [hpc]
    exact @was_runs _ (sign false) rfl _ _ _ _ _ _ hgo P x H w ra Fr F hFr hrR k' hk' _ hs hm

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
  · apply sysv_ret_mem (by omega)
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
  first : ∃ k, XInfixAt ConLecheX86.F2.Prove.Walk.ClFirstCode.code_cl_first k
  more : ∃ k, XInfixAt codeMore k
  reject : ∃ k, XInfixAt rejectCode k
  decline : ∃ k, XInfixAt declineCode k
  exhausted : ∃ k, XInfixAt exhaustedCode k
  leave : ∃ k, XInfixAt leaveCode k
  mark : ∃ k, XInfixAt codeMark k
  restart : capRestartC.Meets 32 (Kraken.Labels.label! "cap_restart")

theorem frame_exits {code ro : Program} {k0 k1 : Nat} {x : CallArgs} {w : Saved} {ra : BitVec 64} {hE hF : Heap} {ws : List (BitVec 64)} {R : SepProp} {top B : BitVec 64}
    [XHost] {v : BitVec 64} (hw : (BlockWords x w top B).holds hE) (hf : (FirstFrame code ro k0 k1 x w ra v hE ws R).holds hF) :
    FrameExits x w ra v R (exactly hF) := by
  refine entails_trans (exactly_of hf) ?_
  unfold FirstFrame
  refine entails_trans (sepConj_mono_left (exactly_of hw)) ?_
  unfold BlockWords
  generalize Flag (Wof x) v = G
  generalize ((Wof x + 57737216#64) ↦₆₄* ws) = C
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ (G ∗ ((((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗
    ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 512#64) ↦₆₄ Wof x) ∗ ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗ ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
    C ∗ RO2 code ro k0 k1 x) ∗ R))))) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))

section Rounds

variable (X : XHost) {code ro : Program} {k0 k1 : Nat} [hX : HostOf code ro] (P : AllParts code ro k0 k1) (hc : Code code k0) (hr : Code ro k1) (Inv : CallArgs → List (BitVec 8) → Prop)

theorem startMem_at {x : CallArgs} {rb : BitVec 64} {Fr : SepProp} {m : DataMem} (h : m ⊨ StartMem x ∗ Fr) (hrb : m ⊨ ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ↦₆₄ rb) ∗ anyHeap) :
    m ⊨ (StartAt x ∗ ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ↦₆₄ rb) ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap) ∗ Fr := by
  have h1 : m ⊨ memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗ (StartAt x ∗ (ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ (anyHeap ∗ Fr))) := by
    refine Satisfies.mono (Entails.of_eq ?_) h
    unfold StartMem
    generalize ConLecheX86.Prove.F9.PinsC.NatOpTblCells = T
    ac_rfl
  refine Satisfies.mono (Entails.of_eq ?_) (ConLecheX86.Isa.Loose.sat_swap (ConLecheX86.Isa.Loose.owns_region _ 8) (ConLecheX86.Isa.Loose.owns_word64 _ rb) h1 hrb)
  generalize ConLecheX86.Prove.F9.PinsC.NatOpTblCells = T
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem after_fold (A : @Around X) {x : CallArgs} {R : SepProp} {ra : Int64} {t : MachineData} {w : Saved} (hwt : w.Of t) (hrR : @RdOK X w.ersp 8) {Q : Nat → Prop} {S : BitVec 64 → DataMem → Prop}
    (hwS : @WrOK (X.narrow Q) (Wof x) 4096) (hfl : @RdOK X (Wof x + 57741312#64) 8) (hrS : @RdOK X (Wof x) 56) {v : BitVec 64} {m : DataMem} {Fr : SepProp} (hFr : FrameExits x w ra.toBitVec v R Fr)
    (hstart : ∀ v m, S v m → ∃ Fr : SepProp, FrameExits x w ra.toBitVec v R Fr ∧ m ⊨ @StartMem (X.narrow Q) x ∗ Fr ∧
      ∀ m', SameKeys m m' → SameOut (fun y => X.wr y ∧ Q y) m m' → m' ⊨ @StartMem (X.narrow Q) x ∗ Fr → S v m')
    (hup : v ≠ 0#64 → ∀ mg : DataMem, SameKeys m mg → SameOut (fun y => X.wr y ∧ Q y) m mg → mg ⊨ anyHeap ∗ Fr →
        ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧ h.v = v ∧ h.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ h.top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧
          (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → s.df = false → @HeadArgs.OK X h s) ∧
          (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ F) ∧
          ∀ (v' : BitVec 64) (m1 : DataMem) (s : MachineData), SameKeys mg m1 →
            m1 ⊨ (@capRestartC X).post h.toRsArgs s s ∗ (Flag h.S v' ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ F))) → S v' m1)
    (ih : ∀ v', left v' < left v → ∀ b st, S v' st.data.dmem → StartRegs x st.data → @AtCall X b st → @Runs X st.pc st.data ((@clFoldC X code ro k0 k1 Inv).Outcome 0 x R ra t))
    {st : MachineState} (hend : GoEnd x (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) w ra.toBitVec (Flag (Wof x) v ∗ (anyHeap ∗ R)) Fr st) (hkg : SameKeys m st.data.dmem)
    (hog : SameOut (fun y => X.wr y ∧ Q y) m st.data.dmem) : @Runs X st.pc st.data ((@clFoldC X code ro k0 k1 Inv).Outcome 0 x R ra t) := by
  obtain ⟨ka, hka⟩ := A.again
  obtain ⟨kn, hkn⟩ := A.more
  obtain ⟨k1, hk1⟩ := A.first
  obtain ⟨kr, hkr⟩ := A.reject
  obtain ⟨kd, hkd⟩ := A.decline
  obtain ⟨ke, hke⟩ := A.exhausted
  obtain ⟨kl, hkl⟩ := A.leave
  rcases hend with hb | hu
  · exact Eventually.done _ (back_out hwt (by
      rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)) hb)
  obtain ⟨hg, u14, u15, udf, um⟩ := hu
  obtain ⟨st, pc⟩ := st
  dsimp only at hg u14 u15 udf um hkg hog
  have um' : st.dmem ⊨ ExitCells (Wof x) w ∗ (w.ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) v ∗ (anyHeap ∗ R)) := by
    refine Satisfies.mono ?_ um
    refine entails_trans (sepConj_mono_right hFr) ?_
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) w ∗ (w.ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) v ∗ ((anyHeap ∗ anyHeap) ∗ R)))) ?_
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))
  have hFR : ∀ v : BitVec 64, Flag (Wof x) v ∗ (anyHeap ∗ R) ⊢ anyHeap ∗ R := fun v => by
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  rcases hg with rfl | rfl | rfl
  · exact (leave_other hkr hkd (Or.inl rfl) u14 hrS hrR um').mono fun st' h => exit_out hwt (hFR _) udf h
  · exact (leave_other hkr hkd (Or.inr rfl) u14 hrS hrR um').mono fun st' h => exit_out hwt (hFR _) udf h
  by_cases hv : v = 0#64
  · rw [hv] at um'
    exact (exhausted_off hke hkl u14 hrS hfl hrR um').mono fun st' h => exit_out hwt (hFR _) udf ⟨3#64, Or.inr (Or.inr rfl), h⟩
  refine eventually_trans _ _ _ _ (exhausted_on X hke u14 hfl hv (Satisfies.mono ?_ um')) ?_
  · refine entails_trans (Entails.of_eq (by ac_rfl : _ = Flag (Wof x) v ∗ (ExitCells (Wof x) w ∗ (w.ersp ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ R)))) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  rintro ⟨st2, pc2⟩ ⟨hpc2, hr2, hd2, hm2⟩
  dsimp only at hpc2 hr2 hd2 hm2
  subst hpc2
  obtain ⟨h, F, hhw, hhS, hhv, hhB, hht, hOK, hhF, hmg, hnext⟩ := hup hv st.dmem hkg hog um
  have G1 := again_runs hka hk1 hkl A.restart (x := h) (F := F) (ra := ra.toBitVec) (s := st2) (hOK st2 (by rw [hr2]; exact u14) (by rw [hr2]; exact u15) (by rw [hd2]; exact udf)) (by rw [hhv]; exact hv)
    (by rw [hm2, hhw]; exact hmg)
  refine eventually_trans _ _ _ _ (eventually_keeps (Loose.sameKeys_closed _ st.dmem) (by show SameKeys st.dmem st2.dmem; rw [hm2]; exact fun _ => Iff.rfl) G1) ?_
  rintro ⟨st3, pc3⟩ ⟨⟨s0, hp, hd0⟩ | ⟨v', k3, hnx, hkr, hpc3, g14, g15, gsp, gdf, gm⟩, hk3⟩
  · rw [hhw] at hp
    refine Eventually.done _ (exit_out hwt (F := anyHeap ∗ F) ?_ hd0 ⟨3#64, Or.inr (Or.inr rfl), hp⟩)
    refine entails_trans (sepConj_mono_right hhF) ?_
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  dsimp only at hpc3 g14 g15 gsp gdf gm hk3
  subst hpc3
  rw [hhw] at gm
  obtain ⟨Fr', hFr', hm3, hcl⟩ := hstart v' _ (hnext v' st3.dmem st3 hk3 gm)
  have hkw : XInfixAt moreWide (kn + moreCall.length) := by
    have h := hkn; unfold codeMore at h; exact h.append_right
  have S1 := @start_step (X.narrow Q) _ _ hkr hkw x hwS hfl v' Fr' (entails_trans hFr' (entails_trans (Entails.of_eq (by ac_rfl : _ = Flag (Wof x) v' ∗ (ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ R)))))
    (sepConj_mono_right (entails_anyHeap _)))) st3 ⟨g14.trans hhS, g15.trans hhB, gsp.trans hht, gdf⟩ hm3
  have S2 := @eventually_keeps _ (X.narrow Q) (Loose.sameKeys_closed _ st3.dmem) _ _ (fun _ => Iff.rfl) S1
  have S3 := @eventually_sameOut (X.narrow Q) _ _ S2
  refine eventually_trans _ _ _ _ (eventually_widen X Q S3) ?_
  rintro st4 ⟨⟨⟨⟨b, hb⟩, hr4, hm4⟩, hk4⟩, ho4⟩
  exact ih v' (by rw [← hhv]; exact hnx) b st4 (hcl _ hk4 ho4 hm4) hr4 hb

set_option maxHeartbeats 1000000 in
theorem fold_twice (A : @Around X)
    (hI : ∀ x w s, CallAccFold code ro k0 k1 x s → Inv x w →
      pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ @JAgain X (sign false) _ _ _ _ (@P X _ (sign false) hc hr) x ∗ anyHeap)
    (htbl : ∀ a, RO2 code ro k0 k1 a ⊢ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ RO2 code ro k0 k1 a)
    (hretry : ∀ (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hT hE hF : Heap) (ws : List (BitVec 64)) (m0 : DataMem),
      (clFoldC code ro k0 k1 Inv).args x t → (clFoldC code ro k0 k1 Inv).acc x t → @Marked1 X (sign false) _ _ _ _ (@P X _ (sign false) hc hr) x (savedOf t) hT hE ws →
      (FirstFrame code ro k0 k1 x (savedOf t) ra.toBitVec (ws.getD 273 0#64) hE ws R).holds hF → SameKeys t.dmem m0 → t.dmem ⊨ callPreFold code ro k0 k1 Inv x ∗ anyHeap →
      m0 ⊨ (exactly hT ∗ memRegion (@topOf X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells) ∗ exactly hF →
      @Reads X (sign false) _ _ _ _ (@P X hX (sign false) hc hr) x ∧ Rounds X P hc hr x (savedOf t) ra.toBitVec R (ws.getD 273 0#64) m0) :
    GoalFold code ro k0 k1 Inv := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide : 0 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨kf, hkf⟩ := A.fold
  obtain ⟨ka, hka⟩ := A.again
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
  obtain ⟨hR0, Q, hH, S, hS0, hGO, hRE, hwS, hfl, hrS, hlaw⟩ := hretry x R ra t hT hE hF ws d.dmem hargs hacc hM hf hkeys (by
    refine Satisfies.mono ?_ hmem
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = callPreFold code ro k0 k1 Inv x ∗ ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ R))) ?_
    exact sepConj_mono_right (entails_anyHeap _)) hm1
  have hrR : RdOK (savedOf t).ersp 8 := hacc.2.2.2.1
  have hT0 := @Reads.top X (sign false) _ _ _ _ _ _ hR0
  have hB0 := @Reads.B X (sign false) _ _ _ _ _ _ hR0
  have hTn := @Reads.top (X.narrow Q) (sign false) _ _ _ _ _ _ (hRE false)
  have hBn := @Reads.B (X.narrow Q) (sign false) _ _ _ _ _ _ (hRE false)
  have hSn := @Reads.start (X.narrow Q) (sign false) _ _ _ _ _ _ (hRE false)
  have hstart : ∀ v m, S v m → ∃ Fr : SepProp, FrameExits x (savedOf t) ra.toBitVec v R Fr ∧ m ⊨ @StartMem (X.narrow Q) x ∗ Fr ∧
      ∀ m', SameKeys m m' → SameOut (fun y => X.wr y ∧ Q y) m m' → m' ⊨ @StartMem (X.narrow Q) x ∗ Fr → S v m' := fun v m h => by
    obtain ⟨Fr, h1, h2, h3, -⟩ := hlaw v m h
    exact ⟨Fr, h1, h2, h3⟩
  have run : ∀ n v, left v = n → ∀ b st, S v st.data.dmem → StartRegs x st.data → @AtCall X b st → @Runs X st.pc st.data ((clFoldC code ro k0 k1 Inv).Outcome 0 x R ra t) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro v hv b s hs hrg hat
      obtain ⟨Fr, hFr, hms, -, hup⟩ := hlaw v _ hs
      have R1 := @second_runs (X.narrow Q) _ _ _ _ hH _ hka b (@P (X.narrow Q) hH (sign b) hc hr) x (hGO b) (savedOf t) ra.toBitVec Fr _ hFr hrR s hat (@Reads.regs (X.narrow Q) (sign b) _ _ _ _ _ _ (hRE b) _ hrg)
        (by rw [@Reads.mem (X.narrow Q) (sign b) _ _ _ _ _ _ (hRE b)]; exact hms)
      rw [show @baseOf (X.narrow Q) (sign b) _ _ _ _ (@P (X.narrow Q) hH (sign b) hc hr) x = _ from @Reads.B (X.narrow Q) (sign b) _ _ _ _ _ _ (hRE b)] at R1
      have R2 := @eventually_keeps _ (X.narrow Q) (Loose.sameKeys_closed _ s.data.dmem) _ _ (fun _ => Iff.rfl) R1
      refine eventually_trans _ _ _ _ (eventually_widen X Q (@eventually_sameOut (X.narrow Q) _ _ R2)) ?_
      rintro st ⟨⟨h1, h2⟩, h3⟩
      exact after_fold X Inv A hwt hrR hwS hfl hrS hFr hstart hup (fun v' hlt => ihn (left v') (hv ▸ hlt) v' rfl) h1 h2 h3
  obtain ⟨Fr, hFr, hms, -, hup⟩ := hlaw _ _ hS0
  have hcell : d.dmem ⊨ ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ↦₆₄ (Host.addrOf kg).toBitVec) ∗ anyHeap := by
    have h := Satisfies.mono (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (entails_anyHeap _)))) hm0
    refine Satisfies.mono ?_ h
    rw [hT0]
    refine entails_trans (Entails.of_eq (by ac_rfl : _ = ((ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) ↦₆₄ (Host.addrOf kg).toBitVec) ∗ (exactly hT ∗ anyHeap ∗ exactly hF))) ?_
    exact sepConj_mono_right (entails_anyHeap _)
  have R1 : @Runs (X.narrow Q) (Kraken.Labels.label! "cap_tiers") d
      (GoEnd x (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (savedOf t) ra.toBitVec (Flag (Wof x) (ws.getD 273 0#64) ∗ (anyHeap ∗ R)) Fr) := by
    rw [← hBn]
    exact @fold_runs (X.narrow Q) (sign false) _ _ _ _ hH _ (@outTail_ok (X.narrow Q)) _ hkg (@P (X.narrow Q) hH (sign false) hc hr) x (hGO false) (savedOf t) ra.toBitVec Fr _ hFr hrR d
      ⟨hregs.1, hregs.2.1.trans (hB0.trans hBn.symm), hregs.2.2.1.trans (congrArg (· - 8#64) (hT0.trans hTn.symm)), hregs.2.2.2⟩ (by
        have h := @startMem_at (X.narrow Q) x _ _ _ hms hcell
        rw [← hSn, ← hTn] at h
        refine Satisfies.mono (sepConj_mono_left (Entails.of_eq ?_)) h
        unfold FoldView GoMemAt
        exact sepConj_assoc _ _ _)
  have R2 := @eventually_keeps _ (X.narrow Q) (Loose.sameKeys_closed _ d.dmem) _ _ (fun _ => Iff.rfl) R1
  refine eventually_trans _ _ _ _ (eventually_widen X Q (@eventually_sameOut (X.narrow Q) _ _ R2)) ?_
  rintro st ⟨⟨h1, h2⟩, h3⟩
  exact after_fold X Inv A hwt hrR hwS hfl hrS hFr hstart hup (fun v' _ => run _ v' rfl) h1 h2 h3

end Rounds

end ConLecheX86.F2.Again

import DoppioParAsm.Release.LowTurn
import DoppioParAsm.EntrySecond

/-!
# The later tries of a worker, one after another

The release's `after_fold` and `fold_twice` (`ConLecheX86/F2/Again/Twice.lean`) for a worker's memories (`LowSt`), with the
worker's ends (`Ended`). What one fold does is a hypothesis here (`Leg`); `Release/LowLeg.lean` proves it.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.F2.Entries
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.Exit (Saved ExitCells rejectCode declineCode)
open ConLecheX86.Isa
open ConLecheX86.Isa.OutKeep
open ConLecheX86.Check.V2.DomKeep (SameKeys)
open ConLecheX86.F2.Again

namespace Doppio.Par.Second

open Doppio.Par.EntryR (Ended back_returned exit_returned)

/-- **One later fold**, from its call at either place (`AtCall`) over a worker's start: the return with 0 and the claim, or a give-up. -/
def Leg [XHost] (x : CallArgs) (h l : BitVec 64) (w : Saved) (ra : BitVec 64) (Claim : Prop) : Prop :=
  ∀ (b : Bool) (G F : SepProp), (G ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ F)) → ∀ st : MachineState, AtCall b st → StartRegs x st.data → LowMem x h l G st.data.dmem →
    Runs st.pc st.data fun st' => (OutRegs w ra st'.pc st'.data ∧ Claim ∧ st'.data.dmem ⊨ (w.ersp ↦₆₄ ra) ∗ (anyHeap ∗ F)) ∨
      GoUp x (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) G st'.pc st'.data

section

variable (X : XHost) {code ro : Program} {k0 k1 : Nat} {x : CallArgs} {w : Saved} {ra : Int64} {R : SepProp} {hE hR0 : Heap} {ws : List (BitVec 64)} {Q : Nat → Prop} {St : BitVec 64 → DataMem → Prop}
  {l top B : BitVec 64} {Claim : Prop} {t : MachineData}

set_option maxHeartbeats 1000000 in
/-- **From `cl_again` behind a give-up**: a return with 3, or the next fold's call with a smaller flag. `ih`: what holds from there. -/
theorem low_again (A : @Around X) (hturn : ∀ v m, LowSt St (Wof x) (ws.getD 150 0#64) l v m → LowTurn X code ro k0 k1 x w ra.toBitVec R hE hR0 ws Q St l v m) (hw : (EntryR.BlockWords x w top B).holds hE)
    (hwt : w.Of t) (hwS : @WrOK (X.narrow Q) (Wof x) 4096) (hfl : @RdOK X (Wof x + 57741312#64) 8) {v : BitVec 64} (hv : v ≠ 0#64)
    (ih : ∀ v', left v' < left v → ∀ b st, LowSt St (Wof x) (ws.getD 150 0#64) l v' st.data.dmem → StartRegs x st.data → @AtCall X b st → @Runs X st.pc st.data (@Ended X Claim R ra t))
    {mg : DataMem}
    (hup : ∃ (h : HeadArgs) (F : SepProp), h.w = w ∧ h.S = Wof x ∧ h.v = v ∧ h.B = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ h.top = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧
        (∀ s : MachineData, s.regs.r14.toBitVec = Wof x → s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x → s.df = false → @HeadArgs.OK X h s) ∧
        (F ⊢ anyHeap ∗ R) ∧ mg ⊨ h.mem ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ F) ∧
        ∀ (v' : BitVec 64) (m1 : DataMem) (s : MachineData), SameKeys mg m1 →
          m1 ⊨ (@capRestartC X).post h.toRsArgs s s ∗ (Flag h.S v' ∗ (memRegion (h.top - 40#64) 40 ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ F))) → LowSt St (Wof x) (ws.getD 150 0#64) l v' m1)
    {s : MachineData} (h14 : s.regs.r14.toBitVec = Wof x) (h15 : s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x) (hdf : s.df = false) (hms : s.dmem = mg) :
    @Runs X (Kraken.Labels.label! "cl_again") s (@Ended X Claim R ra t) := by
  obtain ⟨ka, hka⟩ := A.again
  obtain ⟨kn, hkn⟩ := A.more
  obtain ⟨k1, hk1⟩ := A.first
  obtain ⟨kl, hkl⟩ := A.leave
  subst hms
  obtain ⟨h, F, hhw, hhS, hhv, hhB, hht, hOK, hhF, hmg, hnext⟩ := hup
  have G1 := again_runs hka hk1 hkl A.restart (x := h) (F := F) (ra := ra.toBitVec) (s := s) (hOK s h14 h15 hdf) (by rw [hhv]; exact hv) (by rw [hhw]; exact hmg)
  refine eventually_trans _ _ _ _ (eventually_keeps (Loose.sameKeys_closed _ s.dmem) (fun _ => Iff.rfl) G1) ?_
  rintro ⟨st3, pc3⟩ ⟨⟨s0, hp, hd0⟩ | ⟨v', k3, hnx, hkr, hpc3, g14, g15, gsp, gdf, gm⟩, hk3⟩
  · rw [hhw] at hp
    refine Eventually.done _ (Or.inl (exit_returned hwt (F := anyHeap ∗ F) ?_ hd0 ⟨3#64, Or.inr (Or.inr rfl), hp⟩))
    refine entails_trans (sepConj_mono_right hhF) ?_
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  dsimp only at hpc3 g14 g15 gsp gdf gm hk3
  subst hpc3
  rw [hhw] at gm
  obtain ⟨f, hfr, hm3, hcl, -⟩ := hturn v' _ (hnext v' st3.dmem st3 hk3 gm)
  have hkw : XInfixAt moreWide (kn + moreCall.length) := by
    have h := hkn; unfold codeMore at h; exact h.append_right
  have S1 := @low_step (X.narrow Q) _ _ hkr hkw x hwS hfl v' _ _ _ (entails_trans hfr (entails_trans (EntryR.frame_exits hw) (entails_trans (Entails.of_eq (by ac_rfl :
    _ = Flag (Wof x) v' ∗ (ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ exactly hR0))))) (sepConj_mono_right (entails_anyHeap _))))) st3 ⟨g14.trans hhS, g15.trans hhB, gsp.trans hht, gdf⟩ hm3
  have S2 := @eventually_keeps _ (X.narrow Q) (Loose.sameKeys_closed _ st3.dmem) _ _ (fun _ => Iff.rfl) S1
  have S3 := @eventually_sameOut (X.narrow Q) _ _ S2
  refine eventually_trans _ _ _ _ (eventually_widen X Q S3) ?_
  rintro st4 ⟨⟨⟨⟨b, hb⟩, hr4, hm4⟩, hk4⟩, ho4⟩
  exact ih v' (by rw [← hhv]; exact hnx) b st4 (hcl _ hk4 ho4 hm4) hr4 hb

set_option maxHeartbeats 1000000 in
/-- **All later folds**, from the call of one of them. The flag's `left` falls with each restart. -/
theorem low_rounds (A : @Around X) (hturn : ∀ v m, LowSt St (Wof x) (ws.getD 150 0#64) l v m → LowTurn X code ro k0 k1 x w ra.toBitVec R hE hR0 ws Q St l v m) (hw : (EntryR.BlockWords x w top B).holds hE)
    (hR : exactly hR0 ⊢ R) (hwt : w.Of t) (hrR : @RdOK X w.ersp 8) (hrS : @RdOK X (Wof x) 56) (hwS : @WrOK (X.narrow Q) (Wof x) 4096) (hfl : @RdOK X (Wof x + 57741312#64) 8)
    (hleg : @Leg (X.narrow Q) x (ws.getD 150 0#64) l w ra.toBitVec Claim) :
    ∀ v b st, LowSt St (Wof x) (ws.getD 150 0#64) l v st.data.dmem → StartRegs x st.data → @AtCall X b st → @Runs X st.pc st.data (@Ended X Claim R ra t) := by
  obtain ⟨kr, hkr⟩ := A.reject
  obtain ⟨kd, hkd⟩ := A.decline
  obtain ⟨ke, hke⟩ := A.exhausted
  obtain ⟨kl, hkl⟩ := A.leave
  suffices h : ∀ n v, left v = n → ∀ b st, LowSt St (Wof x) (ws.getD 150 0#64) l v st.data.dmem → StartRegs x st.data → @AtCall X b st → @Runs X st.pc st.data (@Ended X Claim R ra t) from
    fun v => h _ v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    intro v hn b s hs hrg hat
    obtain ⟨f, hfr, hms, -, hup⟩ := hturn v _ hs
    have hFr := entails_trans hfr (EntryR.frame_exits hw)
    have R1 := hleg b _ _ hFr s hat hrg hms
    have R2 := @eventually_keeps _ (X.narrow Q) (Loose.sameKeys_closed _ s.data.dmem) _ _ (fun _ => Iff.rfl) R1
    refine eventually_trans _ _ _ _ (eventually_widen X Q (@eventually_sameOut (X.narrow Q) _ _ R2)) ?_
    rintro ⟨st, pc⟩ ⟨⟨hend, hkg⟩, hog⟩
    dsimp only at hkg hog
    have hFR : ∀ v : BitVec 64, Flag (Wof x) v ∗ (anyHeap ∗ exactly hR0) ⊢ anyHeap ∗ R := fun v => by
      rw [← sepConj_assoc]; exact sepConj_mono (entails_anyHeap _) hR
    rcases hend with ⟨h1, h2, h3⟩ | ⟨hg, u14, u15, udf, um⟩
    · exact Eventually.done _ (Or.inr ⟨back_returned hwt (hFR _) h1 h3, h2⟩)
    dsimp only at hg u14 u15 udf um
    have um' : st.dmem ⊨ ExitCells (Wof x) w ∗ (w.ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) v ∗ (anyHeap ∗ exactly hR0)) := by
      refine Satisfies.mono ?_ um
      refine entails_trans (sepConj_mono_right hFr) ?_
      refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) w ∗ (w.ersp ↦₆₄ ra.toBitVec) ∗ (Flag (Wof x) v ∗ ((anyHeap ∗ anyHeap) ∗ exactly hR0)))) ?_
      exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))
    rcases hg with rfl | rfl | rfl
    · exact (EntryR.leave_other hkr hkd (Or.inl rfl) u14 hrS hrR um').mono fun st' h => Or.inl (exit_returned hwt (hFR _) udf h)
    · exact (EntryR.leave_other hkr hkd (Or.inr rfl) u14 hrS hrR um').mono fun st' h => Or.inl (exit_returned hwt (hFR _) udf h)
    by_cases hv : v = 0#64
    · rw [hv] at um'
      exact (exhausted_off hke hkl u14 hrS hfl hrR um').mono fun st' h => Or.inl (exit_returned hwt (hFR _) udf ⟨3#64, Or.inr (Or.inr rfl), h⟩)
    refine eventually_trans _ _ _ _ (exhausted_on X hke u14 hfl hv (Satisfies.mono ?_ um')) ?_
    · refine entails_trans (Entails.of_eq (by ac_rfl : _ = Flag (Wof x) v ∗ (ExitCells (Wof x) w ∗ (w.ersp ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ exactly hR0)))) ?_
      exact sepConj_mono_right (entails_anyHeap _)
    rintro ⟨st2, pc2⟩ ⟨hpc2, hr2, hd2, hm2⟩
    dsimp only at hpc2 hr2 hd2 hm2
    subst hpc2
    exact low_again X A hturn hw hwt hwS hfl hv (fun v' hlt => ihn (left v') (hn ▸ hlt) v' rfl) (hup hv st.dmem hkg hog um)
      (by rw [hr2]; exact u14) (by rw [hr2]; exact u15) (by rw [hd2]; exact udf) hm2

end

end Doppio.Par.Second

#print axioms Doppio.Par.Second.low_rounds

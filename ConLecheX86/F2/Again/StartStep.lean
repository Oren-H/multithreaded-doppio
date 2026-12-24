import ConLecheX86.F2.Again.WasStart
import ConLecheX86.F2.Again.Head

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)

namespace ConLecheX86.F2.Again

/-- The registers at a fold's start. -/
def StartRegs (x : CallArgs) (s : MachineData) : Prop :=
  s.regs.r14.toBitVec = Wof x ∧ s.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B x ∧ s.regs.rsp.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x ∧ s.df = false

noncomputable def StartMem [XHost] (x : CallArgs) : SepProp :=
  StartAt x ∗ memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap

def AtCall [XHost] (b : Bool) (st : MachineState) : Prop :=
  match b with
  | true => st.pc = Kraken.Labels.label! "cl_again__go"
  | false => ∃ k, XInfixAt wasCall k ∧ st.pc = Host.addrOf k

theorem word_exact {a v : BitVec 64} {h : Heap} (hp : (a ↦₆₄ v).holds h) : (a ↦₆₄ v) = exactly h := by
  rw [pointsTo64_eq] at hp ⊢
  obtain ⟨hs, rfl⟩ := pointsToBytes_holds.mp hp
  ext g
  constructor
  · intro hg; exact (pointsToBytes_holds.mp hg).2
  · intro hg; rw [show g = _ from hg]; exact hp

theorem frame_word {Fr Z : SepProp} {a v : BitVec 64} (h : Fr ⊢ (a ↦₆₄ v) ∗ Z) {m : DataMem} {A : SepProp} (hm : m ⊨ A ∗ Fr) :
    ∃ h2 : Heap, m ⊨ A ∗ ((a ↦₆₄ v) ∗ exactly h2) ∧ (a ↦₆₄ v) ∗ exactly h2 ⊢ Fr := by
  obtain ⟨hF, hf, hm1⟩ := exact_right hm
  obtain ⟨h1, h2, hd, rfl, g1, -⟩ := h hF hf
  have e : (a ↦₆₄ v) ∗ exactly h2 = exactly (h1.union h2) := by rw [word_exact g1, exactly_union hd]
  exact ⟨h2, by rw [e]; exact hm1, by rw [e]; exact exactly_of hf⟩

theorem ac_look (A c B C D E : SepProp) : (A ∗ (c ∗ B)) ∗ (C ∗ (D ∗ E)) = A ∗ (D ∗ (c ∗ (B ∗ (C ∗ E)))) := by ac_rfl

theorem ac_spent (a b c z : SepProp) : a ∗ (b ∗ (c ∗ z)) = c ∗ (a ∗ (b ∗ z)) := by ac_rfl

section Step

variable [XHost]

theorem wpS_spent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {S : BitVec 64} {F : SepProp}
    (h : ∀ w : BitVec 64, wpS p Q E s (Satisfies (((S + 3976#64) ↦₆₄ w) ∗ F))) : wpS p Q E s (Satisfies (ConLecheX86.F2.Prove.Ctx.placeSpent S ∗ F)) := fun m hm k hk => by
  have h5 := Satisfies.mono (sepConj_mono_left (ConLecheX86.F2.Prove.Ctx.placeSpent_out S)) hm
  rw [sepExists_sepConj] at h5
  obtain ⟨hh, ⟨w, hw⟩, h2⟩ := h5
  exact h w m ⟨hh, hw, h2⟩ k hk

theorem at_label {l : String} {p : Program} {Q : MachineData → Prop} {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop} (h : ∀ m, M m → Runs (Kraken.Labels.label! l) { s with dmem := m } T) :
    wpS (.label l :: p) Q (fun a s' => Runs a s' T) s M := by
  refine wpS_stop fun k hk m hm => ?_
  have e := label_addr hk (j := 0) (l := l) rfl
  rw [Nat.add_zero] at e
  rw [← e]; exact h m hm

def SameStart (t s : MachineData) : Prop := s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rsp = t.regs.rsp ∧ s.df = t.df

set_option maxHeartbeats 1000000 in
theorem look_words {k : Nat} (hk : XInfixAt firstRest k) {S v mk : BitVec 64} {Z : SepProp} {t : MachineData} (h14 : t.regs.r14.toBitVec = S) (hw : WrOK (S + 96#64) 8) (hs : WrOK (S + 3976#64) 8) (hf : RdOK (S + 57741312#64) 8)
    (hm : t.dmem ⊨ ((S + 96#64) ↦₆₄ mk) ∗ (Flag S v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent S ∗ Z))) {T : MachineState → Prop}
    (hwide : ∀ (mk : BitVec 64) (s : MachineData), SameStart t s → s.dmem ⊨ ((S + 96#64) ↦₆₄ mk) ∗ (Flag S v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent S ∗ Z)) → Runs (Kraken.Labels.label! "cl_again_more__wide") s T)
    (hcall : ∀ (mk : BitVec 64) (s : MachineData) (k' : Nat), XInfixAt wasCall k' → SameStart t s → s.dmem ⊨ ((S + 96#64) ↦₆₄ mk) ∗ (Flag S v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent S ∗ Z)) → T ⟨s, Host.addrOf k'⟩) :
    Runs (Host.addrOf k) t T := by
  subst h14
  have hrd : RdOK (t.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr hw
  have k1 : XInfixAt restWas (k + 5) := XInfixAt.append_right hk
  have k2 : XInfixAt restWide (k + 5 + 5) := XInfixAt.append_right k1
  have l1 : Kraken.Labels.label! "cl_first__no8" = Host.addrOf (k + 4) := label_addr hk (j := 4) rfl
  have l2 : Kraken.Labels.label! "cl_first__no2" = Host.addrOf (k + 5 + 4) := label_addr k1 (j := 4) rfl
  have W2 : ∀ (mk : BitVec 64) (s : MachineData), SameStart t s → s.dmem ⊨ ((t.regs.r14.toBitVec + 96#64) ↦₆₄ mk) ∗ (Flag t.regs.r14.toBitVec v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent t.regs.r14.toBitVec ∗ Z)) → Runs (Kraken.Labels.label! "cl_first__no2") s T := by
    intro mk s hs hm
    rw [l2]
    have k3 : XInfixAt (⸨prog|
cl_first__no2:⸩ ++ restWide) (k + 5 + 4) := XInfixAt.append_right (a := restWas.take 4) k1
    refine runs_of_wpS_cont k3 (s := s) (M := Satisfies (((t.regs.r14.toBitVec + 96#64) ↦₆₄ mk) ∗ (Flag t.regs.r14.toBitVec v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent t.regs.r14.toBitVec ∗ Z)))) hm ?_
    unfold restWide
    simp only [List.cons_append, List.nil_append]
    xstep 3
    · exact fun m' hm => hwide mk _ ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩ hm
    · exact wpS_stop (p := wasCall) fun k' hk' m hm => Runs.done (hcall mk _ k' hk' ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩ hm)
  have hs' := hs
  have W1 : ∀ (mk : BitVec 64) (s : MachineData), SameStart t s → s.dmem ⊨ ((t.regs.r14.toBitVec + 96#64) ↦₆₄ mk) ∗ (Flag t.regs.r14.toBitVec v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent t.regs.r14.toBitVec ∗ Z)) → Runs (Kraken.Labels.label! "cl_first__no8") s T := by
    intro mk s hs hm
    rw [l1]
    have k3 : XInfixAt (⸨prog|
cl_first__no8:⸩ ++ restWas) (k + 4) := XInfixAt.append_right (a := firstRest.take 4) hk
    refine runs_of_wpS_cont k3 (s := s) (M := Satisfies (((t.regs.r14.toBitVec + 96#64) ↦₆₄ mk) ∗ (Flag t.regs.r14.toBitVec v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent t.regs.r14.toBitVec ∗ Z)))) hm ?_
    have h14 : s.regs.r14 = t.regs.r14 := hs.1
    unfold restWas
    simp only [List.cons_append, List.nil_append]
    rw [← h14] at hw hrd hs' ⊢
    xstep 3
    · exact fun m' hm => W2 mk _ ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩ (h14 ▸ hm)
    · xstep 1
      rw [ac_spent]
      refine wpS_spent fun w => ?_
      xstep 1
      refine at_label (p := restWide) fun m hm => W2 1#64 _ ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩ ?_
      rw [← h14, ac_spent]
      exact Satisfies.mono (sepConj_mono_left (ConLecheX86.F2.Prove.Ctx.placeSpent_in _ _)) hm
  refine runs_of_wpS_cont hk (s := t) (M := Satisfies (((t.regs.r14.toBitVec + 96#64) ↦₆₄ mk) ∗ (Flag t.regs.r14.toBitVec v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent t.regs.r14.toBitVec ∗ Z)))) hm ?_
  unfold firstRest Flag
  simp only [List.cons_append, List.nil_append]
  xstep 3
  · exact fun m' hm => W1 mk _ ⟨rfl, rfl, rfl, rfl⟩ hm
  · xstep 1
    exact at_label (p := restWas) fun m hm => W1 _ _ ⟨rfl, rfl, rfl, rfl⟩ hm

theorem start_step {k kw : Nat} (hk : XInfixAt firstRest k) (hkw : XInfixAt moreWide kw) {x : CallArgs} (hw : WrOK (Wof x) 4096) (hf : RdOK (Wof x + 57741312#64) 8) {v : BitVec 64} {Fr : SepProp}
    (hFr : Fr ⊢ Flag (Wof x) v ∗ anyHeap) {t : MachineData} (hs : StartRegs x t) (hm : t.dmem ⊨ StartMem x ∗ Fr) :
    Runs (Host.addrOf k) t (fun st => (∃ b, AtCall b st) ∧ StartRegs x st.data ∧ st.data.dmem ⊨ StartMem x ∗ Fr) := by
  obtain ⟨h14, h15, hsp, hdf⟩ := hs
  obtain ⟨h2, hm1, hback⟩ := frame_word hFr hm
  let Y : SepProp := memRegion (ConLecheX86.F2.Prove.F9.ClCheck.ELM.top x - 8#64) 8 ∗ ConLecheX86.Prove.F9.PinsC.NatOpTblCells ∗ anyHeap
  have e : ∀ A : SepProp, StartMem x ∗ A = StartAt x ∗ (Y ∗ A) := fun A => sepConj_assoc _ _ _
  rw [e] at hm1
  have wide : ∀ s : MachineData, s.regs.r14 = t.regs.r14 → s.regs.r15 = t.regs.r15 → s.regs.rsp = t.regs.rsp → s.df = t.df → s.dmem ⊨ StartAt x ∗ (Y ∗ (Flag (Wof x) v ∗ exactly h2)) →
      Runs (Kraken.Labels.label! "cl_again_more__wide") s (fun st => (∃ b, AtCall b st) ∧ StartRegs x st.data ∧ st.data.dmem ⊨ StartMem x ∗ Fr) := by
    intro s g14 g15 gsp gdf hms
    refine wide_runs hkw (by rw [g14]; exact h14) hw hms fun s' hr hd h => Runs.done ⟨⟨true, rfl⟩, ⟨by rw [hr, g14]; exact h14, by rw [hr, g15]; exact h15, by rw [hr, gsp]; exact hsp, by rw [hd, gdf]; exact hdf⟩, ?_⟩
    rw [e]
    exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right hback)) h
  obtain ⟨q, ⟨hq, hE⟩, hm2⟩ := start_open hm1
  obtain ⟨mk, Z, hz1, hz2⟩ := start_was hq hE
  have hm3 : t.dmem ⊨ ((Wof x + 96#64) ↦₆₄ mk) ∗ (Flag (Wof x) v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ (Z ∗ (Y ∗ exactly h2)))) := by
    rw [hz1] at hm2
    exact Satisfies.mono (Entails.of_eq (ac_look _ _ Z Y _ _)) hm2
  have back : ∀ (mk' : BitVec 64) (m : DataMem), m ⊨ ((Wof x + 96#64) ↦₆₄ mk') ∗ (Flag (Wof x) v ∗ (ConLecheX86.F2.Prove.Ctx.placeSpent (Wof x) ∗ (Z ∗ (Y ∗ exactly h2)))) → m ⊨ StartAt x ∗ (Y ∗ (Flag (Wof x) v ∗ exactly h2)) := fun mk' m h => by
    exact Satisfies.mono (entails_trans (Entails.of_eq (ac_look _ _ Z Y _ _).symm) (sepConj_mono_left (hz2 mk'))) h
  refine look_words hk h14 (hw.sub 96 8 (by decide)) (hw.sub 3976 8 (by decide)) hf hm3 (fun mk' s hs h => wide s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (back mk' _ h)) (fun mk' s k' hk' hs h => ?_)
  refine ⟨⟨false, k', hk', rfl⟩, ⟨by rw [hs.1]; exact h14, by rw [hs.2.1]; exact h15, by rw [hs.2.2.1]; exact hsp, by rw [hs.2.2.2]; exact hdf⟩, ?_⟩
  rw [e]
  exact Satisfies.mono (sepConj_mono_right (sepConj_mono_right hback)) (back mk' _ h)

end Step

end ConLecheX86.F2.Again

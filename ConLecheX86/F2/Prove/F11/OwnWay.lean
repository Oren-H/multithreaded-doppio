import ConLecheX86.F2.Prove.F11.ViewK
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.Prove.F0.GiveUp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW)

namespace ConLecheX86.F2.Prove.F11

def OwnCells (Q : BitVec 64 → BitVec 32 → Prop) (A : SepProp) (x : KWalk) (ra : Int64) (S r : BitVec 64) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ A ∗ (∃∗ c' : NumSt, ⌜KAfter Q x.c c'⌝ ∗ KWalkCells S x.lim c') ∗ memRegion x.lo (r.toNat - x.lo.toNat)

variable [XHost] {l : Int64} {Q : BitVec 64 → BitVec 32 → Prop} {A : SepProp}

def Own (l : Int64) (Q : BitVec 64 → BitVec 32 → Prop) (A : SepProp) (x : KWalk) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = l ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧ Kept t st.data ∧
    (st.data.dmem ⊨ OwnCells Q A x ra t.regs.r14.toBitVec t.regs.rsp.toBitVec ∗ R)

omit [XHost] in
theorem ownCells_of {x : KWalk} {S r : BitVec 64} {ra : Int64} {R : SepProp} {c : NumSt} (hc : KAfter Q x.c c) :
    (r ↦₆₄ ra.toBitVec) ∗ ((A ∗ KWalkCells S x.lim c ∗ memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R) ⊢ OwnCells Q A x ra S r ∗ R := by
  have h1 : KWalkCells S x.lim c ⊢ (∃∗ c' : NumSt, ⌜KAfter Q x.c c'⌝ ∗ KWalkCells S x.lim c') := fun h hp => ⟨c, (pure_intro hc) h hp⟩
  unfold OwnCells
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left h1)))) ?_
  generalize (∃∗ c' : NumSt, ⌜KAfter Q x.c c'⌝ ∗ KWalkCells S x.lim c') = N
  exact Entails.of_eq (by ac_rfl)

theorem own_exit {x : KWalk} {R P : SepProp} {ra : Int64} {t s : MachineData} {T : MachineState → Prop} {c : NumSt} (hT : ∀ st, Own l Q A x R ra t st → T st)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s) (hc : KAfter Q x.c c)
    (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((A ∗ KWalkCells t.regs.r14.toBitVec x.lim c ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    ExitS (fun a s' => Runs a s' T) l s (Satisfies P) :=
  exit_runs fun m hm => Runs.done (hT _ ⟨rfl, h14, h15, hdf, hk, Satisfies.mono (entails_trans hP (ownCells_of hc)) hm⟩)

theorem Own.up0 {x y : KWalk} {Q' : BitVec 64 → BitVec 32 → Prop} {A' R F : SepProp} {t s : MachineData} {m : DataMem} {ra ra' : Int64} {st : MachineState}
    (h : Own l Q' A' y F ra' (callEntry { s with dmem := m } ra') st)
    (hQ : Q' = Q) (hA : A' = A) (hlim : y.lim = x.lim) (hc : KAfter Q x.c y.c) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hk : Kept t s) (h8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hup : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) :
    Own l Q A x R ra t st := by
  subst hQ hA
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2.trans h14, h3.trans h15, h4, ⟨h5.1.trans hk.1, h5.2.1.trans hk.2.1, h5.2.2.1.trans hk.2.2.1, h5.2.2.2.trans hk.2.2.2⟩, ?_⟩
  have e14 : (callEntry { s with dmem := m } ra').regs.r14.toBitVec = t.regs.r14.toBitVec := by rw [← h14]; rfl
  have ersp : (callEntry { s with dmem := m } ra').regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by rw [callEntry_rsp]; rfl
  have es : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) = memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia)]
    congr 2
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  unfold OwnCells at h6 ⊢
  rw [e14, ersp, hlim] at h6
  rw [es] at hup
  refine Satisfies.mono ?_ h6
  have hN : (∃∗ c' : NumSt, ⌜KAfter Q' y.c c'⌝ ∗ KWalkCells t.regs.r14.toBitVec x.lim c') ⊢ (∃∗ c' : NumSt, ⌜KAfter Q' x.c c'⌝ ∗ KWalkCells t.regs.r14.toBitVec x.lim c') :=
    sepExists_elim fun c' => pure_elim fun hc' h hp => ⟨c', (pure_intro (hc.trans hc')) h hp⟩
  refine entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left hN)))) ?_
  generalize (∃∗ c' : NumSt, ⌜KAfter Q' x.c c'⌝ ∗ KWalkCells t.regs.r14.toBitVec x.lim c') = N
  refine entails_trans (Q := (A' ∗ N) ∗ ((memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)) (Entails.of_eq (by ac_rfl)) ?_
  refine entails_trans (sepConj_mono_right hup) ?_
  exact Entails.of_eq (by ac_rfl)

theorem Own.up {x y : KWalk} {Q' : BitVec 64 → BitVec 32 → Prop} {A' R F : SepProp} {t s : MachineData} {m : DataMem} {ra ra' : Int64} {st : MachineState}
    (h : Own l Q' A' y (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 8) (8 - 8 - 0) ∗ F) ra' (callEntry { s with dmem := m } ra') st)
    (hQ : Q' = Q) (hA : A' = A) (hlim : y.lim = x.lim) (hc : KAfter Q x.c y.c) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hk : Kept t s)
    (h8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hup : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) :
    Own l Q A x R ra t st := by
  rw [show memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 8) (8 - 8 - 0) ∗ F = F by rw [show (8 - 8 - 0 : Nat) = 0 from rfl, memRegion_zero, emp_sepConj]] at h
  exact h.up0 hQ hA hlim hc h14 h15 hk h8 hup

theorem wpS_callO {α : Type} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} (hc : MeetsW c X 0 e) {x : α} {F : SepProp}
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 0) 0 ∗ (c.pre x (callEntry s 0).noMem ∗ F)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 0) 0 ∗ (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hway : ∀ (m : Mem 64) (ra : Int64) (st : MachineState), X x F ra (callEntry { s with dmem := m } ra) st → E st.pc st.data)
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt 0 (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have e0 : ∀ G : SepProp, memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 0) 0 ∗ G = G := fun G => by rw [memRegion_zero, emp_sepConj]
  have e1 : memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 8) (8 - 8 - 0) ∗ F = F := by rw [show (8 - 8 - 0 : Nat) = 0 from rfl, memRegion_zero, emp_sepConj]
  simp only [e0] at hmem hret
  refine ConLecheX86.F2.Prove.Walk.Whole.wpS_callW htgt hc (D := 8) (by decide) (by decide) hmem hal hdf hargs hret hend (fun m ra st h => ?_) hacc hstk
  rw [e1] at h
  exact hway m ra st h

omit [XHost] in
theorem up3r {lo r d : BitVec 64} {R : SepProp} (hlo : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo ((r - 24#64).toNat - lo.toNat) ∗ (memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ∗ (r ↦₆₄ d) ∗ R) ⊢
      (r ↦₆₄ d) ∗ memRegion lo (r.toNat - lo.toNat) ∗ R := by
  have hr := r.isLt
  have e : ∀ k : Nat, k ≤ 32 → (r - BitVec.ofNat 64 k).toNat = r.toNat - k := fun k hk => by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h1 : memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion lo ((r - 24#64).toNat - lo.toNat) := by
    have e8 := e 8 (by decide)
    have e16 := e 16 (by decide)
    have e24 := e 24 (by decide)
    have t1 : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have t2 : r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 := by apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have s1 := memRegion_split_below (lo := lo) (r := r) (n := 8) (by lia)
    have s2 := memRegion_split_below (lo := lo) (r := r - 8#64) (n := 8) (by lia)
    have s3 := memRegion_split_below (lo := lo) (r := r - 16#64) (n := 8) (by lia)
    rw [t1] at s2
    rw [t2] at s3
    rw [s1, ← e8, s2, show (r - 8#64).toNat - 8 = (r - 16#64).toNat by lia, s3, show (r - 16#64).toNat - 8 = (r - 24#64).toNat by lia]
  rw [h1]
  exact Entails.of_eq (by ac_rfl)

omit [XHost] in
theorem up3 {lo r a b c d : BitVec 64} {R : SepProp} (hlo : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo ((r - 24#64).toNat - lo.toNat) ∗ (((r - 24#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 8#64) ↦₆₄ c) ∗ (r ↦₆₄ d) ∗ R) ⊢
      (r ↦₆₄ d) ∗ memRegion lo (r.toNat - lo.toNat) ∗ R :=
  entails_trans (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) (up3r hlo)

omit [XHost] in
theorem open0 {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : DataMem} (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_open0 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ (C a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := open0 hm; h a hφ m hm'

theorem wpS_prop {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop} (h : φ → wpS p Q E s M) : wpS p Q E s (fun m => φ ∧ M m) :=
  fun m hm => h hm.1 m hm.2

def OwnLeft (Q : BitVec 64 → BitVec 32 → Prop) (A : SepProp) (x : KWalk) (S r : BitVec 64) : SepProp :=
  A ∗ (∃∗ c' : NumSt, ⌜KAfter Q x.c c'⌝ ∗ KWalkCells S x.lim c') ∗ memRegion x.lo (r.toNat - x.lo.toNat)

theorem own_door {x : KWalk} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} (h : Own l Q A x R ra t st) :
    st.pc = l ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧
      (st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (OwnLeft Q A x t.regs.r14.toBitVec t.regs.rsp.toBitVec ∗ R))) := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [memRegion_zero, emp_sepConj]
  unfold OwnCells at h6
  unfold OwnLeft
  rw [sepConj_assoc] at h6
  exact h6

theorem wpS_fullWay {T : MachineState → Prop} {rest : Program} {Q : MachineData → Prop} {s : MachineData} {P F : SepProp} {S : BitVec 64} {c : NumSt} (h14 : s.regs.r14.toBitVec = S)
    (hS : WrOK S 4096) (hP : P ⊢ NumCells S c ∗ F) (hfull : ∀ f, ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! "wk_own_full") { s with status := f } (Satisfies P))
    (h : ∀ f, wpS rest Q (fun a s' => Runs a s' T) { s with status := f } (Satisfies P)) :
    wpS (⸨prog|
      cmpl $-1, 3908(%r14)
      jae wk_own_full⸩ ++ rest) Q (fun a s' => Runs a s' T) s (Satisfies P) := by
  subst h14
  have hrd := ConLecheX86.F2.Prove.Walk.Wn.ents_rd hP
  have hok : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr (hS.sub 3908 4 (by decide))
  simp only [List.cons_append, List.nil_append]
  xstep 2
  · exact hfull _
  · exact h _

end ConLecheX86.F2.Prove.F11

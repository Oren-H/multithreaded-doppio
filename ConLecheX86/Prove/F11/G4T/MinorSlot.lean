import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Prove.F11.G4T.MinorSlotSpec
import ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F11.G4T.MinorSlot

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.G4T.Code.IbClassMinorSlot (code code_eq_text)
open SepProp

/-! ## The model's steps -/

theorem hitsTo_zero (rd : ClassRead) (c : Nat) (C : Handle) : hitsTo rd c C 0 = [] := rfl

theorem hitsTo_succ (rd : ClassRead) (c : Nat) (C : Handle) (n : Nat) :
    hitsTo rd c C (n + 1) = hitsTo rd c C n ++ (hitF rd c C n).toList := by
  simp only [hitsTo, List.range_succ, List.filterMap_append]
  congr 1

theorem hitsTo_length_le (rd : ClassRead) (c : Nat) (C : Handle) (n : Nat) : (hitsTo rd c C n).length ≤ n := by
  unfold hitsTo
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- The model returns its hit when there is exactly one. -/
theorem classMinorSlot_of_hits {σ : Type} [IndCtx σ] {rd : ClassRead} {c : Nat} {C : Handle}
    {h : Nat × List (Nat × Nat)} (hh : hitsTo rd c C rd.slots.length = [h]) (st : σ) :
    classMinorSlot (σ := σ) rd c C st = .ok (h, st) := by
  unfold classMinorSlot
  generalize hg : List.filterMap _ (List.range rd.slots.length) = L
  have e : L = [h] := by rw [← hg]; exact hh
  subst e
  rfl

/-- A hit names its slot, a minor premise of class `c` and constructor `C`. -/
theorem hitF_spec {rd : ClassRead} {c : Nat} {C : Handle} {s : Nat} {p : Nat × List (Nat × Nat)}
    (h : hitF rd c C s = some p) : p.1 = s ∧ rd.slots[s]? = some (.minor c C p.2) := by
  unfold hitF at h
  split at h
  · rename_i c' C' ihs hs
    by_cases hc : c' = c ∧ C' = C
    · obtain ⟨rfl, rfl⟩ := hc
      simp at h
      subst h
      exact ⟨rfl, hs⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [hc] at h
  · exact absurd h (by simp)

theorem mem_hitsTo {rd : ClassRead} {c : Nat} {C : Handle} {n : Nat} {p : Nat × List (Nat × Nat)}
    (h : p ∈ hitsTo rd c C n) : rd.slots[p.1]? = some (.minor c C p.2) := by
  unfold hitsTo at h
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.1 h
  obtain ⟨h1, h2⟩ := hitF_spec hs
  rw [h1]; exact h2

/-- Not a minor slot: no hit. -/
theorem hitF_kind {rd : ClassRead} {c : Nat} {C : Handle} {j : Nat} {sl : ClassSlot}
    (hj : rd.slots[j]? = some sl) (hk : slotKind sl ≠ 1#32) : hitF rd c C j = none := by
  cases sl with
  | motive k => simp [hitF, hj]
  | minor c' C' ihs => exact absurd rfl hk

/-- Another class: no hit. -/
theorem hitF_cls {rd : ClassRead} {c : Nat} {C : Handle} {j : Nat} {sl : ClassSlot}
    (hj : rd.slots[j]? = some sl) (hb : slotB sl ≠ BitVec.ofNat 32 c) : hitF rd c C j = none := by
  cases sl with
  | motive k => simp [hitF, hj]
  | minor c' C' ihs =>
    have hne : c' ≠ c := fun h => hb (by simp [slotB, h])
    simp [hitF, hj, hne]

/-- Another constructor: no hit. -/
theorem hitF_ctor {rd : ClassRead} {c : Nat} {C : Handle} {j : Nat} {sl : ClassSlot}
    (hj : rd.slots[j]? = some sl) (ha : slotA sl ≠ BitVec.ofNat 32 C) : hitF rd c C j = none := by
  cases sl with
  | motive k => simp [hitF, hj]
  | minor c' C' ihs =>
    have hne : C' ≠ C := fun h => ha (by simp [slotA, h])
    simp [hitF, hj, hne]

theorem ofNat32_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : BitVec.ofNat 32 a = BitVec.ofNat 32 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The three fields agree: a hit. -/
theorem hitF_hit {rd : ClassRead} {c : Nat} {C : Handle} {j : Nat} {sl : ClassSlot}
    (hj : rd.slots[j]? = some sl) (hfit : SlotFits sl) (hc : c < 2 ^ 32) (hC : C < 2 ^ 32)
    (hk : slotKind sl = 1#32) (hb : slotB sl = BitVec.ofNat 32 c) (ha : slotA sl = BitVec.ofNat 32 C) :
    ∃ ihs, sl = .minor c C ihs ∧ hitF rd c C j = some (j, ihs) ∧ ihs.length < 2 ^ 32 := by
  cases sl with
  | motive k => simp [slotKind] at hk
  | minor c' C' ihs =>
    obtain ⟨hc', hC', hl, -⟩ := hfit
    have e1 : c' = c := ofNat32_inj hc' hc hb
    have e2 : C' = C := ofNat32_inj hC' hC ha
    subst e1; subst e2
    exact ⟨ihs, rfl, by simp [hitF, hj], hl⟩

/-! ## The SLOT array around slot `j` -/

theorem addr24_succ (A : BitVec 64) (j : Nat) :
    A + 24#64 + BitVec.ofNat 64 (24 * j) = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * j) = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem slotArr_split (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (j : Nat)
    (hj : j < sls.length) (hP : Ps.length = sls.length) :
    slotArrRO A sls Ps =
      slotArrRO A (sls.take j) (Ps.take j) ∗ (slotCellsRO (A + BitVec.ofNat 64 (24 * j)) sls[j] (Ps.getD j 0#64) ∗
        slotArrRO (A + BitVec.ofNat 64 (24 * j) + 24#64) (sls.drop (j + 1)) (Ps.drop (j + 1))) := by
  induction j generalizing A sls Ps with
  | zero =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, _ =>
      simp [slotArrRO]
  | succ j ih =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP hj
      have := ih (A + 24#64) sls Ps (by omega) hP
      simp only [slotArrRO, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        List.getD_cons_succ]
      rw [this, addr24_succ, sepConj_assoc]

/-! ## The cut table -/

inductive Cut | entry | loop

variable [XHost]

/-- What holds at the loop head besides the counters. -/
def LoopRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ Untouched t s ∧
  s.regs.rdx = t.regs.rdx ∧ ArgRegs x t ∧ RdFits x.rd x.Ps ∧
  X86WP.RdOK x.SA (24 * x.rd.slots.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8

/-- The counters at the loop head: `j = n - rcx` slots done. -/
def LoopCnt (x : Args) (s : MachineData) : Prop :=
  s.regs.rcx.toBitVec.toNat ≤ x.rd.slots.length ∧
  s.regs.r8.toBitVec = x.SA + BitVec.ofNat 64 (24 * (x.rd.slots.length - s.regs.rcx.toBitVec.toNat)) ∧
  s.regs.r9.toBitVec.toNat = (hitsTo x.rd x.c x.C (x.rd.slots.length - s.regs.rcx.toBitVec.toNat)).length ∧
  ∀ h rest, hitsTo x.rd x.c x.C (x.rd.slots.length - s.regs.rcx.toBitVec.toNat) = h :: rest →
    s.regs.rax.toBitVec = x.Ps.getD h.1 0#64 ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 h.2.length

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_class_minor_slot" | .loop => "ib_class_minor_slot__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ s.regs.rdx = t.regs.rdx ∧ minorSlotC.args x t ∧ minorSlotC.acc x t ∧
        X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s ∧ LoopCnt x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (minorSlotC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (RdRO x.o x.rd x.ncls x.SA x.RC x.Ps ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => s.regs.rcx.toBitVec.toNat

/-- A return of `ib_class_minor_slot`. -/
theorem ms_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : Answer x st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (RdRO x.o x.rd x.ncls x.SA x.RC x.Ps ∗ R)) :
    minorSlotC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [minorSlotC, BitVec.sub_zero]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

omit [XHost] in
/-- The memory at an end: everything but the caller's frame is any heap. -/
theorem end_mem {A B C R : SepProp} {m : Mem 64} (h : m ⊨ A ∗ B ∗ (C ∗ R)) : m ⊨ anyHeap ∗ R := by
  refine Satisfies.mono ?_ h
  rw [← sepConj_assoc, ← sepConj_assoc]
  exact sepConj_mono (entails_anyHeap _) (entails_refl _)

/-! ## The loop's steps on the counters -/

omit [XHost] in
theorem hitsTo_succ_none {rd : ClassRead} {c : Nat} {C : Handle} {j : Nat} (h : hitF rd c C j = none) :
    hitsTo rd c C (j + 1) = hitsTo rd c C j := by
  rw [hitsTo_succ, h]; simp

omit [XHost] in
theorem hitsTo_succ_some {rd : ClassRead} {c : Nat} {C : Handle} {j : Nat} {p : Nat × List (Nat × Nat)}
    (h : hitF rd c C j = some p) : hitsTo rd c C (j + 1) = hitsTo rd c C j ++ [p] := by
  rw [hitsTo_succ, h]; rfl

omit [XHost] in
theorem addr24_next (A : BitVec 64) (j : Nat) :
    A + BitVec.ofNat 64 (24 * j) + 24#64 = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1

omit [XHost] in
/-- The counters after one slot, from the facts at `j + 1`. -/
theorem cnt_step {x : Args} {s' : MachineData} {j : Nat}
    (hj1 : j + 1 = x.rd.slots.length - s'.regs.rcx.toBitVec.toNat)
    (hle' : s'.regs.rcx.toBitVec.toNat ≤ x.rd.slots.length)
    (h8' : s'.regs.r8.toBitVec = x.SA + BitVec.ofNat 64 (24 * (j + 1)))
    (h9' : s'.regs.r9.toBitVec.toNat = (hitsTo x.rd x.c x.C (j + 1)).length)
    (hf' : ∀ h rest, hitsTo x.rd x.c x.C (j + 1) = h :: rest →
      s'.regs.rax.toBitVec = x.Ps.getD h.1 0#64 ∧ s'.regs.r10.toBitVec = BitVec.ofNat 64 h.2.length) :
    LoopCnt x s' := by
  unfold LoopCnt
  rw [← hj1]
  exact ⟨hle', h8', h9', hf'⟩

omit [XHost] in
theorem setWidth64_ofNat32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (minorSlotC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, hargs, hfits, hrA, hrS⟩, hle, h8, h9, hfirst⟩ := hpre
  obtain ⟨j, hjdef⟩ : ∃ j, j = x.rd.slots.length - s.regs.rcx.toBitVec.toNat := ⟨_, rfl⟩
  rw [← hjdef] at h8 h9 hfirst
  have hsi' : BitVec.setWidth 32 s.regs.rsi.toBitVec = BitVec.ofNat 32 x.c := by
    rw [hun.2.1]; exact hargs.2.1
  have hdx' : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 x.C := by
    rw [hdx]; exact hargs.2.2.2.1
  have hc := hargs.2.2.1
  have hC := hargs.2.2.2.2
  have hn32 := hfits.2.1
  have h9le : (hitsTo x.rd x.c x.C j).length ≤ j := hitsTo_length_le _ _ _ _
  xrun hk
  ·
    rename_i hne
    have hrc0 : s.regs.rcx.toBitVec.toNat ≠ 0 := by
      have h1 := beq_eq_false_iff_ne.1 hne
      exact fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hjl : j < x.rd.slots.length := by omega
    have hr8 : X86WP.RdOK s.regs.r8.toBitVec 24 := by
      rw [h8]; exact hrA.sub _ _ (by omega)
    have hsl : x.rd.slots[j]? = some x.rd.slots[j] := List.getElem?_eq_getElem hjl
    have hfit : SlotFits x.rd.slots[j] := hfits.2.2 _ (List.getElem_mem hjl)
    have hrc1 : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    have hj1 : j + 1 = x.rd.slots.length - (s.regs.rcx.toBitVec - 1#64).toNat := by rw [hrc1]; omega
    have hle' : (s.regs.rcx.toBitVec - 1#64).toNat ≤ x.rd.slots.length := by rw [hrc1]; omega
    have h8' : s.regs.r8.toBitVec + 24#64 = x.SA + BitVec.ofNat 64 (24 * (j + 1)) := by
      rw [h8, addr24_next]
    have hmeas : (s.regs.rcx.toBitVec - 1#64).toNat < s.regs.rcx.toBitVec.toNat := by rw [hrc1]; omega
    simp only [RdRO]
    rw [slotArr_split x.SA x.rd.slots x.Ps j hjl hfits.1, slotCellsRO_eq, ← h8]
    simp only [SlotCellsRO]
    xrun hk
    ·
      rename_i hk1
      have hfn : hitF x.rd x.c x.C j = none := hitF_kind hsl (beq_eq_false_iff_ne.1 hk1)
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, hargs, hfits, hrA, hrS⟩, cnt_step hj1 hle' h8' ?_ ?_⟩
        · rw [hitsTo_succ_none hfn]; exact h9
        · rw [hitsTo_succ_none hfn]; exact hfirst
      · simp only [RdRO]
        rw [slotArr_split x.SA x.rd.slots x.Ps j hjl hfits.1, slotCellsRO_eq, ← h8]
        simp only [SlotCellsRO]
        exact hm
      · exact hmeas
    ·
      rename_i hb1
      have hb : slotB x.rd.slots[j] ≠ BitVec.ofNat 32 x.c := by rw [← hsi']; exact beq_eq_false_iff_ne.1 hb1
      have hfn : hitF x.rd x.c x.C j = none := hitF_cls hsl hb
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, hargs, hfits, hrA, hrS⟩, cnt_step hj1 hle' h8' ?_ ?_⟩
        · rw [hitsTo_succ_none hfn]; exact h9
        · rw [hitsTo_succ_none hfn]; exact hfirst
      · simp only [RdRO]
        rw [slotArr_split x.SA x.rd.slots x.Ps j hjl hfits.1, slotCellsRO_eq, ← h8]
        simp only [SlotCellsRO]
        exact hm
      · exact hmeas
    ·
      rename_i ha1
      have ha : slotA x.rd.slots[j] ≠ BitVec.ofNat 32 x.C := by rw [← hdx']; exact beq_eq_false_iff_ne.1 ha1
      have hfn : hitF x.rd x.c x.C j = none := hitF_ctor hsl ha
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, hargs, hfits, hrA, hrS⟩, cnt_step hj1 hle' h8' ?_ ?_⟩
        · rw [hitsTo_succ_none hfn]; exact h9
        · rw [hitsTo_succ_none hfn]; exact hfirst
      · simp only [RdRO]
        rw [slotArr_split x.SA x.rd.slots x.Ps j hjl hfits.1, slotCellsRO_eq, ← h8]
        simp only [SlotCellsRO]
        exact hm
      · exact hmeas
    ·
      rename_i hkind hb ha _ hr9
      obtain ⟨ihs, hsleq, hfh, hl⟩ := hitF_hit hsl hfit hc hC hkind (hb.trans hsi') (ha.trans hdx')
      have hr9' : s.regs.r9.toBitVec.toNat ≠ 0 := by
        have h1 := beq_eq_false_iff_ne.1 hr9
        exact fun h => h1 (BitVec.eq_of_toNat_eq (by simpa using h))
      have hr9a : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r9.toBitVec.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨h0, rest0, heq0⟩ := List.exists_cons_of_ne_nil
        (fun (hnil : hitsTo x.rd x.c x.C j = []) => hr9' (by rw [h9, hnil]; rfl))
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, hargs, hfits, hrA, hrS⟩, cnt_step hj1 hle' h8' ?_ ?_⟩
        · show (s.regs.r9.toBitVec + 1#64).toNat = _
          rw [hitsTo_succ_some hfh, hr9a, h9, List.length_append]; rfl
        · intro h rest hh
          rw [hitsTo_succ_some hfh, heq0, List.cons_append] at hh
          obtain ⟨rfl, -⟩ := List.cons.inj hh
          exact hfirst h0 rest0 heq0
      · simp only [RdRO]
        rw [slotArr_split x.SA x.rd.slots x.Ps j hjl hfits.1, slotCellsRO_eq, ← h8]
        simp only [SlotCellsRO]
        exact hm
      · exact hmeas
    ·
      rename_i hkind hb ha _ hr9
      obtain ⟨ihs, hsleq, hfh, hl⟩ := hitF_hit hsl hfit hc hC hkind (hb.trans hsi') (ha.trans hdx')
      have hnil : hitsTo x.rd x.c x.C j = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [← h9, hr9]; rfl
      xcut .loop
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, hargs, hfits, hrA, hrS⟩, cnt_step hj1 hle' h8' ?_ ?_⟩
        · show (s.regs.r9.toBitVec + 1#64).toNat = _
          rw [hitsTo_succ_some hfh, hnil, hr9]; rfl
        · intro h rest hh
          rw [hitsTo_succ_some hfh, hnil, List.nil_append] at hh
          obtain ⟨rfl, -⟩ := List.cons.inj hh
          refine ⟨rfl, ?_⟩
          show BitVec.setWidth 64 (slotM x.rd.slots[j]) = _
          rw [hsleq]
          exact setWidth64_ofNat32 hl
      · simp only [RdRO]
        rw [slotArr_split x.SA x.rd.slots x.Ps j hjl hfits.1, slotCellsRO_eq, ← h8]
        simp only [SlotCellsRO]
        exact hm
      · exact hmeas
  ·
    xend
    exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩,
      end_mem hm⟩
  ·
    rename_i hrc hr9
    have hjn : j = x.rd.slots.length := by
      rw [hjdef, hrc]; simp
    have hlen : (hitsTo x.rd x.c x.C x.rd.slots.length).length = 1 := by
      rw [← hjn, ← h9, hr9]; rfl
    obtain ⟨h0, hone⟩ := List.length_eq_one_iff.1 hlen
    have hmem0 := mem_hitsTo (show h0 ∈ hitsTo x.rd x.c x.C x.rd.slots.length by rw [hone]; simp)
    have hf0 := hfirst h0 [] (by rw [hjn]; exact hone)
    xend
    rw [hsp] at hm
    refine ms_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    exact ⟨h0.1, h0.2, hmem0, fun σ _ st => classMinorSlot_of_hits hone st, hf0.1, hf0.2⟩

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (minorSlotC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, hdx, ⟨⟨hdi, hsi, hc, hdx2, hC⟩, hfits⟩, ⟨hro, hrA⟩, hrS⟩ := hpre
  have hdi' : s.regs.rdi.toBitVec = x.o := by rw [hun.1]; exact hdi
  have hro' : X86WP.RdOK s.regs.rdi.toBitVec 16 := by rw [hdi']; exact hro
  have hpe : minorSlotC.pre x t.noMem = RdRO x.o x.rd x.ncls x.SA x.RC x.Ps := rfl
  rw [hpe]
  simp only [RdRO, RdCellsRO]
  rw [← hdi']
  xrun hk
  have hn32 := hfits.2.1
  have hn64 : (BitVec.setWidth 64 (BitVec.ofNat 32 x.rd.slots.length)).toNat = x.rd.slots.length := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  xcut .loop
  · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdx, ⟨hdi, hsi, hc, hdx2, hC⟩, hfits, hrA, hrS⟩, ?_, ?_, ?_, ?_⟩
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 x.rd.slots.length)).toNat ≤ _
      omega
    · show x.SA = x.SA + BitVec.ofNat 64 (24 * (x.rd.slots.length -
        (BitVec.setWidth 64 (BitVec.ofNat 32 x.rd.slots.length)).toNat))
      rw [hn64, Nat.sub_self]; simp
    · show (0#64).toNat = (hitsTo x.rd x.c x.C (x.rd.slots.length -
        (BitVec.setWidth 64 (BitVec.ofNat 32 x.rd.slots.length)).toNat)).length
      rw [hn64, Nat.sub_self]; rfl
    · intro h rest hh
      rw [show (BitVec.setWidth 64 (BitVec.ofNat 32 x.rd.slots.length)).toNat = x.rd.slots.length from hn64,
        Nat.sub_self, hitsTo_zero] at hh
      exact absurd hh (by simp)
  · simp only [RdRO, RdCellsRO]
    rw [← hdi']
    exact hm
  · show (BitVec.setWidth 64 (BitVec.ofNat 32 x.rd.slots.length)).toNat < 2 ^ 64
    omega

/-- **`ib_class_minor_slot` meets its contract** on every host that holds the file's code, at every placement
`k`. -/
theorem minor_slot_meets_code {k : Nat} (hk : XInfixAt code k) :
    minorSlotC.Meets 0 (Kraken.Labels.label! "ib_class_minor_slot") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl,
      hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`ib_class_minor_slot` meets its contract**: the code the reader reads from the pinned text
`ib_class_minor_slot.s`, placed anywhere in any host program. For every RD lent
read-only at `rdi` (its SLOT array with the slots `rd.slots`, every slot fitting its cells), every class `c` and
constructor `C` in the low halves of `rsi` / `rdx`: the call returns with the System V registers and `rdi rsi r11`
kept, nothing written, and M4b's `classMinorSlot rd c C` returns `(sl, ihs)` at every state, unchanged, with slot
`sl` the minor `.minor c C ihs`, `rax` its `CSL_P`, `rdx` the count of `ihs`; or it jumps to `cl_reject` (a give-up,
which claims nothing; the model fails there). -/
theorem minor_slot_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11G4T1.fn.ib_class_minor_slot k) :
    minorSlotC.Meets 0 (Kraken.Labels.label! "ib_class_minor_slot") :=
  minor_slot_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.G4T.MinorSlot

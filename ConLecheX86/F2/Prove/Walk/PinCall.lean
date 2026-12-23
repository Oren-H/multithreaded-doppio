import X86WP.Rules.Call
import X86WP.Mech.CallRoom

open Kraken.X64

open Std Std.ExtHashMap
open Kraken.Stack (Owned Reserve)
open X86WP X86WP.Mech X86WP.Heap SepProp

namespace ConLecheX86.F2.Prove.Walk.Pin

/-- The saved registers but `r13`. -/
def SavedPin (t s : MachineData) : Prop :=
  s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15

/-- A return with the saved registers but `r13`. -/
def RetPin (d : Nat) (R : Mem 64 → Prop) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8 ∧ s.df = false ∧ SavedPin t s ∧
    (Owned 8 t.regs.rsp.toBitVec ⋆ (Reserve d t.regs.rsp.toBitVec ⋆ R)) s.dmem

variable {α : Type}

/-- The outcome of a run: a return without `r13`, or one of the contract's ends. -/
def OutcomePin (c : Contract α) (d : Nat) (x : α) (R : SepProp) (ra : Int64) (t : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = ra ∧ RetPin d (Satisfies (c.post x t.noMem st.data.noMem ∗ R)) t st.data) ∨
    (c.ends x t.noMem st.pc st.data.noMem ∧ st.data.dmem ⊨ anyHeap ∗ R)

/-- The code at `entry` meets the contract, `r13` given up. -/
def MeetsPin [XHost] (c : Contract α) (d : Nat) (entry : Int64) : Prop :=
  ∀ (x : α) (R : SepProp) (ra : Int64) (t : MachineData),
    Kraken.X64.SysV.Call d (Satisfies (c.pre x t.noMem ∗ R)) ra t → c.args x t.noMem →
    c.acc x t.noMem → StackOK d t →
    Eventually (step1C Host.exe) (OutcomePin c d x R ra t) ⟨t, entry⟩

/-- A function that keeps every saved register keeps all but `r13`. -/
theorem Meets.pin [XHost] {c : Contract α} {d : Nat} {e : Int64} (h : c.Meets d e) : MeetsPin c d e := by
  intro x R ra t h1 h2 h3 h4
  refine eventually_trans _ _ _ _ (h x R ra t h1 h2 h3 h4) fun st ho => Eventually.done _ ?_
  rcases ho with ⟨hpc, ⟨a, b, ⟨s1, s2, s3, -, s5, s6⟩, m⟩, -, -⟩ | he
  · exact Or.inl ⟨hpc, a, b, ⟨s1, s2, s3, s5, s6⟩, m⟩
  · exact Or.inr he

/-- The return's memory from one heap assertion. -/
theorem sysv_pin_mem {d : Nat} {Q : SepProp} {r : BitVec 64} {m : Mem 64} (hd : d ≤ 2 ^ 64)
    (h : m ⊨ memRegion r 8 ∗ memRegion (r - BitVec.ofNat 64 d) d ∗ Q) :
    (Owned 8 r ⋆ (Reserve d r ⋆ Satisfies Q)) m := sysv_ret_mem hd h

/-- The state after the call: the caller's saved registers but `r13`, which is the callee's. -/
def afterPin (s s' : MachineData) : MachineData :=
  { s' with
    regs := { s'.regs with rbx := s.regs.rbx, rsp := s.regs.rsp, rbp := s.regs.rbp,
                           r12 := s.regs.r12, r14 := s.regs.r14, r15 := s.regs.r15 }
    df := false }

theorem afterPin_eq {s s' : MachineData} {ra : Int64} {d : Nat} {R : DataMem → Prop}
    (h : RetPin d R (callEntry s ra) s') : { afterPin s s' with dmem := s'.dmem } = s' := by
  obtain ⟨hrsp, hdf, ⟨hbx, hbp, h12, h14, h15⟩, -⟩ := h
  have hrsp' : s'.regs.rsp = s.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    rw [hrsp]
    simp [callEntry, Reg64s.set64, Reg64s.get64, BitVec.sub_add_cancel]
  cases s' with
  | mk regs zmms status df dmem =>
    cases regs
    simp only [callEntry, Reg64s.set64] at hbx hbp h12 h14 h15 hdf hrsp'
    simp only [afterPin, hbx, hbp, h12, h14, h15, hdf, hrsp']

variable [XHost]

/-- **A call to such a function with the caller's room in one piece** (as `wpS_callR'`). -/
theorem wpS_callPin {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {d : Nat} (hc : MeetsPin c d e) {x : α} {F : SepProp} {D : Nat}
    (hroom : 8 + d ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, wpS rest Q E (afterPin s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗
          (c.post x (callEntry s 0).noMem (afterPin s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hcarve := room_carve (s.regs.get64 .rsp) hroom hD
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have hown : ({ s with dmem := m } : MachineData).dmem =⋆
      Owned 8 (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆
      (Reserve d (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆
        Satisfies (c.pre x (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))).noMem ∗
          (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F))) := by
    refine sysv_ret_mem (by omega) (Satisfies.mono ?_ hm)
    refine entails_trans hmem ?_
    rw [hcarve]
    show _ ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗
      (c.pre x (callEntry s 0).noMem ∗ (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F))
    xent
  have hentry := hc x (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F) (Host.addrOf (k + 0 + 1))
    (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))) (callEntry_call hown hal hdf) hargs hacc (by
      show StackAt d (callEntry { s with dmem := m } _).regs.rsp.toBitVec
      rw [callEntry_rsp]; exact hstk)
  rw [← Int64.ofBitVec_toBitVec e] at hentry
  have h := call_step (p := [Kraken.Directive.instr (.regular aw .W64 (.call tgt))]) (i := 0) hk rfl
    (htgt m hm _) hown (StackAt.ret_below hstk)
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (eventually_trans _ _ _ _ hentry fun st hout => by
      apply Eventually.done
      rcases hout with ⟨hpc, hret'⟩ | ⟨hends, hany⟩
      · refine Or.inl ⟨hpc, ?_⟩
        have he : { afterPin s st.data with dmem := st.data.dmem } = st.data :=
          afterPin_eq (ra := Host.addrOf (k + 0 + 1)) hret'
        obtain ⟨-, -, -, hm'⟩ := hret'
        have hnm : (afterPin s st.data).noMem = st.data.noMem := by
          conv => rhs; rw [← he]
        have hr : (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))).regs.rsp.toBitVec = s.regs.get64 .rsp - 8 := by
          rw [callEntry_rsp]
        rw [hr] at hm'
        have hw := hret st.data st.data.dmem ?_
        · rw [he] at hw; exact hw
        · rw [hnm]
          have hj := sat_join_owned (by decide)
            (sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by omega : d ≤ 2 ^ 64) h) hm')
          refine Satisfies.mono ?_ hj
          rw [hcarve]
          generalize memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d = A
          generalize memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) = B
          show _ ∗ (A ∗ (c.post x (callEntry s 0).noMem st.data.noMem ∗ (B ∗ F))) ⊢ _
          rw [sepConj_assoc, sepConj_assoc, sepConj_left_comm B]
          exact entails_refl _
      · refine Or.inr (hend (Host.addrOf (k + 0 + 1)) st.pc st.data hends (Satisfies.mono ?_ hany))
        rw [← sepConj_assoc]
        exact sepConj_mono_left (entails_anyHeap _))
  simpa using h

end ConLecheX86.F2.Prove.Walk.Pin

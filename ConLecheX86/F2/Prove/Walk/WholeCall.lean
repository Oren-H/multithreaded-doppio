import X86WP.Rules.Call
import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import X86WP.Mech.Conseq
import X86WP.Loop.Cuts

open Kraken.X64

open Std Std.ExtHashMap
open Kraken.Stack (Owned Reserve)
open X86WP X86WP.Mech X86WP.Heap X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Walk.Whole

variable {α : Type}

def OutcomeW (c : Contract α) (X : α → SepProp → Int64 → MachineData → MachineState → Prop) (d : Nat) (x : α) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  c.Outcome d x R ra t st ∨ X x R ra t st

variable [XHost]

def MeetsW (c : Contract α) (X : α → SepProp → Int64 → MachineData → MachineState → Prop) (d : Nat) (entry : Int64) : Prop :=
  ∀ (x : α) (R : SepProp) (ra : Int64) (t : MachineData),
    Kraken.X64.SysV.Call d (Satisfies (c.pre x t.noMem ∗ R)) ra t → c.args x t.noMem → c.acc x t.noMem → StackOK d t →
    Eventually (step1C Host.exe) (OutcomeW c X d x R ra t) ⟨t, entry⟩

theorem wpS_callW {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} (hc : MeetsW c X d e) {x : α} {F : SepProp} {D : Nat} (hroom : 8 + d ≤ D) (hD : D < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.pre x (callEntry s 0).noMem ∗ F))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hway : ∀ (m : Mem 64) (ra : Int64) (st : MachineState), X x (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F) ra (callEntry { s with dmem := m } ra) st → E st.pc st.data)
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hcarve := room_carve (s.regs.get64 .rsp) hroom hD
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have hown : ({ s with dmem := m } : MachineData).dmem =⋆
      Owned 8 (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆ (Reserve d (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆
        Satisfies (c.pre x (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))).noMem ∗ (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F))) := by
    refine sysv_ret_mem (by lia) (Satisfies.mono ?_ hm)
    refine entails_trans hmem ?_
    rw [hcarve]
    show _ ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.pre x (callEntry s 0).noMem ∗ (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F))
    xent
  have hentry := hc x (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F) (Host.addrOf (k + 0 + 1)) (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))) (callEntry_call hown hal hdf) hargs hacc (by
      show StackAt d (callEntry { s with dmem := m } _).regs.rsp.toBitVec
      rw [callEntry_rsp]; exact hstk)
  rw [← Int64.ofBitVec_toBitVec e] at hentry
  have h := call_step (p := [Kraken.Directive.instr (.regular aw .W64 (.call tgt))]) (i := 0) hk rfl (htgt m hm _) hown (StackAt.ret_below hstk)
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (eventually_trans _ _ _ _ hentry fun st hout => by
      apply Eventually.done
      rcases hout with (⟨hpc, hret', hkept, hres⟩ | ⟨hends, hany⟩) | hX
      · refine Or.inl ⟨hpc, ?_⟩
        have he : { afterCall s st.data with dmem := st.data.dmem } = st.data := afterCall_eq (ra := Host.addrOf (k + 0 + 1)) hret' hkept
        obtain ⟨-, -, -, hm'⟩ := hret'
        have hnm : (afterCall s st.data).noMem = st.data.noMem := by conv => rhs; rw [← he]
        have hr : (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))).regs.rsp.toBitVec = s.regs.get64 .rsp - 8 := by rw [callEntry_rsp]
        rw [hr] at hm'
        have hw := hret st.data (by rw [hnm]; exact hres) st.data.dmem ?_
        · rw [he] at hw; exact hw
        · rw [hnm]
          have hj := sat_join_owned (by decide) (sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by lia : d ≤ 2 ^ 64) h) hm')
          refine Satisfies.mono ?_ hj
          rw [hcarve]
          generalize memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d = A
          generalize memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) = B
          show _ ∗ (A ∗ (c.post x (callEntry s 0).noMem st.data.noMem ∗ (B ∗ F))) ⊢ _
          rw [sepConj_assoc, sepConj_assoc, sepConj_left_comm B]
          exact entails_refl _
      · refine Or.inr (hend (Host.addrOf (k + 0 + 1)) st.pc st.data hends (Satisfies.mono ?_ hany))
        rw [← sepConj_assoc]
        exact sepConj_mono_left (entails_anyHeap _)
      · exact Or.inr (hway m _ st hX))
  simpa using h

theorem MeetsW.of_meets {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} {e : Int64} (h : c.Meets d e) : MeetsW c X d e :=
  fun x R ra t hcall hargs hacc hstk => Runs.mono (h x R ra t hcall hargs hacc hstk) fun _ h => Or.inl h

theorem MeetsW.of_large {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} (hd : 2 ^ 64 ≤ d) (e : Int64) : MeetsW c X d e :=
  .of_meets (Contract.Meets.of_large hd e)

theorem MeetsW.meets {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} {e : Int64} (h : MeetsW c X d e)
    (hX : ∀ x R ra t, c.args x t.noMem → c.acc x t.noMem → StackOK d t → ∀ st, X x R ra t st → Runs st.pc st.data (c.Outcome d x R ra t)) : c.Meets d e :=
  fun x R ra t hcall hargs hacc hstk => runs_trans (h x R ra t hcall hargs hacc hstk) fun st hst => hst.elim (fun h => Runs.done h) (hX x R ra t hargs hacc hstk st)

theorem MeetsW.refine {β : Type} {c1 : Contract α} {c2 : Contract β} {X1 : α → SepProp → Int64 → MachineData → MachineState → Prop} {X2 : β → SepProp → Int64 → MachineData → MachineState → Prop}
    {d : Nat} {e : Int64} (h : MeetsW c1 X1 d e)
    (hpre : ∀ (y : β) (t : MachineData) (m : Mem 64) (R : SepProp), c2.args y t.noMem → c2.acc y t.noMem → m ⊨ c2.pre y t.noMem ∗ R →
      ∃ (x : α) (F : SepProp), (c2.pre y t.noMem ⊢ c1.pre x t.noMem ∗ F) ∧ c1.args x t.noMem ∧ c1.acc x t.noMem ∧
        (∀ s, c1.post x t.noMem s ∗ F ⊢ c2.post y t.noMem s) ∧ (∀ s, c1.res x t.noMem s → c2.res y t.noMem s) ∧ (∀ a s, c1.ends x t.noMem a s → c2.ends y t.noMem a s) ∧
        (∀ ra st, X1 x (F ∗ R) ra t st → X2 y R ra t st)) : MeetsW c2 X2 d e := by
  intro y R ra t hcall hargs hacc hstk
  obtain ⟨hal, hdf, hm⟩ := hcall
  have hsat : t.dmem ⊨ c2.pre y t.noMem ∗ R := satisfies_of_sep_right (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => satisfies_of_sep_right h) hm)
  obtain ⟨x, F, hpe, hxa, hxacc, hpo, hres, hends, hX⟩ := hpre y t t.dmem R hargs hacc hsat
  have e1 : c2.pre y t.noMem ∗ R ⊢ c1.pre x t.noMem ∗ (F ∗ R) := by rw [← sepConj_assoc]; exact sepConj_mono_left hpe
  refine Runs.mono (h x (F ∗ R) ra t ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono e1 h) h) hm⟩ hxa hxacc hstk) fun st ho => ?_
  rcases ho with (⟨hpc, ⟨h1, h2, h3, hmem⟩, hk, hr⟩ | ⟨he, hany⟩) | hx
  · refine Or.inl (Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono ?_ h) h) hmem⟩, hk, hres _ hr⟩)
    rw [← sepConj_assoc]; exact sepConj_mono_left (hpo _)
  · refine Or.inl (Or.inr ⟨hends _ _ he, Satisfies.mono ?_ hany⟩)
    rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)
  · exact Or.inr (hX ra st hx)

end ConLecheX86.F2.Prove.Walk.Whole

import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.LeafCode
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open Std Std.ExtHashMap
open Kraken.Stack (Owned Reserve)
open X86WP X86WP.Mech X86WP.Heap X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Walk.Whole

variable [XHost]

theorem leaf_runs {k : Nat} (hk : XInfixAt leafCode k) {s : MachineData} {A : BitVec 64} {ra : Int64} {G : SepProp} (hw : WrOK (s.regs.r14.toBitVec + 3920#64) 8) (hA : RdOK A 8) (hdf : s.df = false)
    (hm : s.dmem ⊨ (A ↦₆₄ ra.toBitVec) ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ A) ∗ G)) :
    Runs (Kraken.Labels.label! "wk_own_full") s fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = A + 8#64 ∧ st.data.regs.r14 = s.regs.r14 ∧ st.data.regs.r15 = s.regs.r15 ∧ st.data.df = false ∧
      (st.data.dmem ⊨ (A ↦₆₄ ra.toBitVec) ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ G)) := by
  have hr : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr hw
  refine region_enter (s := s) (m := s.dmem) (M := Satisfies _) hk (label_addr (j := 0) hk rfl) hm ?_
  xstep 4
  exact exit_runs fun m hm => Runs.done ⟨rfl, rfl, rfl, rfl, hdf, Satisfies.mono (Entails.of_eq (sepConj_left_comm _ _ _)) hm⟩

theorem wpS_callDoor {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {α : Type} {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} (hc : MeetsW c X d e) {x : α} {W : SepProp} {F : SepProp} {D : Nat}
    (hroom : 8 + d ≤ D) (hD : D < 2 ^ 64) {kl : Nat} (hleaf : XInfixAt leafCode kl)
    (hX : ∀ (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState), (∃ (m : Mem 64) (ra' : Int64), t = callEntry { s with dmem := m } ra') → X x R ra t st →
      st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧
        (st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (W ∗ R))))
    (hcell : WrOK (s.regs.r14.toBitVec + 3920#64) 8)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (c.pre x (callEntry s 0).noMem ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗
          (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)))))
    (hback : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → wpS rest Q E s' (Satisfies
        (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) D ∗ (W ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F)) → E a' s')
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hcarve := room_carve (s.regs.get64 .rsp) hroom hD
  generalize hF' : (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.rsp.toBitVec - 8#64)) ∗ F) = F' at hmem hret hend
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have hown : ({ s with dmem := m } : MachineData).dmem =⋆
      Owned 8 (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆ (Reserve d (({ s with dmem := m } : MachineData).regs.get64 .rsp - 8) ⋆
        Satisfies (c.pre x (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))).noMem ∗ (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F'))) := by
    refine sysv_ret_mem (by lia) (Satisfies.mono ?_ hm)
    refine entails_trans hmem ?_
    rw [hcarve]
    show _ ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.pre x (callEntry s 0).noMem ∗ (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F'))
    xent
  have hrspE : (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))).regs.rsp.toBitVec = s.regs.get64 .rsp - 8 := callEntry_rsp _ _
  have hentry := hc x (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F') (Host.addrOf (k + 0 + 1)) (callEntry { s with dmem := m } (Host.addrOf (k + 0 + 1))) (callEntry_call hown hal hdf) hargs hacc (by
      show StackAt d (callEntry { s with dmem := m } _).regs.rsp.toBitVec
      rw [callEntry_rsp]; exact hstk)
  rw [← Int64.ofBitVec_toBitVec e] at hentry
  have h := call_step (p := [Kraken.Directive.instr (.regular aw .W64 (.call tgt))]) (i := 0) hk rfl (htgt m hm _) hown (StackAt.ret_below hstk)
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data)
    (eventually_trans _ _ _ _ hentry fun st hout => by
      rcases hout with (⟨hpc, hret', hkept, hres⟩ | ⟨hends, hany⟩) | hXs
      · refine Eventually.done _ (Or.inl ⟨hpc, ?_⟩)
        have he : { afterCall s st.data with dmem := st.data.dmem } = st.data := afterCall_eq (ra := Host.addrOf (k + 0 + 1)) hret' hkept
        obtain ⟨-, -, -, hm'⟩ := hret'
        have hnm : (afterCall s st.data).noMem = st.data.noMem := by conv => rhs; rw [← he]
        rw [hrspE] at hm'
        have hw := hret st.data (by rw [hnm]; exact hres) st.data.dmem ?_
        · rw [he] at hw; exact hw
        · rw [hnm]
          have hj := sat_join_owned (by decide) (sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by lia : d ≤ 2 ^ 64) h) hm')
          refine Satisfies.mono ?_ hj
          rw [hcarve]
          generalize memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d = A
          generalize memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) = B
          show _ ∗ (A ∗ (c.post x (callEntry s 0).noMem st.data.noMem ∗ (B ∗ F'))) ⊢ _
          rw [sepConj_assoc, sepConj_assoc, sepConj_left_comm B]
          exact entails_refl _
      · refine Eventually.done _ (Or.inr (hend (Host.addrOf (k + 0 + 1)) st.pc st.data hends (Satisfies.mono ?_ hany)))
        rw [← sepConj_assoc]
        exact sepConj_mono_left (entails_anyHeap _)
      · obtain ⟨hpc, h14, h15, hdf', hm'⟩ := hX _ _ _ _ ⟨m, _, rfl⟩ hXs
        have h14s : st.data.regs.r14 = s.regs.r14 := h14
        have h15s : st.data.regs.r15 = s.regs.r15 := h15
        rw [hrspE, ← hF'] at hm'
        have hrun := leaf_runs hleaf (s := st.data) (A := s.regs.get64 .rsp - 8) (ra := Host.addrOf (k + 0 + 1))
          (G := memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (W ∗ (memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) ∗ F))) (by rw [h14s]; exact hcell)
          (RdOK.of_wr (StackAt.ret_below hstk)) hdf' (by
            rw [h14s]
            refine Satisfies.mono ?_ hm'
            show _ ∗ (_ ∗ (W ∗ (_ ∗ (((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.get64 .rsp - 8)) ∗ F)))) ⊢ _
            generalize ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ (s.regs.get64 .rsp - 8)) = C
            generalize memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d = A
            generalize memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) = B
            exact Entails.of_eq (by ac_rfl))
        have hst : st = ⟨st.data, Kraken.Labels.label! "wk_own_full"⟩ := by rw [← hpc]
        rw [hst]
        refine Runs.mono hrun ?_
        rintro st' ⟨p1, p2, p3, p4, p5, p6⟩
        refine Or.inl ⟨p1, ?_⟩
        have hsp : st'.data.regs.rsp = s.regs.rsp := by
          apply UInt64.toBitVec_inj.mp
          rw [p2]
          exact BitVec.sub_add_cancel _ _
        refine hback st'.data hsp (p3.trans h14s) (p4.trans h15s) p5 st'.data.dmem (Satisfies.mono ?_ p6)
        rw [h14s, hcarve]
        refine entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
        generalize ((s.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) = C
        generalize memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d = A
        generalize memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 D) (D - 8 - d) = B
        exact Entails.of_eq (by ac_rfl))
  simpa using h

end ConLecheX86.F2.Prove.Walk.Whole

import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkOver
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open ConLecheX86.F2.Prove.Walk.Wn.Look (setWk wpS_call_any sat_open_out)

namespace ConLecheX86.F2.Prove.Walk.Wn.Key

variable [XHost]

theorem wpS_lookK {rest : Program} {Q0 : MachineData → Prop} {post : MachineState → Prop} (look : KLookRuns) {Q : BitVec 64 → BitVec 32 → Prop} {N : Nat} {k : BitVec 64} {c : NumSt}
    {i : Place} {s : MachineData} {P F : SepProp} (hm : Memo Q N c) (hk : KeyLe N k) (hdx : s.regs.rdx.toBitVec = k) (hi : IsPlace i) (hcx : s.regs.rcx.toBitVec = i.off)
    (hS : WrOK s.regs.r14.toBitVec 4096) (hW : WkAcc s.regs.r14.toBitVec) (hdf : s.df = false) (hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64))
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec c ∗ F))
    (h : ∀ j, XInfixAt rest j → ∀ (s' : MachineData) (v : WkSt), Memo Q N { c with wk := v } → v.mark = c.wk.mark → s'.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s s' →
      s'.df = false → s'.regs.rdi = s.regs.rdi → s'.regs.rdx = s.regs.rdx →
      ((∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ Q k r) ∨ (s'.regs.rax.toBitVec = 0#64 ∧ ∃ i', IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off)) →
      (s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { c with wk := v } ∗ F)) → Runs (Host.addrOf j) s' post) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "wk_look") .after_current_instruction)))) :: rest) Q0 (fun a s' => Runs a s' post) s (Satisfies P) := by
  have hspl := memRegion_split_top (d := 24) (n := 8) (r := s.regs.rsp.toBitVec) (by decide) (by decide)
  have e16 : s.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 := by bv_omega
  refine wpS_call_any (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 16 ∗ (NumCells s.regs.r14.toBitVec c ∗ F))
    (entails_trans hP (Entails.of_eq (by rw [hspl, sepConj_assoc]))) (StackAt.ret_below hst) fun j hj m hm' => ?_
  have hrs : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp s 0
  refine runs_trans (look.1 ⟨Q, k, c⟩ F (Host.addrOf j) { callEntry s 0 with dmem := m }
    ⟨hm.ok, hm.num.symm ▸ hm.pos, hm.second, hm.num.symm ▸ hk, hdx⟩ ⟨hS, hW⟩ hdf
    (by show StackAt 16 (callEntry s 0).regs.rsp.toBitVec; rw [hrs]; exact hst)
    (by show m ⊨ ((callEntry s 0).regs.rsp.toBitVec ↦₆₄ _) ∗ memRegion ((callEntry s 0).regs.rsp.toBitVec - _) 16 ∗ _; rw [hrs, ← e16]; exact hm')) fun st hst => ?_
  obtain ⟨s', pc⟩ := st
  obtain ⟨hpc, ⟨h1, h2, h3, h4⟩, -, h5, h6⟩ | ⟨h1, -⟩ := hst
  · have hpc : pc = Host.addrOf j := hpc
    rw [hpc]
    have h7 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm1 => sat_join_owned (n := 16) (by decide) hm1) h4)
    rw [hrs, ← e16, ← sepConj_assoc, ← hspl] at h7
    obtain ⟨v, ho, h9⟩ := sat_open_out h7
    refine h j hj s' v (hm.look (hm.num ▸ ho.ok) ho.inv) ho.mark ?_ h3 h2 h5 h6 ?_ h9
    · apply UInt64.toBitVec_inj.mp
      rw [h1]
      show (callEntry s 0).regs.rsp.toBitVec + 8 = _
      rw [hrs]; bv_omega
    · by_cases hz : s'.regs.rax.toBitVec = 0#64
      · refine Or.inr ⟨hz, ?_⟩
        obtain h | ⟨p, hp, h⟩ := ho.place hz
        · exact ⟨i, hi, by rw [show s'.regs.rcx = s.regs.rcx from h]; exact hcx⟩
        · exact ⟨.far p, hp, h⟩
      · obtain ⟨r, hr, hs⟩ := ho.hit hz
        exact Or.inl ⟨r, hr, by rintro rfl; exact hz (by rw [hr]; rfl), hs⟩
  · exact h1.elim

end ConLecheX86.F2.Prove.Walk.Wn.Key

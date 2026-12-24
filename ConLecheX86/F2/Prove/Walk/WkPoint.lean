import ConLecheX86.F2.Prove.Walk.WkOver
import ConLecheX86.F2.Prove.Walk.WkDeepCode
import ConLecheX86.F2.Prove.Walk.WnRule
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Hand.Kept.SlotTab ConLecheX86.Hand.Kept.WkTab
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Wn.Look
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

theorem wpS_look_call {rest : Program} {Q : MachineData → Prop} {post : MachineState → Prop} (look : LookRuns) {x : Args} {s : MachineData} {P F : SepProp}
    (hargs : lookC.args x s.noMem) (hacc : lookC.acc x s.noMem) (hdf : s.df = false) (hst : StackAt 16 (s.regs.rsp.toBitVec - 8#64))
    (hP : P ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F))
    (h : ∀ j, XInfixAt rest j → ∀ (s' : MachineData) (v : WkSt), Out x s s' v → s'.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s s' → s'.df = false →
      s'.regs.rdi = s.regs.rdi → s'.regs.rdx = s.regs.rdx →
      (s'.dmem ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.c with wk := v } ∗ F)) → Runs (Host.addrOf j) s' post) :
    wpS (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label "wk_look") .after_current_instruction)))) :: rest) Q (fun a s' => Runs a s' post) s (Satisfies P) := by
  have hspl := memRegion_split_top (d := 24) (n := 8) (r := s.regs.rsp.toBitVec) (by decide) (by decide)
  have e16 : s.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine wpS_call_any (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 16 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F))
    (entails_trans hP (Entails.of_eq (by rw [hspl, sepConj_assoc]))) (StackAt.ret_below hst) fun j hj m hm' => ?_
  have hrs : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp s 0
  refine runs_trans (look x F (Host.addrOf j) { callEntry s 0 with dmem := m } hargs hacc hdf
    (by show StackAt 16 (callEntry s 0).regs.rsp.toBitVec; rw [hrs]; exact hst)
    (by show m ⊨ ((callEntry s 0).regs.rsp.toBitVec ↦₆₄ _) ∗ memRegion ((callEntry s 0).regs.rsp.toBitVec - _) 16 ∗ _; rw [hrs, ← e16]; exact hm')) fun st hst => ?_
  obtain ⟨s', pc⟩ := st
  obtain ⟨hpc, ⟨h1, h2, h3, h4⟩, -, h5, h6⟩ | ⟨h1, -⟩ := hst
  · have hpc : pc = Host.addrOf j := hpc
    rw [hpc]
    have h7 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm1 => sat_join_owned (n := 16) (by decide) hm1) h4)
    rw [hrs, ← e16, ← sepConj_assoc, ← hspl] at h7
    obtain ⟨v, ho, h9⟩ := sat_open_out h7
    refine h j hj s' v ⟨ho.ok, ho.inv, ho.hit, ho.mark, ho.place⟩ ?_ h3 h2 h5 h6 h9
    apply UInt64.toBitVec_inj.mp
    rw [h1]
    show (callEntry s 0).regs.rsp.toBitVec + 8 = _
    rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact h1.elim

theorem point_runs (look : LookRuns) {k : Nat} (hk : XInfixAt WkDeepCode.code_wk_point k) {x : Args} {s : MachineData} {ra : Int64} {F : SepProp} {post : MachineState → Prop}
    (hargs : lookC.args x s.noMem) (hacc : lookC.acc x s.noMem) (hwT : WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords))
    (hdf : s.df = false) (hsays : Says x.q x.args x.n x.B x.st x.e x.d (BitVec.setWidth 32 s.regs.rax.toBitVec)) (hst : StackOK 32 s)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗ (NumCells s.regs.r14.toBitVec x.c ∗ F))
    (h : ∀ (s' : MachineData) (v : WkSt), WkOK x.c.num v → WkInv x.q x.args x.n x.B x.st x.c.num v → v.mark = x.c.wk.mark →
      s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → Kraken.X64.SysV.SavedRegs s s' → s'.df = false → s'.regs.rax = s.regs.rax →
      (s'.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 32 ∗ (NumCells s.regs.r14.toBitVec { x.c with wk := v } ∗ F)) →
      post ⟨s', ra⟩) :
    Runs (Kraken.Labels.label! "wk_point") s post := by
  obtain ⟨hok, h1n, hinv, he, hd, hdx⟩ := id hargs
  obtain ⟨hS, hW⟩ := id hacc
  have hrd : RdOK s.regs.rsp.toBitVec 8 := StackOK.ret hst (by decide)
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) (32 + 8) := hst.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) (32 + 8) := hst.1
  have hk0 : XInfixAt WkDeepCode.pt0 k := XInfixAt.append_left (XInfixAt.append_left hk)
  obtain ⟨k1, hk1⟩ : ∃ j, XInfixAt WkDeepCode.pt1 j := ⟨_, XInfixAt.append_right (XInfixAt.append_left hk)⟩
  obtain ⟨k2, hk2⟩ : ∃ j, XInfixAt WkDeepCode.pt2 j := ⟨_, XInfixAt.append_right hk⟩
  refine region_enter (s := s) (m := s.dmem) (M := Satisfies _) hk0 (label_addr (j := 0) hk0 rfl) hm ?_
  have e8 : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := StackOK.rd hst (by decide) (j := 8) (n := 8) (by decide) (by decide)
  have h32' : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hspl := memRegion_split_top (d := 32) (n := 8) (r := s.regs.rsp.toBitVec) (by decide) (by decide)
  have hhave : ∀ (s' : MachineData) (v : WkSt), WkOK x.c.num v → WkInv x.q x.args x.n x.B x.st x.c.num v → v.mark = x.c.wk.mark →
      s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 → Kraken.X64.SysV.SavedRegs s s' → s'.df = false → (s'.dmem ⊨ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.c with wk := v } ∗ F)) →
        Runs (Kraken.Labels.label! "wk_point__have") s' post := by
    intro s' v g1 g2 g3 hsp' hsv' hdf' hm'
    rw [← hsp', ← e8, ← hsp'] at hm'
    have hr' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hsp']; exact hr8
    have hr2 : RdOK (s'.regs.rsp.toBitVec + 8#64) 8 := by rw [hsp', e8]; exact hrd
    refine region_enter (s := s') (m := s'.dmem) (M := Satisfies _) hk2 (label_addr (j := 0) hk2 rfl) hm' ?_
    simp only [WkDeepCode.pt2]
    refine wpS_label ?_
    xstep 2
    refine exit_runs (fun m2 hm2 => Runs.done ?_)
    refine h _ v g1 g2 g3 ?_ hsv' hdf' rfl ?_
    · show s'.regs.rsp.toBitVec + 16#64 = _
      rw [hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [hsp', e8] at hm2
      rw [hspl, ← h32']
      xsep hm2
  simp only [WkDeepCode.pt0]
  refine wpS_label ?_
  xstep 3
  ·
    refine exit_goto hk1 (label_addr (j := 0) hk1 rfl) ?_
    simp only [WkDeepCode.pt1]
    refine wpS_label ?_
    xstep 2
    refine wpS_look_call (x := x) (F := ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ F) look
      ⟨hok, h1n, hinv, he, hd, hdx⟩ ⟨hS, hW⟩ hdf ?_ ?_ ?_
    · have e : s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have a1 := hsr.sub 0 24 (by decide)
      have a2 := hsw.sub 0 24 (by decide)
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 + BitVec.ofNat 64 0 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by exact BitVec.add_zero _] at a1 a2
      exact ⟨by show RdOK (s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16) 24; rw [e]; exact a1,
        by show WrOK (s.regs.rsp.toBitVec - 8#64 - 8#64 - BitVec.ofNat 64 16) 24; rw [e]; exact a2⟩
    · show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ _
      rw [h32']
      xent
    · intro j hj s' v ho hsp' hsv' hdf' hdi' hdx' hm'
      have hspB : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := by rw [hsp']
      have hsv : Kraken.X64.SysV.SavedRegs s s' := hsv'
      have hto : ∀ m, (m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.c with wk := v } ∗
          (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ F))) →
          (m ⊨ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.c with wk := v } ∗ F)) := by
        intro m hm
        refine Satisfies.mono (Entails.of_eq ?_) hm
        generalize NumCells s.regs.r14.toBitVec { x.c with wk := v } = N0
        ac_rfl
      refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj (hto _ hm') ?_
      xstep 2
      · exact exit_runs (fun m hm2 => hhave _ v ho.ok ho.inv ho.mark hspB hsv hdf' (by rw [h32']; exact hm2))
      xstep 2
      · exact exit_runs (fun m hm2 => hhave _ v ho.ok ho.inv ho.mark hspB hsv hdf' (by rw [h32']; exact hm2))
      have h0 : s'.regs.rax.toBitVec = 0#64 := by
        by_cases hz : s'.regs.rax.toBitVec = 0#64
        · exact hz
        · obtain ⟨r, hr, -⟩ := ho.hit hz
          have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
          rw [hr] at hb ⊢
          rw [show r = 0#32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; rfl
      obtain ⟨p, hp, hcx⟩ : ∃ p, WkPlace p ∧ s'.regs.rcx.toBitVec = wkOff p := by
        obtain h1 | h1 := ho.place h0
        · exfalso
          have hne : (s'.regs.rcx.toBitVec == 1#64) = false := by assumption
          rw [show s'.regs.rcx.toBitVec = 1#64 from congrArg UInt64.toBitVec h1] at hne
          exact absurd hne (by decide)
        · exact h1
      have h14 : s'.regs.r14 = s.regs.r14 := hsv.2.2.2.2.1
      have hdx2 : s'.regs.rdx.toBitVec = keyN x.e x.d x.c.num := by rw [show s'.regs.rdx = s.regs.rdx from hdx']; exact hdx
      have hr' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hspB]; exact hr8
      have hr2 : RdOK (s'.regs.rsp.toBitVec + 8#64) 8 := by rw [hspB, e8]; exact hrd
      have hvo : NumOK { x.c with wk := v } := ⟨hok.num, hok.old, hok.len, hok.fresh, ho.ok⟩
      have hsl := WkPlace.slot hp ho.ok
      rw [show (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) = ((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) by rw [hspB, e8], ← hspB, ← h14]
      xstep 1
      refine wpS_nput (c := { x.c with wk := v }) (i := .far p) (e := x.e) (d := x.d) (S := s'.regs.r14.toBitVec)
        (F := (s'.regs.rsp.toBitVec ↦₆₄ s.regs.rax.toBitVec) ∗ ((s'.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 24 ∗ F) rfl hvo hp ?hcx ?hdx (by rw [h14]; exact hwT) (by rw [h14]; exact hW) ?hF ?_
      case hcx => exact hcx
      case hdx => exact hdx2
      case hF => xent
      xstep 1
      refine exit_runs (fun m2 hm2 => Runs.done ?_)
      refine h _ { v with tab := putKA v.tab p (keyN x.e x.d x.c.num) (ansW (aW v.tab p) (BitVec.setWidth 32 s.regs.rax.toBitVec)) }
        (WkOK.put ho.ok h1n hok.num hsl he hd _) (ho.inv.put h1n hok.num hsl he hd hsays) ho.mark ?_ hsv hdf' rfl ?_
      · show s'.regs.rsp.toBitVec + 16#64 = _
        rw [hspB]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · rw [hspB, e8, h14] at hm2
        have hm3 : m2 ⊨ NumCells s.regs.r14.toBitVec { x.c with wk := { v with tab := putKA v.tab p (keyN x.e x.d x.c.num) (ansW (aW v.tab p) (BitVec.setWidth 32 s.regs.rax.toBitVec)) } } ∗
          ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rax.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 32) 24 ∗ F := hm2
        rw [hspl]
        show m2 ⊨ _
        xsep hm3
  ·
    xstep 1
    refine exit_runs (fun m2 hm2 => Runs.done ?_)
    refine h _ x.c.wk hok.wk hinv rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf rfl hm2

end ConLecheX86.F2.Prove.Walk.Wn.Look

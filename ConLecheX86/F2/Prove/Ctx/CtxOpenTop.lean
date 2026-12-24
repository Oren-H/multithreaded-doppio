import ConLecheX86.F2.Prove.Ctx.CtxOpenCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk.CtxCode

variable [XHost]

/-- A maker's answer, opened under a WP judgement. -/
theorem open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop}
    {C : α → β → γ → SepProp} (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hp
  obtain ⟨a, b, c, hp⟩ := hp
  simp only [] at hp
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact h a b c hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem to_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A give-up. -/
theorem open_end {V : Tables2} {mk : Nat} {x : OpenArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (ctxOpenC V).Outcome (mk + 32) x R ra t ⟨st, a⟩ := Or.inr ⟨h, hm⟩

/-- The top `n` bytes of a stack grant, the return cell included. -/
theorem stack_low {dd n : Nat} {r : BitVec 64} (h : StackAt dd r) (hn : n ≤ dd) :
    RdOK (r - BitVec.ofNat 64 n) (n + 8) ∧ WrOK (r - BitVec.ofNat 64 n) (n + 8) := by
  have key : ∀ j, j < n + 8 → ((r - BitVec.ofNat 64 dd).toNat + (dd - n + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n).toNat + j) % 2 ^ 64 := by
    intro j _
    have := r.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (dd - n + j) (by lia); rwa [key j hj] at this
  · have := h.2 (dd - n + j) (by lia); rwa [key j hj] at this

/-- The grant below `n` bytes. -/
theorem stack_sub {D n e : Nat} {r : BitVec 64} (h : StackAt D r) (he : e + n ≤ D) :
    StackAt e (r - BitVec.ofNat 64 n) := by
  have hr := r.isLt
  have key : ∀ j, j < e + 8 → ((r - BitVec.ofNat 64 D).toNat + (D - n - e + j)) % 2 ^ 64 =
      ((r - BitVec.ofNat 64 n - BitVec.ofNat 64 e).toNat + j) % 2 ^ 64 := by
    intro j _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := h.1 (D - n - e + j) (by lia); rwa [key j hj] at this
  · have := h.2 (D - n - e + j) (by lia); rwa [key j hj] at this

omit [XHost] in
theorem kept_tr {a b c : MachineData} (h : Kept a b) (h' : Kept b c) : Kept a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

section Regions

variable {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
  (hmk : (ConLecheX86.F2.Prove.Store.mkFVarNVC V).Meets mk (Kraken.Labels.label! "st_mk_fvar_n"))

set_option maxHeartbeats 1000000 in
include hk hmk in
theorem r_top (ws : List (BitVec 32)) (sers : List (BitVec 64)) : (openCuts V mk x R ra t).Region ((ctxOpenC V).Outcome (mk + 32) x R ra t) (.top ws sers) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hd, hTab, hSr⟩ := hpre
  obtain ⟨⟨hiok, hvok, hdec, hT0, hP0, hPT, hj⟩, ⟨hacc, hvacc, hwC, hwP⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  obtain ⟨hr24, hw24⟩ := stack_low hstk (n := 24) (by lia)
  rw [← hsp] at hr24 hw24
  simp only [OpenMem, CtxCells]
  rw [open_split _ hd64, ← h14, ← h15, ← hsp]
  xrun hk
  xcallHe hmk with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
  case F =>
    exact ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rdx.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ ((s.regs.r14.toBitVec + 3672#64) ↦₆₄ (s.regs.rdi.toBitVec + 1#64)) ∗
      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) ws ∗
      PlaceCells s.regs.r14.toBitVec x.first x.left x.ser sers x.tab ∗ ((s.regs.r14.toBitVec + 3744#64) ↦₃₂ x.mq) ∗ R
  case hd => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hiok, hvok, by rw [BitVec.toNat_ofNat]; lia, by rw [hsi]; exact hdec⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, trivial⟩
  case hstk =>
    show StackAt mk (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact stack_sub hstk (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    obtain ⟨ha', -, h14', h15', hdf', hk'⟩ := hends
    exact X86WP.Runs.done (Or.inl (open_end ⟨by rw [ha']; exact GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', kept_tr hkept hk'⟩ (to_any hm' (by xent))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkFVarNVC, mkVC2]
    refine open3 fun st img vi hφ => ?_
    obtain ⟨hrun, hok1, hvok1, hva1, hgr, hfr, hpads⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hva1 hfr
    rw [show (1073741824#64 : BitVec 64).toNat = nameBase by rw [BitVec.toNat_ofNat]; unfold nameBase; lia, hsi] at hrun
    obtain ⟨hmade, hview⟩ := Made.one hiok hdec hrun hok1 hgr (hfr 2 (by simp)) hpads
    have hspan : s'.regs.rax.toBitVec.toNat + 6 ≤ img.us.length := (live_facts2 hok1 hview).2.2.2.1
    have hr32 := (live_facts2 hok1 hview).2.2.2.2
    have hcap : img.us.length ≤ 2 ^ 32 := by rw [hok1.arena.len]; exact hok1.wf2.cap_le
    have hB1 : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hgr.len, h15]; exact hwB
    have hix : s'.regs.rax.toBitVec.toNat + 5 < img.us.length := by lia
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, StoreCells2]
    have hone : One x t st img vi s'.regs.rax.toBitVec.toNat := ⟨hmade, hvok1, by rw [← h14]; exact hva1, hrun, hview⟩
    obtain ⟨tp, hT⟩ := id hTab
    have hT1 := hT.ext hmade.ext
    have hP1 := (hP0.padTo t.regs.rdi.toBitVec.toNat).grow hT hiok hgr
    have hLen : (padTo x.opened t.regs.rdi.toBitVec.toNat).length = t.regs.rdi.toBitVec.toNat := padTo_length _ _
    have hC : (BitVec.setWidth 64 (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32)).toNat = (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).isLt (by decide))
    have hwl := hT.len
    have K := fun (_ : Unit) => And.intro hC (And.intro hLen hwl)
    clear hC hLen hwl
    xrun hk
    ·
      rename_i hlt
      obtain ⟨hC, hLen, -⟩ := K ()
      have hnc : ¬ (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat < t.regs.rdi.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not] at hlt
        rwa [hC, hdi] at hlt
      xcut (.first st img vi ws s'.regs.rax.toBitVec.toNat sers)
      · refine ⟨⟨by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp], hbx, hbp, h12, h13, h14, h15, rfl, hkept, hdi⟩, hE, hd, hTab, hone, rfl, ?_, hSr⟩
        exact hT1.not_found hok1.wf hP1 hview (by rw [hLen]; exact fun h => hnc h.1)
      · simp only [OpenMem2, CtxCells, StoreCells2]
        rw [← h14, ← h15, ← hsp, ← hsi, ← hdx, ← hdi]
        xsep hm
    ·
      rename_i hlt _ _
      obtain ⟨hC, hLen, hwl⟩ := K ()
      have hc : (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat < t.regs.rdi.toBitVec.toNat := by
        simp only [BitVec.ult, decide_eq_true_eq] at hlt
        rwa [hC, hdi] at hlt
      have a0 : AtC s.regs.r14.toBitVec _ _ := AtC.word (k := 0) (c := 277872640) hC (by lia) (by decide) (by lia)
      rw [← h14] at hwC
      have r0 := a0.rd hwC
      have b0 : 4 * (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat + 0 < ws.length := by lia
      have K' := fun (_ : Unit) => And.intro hC (And.intro hLen hwl)
      clear hC hLen hwl hlt
      refine rd_in (rdC rfl a0 (by xent) b0) fun hrd => ?_
      xrun hk
      all_goals
        obtain ⟨hC, hLen, hwl⟩ := K' ()
        have h32 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = s'.regs.rax.toBitVec.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hr32
      ·
        rename_i he
        have he' : cwd ws (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat 0 = s'.regs.rax.toBitVec.toNat := (congrArg BitVec.toNat he).trans h32
        have h0 : s'.regs.rax.toBitVec.toNat ≠ 0 := by
          have := (live_facts2 hok1 hview).2.2.1
          lia
        obtain ⟨hf, hff⟩ := hT1.found hview h0 (by rw [hLen]; exact hc) he'
        xcut (.again st img vi ws s'.regs.rax.toBitVec.toNat (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat sers)
        · exact ⟨⟨by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp], hbx, hbp, h12, h13, h14, h15, rfl, hkept, hdi⟩, hE, hd, hTab, hone, hC, rfl, hf, hff, hSr⟩
        · simp only [OpenMem2, CtxCells, StoreCells2]
          rw [← h14, ← h15, ← hsp, ← hsi, ← hdx, ← hdi]
          xsep hm
      ·
        rename_i he
        have he' : ¬ cwd ws (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat 0 = s'.regs.rax.toBitVec.toNat := by
          intro e
          have : ws.getD (4 * (img.us.getD (s'.regs.rax.toBitVec.toNat + 5) 0#32).toNat) 0#32 = BitVec.setWidth 32 s'.regs.rax.toBitVec :=
            BitVec.eq_of_toNat_eq (e.trans h32.symm)
          rw [this] at he
          simp at he
        xcut (.first st img vi ws s'.regs.rax.toBitVec.toNat sers)
        · refine ⟨⟨by show s.regs.rsp.toBitVec - 16#64 = _; rw [hsp], hbx, hbp, h12, h13, h14, h15, rfl, hkept, hdi⟩, hE, hd, hTab, hone, rfl, ?_, hSr⟩
          exact hT1.not_found hok1.wf hP1 hview fun h => he' h.2
        · simp only [OpenMem2, CtxCells, StoreCells2]
          rw [← h14, ← h15, ← hsp, ← hsi, ← hdx, ← hdi]
          xsep hm

end Regions

end ConLecheX86.F2.Prove.Ctx

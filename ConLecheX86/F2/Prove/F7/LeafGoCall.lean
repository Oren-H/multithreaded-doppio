import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.LeafGoProof
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA ParS putK Has)
open ConLecheX86.F2.Prove.F11 (KWalkCells)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

/-! ## A recursive call of an arm, once for all sites (the states are variables here) -/

/-- The memory at an arm in the arm's own registers: the return cell at `S + 8`, the saved word, the callee's
return slot at `S - 8`, the walk's cells, the frame (`S` the arm's `rsp`, `B` `r15`, `T` `r14`, `sb` the block). -/
def AMem (x : GoArgs) (R : SepProp) (ra : Int64) (S B T sb v1 : BitVec 64) (b : Blk)
    (c : NumSt) : SepProp :=
  ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗
    memRegion (S - 8#64) 8 ∗ (GoMem x B T sb (S - 8#64) c b ∗ R)

omit [XHost] in
theorem armMem_eq {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {c : NumSt}
    {S : BitVec 64} (hS : S = t.regs.rsp.toBitVec - 8#64) :
    ArmMem x R ra t b c = AMem x R ra S t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec
      t.regs.rbx.toBitVec b c := by
  have e3 : S + 8#64 = t.regs.rsp.toBitVec := by subst hS; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : S - 8#64 = t.regs.rsp.toBitVec - 16#64 := by subst hS; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  unfold AMem
  rw [e3, e4, hS]; rfl

omit [XHost] in
/-- The memory after a call whose post opens one ghost value under a pure fact. -/
theorem sat_open1' {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem call_go {N : Nat} (ih : GoMet N)
    {ι : Type} {C : Cuts ι} {N' kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {x : GoArgs} {R : SepProp} {ra : Int64} {S B T sb v1 : BitVec 64}
    {b : Blk} {c1 : NumSt} {q : Nat} {P : SepProp}
    (hPA : P ⊢ AMem x (FrQ x t R) ra S B T sb v1 b c1)
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "leaf_go").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S) (hB : σ.regs.r15.toBitVec = B) (hT : σ.regs.r14.toBitVec = T)
    (hsb : σ.regs.rbp.toBitVec = sb) (ht : t.regs.rsp.toBitVec = S + 8#64) (hbpt : sb = t.regs.rbp.toBitVec) (hrdi : σ.regs.rdi.toBitVec.toNat = q) (hdf : σ.df = false)
    (h14 : σ.regs.r14 = t.regs.r14) (h15 : σ.regs.r15 = t.regs.r15) (hkept : Kept t σ)
    (hal : S.toNat % 16 = 0) (hlo : x.lo.toNat + 40 ≤ S.toNat) (hSA : StackArea x.lo S)
    (hmd : x.m = false) (hcN : q < N) (hpre : GoPre { x with e := q, c := c1, b := b }) (hsm : ConLecheX86.F2.Prove.Walk.Wn.Key.Same x.c c1)
    (hBr : RdOK B (4 * x.img.us.length)) (hT4 : WrOK T 4096) (hna : NumAcc T) (hWs : WrOK sb 4120)
    (hQd : Queued x) (hWq : WrOK x.wb (8 * aWords))
    (hret : ∀ σ' b1 c2, GoPost { x with e := q, c := c1, b := b } b1 c2 →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt (GoFin N' x R ra t) kk)) (afterCall σ σ')
        (Satisfies (AMem x (FrQ x t R) ra S B T sb v1 b1 c2))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt (GoFin N' x R ra t) kk)) σ
      (Satisfies P) := by
  have hSn := S.isLt
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 8#64 := by rw [hS]; rfl
  have hS8 : σ.regs.get64 .rsp - 8 = S - 8#64 := hS8'
  have e8 : S - 8#64 = S - BitVec.ofNat 64 8 := rfl
  refine ConLecheX86.F2.Prove.F11.wpS_callO htgt ih (x := { x with e := q, c := c1, b := b })
    (F := ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗ R)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hPA ?_
    rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [leafGoC, GoMemQ, GoMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB, hT, hsb, hS]
    unfold AMem GoMem FrQ
    rw [← h14, hT]
    xent
  ·
    show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; exact hal
  ·
    simp only [leafGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hrdi, hcN, hpre, hQd, ?_, hmd⟩
    rw [hS8', BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    lia
  ·
    intro σ' hres m hm
    simp only [leafGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hm
    obtain ⟨r, hφ, hm'⟩ := sat_open1' hm
    refine hret σ' r.1 r.2 hφ m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm'
    rw [hB, hT, hsb] at hm'
    unfold AMem FrQ
    rw [← h14, hT]
    dsimp only [GoMemQ, GoMem] at hm' ⊢
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := σ) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, Leaf.any_absorb (Leaf.any_absorb hm')⟩)))
  ·
    intro m' ra' st hw
    have hw' : LeafWay { x with e := q, c := c1, b := b } (((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗ FrQ x t R) ra' (callEntry { σ with dmem := m' } ra') st := by
      refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, Satisfies.mono ?_ hw.2.2.2.2.2⟩
      show _ ∗ (QArea (callEntry { σ with dmem := m' } ra').regs.r14.toBitVec x.wb x.ws ∗ _) ⊢ _
      rw [show (callEntry { σ with dmem := m' } ra').regs.r14.toBitVec = t.regs.r14.toBitVec by rw [← h14]; rfl]
      unfold FrQ
      exact Entails.of_eq (by ac_rfl)
    exact Runs.done (Or.inl (Or.inr (hw'.up hS (hsb.trans hbpt) h14 h15 hkept ht (by rw [ht, BitVec.toNat_add, BitVec.toNat_ofNat]; have := hSA.2.1; lia) hsm)))
  ·
    simp only [leafGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB, hT, hsb, hS]
    exact ⟨hBr, hT4, hna, hWs, hWq, hSA.below (n := 8) (by lia)⟩
  ·
    rw [hS8]
    have hg := hSA.guard (slack := 8) (by lia)
    exact ⟨hg.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hg.2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩

/-! ## The tail call of the last child of an arm: `jmp leaf_go` with the stack back at the entry -/

/-- A tail jump to a contract, as the exit of a region: at the jump the
stack is as at the entry (`rsp` holds the return address), the assertion holds the return cell, the callee's grant,
its `pre` and the frame; every outcome of the callee is an end of the region. -/
theorem exitS_tail' {α : Type} {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} {e : Int64}
    (hc : ConLecheX86.F2.Prove.Walk.Whole.MeetsW c X d e) {x : α}
    {R : SepProp} {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → ConLecheX86.F2.Prove.Walk.Whole.OutcomeW c X d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact eventually_trans _ _ _ _ (hc x R ra _ hcall hargs hacc hstk) fun st hst => Eventually.done _ (hout m st hm hst)

theorem tail_out {N N' : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    {q : Nat} {b1 : Blk} {c1 : NumSt}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (hpost : ∀ b' c', GoPost { x with e := q, c := c1, b := b1 } b' c' → GoPost x b' c')
    (hsm : ConLecheX86.F2.Prove.Walk.Wn.Key.Same x.c c1) (h : GoFin N { x with e := q, c := c1, b := b1 } R ra s st) :
    GoFin N' x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : (leafGoC N).post { x with e := q, c := c1, b := b1 } s.noMem st.data.noMem ⊢
      (leafGoC N').post x t.noMem st.data.noMem := by
    simp only [leafGoC, MachineData.noMem]
    rw [hsp, h14, h15, hbp]
    exact Entails.sepExists_elim fun r => Entails.pure_left fun hφ =>
      Entails.sepExists_right r (SepProp.pure_intro (hpost _ _ hφ))
  rcases h with (⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', -⟩ | ⟨hend, hm⟩) | hX
  · refine Or.inl (Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', trivial⟩)
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
        (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh')
          (fun mm hmm => SepProp.Satisfies.mono (sepConj_mono_left hent) hmm) hh) hm
  · exact Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩)
  · refine Or.inr (LeafWay.tail (s := s) (q := q) (b := b1) (c := c1) ?_ hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hk hsm)
    rw [show FrQ x t R = FrQ { x with e := q, c := c1, b := b1 } s R by unfold FrQ; rw [h14]]
    exact hX

/-- **The tail call of an arm, once for all sites**: at `jmp leaf_go` the saved word is popped (`σ` has the
entry's stack pointer and callee-saved registers), `rdi` holds the child `c < N`; the child's call at the bound `N`
(the induction hypothesis) returns to the parent's caller, and its outcome is the parent's (`tail_out`). -/
theorem tail_go {N : Nat} (ih : GoMet N)
    {ι : Type} {C : Cuts ι} {N' kk : Nat} {t σ : MachineData} {x : GoArgs} {R : SepProp} {ra : Int64}
    {b1 : Blk} {c1 : NumSt} {q : Nat} {P : SepProp}
    (hPA : P ⊢ ArmMem x (FrQ x t R) ra t b1 c1)
    (hS : σ.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t σ)
    (hrdi : σ.regs.rdi.toBitVec.toNat = q) (hdf : σ.df = false)
    (hkept : Kept t σ) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hSA : StackArea x.lo t.regs.rsp.toBitVec)
    (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hmd : x.m = false) (hcN : q < N) (hpre : GoPre { x with e := q, c := c1, b := b1 }) (hsm : ConLecheX86.F2.Prove.Walk.Wn.Key.Same x.c c1)
    (hBr : RdOK t.regs.r15.toBitVec (4 * x.img.us.length)) (hT4 : WrOK t.regs.r14.toBitVec 4096) (hna : NumAcc t.regs.r14.toBitVec)
    (hWs : WrOK t.regs.rbp.toBitVec 4120) (hQd : Queued x) (hWq : WrOK x.wb (8 * aWords))
    (hpost : ∀ b' c', GoPost { x with e := q, c := c1, b := b1 } b' c' → GoPost x b' c') :
    ExitS (fun a s' => Runs a s' (C.Tgt (GoFin N' x R ra t) kk))
      (Kraken.Labels.label! "leaf_go") σ (Satisfies P) := by
  have hsb := hsv.2.1
  have h14 := hsv.2.2.2.2.1
  have h15 := hsv.2.2.2.2.2
  refine exitS_tail' ih (x := { x with e := q, c := c1, b := b1 }) (R := R) (ra := ra) (by decide) ?_ ?_ hdf
    ?_ ?_ ?_ ?_
  ·
    refine entails_trans hPA ?_
    rw [memRegion_zero, SepProp.emp_sepConj]
    simp only [leafGoC, GoMemQ, GoMem, ArmMem, FrQ, MachineData.noMem]
    have h16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := Nat.le_trans (Nat.add_le_add_left (by decide) _) hlo
    rw [hS, h14, h15, hsb, ConLecheX86.Prove.Kept.Fresh.area_split16 h16]
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
    xent
  · show σ.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hS]; exact hal
  · simp only [leafGoC, MachineData.noMem]
    exact ⟨hrdi, hcN, hpre, hQd, by rw [hS]; lia, hmd⟩
  · simp only [leafGoC, MachineData.noMem]
    rw [h14, h15, hsb, hS]
    exact ⟨hBr, hT4, hna, hWs, hWq, hSA⟩
  · show StackAt 0 σ.regs.rsp.toBitVec
    rw [hS]; exact hSA.guard (by lia)
  · intro m st hm hout
    exact Or.inl (tail_out hS hsv hkept hpost hsm hout)

/-! ## The arms with calls: `proj`, `two`, `let`, `type` -/

omit [XHost] in
theorem e_bounds {x : GoArgs} (himg : StoreImgOK2 x.st x.img) (hdec : (x.st.decodeE x.e).isSome = true) :
    x.e < 2 ^ 32 ∧ x.e + 3 ≤ x.img.us.length := by
  obtain ⟨-, h3, h32⟩ := ConLecheX86.Prove.Store.kid_facts2 himg hdec
  exact ⟨h32, h3⟩

omit [XHost] in
/-- The unit index of a field read `d(%r15,%rbx,4)`. -/
theorem idx_add4 {r : BitVec 64} {e : Nat} (hr : r.toNat = e) (he : e < 2 ^ 32) {d q : Nat} (hd : d < 2 ^ 32)
    (hq : d / 4 = q) : (r * 4#64 + BitVec.ofNat 64 d).toNat / 4 = e + q := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr]; simp only [BitVec.toNat_ofNat]; lia

/-- A register fact of a stepped state. -/
macro "xstf" : tactic => `(tactic| (xnormt <;> first | rfl | assumption))

set_option hygiene false in
/-- The facts and the memory form of an arm with calls (local names of the arm regions). -/
macro "arm_setup" : tactic => `(tactic| (
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, hgp, hQd, hlo32, hmd⟩ := id hargs
  obtain ⟨himg, hdec, hbok, hok, hN1, hseen, hlim⟩ := id hgp
  obtain ⟨hB, hT4, hna, hWs, hWq, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hdit hlo32 hB hT4 hna hWs hSA
  obtain ⟨he32, hix⟩ := e_bounds himg hdec
  try simp only [Handle] at hbx hdit heN he32 hix
  have hrt := t.regs.rsp.toBitVec.isLt
  have hst24 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp, hst24]; omega
  have hlo' : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp, hst24]; omega
  have hSA' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact hSA.below (n := 8) (by omega)
  have hlo16 : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hRst : RdOK (s.regs.rsp.toBitVec - 8#64) (16 + 8) := by
    have h := (hSA.guard (slack := 16) (by omega)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h
  rw [← h15] at hB
  rw [← h14] at hT4 hna
  rw [← hbp] at hWs
  rw [armMem_eq hsp, ← h14, ← h15, ← hbp]))

set_option hygiene false in
/-- A child read `movl d(%r15,%rbx,4), %edi`, closed from the unit's value `hf`
(local names of the arm regions: `hbx`, `he32`). -/
macro "uread " hf:term:max d:num q:num : tactic => `(tactic| (xnormt; first
  | exact ConLecheX86.Prove.Store.unit_val $hf (by omega)
  | (rw [hbx]; exact ConLecheX86.Prove.Store.unit_val $hf (by omega))
  | (rw [idx_add4 hbx he32 (d := $d) (q := $q) (by omega) rfl]; exact ConLecheX86.Prove.Store.unit_val $hf (by omega))
  | (simp only [hbx]; exact ConLecheX86.Prove.Store.unit_val $hf (by omega))
  | fail "UREAD"))

set_option hygiene false in
/-- The kept facts at a stepped state of an arm. -/
macro "arm_kept" : tactic => `(tactic|
  exact ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩)

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof

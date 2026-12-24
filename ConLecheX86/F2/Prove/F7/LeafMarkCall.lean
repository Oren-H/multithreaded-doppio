import ConLecheX86.F2.Prove.F7.LeafMarkProof

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F11 (KWalkCells)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

variable [XHost]

/-! ## A recursive call of an arm, once for all sites (the states are variables here) -/

/-- The memory at an arm in the arm's own registers: the return cell at `S + 8`, the saved word, the callee's
return slot at `S - 8`, the walk's cells, the frame (`S` the arm's `rsp`, `B` `r15`, `T` `r14`, `sb` the block). -/
def AMem (x : GoArgs) (R : SepProp) (ra : Int64) (S B T sb v1 : BitVec 64) (b : Blk) (c : NumSt) : SepProp :=
  ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗ memRegion (S - 8#64) 8 ∗ (GoMem x B T sb (S - 8#64) c b ∗ R)

omit [XHost] in
theorem armMem_eq {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {c : NumSt} {S : BitVec 64} (hS : S = t.regs.rsp.toBitVec - 8#64) :
    ArmMem x R ra t b c = AMem x R ra S t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec b c := by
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

theorem call_go {N : Nat} (ih : MarkMet N)
    {ι : Type} {C : Cuts ι} {N' kk : Nat} {t : MachineData} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {x : GoArgs} {R : SepProp} {ra : Int64} {S B T sb v1 : BitVec 64} {b : Blk} {c : NumSt} {q : Handle} {P : SepProp}
    (hPA : P ⊢ AMem x R ra S B T sb v1 b c)
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "leaf_mark").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S) (hB : σ.regs.r15.toBitVec = B) (hT : σ.regs.r14.toBitVec = T)
    (hsb : σ.regs.rbp.toBitVec = sb) (ht : t.regs.rsp.toBitVec = S + 8#64) (hbpt : sb = t.regs.rbp.toBitVec) (hrdi : σ.regs.rdi.toBitVec.toNat = q) (hdf : σ.df = false)
    (h14 : σ.regs.r14 = t.regs.r14) (h15 : σ.regs.r15 = t.regs.r15) (hkept : Kept t σ)
    (hal : S.toNat % 16 = 0) (hlo : x.lo.toNat + 40 ≤ S.toNat) (hSA : StackArea x.lo S)
    (hqN : q < N) (hgp : GoPre { x with e := q, c := c, b := b }) (hsm : ConLecheX86.F2.Prove.Walk.Wn.Key.Same x.c c) (hmT : x.m = true) (h8 : σ.regs.r8.toBitVec.toNat = b.c) (hb0 : 0 < b.c)
    (hBr : RdOK B (4 * x.img.us.length)) (hS4 : WrOK T 4096) (hNA : NumAcc T) (hWs : WrOK sb 4120)
    (hret : ∀ σ' b1 c1, GoPost { x with e := q, c := c, b := b } b1 c1 → σ'.regs.r8.toBitVec.toNat = b1.c →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt (MarkFin N' x R ra t) kk)) (afterCall σ σ') (Satisfies (AMem x R ra S B T sb v1 b1 c1))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q (fun a s' => Runs a s' (C.Tgt (MarkFin N' x R ra t) kk)) σ (Satisfies P) := by
  have hSn := S.isLt
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 8#64 := by rw [hS]; rfl
  have hS8 : σ.regs.get64 .rsp - 8 = S - 8#64 := hS8'
  have hSs : (S - 8#64).toNat = S.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine ConLecheX86.F2.Prove.F11.wpS_callO htgt ih (x := { x with e := q, c := c, b := b })
    (F := ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗ R)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hPA ?_
    rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [leafMarkC, GoMem, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB, hT, hsb, hS]
    unfold AMem GoMem
    xent
  ·
    show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; exact hal
  ·
    simp only [leafMarkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrdi, hqN, hgp, by rw [hS8', hSs]; lia, hmT, h8, hb0⟩
  ·
    intro σ' hres m hm
    simp only [leafMarkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hm
    obtain ⟨r, hφ, hm'⟩ := sat_open1' hm
    refine hret σ' r.1 r.2 hφ.1 hφ.2 m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm'
    rw [hB, hT, hsb] at hm'
    unfold AMem
    dsimp only [GoMem] at hm' ⊢
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := σ) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, ConLecheX86.F2.Prove.F7.IotaB.Leaf.any_absorb (ConLecheX86.F2.Prove.F7.IotaB.Leaf.any_absorb hm')⟩)))
  ·
    intro m' ra' st hw
    exact Runs.done (Or.inl (Or.inr (hw.up hS (hsb.trans hbpt) h14 h15 hkept ht (by rw [ht, BitVec.toNat_add, BitVec.toNat_ofNat]; have := hSA.2.1; lia) hsm)))
  ·
    simp only [leafMarkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB, hT, hsb, hS]
    exact ⟨hBr, hS4, hNA, hWs, hSA.below (n := 8) (by lia)⟩
  ·
    rw [hS8]
    have hg := hSA.guard (slack := 8) (by lia)
    exact ⟨hg.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hg.2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩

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

theorem tail_out {N N' : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState} {q : Handle} {b1 : Blk} {c1 : NumSt}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (hpost : ∀ b' c', GoPost { x with e := q, c := c1, b := b1 } b' c' → GoPost x b' c')
    (hsm : ConLecheX86.F2.Prove.Walk.Wn.Key.Same x.c c1) (h : MarkFin N { x with e := q, c := c1, b := b1 } R ra s st) : MarkFin N' x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : (leafMarkC N).post { x with e := q, c := c1, b := b1 } s.noMem st.data.noMem ⊢ (leafMarkC N').post x t.noMem st.data.noMem := by
    simp only [leafMarkC, MachineData.noMem]
    rw [hsp, h14, h15, hbp]
    exact Entails.sepExists_elim fun r => Entails.pure_left fun hφ =>
      Entails.sepExists_right r (SepProp.pure_intro ⟨hpost _ _ hφ.1, hφ.2⟩)
  rcases h with (⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', -⟩ | ⟨hend, hm⟩) | hX
  · refine Or.inl (Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', trivial⟩)
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
        (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh')
          (fun mm hmm => SepProp.Satisfies.mono (sepConj_mono_left hent) hmm) hh) hm
  · exact Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩)
  · exact Or.inr (LeafWay.tail (s := s) hX hsp ⟨hbx, hbp, h12, h13, h14, h15⟩ hk hsm)

theorem tail_go {N : Nat} (ih : MarkMet N)
    {ι : Type} {C : Cuts ι} {N' kk : Nat} {t σ : MachineData} {x : GoArgs} {R : SepProp} {ra : Int64} {b1 : Blk} {c1 : NumSt} {q : Handle} {P : SepProp}
    (hPA : P ⊢ ArmMem x R ra t b1 c1)
    (hS : σ.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t σ) (hrdi : σ.regs.rdi.toBitVec.toNat = q) (hdf : σ.df = false)
    (hkept : Kept t σ) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hSA : StackArea x.lo t.regs.rsp.toBitVec) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hqN : q < N) (hgp : GoPre { x with e := q, c := c1, b := b1 }) (hsm : ConLecheX86.F2.Prove.Walk.Wn.Key.Same x.c c1) (hmT : x.m = true) (h8 : σ.regs.r8.toBitVec.toNat = b1.c) (hb0 : 0 < b1.c)
    (hBr : RdOK t.regs.r15.toBitVec (4 * x.img.us.length)) (hS4 : WrOK t.regs.r14.toBitVec 4096) (hNA : NumAcc t.regs.r14.toBitVec) (hWs : WrOK t.regs.rbp.toBitVec 4120)
    (hpost : ∀ b' c', GoPost { x with e := q, c := c1, b := b1 } b' c' → GoPost x b' c') :
    ExitS (fun a s' => Runs a s' (C.Tgt (MarkFin N' x R ra t) kk)) (Kraken.Labels.label! "leaf_mark") σ (Satisfies P) := by
  have hsb := hsv.2.1
  have h14 := hsv.2.2.2.2.1
  have h15 := hsv.2.2.2.2.2
  refine exitS_tail' ih (x := { x with e := q, c := c1, b := b1 }) (R := R) (ra := ra) (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_
  ·
    refine entails_trans hPA ?_
    rw [memRegion_zero, SepProp.emp_sepConj]
    simp only [leafMarkC, ArmMem, GoMem, MachineData.noMem]
    rw [hS, h14, h15, hsb, ConLecheX86.Prove.Kept.Fresh.area_split16 (show x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat by lia)]
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
    xent
  · rw [hS]; exact hal
  · simp only [leafMarkC, MachineData.noMem]
    exact ⟨hrdi, hqN, hgp, by rw [hS]; exact hlo, hmT, h8, hb0⟩
  · simp only [leafMarkC, MachineData.noMem]
    rw [hS, h14, h15, hsb]
    exact ⟨hBr, hS4, hNA, hWs, hSA⟩
  · show StackAt 0 σ.regs.rsp.toBitVec
    rw [hS]
    have hg := hSA.guard (slack := 0) (by lia)
    exact ⟨by simpa using hg.1, by simpa using hg.2⟩
  · intro m st hm hout
    exact Or.inl (tail_out hS hsv hkept hpost hsm hout)

structure AF (N : Nat) (x : GoArgs) (t s : MachineData) : Prop where
  gp : GoPre x
  mT : x.m = true
  c0 : 0 < x.b.c
  eN : x.e < N
  e32 : x.e < 2 ^ 32
  ix : x.e + 3 ≤ x.img.us.length
  fv : x.st.hasFV x.e = true
  al : t.regs.rsp.toBitVec.toNat % 16 = 8
  al' : s.regs.rsp.toBitVec.toNat % 16 = 0
  lo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat
  lo' : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat
  sa : StackArea x.lo t.regs.rsp.toBitVec
  sa' : StackArea x.lo s.regs.rsp.toBitVec
  rst : RdOK (s.regs.rsp.toBitVec - 8#64) (16 + 8)
  B : RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
  S : WrOK s.regs.r14.toBitVec 4096
  N : NumAcc s.regs.r14.toBitVec
  W : WrOK s.regs.rbp.toBitVec 4120

theorem arm_facts {N : Nat} {x : GoArgs} {t s : MachineData} (hr : ArmRegs x t s) (hs : Static N x t) : AF N x t s := by
  obtain ⟨hsp, -, hbp, -, -, h14, h15, -, -⟩ := hr
  obtain ⟨⟨-, heN, hp, hlo, hmT, -, hc0⟩, ⟨hB, hS, hN, hWs, hSA⟩, hal, hg, hfv⟩ := hs
  dsimp only [leafMarkC, MachineData.noMem] at hB hS hN hWs hSA hlo
  obtain ⟨he32, hix⟩ := e_bounds hp.1 hp.2.1
  have hlim : x.lo.toNat + 48 ≤ x.lim.toNat := hp.2.2.2.2.2.2
  have hrt := t.regs.rsp.toBitVec.isLt
  have hs8 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have h := (hSA.guard (slack := 16) (by lia)).1
  exact ⟨hp, hmT, hc0, heN, he32, hix, hfv, hal, by lia, hlo, by lia, hSA, by rw [hsp]; exact hSA.below (n := 8) (by lia),
    by rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h,
    by rw [h15]; exact hB, by rw [h14]; exact hS, by rw [h14]; exact hN, by rw [hbp]; exact hWs⟩

omit [XHost] in
theorem popped {t s : MachineData} (h : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec := by rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem count_pos {r : BitVec 64} {n : Nat} (h : r.toNat = n) (hz : (r == 0#64) = false) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0] at h
    rw [BitVec.eq_of_toNat_eq (x := r) (y := 0#64) h] at hz; simp at hz
  · exact h0

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProof

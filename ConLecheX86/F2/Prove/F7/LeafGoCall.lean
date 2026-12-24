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
    (ws : List (BitVec 64)) : SepProp :=
  ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗
    memRegion (S - 8#64) 8 ∗ (GoMem x B T sb (S - 8#64) ws b ∗ R)

omit [XHost] in
theorem armMem_eq {x : GoArgs} {R : SepProp} {ra : Int64} {t : MachineData} {b : Blk} {ws : List (BitVec 64)}
    {S : BitVec 64} (hS : S = t.regs.rsp.toBitVec - 8#64) :
    ArmMem x R ra t b ws = AMem x R ra S t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rbp.toBitVec
      t.regs.rbx.toBitVec b ws := by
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

theorem call_go {N : Nat} (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    {ι : Type} {C : Cuts ι} {N' kk : Nat} {t : MachineData}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {σ : MachineData} {x : GoArgs} {R : SepProp} {ra : Int64} {S B T sb v1 : BitVec 64}
    {b : Blk} {ws : List (BitVec 64)} {c : Nat} {P : SepProp}
    (hPA : P ⊢ AMem x R ra S B T sb v1 b ws)
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr (Kraken.Labels.label! "leaf_go").toBitVec)
    (hS : σ.regs.rsp.toBitVec = S) (hB : σ.regs.r15.toBitVec = B) (hT : σ.regs.r14.toBitVec = T)
    (hsb : σ.regs.rbp.toBitVec = sb) (hrdi : σ.regs.rdi.toBitVec.toNat = c) (hdf : σ.df = false)
    (h14 : σ.regs.r14 = t.regs.r14) (h15 : σ.regs.r15 = t.regs.r15) (hkept : Kept t σ)
    (hal : S.toNat % 16 = 0) (hlo : x.lo.toNat + 8 ≤ S.toNat) (hSA : StackArea x.lo S)
    (hmd : x.m = false) (hcN : c < N) (himg : StoreImgOK2 x.st x.img) (hdc : (x.st.decodeE c).isSome) (hbok : BlkOK x.m b)
    (hml : ws.length = aWords) (hwb : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64) (hst : StampsLe x.gen ws)
    (hdead : DeadExcept leafKind x.gen ws) (hmemo : MemoLE x.st x.A x.m b x.gen ws c)
    (hlim : x.lo.toNat + 32 ≤ x.lim.toNat)
    (h10 : σ.regs.r10.toBitVec = x.wbase) (h11 : BitVec.setWidth 32 σ.regs.r11.toBitVec = x.gen)
    (hBr : RdOK B (4 * x.img.us.length)) (h56 : RdOK (T + 56#64) 8) (h532 : RdOK (T + 532#64) 4)
    (h928 : RdOK (T + 928#64) 8) (hW : WrOK x.wbase (8 * aWords)) (hWs : WrOK sb 4120)
    (hret : ∀ σ' b1 ws1, σ'.regs.r10 = σ.regs.r10 → σ'.regs.r11 = σ.regs.r11 → GoPost { x with e := c, mws := ws, b := b } b1 ws1 →
      wpS rest Q (fun a s' => Runs a s' (C.Tgt ((leafGoC N').Outcome 0 x R ra t) kk)) (afterCall σ σ')
        (Satisfies (AMem x R ra S B T sb v1 b1 ws1))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun a s' => Runs a s' (C.Tgt ((leafGoC N').Outcome 0 x R ra t) kk)) σ
      (Satisfies P) := by
  have hSn := S.isLt
  have hS8' : σ.regs.rsp.toBitVec - 8 = S - 8#64 := by rw [hS]; rfl
  have hS8 : σ.regs.get64 .rsp - 8 = S - 8#64 := hS8'
  have e8 : S - 8#64 = S - BitVec.ofNat 64 8 := rfl
  refine X86WP.wpS_callHe htgt ih (x := { x with e := c, mws := ws, b := b })
    (F := ((S + 8#64) ↦₆₄ ra.toBitVec) ∗ (S ↦₆₄ v1) ∗ R)
    (by decide) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hPA ?_
    rw [hS8, memRegion_zero, SepProp.emp_sepConj]
    simp only [leafGoC, GoMem, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB, hT, hsb, hS]
    unfold AMem GoMem WalkCells
    xent
  ·
    show σ.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hS]; exact hal
  ·
    simp only [leafGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrdi, hcN, himg, hdc, hbok, hml, hwb, hst, hdead, hmemo, hlim, h10, h11, hmd⟩
  ·
    intro σ' hres m hm
    simp only [leafGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hm
    obtain ⟨r, hφ, hm'⟩ := sat_open1' hm
    refine hret σ' r.1 r.2 hres.1 hres.2 hφ m ?_
    rw [hS8', memRegion_zero, SepProp.emp_sepConj] at hm'
    rw [hB, hT, hsb] at hm'
    unfold AMem
    dsimp only [GoMem] at hm' ⊢
    xsep hm'
  ·
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans (t' := σ) ⟨hends.1, hends.2.1, hends.2.2.1, hends.2.2.2.1,
      hends.2.2.2.2⟩ h14 h15 hkept, any_absorb (any_absorb hm')⟩))
  ·
    simp only [leafGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hB, hT, hsb, hS]
    exact ⟨hBr, h56, h532, h928, hW, hWs, hSA.below (n := 8) (by lia)⟩
  ·
    rw [hS8]
    have hg := hSA.guard (slack := 8) (by lia)
    exact ⟨hg.1.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hg.2.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩

/-! ## The tail call of the last child of an arm: `jmp leaf_go` with the stack back at the entry -/

/-- A tail jump to a contract, as the exit of a region: at the jump the
stack is as at the entry (`rsp` holds the return address), the assertion holds the return cell, the callee's grant,
its `pre` and the frame; every outcome of the callee is an end of the region. -/
theorem exitS_tail' {α : Type} {c : Contract α} {d : Nat} {e : Int64} (hc : c.Meets d e) {x : α}
    {R : SepProp} {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem)
    (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → c.Outcome d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h1 := SepProp.Satisfies.mono hmem hm
    have h2 := sat_split_retCell h1
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Contract.Meets.use hc hcall hargs hacc hstk fun st hst => Eventually.done _ (hout m st hm hst)

/-- **The tail call's outcome is the parent's**: the child was entered with the parent's stack pointer and
callee-saved registers (the state pointer `rbp` among them), at the parent's ghost values but for the handle, the block and the area; what the
child leaves, the parent leaves (`hpost`). -/
theorem tail_out {N N' : Nat} {x : GoArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    {c : Nat} {b1 : Blk} {ws1 : List (BitVec 64)}
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (h10 : s.regs.r10 = t.regs.r10) (h11 : s.regs.r11 = t.regs.r11)
    (hpost : ∀ b' ws', GoPost { x with e := c, mws := ws1, b := b1 } b' ws' → GoPost x b' ws')
    (h : (leafGoC N).Outcome 0 { x with e := c, mws := ws1, b := b1 } R ra s st) :
    (leafGoC N').Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hent : (leafGoC N).post { x with e := c, mws := ws1, b := b1 } s.noMem st.data.noMem ⊢
      (leafGoC N').post x t.noMem st.data.noMem := by
    simp only [leafGoC, MachineData.noMem]
    rw [hsp, h14, h15, hbp]
    exact Entails.sepExists_elim fun r => Entails.pure_left fun hφ =>
      Entails.sepExists_right r (SepProp.pure_intro (hpost _ _ hφ))
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', hres.1.trans h10, hres.2.trans h11⟩
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh)
        (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh')
          (fun mm hmm => SepProp.Satisfies.mono (sepConj_mono_left hent) hmm) hh) hm
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩

/-- **The tail call of an arm, once for all sites**: at `jmp leaf_go` the saved word is popped (`σ` has the
entry's stack pointer and callee-saved registers), `rdi` holds the child `c < N`; the child's call at the bound `N`
(the induction hypothesis) returns to the parent's caller, and its outcome is the parent's (`tail_out`). -/
theorem tail_go {N : Nat} (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    {ι : Type} {C : Cuts ι} {N' kk : Nat} {t σ : MachineData} {x : GoArgs} {R : SepProp} {ra : Int64}
    {b1 : Blk} {ws1 : List (BitVec 64)} {c : Nat} {P : SepProp}
    (hPA : P ⊢ ArmMem x R ra t b1 ws1)
    (hS : σ.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t σ)
    (hrdi : σ.regs.rdi.toBitVec.toNat = c) (hdf : σ.df = false)
    (hkept : Kept t σ) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hSA : StackArea x.lo t.regs.rsp.toBitVec)
    (hlo : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (hmd : x.m = false) (hcN : c < N) (himg : StoreImgOK2 x.st x.img) (hdc : (x.st.decodeE c).isSome) (hbok : BlkOK x.m b1)
    (hml : ws1.length = aWords) (hwb : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64) (hst : StampsLe x.gen ws1)
    (hdead : DeadExcept leafKind x.gen ws1) (hmemo : MemoLE x.st x.A x.m b1 x.gen ws1 c)
    (hlim : x.lo.toNat + 32 ≤ x.lim.toNat)
    (h10 : σ.regs.r10 = t.regs.r10) (h11 : σ.regs.r11 = t.regs.r11)
    (hr10 : t.regs.r10.toBitVec = x.wbase) (hr11 : BitVec.setWidth 32 t.regs.r11.toBitVec = x.gen)
    (hBr : RdOK t.regs.r15.toBitVec (4 * x.img.us.length)) (h56 : RdOK (t.regs.r14.toBitVec + 56#64) 8)
    (h532 : RdOK (t.regs.r14.toBitVec + 532#64) 4) (h928 : RdOK (t.regs.r14.toBitVec + 928#64) 8)
    (hW : WrOK x.wbase (8 * aWords)) (hWs : WrOK t.regs.rbp.toBitVec 4120)
    (hpost : ∀ b' ws', GoPost { x with e := c, mws := ws1, b := b1 } b' ws' → GoPost x b' ws') :
    ExitS (fun a s' => Runs a s' (C.Tgt ((leafGoC N').Outcome 0 x R ra t) kk))
      (Kraken.Labels.label! "leaf_go") σ (Satisfies P) := by
  have hsb := hsv.2.1
  have h14 := hsv.2.2.2.2.1
  have h15 := hsv.2.2.2.2.2
  refine exitS_tail' ih (x := { x with e := c, mws := ws1, b := b1 }) (R := R) (ra := ra) (by decide) ?_ ?_ hdf
    ?_ ?_ ?_ ?_
  ·
    refine entails_trans hPA ?_
    rw [memRegion_zero, SepProp.emp_sepConj]
    simp only [leafGoC, GoMem, WalkCells, ArmMem, MachineData.noMem]
    rw [hS, h14, h15, hsb, ConLecheX86.Prove.Kept.Fresh.area_split16 hlo]
    refine entails_trans (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
    xent
  · show σ.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hS]; exact hal
  · simp only [leafGoC, MachineData.noMem]
    exact ⟨hrdi, hcN, himg, hdc, hbok, hml, hwb, hst, hdead, hmemo, hlim, by rw [h10]; exact hr10,
      by rw [h11]; exact hr11, hmd⟩
  · simp only [leafGoC, MachineData.noMem]
    rw [h14, h15, hsb, hS]
    exact ⟨hBr, h56, h532, h928, hW, hWs, hSA⟩
  · show StackAt 0 σ.regs.rsp.toBitVec
    rw [hS]; exact hSA.guard (by lia)
  · intro m st hm hout
    exact Or.inl (tail_out hS hsv hkept h10 h11 hpost hout)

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

omit [XHost] in
/-- The post of the parent from the invariant after its last child. -/
theorem post_of_par {x : GoArgs} {b' : Blk} {ws' : List (BitVec 64)}
    (hpi : ParInv x.st x.A x.m x.gen x.mws x.e b' ws') (hbok : BlkOK x.m b') (hg : ConLecheX86.Prove.F7.IotaB.Leaf.Grows x.m x.b b' (Lf x.st x.e))
    (hd : Done x.A x.m b' (Lf x.st x.e)) (hl : ws'.length = aWords) (hs : StampsLe x.gen ws')
    (hde : DeadExcept leafKind x.gen ws') : GoPost x b' ws' :=
  ⟨hbok, hg, hd, hl, hs, hde, (hpi.post hd).1, (hpi.post hd).2⟩

/-- A register fact of a stepped state. -/
macro "xstf" : tactic => `(tactic| (xnormt <;> first | rfl | assumption))

set_option hygiene false in
/-- The facts and the memory form of an arm with calls (local names of the arm regions). -/
macro "arm_setup" : tactic => `(tactic| (
  obtain ⟨hargs, hacc, hal, hg, hfvT⟩ := id hstatic
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmd⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  dsimp only [MachineData.noMem] at hdit hB h56 h532 h928 hWs hSA hr10 hr11
  obtain ⟨he32, hix⟩ := e_bounds himg hdec
  try simp only [Handle] at hbx hdit heN he32 hix
  have hrt := t.regs.rsp.toBitVec.isLt
  have hst24 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp, hst24]; omega
  have hlo' : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp, hst24]; omega
  have hSA' : StackArea x.lo s.regs.rsp.toBitVec := by rw [hsp]; exact hSA.below (n := 8) (by omega)
  have hpi0 := parInv0 hmemo hml (Nat.lt_trans he32 (by omega))
  obtain ⟨hl0, hs0, hd0⟩ := wsP_ok hml hst hdead
  have h10x : s.regs.r10.toBitVec = x.wbase := by rw [h10]; exact hr10
  have hG11 : BitVec.setWidth 32 s.regs.r11.toBitVec = x.gen := by rw [h11]; exact hr11
  have hlo16 : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hRst : RdOK (s.regs.rsp.toBitVec - 8#64) (16 + 8) := by
    have h := (hSA.guard (slack := 16) (by omega)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at h
  rw [← h15] at hB
  rw [← h14] at h56 h532 h928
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

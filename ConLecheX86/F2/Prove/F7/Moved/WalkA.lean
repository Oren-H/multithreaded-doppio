import ConLecheX86.F2.Prove.F7.Moved.MoveEnds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords)

namespace ConLecheX86.F2.Prove.F7.Moved

/-- The stack's area below `r`: the return address of the call, the walk's room, the rest. -/
theorem area_walk {lo r : BitVec 64} {n : Nat} (hn : n ≤ 2048) (h : lo.toNat + 32776 ≤ r.toNat) : memRegion lo (r.toNat - lo.toNat) =
    memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - BitVec.ofNat 64 (16 * n)) (16 * n) ∗ memRegion lo ((r - 8#64 - BitVec.ofNat 64 (16 * n)).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : (r - 8#64 - BitVec.ofNat 64 (16 * n)).toNat = r.toNat - 8 - 16 * n := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [memRegion_split_below (lo := lo) (r := r) (n := 8) (by lia), show r - BitVec.ofNat 64 8 = r - 8#64 from rfl, ← e8, memRegion_split_below (lo := lo) (r := r - 8#64) (n := 16 * n) (by lia), e8, e1]

/-- The variable that a walk names is one, with a number of `mqName` or more. -/
theorem wk_var {st : Store} (hwf : st.WF) : ∀ e, LiveE st e → ∀ y x n, (wk st y e x n).x = x ∨ ∃ i T, st.viewE? (wk st y e x n).x = some (.fvar i T) := by
  have two : ∀ {r : MqW} {k : Nat → Nat → MqW} {x : Nat}, (r.x = x ∨ ∃ i T, st.viewE? r.x = some (.fvar i T)) → (∀ x n, (k x n).x = x ∨ ∃ i T, st.viewE? (k x n).x = some (.fvar i T)) →
      (andW r k).x = x ∨ ∃ i T, st.viewE? (andW r k).x = some (.fvar i T) := by
    intro r k x h1 h2
    cases hr : r.ok with
    | true =>
      rw [andW_go hr]
      rcases h2 r.x r.left with h | h
      · rw [h]; exact h1
      · exact .inr h
    | false => rw [andW_no hr]; exact h1
  refine wk_ind hwf ?_ ?_ ?_ ?_ ?_ ?_
  · intro e _ hf y x n; rw [wk_off hf]; exact .inl rfl
  · intro e a b _ _ _ hf hw ha hb y x n
    cases n with
    | zero => rw [wk_zero hf]; exact .inl rfl
    | succ n => rw [hw]; exact two (ha y x n) fun x m => hb y x m
  · intro e a b c _ _ _ _ hf hw ha hb hc y x n
    cases n with
    | zero => rw [wk_zero hf]; exact .inl rfl
    | succ n => rw [hw]; exact two (ha y x n) fun x m => two (hb y x m) fun x m => hc y x m
  · intro e a _ _ hf hw ha y x n
    cases n with
    | zero => rw [wk_zero hf]; exact .inl rfl
    | succ n => rw [hw]; exact ha y x n
  · intro e i a _ hf hv y x n
    cases n with
    | zero => rw [wk_zero hf]; exact .inl rfl
    | succ n =>
      rw [wk_fvar hf hv]
      repeat' split
      all_goals first | exact .inl rfl | exact .inr ⟨i, a, hv⟩
  · intro e _ hf hw y x n
    cases n with
    | zero => rw [wk_zero hf]; exact .inl rfl
    | succ n => rw [hw]; exact .inl rfl

/-- The variable that the look found. -/
theorem look_var {st : Store} (hwf : st.WF) {a b n : Nat} (hla : LiveE st a) (hlb : LiveE st b) (hx : (st.mqLook 0 a b n).x ≠ 0) : ∃ i T, st.viewE? (st.mqLook 0 a b n).x = some (.fvar i T) := by
  rw [look_eq] at hx ⊢
  cases hr : (wk st 0 a 0 n).ok with
  | true =>
    rw [andW_go hr] at hx ⊢
    rcases wk_var hwf b hlb 0 (wk st 0 a 0 n).x (wk st 0 a 0 n).left with h | h
    · rw [h] at hx ⊢
      exact (wk_var hwf a hla 0 0 n).resolve_left hx
    · exact h
  | false =>
    rw [andW_no hr] at hx ⊢
    exact (wk_var hwf a hla 0 0 n).resolve_left hx

variable [XHost]

/-- **The call of `mq_walk`** with the stack's area as its room. -/
theorem wpS_walkA {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {st : Store}
    {img : StoreImg2} {lo : BitVec 64} (y e x n : Nat) (hw : ∀ N, WalkRuns N (Kraken.Labels.label! "mq_walk"))
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "mq_walk" : Int64).toBitVec)
    (hmem : P ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F))
    (hok : StoreImgOK2 st img) (hl : LiveE st e) (hdi : s.regs.rdi.toBitVec.toNat = e) (hsi : s.regs.rsi.toBitVec.toNat = y) (h8 : s.regs.r8.toBitVec.toNat = x)
    (h9 : s.regs.r9.toBitVec.toNat = n) (hy : y < 2 ^ 32) (hx : x < 2 ^ 32) (hn : n ≤ 2048) (hlo : lo.toNat + 32776 ≤ s.regs.rsp.toBitVec.toNat)
    (hrd : RdOK s.regs.r15.toBitVec (4 * img.us.length)) (hwr : WrOK (s.regs.rsp.toBitVec - 32776#64) 32776)
    (hret : ∀ (ax di r8 r9 : BitVec 64) (fl : StatusFlags), WRes (wk st y e x n) ax r8 r9 →
      wpS rest Q E (mqOut s ax di r8 r9 fl) (SepProp.Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hr := s.regs.rsp.toBitVec.isLt
  refine wpS_walk (st := st) (img := img) (y := y) (e := e) (x := x) (n := n) (F := memRegion lo ((s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (16 * n)).toNat - lo.toNat) ∗ F)
    (hw (e + 1)) htgt (entails_trans hmem ?_) hok hl (Nat.lt_succ_self e) hdi hsi h8 h9 hy hx (by lia) (by lia) hrd (hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (hwr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) ?_
  · rw [area_walk hn hlo]; xent
  · intro ax di r8 r9 fl h
    have h1 := hret ax di r8 r9 fl h
    rw [area_walk hn hlo] at h1
    exact X86WP.wpS_conseq (fun m hm => by xsep hm) h1

end ConLecheX86.F2.Prove.F7.Moved

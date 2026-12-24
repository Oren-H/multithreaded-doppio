import ConLecheX86.F2.Prove.Walk.WholeCall

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap X86WP.Loop SepProp

namespace ConLecheX86.F2.Prove.Walk.Whole

variable [XHost]

theorem wpS_callHeW {α : Type} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {e : Int64}
    (htgt : ∀ m, Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} (hc : MeetsW c X d e) {x : α} {F : SepProp} (hd : 8 + d < 2 ^ 64)
    (hmem : P ⊢ memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.pre x (callEntry s 0).noMem ∗ F)))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry s 0).noMem (afterCall s s').noMem → wpS rest Q E (afterCall s s') (Satisfies
        (memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ (c.post x (callEntry s 0).noMem (afterCall s s').noMem ∗ F)))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry s ra).noMem a' s'.noMem → (s'.dmem ⊨ anyHeap ∗ F) → E a' s')
    (hway : ∀ (m : Mem 64) (ra : Int64) (st : MachineState), X x F ra (callEntry { s with dmem := m } ra) st → E st.pc st.data)
    (hacc : c.acc x (callEntry s 0).noMem) (hstk : StackAt d (s.regs.get64 .rsp - 8)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have e0 : ∀ G : SepProp, memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 (8 + d)) (8 + d) ∗ G = memRegion (s.regs.get64 .rsp - 8) 8 ∗ (memRegion (s.regs.get64 .rsp - 8 - BitVec.ofNat 64 d) d ∗ G) := fun G => by
    rw [X86WP.Mech.room_carve (s.regs.get64 .rsp) (Nat.le_refl _) hd, show 8 + d - 8 - d = 0 by omega, memRegion_zero, sepConj_emp, sepConj_assoc]
  have e1 : memRegion (s.regs.get64 .rsp - BitVec.ofNat 64 (8 + d)) (8 + d - 8 - d) ∗ F = F := by rw [show 8 + d - 8 - d = 0 by omega, memRegion_zero, emp_sepConj]
  refine wpS_callW htgt hc (D := 8 + d) (Nat.le_refl _) hd (by rw [e0]; exact hmem) hal hdf hargs (fun s' h => by rw [e0]; exact hret s' h) hend (fun m ra st h => ?_) hacc hstk
  rw [e1] at h
  exact hway m ra st h

theorem MeetsW.know {α : Type} {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} {e : Int64} (h : MeetsW c X d e) (K : α → MachineData → Prop) :
    MeetsW { c with args := fun x t => c.args x t ∧ K x t } (fun x R ra t st => X x R ra t st ∧ K x t.noMem) d e :=
  fun x R ra t hcall hargs hacc hstk => Runs.mono (h x R ra t hcall hargs.1 hacc hstk) fun _ ho => ho.imp (fun h => h) fun h => ⟨h, hargs.2⟩

omit [XHost] in
theorem grant48 (r : BitVec 64) {dd : Nat} (h : 48 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48)))))) := by
  have hr := r.isLt
  have top : ∀ (q : BitVec 64) (n : Nat), 8 ≤ n → n < 2 ^ 64 → memRegion (q - BitVec.ofNat 64 n) n = memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (n - 8)) (n - 8) := fun q n h1 h2 => by
    rw [memRegion_split_top (n := 8) h1 h2]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e : ∀ a b c : Nat, a + b = c → r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := fun a b c hc => by rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat, hc]
  rw [top r dd (by omega) hd, top _ (dd - 8) (by omega) (by omega), top _ (dd - 8 - 8) (by omega) (by omega), top _ (dd - 8 - 8 - 8) (by omega) (by omega),
    top _ (dd - 8 - 8 - 8 - 8) (by omega) (by omega), top _ (dd - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)]
  simp only [e 8 8 16 rfl, e 16 8 24 rfl, e 24 8 32 rfl, e 32 8 40 rfl, e 40 8 48 rfl]
  rw [show dd - 8 - 8 - 8 - 8 - 8 - 8 = dd - 48 by omega]

omit [XHost] in
theorem area48 {r ra ra' a b c d e : BitVec 64} {dd : Nat} (h : 48 ≤ dd) (hd : dd < 2 ^ 64) {C R : SepProp} :
    ((r - 48#64) ↦₆₄ ra') ∗ (memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) ∗ (C ∗ ((r ↦₆₄ ra) ∗ ((((r - 8#64) ↦₆₄ a) ∗ ((r - 16#64) ↦₆₄ b) ∗ ((r - 24#64) ↦₆₄ c) ∗ ((r - 32#64) ↦₆₄ d) ∗
      ((r - 40#64) ↦₆₄ e)) ∗ R)))) ⊢ (r ↦₆₄ ra) ∗ (memRegion (r - BitVec.ofNat 64 dd) dd ∗ (C ∗ R)) := by
  rw [grant48 r h hd]
  generalize memRegion (r - 48#64 - BitVec.ofNat 64 (dd - 48)) (dd - 48) = G
  have w : ∀ q v : BitVec 64, (q ↦₆₄ v) ⊢ memRegion q 8 := pointsTo64_memRegion
  refine entails_trans (sepConj_mono (w _ _) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono (w _ _) (sepConj_mono (w _ _) (sepConj_mono (w _ _)
    (sepConj_mono (w _ _) (w _ _)))))))))) (Entails.of_eq ?_)
  ac_rfl

end ConLecheX86.F2.Prove.Walk.Whole

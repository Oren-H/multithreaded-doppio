import ConLecheX86.F2.FlushCone.Cap16.PromoteGoTable2
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.F2.Store.Core2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.FlushCone.Cap16.PromoteMemoSlot

open Kraken.X64

set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (StackFit)

namespace ConLecheX86.F2.Prove.Cap16.GoOut
open_if_ns ConLecheX86.Prove.Cap16.GoOut ConLecheX86.Prove.Cap16 ConLecheX86.Prove

open ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.GoCuts ConLecheX86.F2.Prove.Cap16.GoTable

variable [XHost]

omit [XHost] in
/-- A memory that satisfies an existential satisfies it at some witness. -/
theorem satisfies_sepExists {α : Sort _} {P : α → SepProp} {m : DataMem} (h : m ⊨ ∃∗ y, P y) :
    ∃ y, m ⊨ P y := by
  obtain ⟨hp, ⟨y, hy⟩, hk⟩ := h
  exact ⟨y, hp, hy, hk⟩

/-- The cut's existentials and its pure part, opened under the two stack cells. -/
theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) := by
  intro m hm
  have e : (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) =
      ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ (A ∗ B ∗ F)) := by ac_rfl
  rw [e] at hm
  simp only [sepExists_sepConj_left] at hm
  obtain ⟨a, hm⟩ := satisfies_sepExists hm
  obtain ⟨b, hm⟩ := satisfies_sepExists hm
  obtain ⟨c, hm⟩ := satisfies_sepExists hm
  rw [sepConj_assoc] at hm
  obtain ⟨h0, hh0, hk0⟩ := hm
  rw [pure_sepConj] at hh0
  exact h a b c hh0.1 m (Satisfies.mono (Entails.of_eq (by ac_rfl)) ⟨h0, hh0.2, hk0⟩)

/-- **Behind `popq %rbx; retq`**: a state `st` whose registers are the cut's (`s`) with `rbx` and `rsp` given back, and
whose memory is the cut's, is `goBelow`'s outcome at the entry's frame. -/
theorem ret_out {V : Tables2} {n : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (hbody : BodyRegs V n x t s) (hres0 : s.regs.rax.toBitVec.toNat < 2 ^ 32) (e0 : st.regs.rax = s.regs.rax)
    (e1 : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (e2 : st.regs.rbx = t.regs.rbx)
    (e3 : st.regs.rbp = s.regs.rbp) (e4 : st.regs.r12 = s.regs.r12) (e5 : st.regs.r13 = s.regs.r13)
    (e6 : st.regs.r14 = s.regs.r14) (e7 : st.regs.r15 = s.regs.r15) (e8f : st.df = false) (ek : Kept t st)
    (hm : st.dmem ⊨ OutMem x R ra t s) : (goBelow V n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩ := id hbody
  obtain ⟨hsa, hva, harea, hsacc⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hscr, hagree, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads⟩, hdin⟩ :=
    id hargs
  have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hfit.1
  have h8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hres : st.regs.rax.toBitVec.toNat < 2 ^ 32 := by rw [e0]; exact hres0
  have hrsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e8 : s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  simp only [OutMem, hrsp', e8] at hm
  simp only [GoDone, sepExists_sepConj_left, sepExists_sepConj_right] at hm
  obtain ⟨st', hm⟩ := satisfies_sepExists hm
  obtain ⟨img', hm⟩ := satisfies_sepExists hm
  obtain ⟨vi', hm⟩ := satisfies_sepExists hm
  refine Or.inl ⟨rfl, ⟨e1, e8f, ⟨e2, e3.trans hbp, e4.trans h12, e5.trans h13, e6.trans h14, e7.trans h15⟩, ?_⟩, ek, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [goBelow, goC, e0, memRegion_zero, SepProp.emp_sepConj, sepExists_sepConj_left,
    sepExists_sepConj_right]
  refine SepProp.Satisfies.mono ?_ hm
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' ?_))
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 8 := by
    rw [hrsp]
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hsn : (s.regs.rsp.toBitVec + 8#64).toNat = s.regs.rsp.toBitVec.toNat + 8 := by
    rw [hrsp]
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hjoin : memRegion x.lo ((s.regs.rsp.toBitVec + 8#64).toNat - x.lo.toNat)
      = memRegion s.regs.rsp.toBitVec 8 ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) := by
    rw [memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec + 8#64) (n := 8) (by omega), e8,
      show (s.regs.rsp.toBitVec + 8#64).toNat - 8 = s.regs.rsp.toBitVec.toNat by omega]
  rw [hrsp', e8]
  refine Entails.trans (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _))) ?_
  simp only [GoArgs.cells, hjoin]
  xent

/-- **The region of `ret`**: `popq %rbx; retq` from the cut's registers and memory. -/
theorem r_ret (V : Tables2) (n nw : Nat) (L : LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .ret := by
  xenter hk
  obtain ⟨hbody, hres⟩ := id hpre
  obtain ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩ := id hbody
  obtain ⟨hsa, hva, harea, hsacc⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hscr, hagree, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads⟩, hdin⟩ :=
    id hargs
  have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hfit.1
  have h8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hat : StackAt 8 t.regs.rsp.toBitVec := harea.guard h8
  have hrd1 : RdOK s.regs.rsp.toBitVec 16 := by rw [hrsp]; exact hat.1
  have hrsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e8 : s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp', BitVec.add_assoc]; rfl
  simp only [OutMem, hrsp', e8]
  xrun hk
  xend
  exact ret_out hbody hres rfl e16 rfl rfl rfl rfl rfl rfl hdf hkept (by simp only [OutMem, hrsp', e8]; exact hm)

/-- **The run from `ret`** at a state that satisfies the cut, in the form in which `out` runs into it. -/
theorem ret_at {V : Tables2} {n nw : Nat} {L : LoopCuts V} {k : Nat} (hk : XInfixAt GoTable.code k) {x : GoArgs V}
    {R : SepProp} {ra : Int64} {t st : MachineData} (hbody : BodyRegs V n x t st)
    (hres : st.regs.rax.toBitVec.toNat < 2 ^ 32) (hm : st.dmem ⊨ OutMem x R ra t st) :
    Runs (Kraken.Labels.label! "cap_promote_go__ret") st
      ((cuts V n nw L x R ra t).Tgt ((goBelow V n).Outcome 0 x R ra t) (GoCut.meas nw GoCut.out)) :=
  r_ret V n nw L hk x R ra t st ⟨hbody, hres⟩ st.dmem hm

set_option maxHeartbeats 4000000 in
/-- **The region of `out` over the memo's family**: the slot of the handle takes the key, the generation and the
result; the block then runs into `ret` (`ret_at`). -/
theorem r_out_mem (W : Tables2) (src : Store) (gen : BitVec 32) (wb : BitVec 64) (n nw : Nat)
    (L : LoopCuts (memT W src gen wb)) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs (memT W src gen wb)) (hsrc : x.src = src) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts (memT W src gen wb) n nw L x R ra t).Region ((goBelow (memT W src gen wb) n).Outcome 0 x R ra t) .out := by
  xenter hk
  obtain ⟨hbody, hres, hrbx⟩ := id hpre
  obtain ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩ := id hbody
  obtain ⟨hsa, hva, harea, hsacc⟩ := id hacc
  obtain ⟨⟨hio, hvok, hwf, hsb, hlit, hscr, hagree, hlimsb, hdi32, hsbdi, hditop, hnode, hfit, hpads⟩, hdin⟩ :=
    id hargs
  have hslack : x.lo.toNat + 1048576 ≤ x.lim.toNat := hfit.1
  have h8 : x.lo.toNat + 8 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hat : StackAt 8 t.regs.rsp.toBitVec := harea.guard h8
  have hrd1 : RdOK s.regs.rsp.toBitVec 16 := by rw [hrsp]; exact hat.1
  have hrsp' : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e8 : s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e16 : s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hrsp', BitVec.add_assoc]; rfl
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsa.1
  have hA := promoSlot_addr wb s.regs.rbx.toBitVec
  have hrA := promoSlot_acc hva.2 hA
  simp only [OutMem, GoDone]
  rw [← h14, ← h15]
  refine wpS_open3 (fun st' img' vi' hφ => ?_)
  obtain ⟨vi', ws⟩ := vi'
  obtain ⟨hP, hok', hvok', hva', hgr', hlr', hsc', hsag', hdecl', hnw', hcz', hpz'⟩ := hφ
  have hlen : ws.length = aWords := hvok'.2.1
  simp only [GoArgs.cells, hrsp', e8]
  obtain ⟨A, hAe⟩ : ∃ A, wb + ((11400714819323198485#64 * s.regs.rbx.toBitVec) >>> 44 &&&
    18446744073709551600#64) + 14680064#64 = A := ⟨_, rfl⟩
  have hX : wb + ((11400714819323198485#64 * s.regs.rbx.toBitVec) >>> 44 &&&
    18446744073709551600#64) = A - 14680064#64 := by
    rw [← hAe, BitVec.add_sub_cancel]
  rw [hAe] at hrA hA
  rw [memT_slot W src gen wb _ vi' hlen hA]
  have hent : PromoEnt src st' s.regs.rbx.toBitVec (BitVec.setWidth 32 s.regs.rax.toBitVec) := by
    have e : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = s.regs.rax.toBitVec.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hres]
    refine Promoted.ent (st := x.st) (sb := x.sb) ?_
    have hP' := hP
    rw [hsrc] at hP'
    rw [e, hrbx]; exact hP'
  have hput := memT_put hvok' hent
  have hback := memT_slot_put W src gen wb s.regs.r14.toBitVec vi' hlen hA (BitVec.setWidth 32 s.regs.rax.toBitVec)
  generalize promoSlot s.regs.rbx.toBitVec = j at hput hback ⊢
  xrun hk
  rw [hX]
  xrun hk
  intro m hm
  show Runs _ _ _
  refine ret_at hk ?_ ?_ ?_
  · exact ⟨hrsp, hbp, h12, h13, h14, h15, hdf, hkept, hal, hargs, hacc, hrR, hg⟩
  · exact hres
  simp only [OutMem, GoDone]
  rw [← h14, ← h15]
  have hm2 := Satisfies.mono (Q := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      (x.cells s.regs.r15.toBitVec s.regs.r14.toBitVec img'
        (vi', wPut ws j s.regs.rbx.toBitVec gen (BitVec.setWidth 32 s.regs.rax.toBitVec))
        (t.regs.rsp.toBitVec - 8#64) ∗ R)) (by
      simp only [GoArgs.cells, hrsp', e8]
      rw [← hback]
      xent) hm
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm2
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right
    (vi', wPut ws j s.regs.rbx.toBitVec gen (BitVec.setWidth 32 s.regs.rax.toBitVec)) ?_))
  exact Entails.pure_right ⟨hP, hok', hput, hva', hgr', hlr', hsc', hsag', hdecl', hnw', hcz', hpz'⟩ (Entails.refl _)

/-- **The region of `out`**: the contract's tie says that the family keeps the memo of the store the call reads. -/
theorem r_out (V : Tables2) (n nw : Nat) (L : LoopCuts V) {k : Nat} (hk : XInfixAt GoTable.code k)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V n nw L x R ra t).Region ((goBelow V n).Outcome 0 x R ra t) .out := by
  intro s hp
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨⟨-, -, -, ⟨-, W, src, gen, wb, hV, hs⟩, -⟩, -⟩, -⟩ := id hp.1
  subst hV
  exact r_out_mem W src gen wb n nw L hk x hs R ra t s hp

end ConLecheX86.F2.Prove.Cap16.GoOut

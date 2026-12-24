import X86WP.Mech.CallRoom
import X86WP.Heap.Extra
import X86WP.Loop.Tactic

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open Kraken.Stack (Owned)
open Kraken.X64.Stack Kraken.X64.SysV
open Std Std.ExtHashMap

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- The contract of a local procedure, with a ghost value `x` at the entry and `y` at the return. -/
structure Proc (α β : Type) where
  need : α → Nat
  mem : α → SepProp
  args : α → MachineData → Prop
  res : α → β → MachineData → MachineData → Prop
  out : α → β → SepProp

variable {α β : Type}

/-- The registers that every local procedure keeps. -/
def KeepB (t s : MachineData) : Prop := s.regs.rbx = t.regs.rbx ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15

/-- The return of a run entered in `t`. -/
def Proc.Out (c : Proc α β) (x : α) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = ra ∧ st.data.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 ∧ st.data.df = false ∧ KeepB t st.data ∧
    ∃ y, c.res x y t.noMem st.data.noMem ∧ st.data.dmem ⊨ memRegion lo ((t.regs.rsp.toBitVec + 8#64).toNat - lo.toNat) ∗ (c.out x y ∗ R)

/-- The code at `e` meets the contract. -/
def Proc.Meets [XHost] (c : Proc α β) (e : Int64) : Prop :=
  ∀ (x : α) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData), t.df = false → StackArea lo t.regs.rsp.toBitVec → lo.toNat + c.need x ≤ t.regs.rsp.toBitVec.toNat →
    t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64 → c.args x t.noMem →
    (t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.mem x ∗ R))) → Runs e t (c.Out x lo R ra t)

/-- The area below `r` with the cell at `r`. -/
theorem area_up {lo r : BitVec 64} (h : lo.toNat ≤ r.toNat) (hr : r.toNat + 8 < 2 ^ 64) :
    memRegion lo ((r + 8#64).toNat - lo.toNat) = memRegion lo (r.toNat - lo.toNat) ∗ memRegion r 8 := by
  have e : (r + 8#64).toNat = r.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e, show r.toNat + 8 - lo.toNat = (r.toNat - lo.toNat) + 8 by lia, memRegion_split lo _ _ (by lia)]
  congr 1
  congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- The state after a call from `s` that came back in `s'`. -/
def afterP (s s' : MachineData) : MachineData :=
  { s' with
    regs := { s'.regs with rbx := s.regs.rbx, rsp := s.regs.rsp, rbp := s.regs.rbp, r14 := s.regs.r14, r15 := s.regs.r15 }
    df := false }

theorem afterP_eq {s s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp) (hdf : s'.df = false) (hk : KeepB s s') : afterP s s' = s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hk
  cases s' with
  | mk regs zmms status df dmem =>
    cases regs
    simp only at h1 h2 h3 h4 hrsp hdf
    simp only [afterP, ← h1, ← h2, ← h3, ← h4, ← hrsp, hdf]

variable [XHost]

/-- **A call of a local procedure.** -/
theorem wpS_callP {aw : Width} {l : String} {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {c : Proc α β}
    (hc : c.Meets (Kraken.Labels.label! l)) (x : α) (lo : BitVec 64)
    (hmem : P ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.mem x ∗ F)) (hdf : s.df = false) (har : StackArea lo (s.regs.rsp.toBitVec - 8#64))
    (hneed : lo.toNat + c.need x + 8 ≤ s.regs.rsp.toBitVec.toNat) (hargs : c.args x (callEntry s 0).noMem)
    (hret : ∀ (y : β) (s' : MachineData), c.res x y (callEntry s 0).noMem (afterP s s').noMem →
      wpS rest Q E (afterP s s') (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.out x y ∗ F)))) :
    wpS (.instr (.regular aw .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))) :: rest) Q E s (Satisfies P) := by
  intro m hm
  apply Program.wpC_cons
  intro k hk
  have hs := s.regs.rsp.toBitVec.isLt
  have e8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have eb : s.regs.rsp.toBitVec - 8#64 + 8#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hcut := area_up (lo := lo) (r := s.regs.rsp.toBitVec - 8#64) (by lia) (by lia)
  rw [eb] at hcut
  have h1 : m ⊨ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ (c.mem x ∗ F)) := by
    refine Satisfies.mono ?_ hm
    refine entails_trans hmem ?_
    rw [hcut]; xent
  have hown := sat_split_region (by decide) h1
  have hw : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have := (har.guard (slack := 0) (by lia)).2
    simpa using this
  have h := call_step (p := [Kraken.Directive.instr (.regular aw .W64 (.call (.rel (.sub (.label l) .after_current_instruction))))]) (i := 0) hk rfl
    (s := { s with dmem := m }) (tgt_label (s := s) (M := Satisfies P) m hm _) (F := Satisfies (memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ (c.mem x ∗ F))) hown hw
    (post := fun st => (st.pc = Host.addrOf (k + 1) ∧ Program.wpC rest Q E st.data) ∨ E st.pc st.data) ?_
  · simpa using h
  rw [Int64.ofBitVec_toBitVec]
  have hra : Host.addrOf (k + 0 + 1) = Host.addrOf (k + 1) := rfl
  rw [hra]
  generalize Host.addrOf (k + 1) = ra
  have hsp : (callEntry { s with dmem := m } ra).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := callEntry_rsp _ _
  have hmm : (callEntry { s with dmem := m } ra).dmem ⊨ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ ra.toBitVec) ∗ (memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ (c.mem x ∗ F)) := by
    refine sat_join_retCell ?_
    obtain ⟨bs, hbs, hb⟩ := Owned.elim hown
    exact Mem.storeInt_sep _ 8 bs _ _ ⟨hb, hbs⟩ _
  refine Runs.mono (hc x lo F ra (callEntry { s with dmem := m } ra) hdf (by rw [hsp]; exact har) (by rw [hsp]; lia) (by rw [hsp]; lia) hargs (by rw [hsp]; exact hmm)) ?_
  rintro st ⟨hpc, hrsp, hdf', hk', y, hres, hmem'⟩
  refine Or.inl ⟨hpc, ?_⟩
  rw [hsp, eb] at hrsp hmem'
  have hrsp' : st.data.regs.rsp = s.regs.rsp := UInt64.toBitVec_inj.mp hrsp
  have he : afterP s st.data = st.data := afterP_eq hrsp' hdf' hk'
  have := hret y st.data (by rw [he]; exact hres) st.data.dmem hmem'
  rw [he] at this
  exact this

omit [XHost] in
/-- **A return of a local procedure.** -/
theorem Proc.out_ret {c : Proc α β} {x : α} {lo : BitVec 64} {R : SepProp} {ra : Int64} {t st : MachineData} (y : β) (hlo : lo.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (hr : t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hk : KeepB t st)
    (hres : c.res x y t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.out x y ∗ R))) : c.Out x lo R ra t ⟨st, ra⟩ := by
  refine ⟨rfl, hrsp, hdf, hk, y, hres, ?_⟩
  rw [area_up hlo hr]
  refine Satisfies.mono ?_ hm
  refine entails_trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
  xent

end ConLecheX86.F2.Prove.Lvl.Nf

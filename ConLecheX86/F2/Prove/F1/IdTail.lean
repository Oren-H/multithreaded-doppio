import ConLecheX86.F2.Prove.F1.MaskMode
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.Prove.Env.InstallCv
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells MaskCells xmB lmB IdAcc NamAcc MapImg)
open ConLecheX86.F2.Prove.F1.Masks (disp_wr wr_disp under_wr wr_under)

namespace ConLecheX86.F2.Prove.F1.IdTail

/-! ## `pa_gap` -/

def gap : Program := ⸨prog|
pa_gap:
  movl $1, 3696(%r14)
  retq⸩

variable [XHost]

/-- **`pa_gap`** with the id `x.1`: the word `S_GAPS` is 1 behind it. It returns always. -/
def gapC : Contract (Nat × BitVec 32) where
  pre x t := (t.regs.r14.toBitVec + 3696#64) ↦₃₂ x.2
  args x t := t.regs.rcx.toBitVec.toNat = x.1
  post _ t _ := (t.regs.r14.toBitVec + 3696#64) ↦₃₂ 1#32
  ends _ _ _ _ := False
  acc _ t := WrOK (t.regs.r14.toBitVec + 3696#64) 4

def gapCuts (x : Nat × BitVec 32) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "pa_gap"
  pre _ s := s.regs = t.regs ∧ s.df = false ∧ Kept t s ∧ gapC.args x t ∧ gapC.acc x t ∧ StackAt 0 t.regs.rsp.toBitVec
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.r14.toBitVec + 3696#64) ↦₃₂ x.2) ∗ R)
  meas _ _ := 0

theorem r_gap {k : Nat} (hk : XInfixAt gap k) (x : Nat × BitVec 32) (R : SepProp) (ra : Int64) (t : MachineData) : (gapCuts x R ra t).Region (gapC.Outcome 0 x R ra t) () := by
  xenter hk
  obtain ⟨hregs, hdf, hkept, hcx, hw, hstk⟩ := hpre
  have hr := hstk.1
  simp only [gapC] at hcx hw
  rw [← hregs] at hcx hw hr ⊢
  simp only [BitVec.sub_zero, Nat.zero_add] at hr
  have hsv : Kraken.X64.SysV.SavedRegs t s := ⟨congrArg Reg64s.rbx hregs, congrArg Reg64s.rbp hregs, congrArg Reg64s.r12 hregs, congrArg Reg64s.r13 hregs, congrArg Reg64s.r14 hregs,
    congrArg Reg64s.r15 hregs⟩
  have hrsp : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hregs]
  xrun hk
  xend
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsv, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj, ← hregs]
  refine Satisfies.mono ?_ hm
  refine entails_trans ?_ (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec))
  simp only [gapC, MachineData.noMem]
  rw [← hregs]
  xent

/-- **`pa_gap` meets its contract.** -/
theorem gap_meets {k : Nat} (hk : XInfixAt gap k) : gapC.Meets 0 (Kraken.Labels.label! "pa_gap") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨-, hdf, -⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  exact (gapCuts x R ra t).runs_label (post := gapC.Outcome 0 x R ra t) (fun _ => r_gap hk x R ra t) () rfl ⟨rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk⟩ hmem

/-! ## The kinds, the four ends -/

inductive Kind
  | name
  | level
  | expr

/-- The end of a name's applier. -/
def tailName : Program := ⸨prog|
  movq 1024(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  cmpq 1048(%r14), %rcx
  jne pa_gap
  addq $1, 1048(%r14)
  retq⸩

def tailExpr (l : String) : Program := ⸨prog|
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae ❰l❱
  movl 4032(%r14), %r8d
  movl %r8d, -536868800(%rdx,%rcx,4)⸩

/-- The same for a bound variable or a literal: no level name, the mask 0. -/
def tailLeaf (l : String) : Program := ⸨prog|
  movq 1040(%r14), %rdx
  cmpq 4048(%r14), %rcx
  jae ❰l❱
  movl $0, -536868800(%rdx,%rcx,4)⸩

/-- The end of an expression's applier, from the label on: a block of its own in the applier's code. -/
def halfExpr (l : String) : Program := ⸨prog|
❰l❱:
  movl %eax, (%rdx,%rcx,4)
  cmpq 1064(%r14), %rcx
  jne pa_gap
  addq $1, 1064(%r14)
  retq⸩

/-- The end of a level's applier, up to the mask's store, which an id from `2 ^ 17` on jumps over, to the label `l`. -/
def tailLevel (l : String) : Program := ⸨prog|
  movq 1032(%r14), %rdx
  movl %eax, (%rdx,%rcx,4)
  cmpq $131072, %rcx
  jae ❰l❱
  movl 4032(%r14), %r8d
  movl %r8d, 57741376(%r14,%rcx,4)⸩

/-- The end of a level's applier, from the label on: a block of its own in the applier's code. -/
def halfLevel (l : String) : Program := ⸨prog|
❰l❱:
  cmpq 1056(%r14), %rcx
  jne pa_gap
  addq $1, 1056(%r14)
  retq⸩

/-- The kind's map. -/
def Kind.map : Kind → IdImg → MapImg
  | .name, m => m.nm
  | .level, m => m.lv
  | .expr, m => m.ex

/-- The kind's counter. -/
def Kind.cnt : Kind → IdImg → Nat
  | .name, m => m.nn
  | .level, m => m.nl
  | .expr, m => m.ne

/-- No id of a kind from here on has a mask. -/
def Kind.mlim : Kind → Nat
  | .name => 0
  | .level => 2 ^ 17
  | .expr => 2 ^ 28

/-- The maps with `v` at the kind's id `i`, its mask `k` (names have none; the levels from `2 ^ 17` on neither: the list of masks ends there), the counter `n`. -/
def Kind.bind : Kind → IdImg → Nat → BitVec 32 → Nat → BitVec 32 → IdImg
  | .name, m, i, v, n, _ => { m with nm := ⟨m.nm.base, m.nm.cells.set i v⟩, nn := n }
  | .level, m, i, v, n, k => { m with lv := ⟨m.lv.base, m.lv.cells.set i v⟩, nl := n, lvm := m.lvm.set i k }
  | .expr, m, i, v, n, k => { m with ex := ⟨m.ex.base, m.ex.cells.set i v⟩, ne := n, exm := m.exm.set i k }

/-- The state at the applier's return, from the state `s` at the end's first instruction. -/
structure Back (s st : MachineData) : Prop where
  rsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64
  saved : Kraken.X64.SysV.SavedRegs s st
  df : st.df = false
  kept : Kept s st

def EndOK (κ : Kind) (P : Program) (Q : (MachineState → Prop) → MachineData → Prop) (mask : IdImg → Nat → BitVec 32 → BitVec 32) : Prop :=
  ∀ {T : MachineState → Prop} {s : MachineData} {ids : IdImg} {g k : BitVec 32} {i : Nat} {ra : Int64} {F : SepProp}, s.regs.rcx.toBitVec.toNat = i → i < ids.cap →
    ids.cap ≤ (κ.map ids).cells.length → ids.cap ≤ 2 ^ 32 → κ.cnt ids < 2 ^ 64 → (ids.exm.length = ids.xl ∧ ids.xl ≤ 2 ^ 28) → ids.lvm.length = 2 ^ 17 →
    WrOK s.regs.r14.toBitVec 4096 → IdAcc ids → NamAcc s.regs.r14.toBitVec → s.regs.rsp.toBitVec.toNat % 16 = 8 → s.df = false → StackAt 0 s.regs.rsp.toBitVec →
    (i = κ.cnt ids → ∀ st, Back s st → st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗
      IdCells s.regs.r14.toBitVec (κ.bind ids i (BitVec.setWidth 32 s.regs.rax.toBitVec) (κ.cnt ids + 1) (mask ids i k)) ∗
      ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗ ((s.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ F → T ⟨st, ra⟩) →
    (i ≠ κ.cnt ids → ∀ st, Back s st → st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗
      IdCells s.regs.r14.toBitVec (κ.bind ids i (BitVec.setWidth 32 s.regs.rax.toBitVec) (κ.cnt ids) (mask ids i k)) ∗
      ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ 1#32) ∗ ((s.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ F → T ⟨st, ra⟩) →
    wpS P (Q T) (fun a s' => Runs a s' T) s (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ IdCells s.regs.r14.toBitVec ids ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗
      ((s.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ F))

theorem end_name (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (Q : (MachineState → Prop) → MachineData → Prop) : EndOK .name tailName Q fun _ _ k => k := by
  intro T s ids g k i ra F hcx hic hle hcap hn hpk hlm hS hia hna hal hdf hstk hup hgp
  have hr := hstk.1
  simp only [BitVec.sub_zero, Nat.zero_add] at hr
  obtain ⟨w1, w2, w3, -⟩ := hia
  obtain ⟨n1, n3⟩ := hna
  have hwg : WrOK (s.regs.r14.toBitVec + 3696#64) 4 := hS.within (by rw [show s.regs.r14.toBitVec + 3696#64 - s.regs.r14.toBitVec = 3696#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hi := Nat.lt_of_lt_of_le hic hle
  have hi32 : i < 2 ^ 32 := Nat.lt_of_lt_of_le hic hcap
  have ix : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = i := by rw [BitVec.toNat_mul, hcx, BitVec.toNat_ofNat]; lia
  simp only [Kind.map, Kind.cnt] at hi hle hn hup hgp
  have hi' := hi
  have hic' := hic
  rw [← hcx] at hi' hic'
  simp only [tailName, IdCells, MaskCells]
  xstep 4
  ·
    have hc := ‹(s.regs.rcx.toBitVec == BitVec.ofNat 64 ids.nn) = false›
    have hne : i ≠ ids.nn := fun e => by
      rw [BitVec.eq_of_toNat_eq (x := s.regs.rcx.toBitVec) (y := BitVec.ofNat 64 ids.nn) (by rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, e]), beq_self_eq_true] at hc; cases hc
    rw [ix]
    refine ConLecheX86.Prove.Env.InstallCv.exit_tail hgap (x := (i, g)) (ra := ra)
      (R := IdCells s.regs.r14.toBitVec (Kind.bind .name ids i (BitVec.setWidth 32 s.regs.rax.toBitVec) ids.nn k) ∗ ((s.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ F) (by decide) ?_ hal hdf hcx hwg hstk ?_
    · intro m hm
      rw [memRegion_zero, emp_sepConj]
      simp only [gapC, Kind.bind, IdCells, MaskCells]
      exact Satisfies.mono (by xent) hm
    · rintro m st - (⟨hpc, ⟨hrsp, hdf', hsv, hm'⟩, hk', -⟩ | ⟨hf, -⟩)
      · have h2 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by decide) h) hm')
        obtain ⟨st, pc⟩ := st
        dsimp only at hpc
        subst hpc
        refine hgp hne st ⟨hrsp, hsv, hdf', hk'⟩ (Satisfies.mono ?_ h2)
        rw [memRegion_zero, emp_sepConj]
        simp only [gapC]
        xent
      · exact hf.elim
  ·
    have hc := ‹s.regs.rcx.toBitVec = BitVec.ofNat 64 ids.nn›
    have he : i = ids.nn := by rw [← hcx, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rw [ix]
    xstep 2
    intro m hm
    refine Runs.done (hup he _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ (Satisfies.mono ?_ hm))
    refine entails_trans ?_ (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec))
    simp only [Kind.bind, IdCells, MaskCells]
    rw [BitVec.ofNat_add]
    xent

/-- **The level's end from the label on**, over the maps `ids` in which the id is bound already: the counter, or `S_GAPS`. -/
theorem half_runs (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (l : String) {Q : MachineData → Prop} {T : MachineState → Prop} {s : MachineData} {ids : IdImg} {g : BitVec 32} {i : Nat}
    {ra : Int64} {F : SepProp} (hcx : s.regs.rcx.toBitVec.toNat = i) (hn : ids.nl < 2 ^ 64) (hS : WrOK s.regs.r14.toBitVec 4096) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false)
    (hstk : StackAt 0 s.regs.rsp.toBitVec)
    (hup : i = ids.nl → ∀ st, Back s st → st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ IdCells s.regs.r14.toBitVec { ids with nl := ids.nl + 1 } ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗ F →
      T ⟨st, ra⟩)
    (hgp : i ≠ ids.nl → ∀ st, Back s st → st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ IdCells s.regs.r14.toBitVec ids ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ 1#32) ∗ F → T ⟨st, ra⟩) :
    wpS (halfLevel l) Q (fun a s' => Runs a s' T) s (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ IdCells s.regs.r14.toBitVec ids ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗ F)) := by
  have hr := hstk.1
  simp only [BitVec.sub_zero, Nat.zero_add] at hr
  have hwg : WrOK (s.regs.r14.toBitVec + 3696#64) 4 := hS.within (by rw [show s.regs.r14.toBitVec + 3696#64 - s.regs.r14.toBitVec = 3696#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  simp only [halfLevel, IdCells, MaskCells]
  xstep 3
  ·
    have hc := ‹(s.regs.rcx.toBitVec == BitVec.ofNat 64 ids.nl) = false›
    have hne : i ≠ ids.nl := fun e => by
      rw [BitVec.eq_of_toNat_eq (x := s.regs.rcx.toBitVec) (y := BitVec.ofNat 64 ids.nl) (by rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, e]), beq_self_eq_true] at hc; cases hc
    refine ConLecheX86.Prove.Env.InstallCv.exit_tail hgap (x := (i, g)) (ra := ra) (R := IdCells s.regs.r14.toBitVec ids ∗ F) (by decide) ?_ hal hdf hcx hwg hstk ?_
    · intro m hm
      rw [memRegion_zero, emp_sepConj]
      simp only [gapC, IdCells, MaskCells]
      exact Satisfies.mono (by xent) hm
    · rintro m st - (⟨hpc, ⟨hrsp, hdf', hsv, hm'⟩, hk', -⟩ | ⟨hf, -⟩)
      · have h2 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by decide) h) hm')
        obtain ⟨st, pc⟩ := st
        dsimp only at hpc
        subst hpc
        refine hgp hne st ⟨hrsp, hsv, hdf', hk'⟩ (Satisfies.mono ?_ h2)
        rw [memRegion_zero, emp_sepConj]
        simp only [gapC]
        xent
      · exact hf.elim
  ·
    have hc := ‹s.regs.rcx.toBitVec = BitVec.ofNat 64 ids.nl›
    have he : i = ids.nl := by rw [← hcx, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    xstep 2
    intro m hm
    refine Runs.done (hup he _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ (Satisfies.mono ?_ hm))
    refine entails_trans ?_ (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec))
    simp only [IdCells, MaskCells]
    rw [BitVec.ofNat_add]
    xent

/-- **The expression's end from the label on**, over the maps `ids` whose mask is written already: the handle, the counter, or `S_GAPS`. `rdx`: the map's base. -/
theorem halfExpr_runs (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) (l : String) {Q : MachineData → Prop} {T : MachineState → Prop} {s : MachineData} {ids : IdImg} {g : BitVec 32} {i : Nat}
    {ra : Int64} {F : SepProp} (hcx : s.regs.rcx.toBitVec.toNat = i) (hdx : s.regs.rdx.toBitVec = ids.ex.base) (hic : i < ids.cap) (hle : ids.cap ≤ ids.ex.cells.length) (hcap : ids.cap ≤ 2 ^ 32)
    (hw : WrOK ids.ex.base (4 * ids.cap)) (hn : ids.ne < 2 ^ 64) (hS : WrOK s.regs.r14.toBitVec 4096) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false)
    (hstk : StackAt 0 s.regs.rsp.toBitVec)
    (hup : i = ids.ne → ∀ st, Back s st → st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ IdCells s.regs.r14.toBitVec { ids with ex := ⟨ids.ex.base, ids.ex.cells.set i (BitVec.setWidth 32 s.regs.rax.toBitVec)⟩, ne := ids.ne + 1 } ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗ F →
      T ⟨st, ra⟩)
    (hgp : i ≠ ids.ne → ∀ st, Back s st → st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗
      IdCells s.regs.r14.toBitVec { ids with ex := ⟨ids.ex.base, ids.ex.cells.set i (BitVec.setWidth 32 s.regs.rax.toBitVec)⟩ } ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ 1#32) ∗ F → T ⟨st, ra⟩) :
    wpS (halfExpr l) Q (fun a s' => Runs a s' T) s (Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ IdCells s.regs.r14.toBitVec ids ∗ ((s.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗ F)) := by
  obtain ⟨nm, lv, ⟨eb, ec⟩, nn, nl, ne, cap, exm, lvm, tab, xl⟩ := ids
  dsimp only at hdx hic hle hcap hw hn hup hgp ⊢
  subst hdx
  have hr := hstk.1
  simp only [BitVec.sub_zero, Nat.zero_add] at hr
  have hwg : WrOK (s.regs.r14.toBitVec + 3696#64) 4 := hS.within (by rw [show s.regs.r14.toBitVec + 3696#64 - s.regs.r14.toBitVec = 3696#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  have hi := Nat.lt_of_lt_of_le hic hle
  have hi32 : i < 2 ^ 32 := Nat.lt_of_lt_of_le hic hcap
  have ix : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = i := by rw [BitVec.toNat_mul, hcx, BitVec.toNat_ofNat]; lia
  have hi' := hi
  have hic' := hic
  rw [← hcx] at hi' hic'
  simp only [halfExpr, IdCells, MaskCells]
  xstep 4
  ·
    have hc := ‹(s.regs.rcx.toBitVec == BitVec.ofNat 64 ne) = false›
    rw [ix]
    have hne : i ≠ ne := fun e => by
      rw [BitVec.eq_of_toNat_eq (x := s.regs.rcx.toBitVec) (y := BitVec.ofNat 64 ne) (by rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, e]), beq_self_eq_true] at hc; cases hc
    refine ConLecheX86.Prove.Env.InstallCv.exit_tail hgap (x := (i, g)) (ra := ra) (R := IdCells s.regs.r14.toBitVec ⟨nm, lv, ⟨s.regs.rdx.toBitVec, ec.set i (BitVec.setWidth 32 s.regs.rax.toBitVec)⟩, nn, nl, ne, cap, exm, lvm, tab, xl⟩ ∗ F) (by decide) ?_ hal hdf hcx hwg hstk ?_
    · intro m hm
      rw [memRegion_zero, emp_sepConj]
      simp only [gapC, IdCells, MaskCells]
      exact Satisfies.mono (by xent) hm
    · rintro m st - (⟨hpc, ⟨hrsp, hdf', hsv, hm'⟩, hk', -⟩ | ⟨hf, -⟩)
      · have h2 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by decide) h) hm')
        obtain ⟨st, pc⟩ := st
        dsimp only at hpc
        subst hpc
        refine hgp hne st ⟨hrsp, hsv, hdf', hk'⟩ (Satisfies.mono ?_ h2)
        rw [memRegion_zero, emp_sepConj]
        simp only [gapC]
        xent
      · exact hf.elim
  ·
    have hc := ‹s.regs.rcx.toBitVec = BitVec.ofNat 64 ne›
    rw [ix]
    have he : i = ne := by rw [← hcx, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    xstep 2
    intro m hm
    refine Runs.done (hup he _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ (Satisfies.mono ?_ hm))
    refine entails_trans ?_ (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec))
    simp only [IdCells, MaskCells]
    rw [BitVec.ofNat_add]
    xent

theorem end_level (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) {l : String} {k2 : Nat} (hk2 : XInfixAt (halfLevel l) k2) :
    EndOK .level (tailLevel l) (fun T s' => Runs (Host.addrOf k2) s' T) (fun _ _ k => k) := by
  intro T s ids g k i ra F hcx hic hle hcap hn hpk hlm hS hia hna hal hdf hstk hup hgp
  obtain ⟨w1, w2, w3, -⟩ := hia
  obtain ⟨n1, n3⟩ := hna
  have hi := Nat.lt_of_lt_of_le hic hle
  have hi32 : i < 2 ^ 32 := Nat.lt_of_lt_of_le hic hcap
  have ix : (s.regs.rcx.toBitVec * 4#64).toNat / 4 = i := by rw [BitVec.toNat_mul, hcx, BitVec.toNat_ofNat]; lia
  simp only [Kind.map, Kind.cnt] at hi hle hn hup hgp
  have hi' := hi
  have hic' := hic
  rw [← hcx] at hi' hic'
  have go : ∀ (s1 : MachineData) (Q1 : MachineData → Prop), s1.regs.rcx = s.regs.rcx → s1.regs.rsp = s.regs.rsp → Kraken.X64.SysV.SavedRegs s s1 → s1.df = s.df → Kept s s1 →
      wpS (halfLevel l) Q1 (fun a s' => Runs a s' T) s1 (Satisfies ((s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        IdCells s1.regs.r14.toBitVec (Kind.bind .level ids i (BitVec.setWidth 32 s.regs.rax.toBitVec) ids.nl k) ∗ ((s1.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗
          ((s1.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ F)) := by
    intro s1 Q1 e1 e2 hsv e3 hk
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
    have back : ∀ st, Back s1 st → Back s st := fun st hb => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hb.saved
      exact ⟨by rw [hb.rsp, e2], ⟨c1.trans b1, c2.trans b2, c3.trans b3, c4.trans b4, c5.trans b5, c6.trans b6⟩, hb.df, ConLecheX86.Prove.F1.Apply.Kept.trans' hk hb.kept⟩
    refine half_runs hgap l (i := s.regs.rcx.toBitVec.toNat) (by rw [e1]) hn (by rw [b5]; exact hS) (by rw [e2]; exact hal) (e3.trans hdf) (by rw [e2]; exact hstk) (fun e st hb hm => ?_) (fun e st hb hm => ?_)
    · rw [e2, b5] at hm; exact hup (hcx.symm.trans e) st (back st hb) hm
    · rw [e2, b5] at hm; exact hgp (fun e' => e (hcx.trans e')) st (back st hb) hm
  simp only [tailLevel, IdCells, MaskCells, lmB]
  xstep 4
  ·
    have hge : 2 ^ 17 ≤ i := by
      have h := ‹s.regs.rcx.toBitVec.ult 131072#64 = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
      lia
    refine exit_goto hk2 (label_head hk2 rfl) (wpS_conseq (M' := Satisfies _) (fun m hm => ?_)
      (go _ _ (by rfl) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)))
    refine Satisfies.mono ?_ hm
    simp only [Kind.bind, IdCells, MaskCells, lmB]
    rw [ix, List.set_eq_of_length_le (l := ids.lvm) (by rw [hlm]; exact hge)]
    xent
  ·
    have hlt : s.regs.rcx.toBitVec.toNat < 131072 := by
      have h := ‹s.regs.rcx.toBitVec.ult 131072#64 = true›
      simpa only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] using h
    have hlt' : s.regs.rcx.toBitVec.toNat < ids.lvm.length := by rw [hlm]; exact hlt
    have hwm : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 4#64 + 57741376#64) 4 := wr_disp (n := 2 ^ 17) n3 (by decide) hlt
    refine ConLecheX86.Prove.F1.Given.wpS_wr (disp_wr (v := k) 57741376 rfl rfl (by xent) hlt') (fun gw => ?_)
    xstep 2
    refine nil_goto hk2 (wpS_conseq (M' := Satisfies _) (fun m hm => ?_)
      (go _ _ (by rfl) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)))
    refine Satisfies.mono ?_ hm
    simp only [Kind.bind, IdCells, MaskCells, lmB]
    rw [ix, hcx]
    xent

theorem end_expr (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) {l : String} {k2 : Nat} (hk2 : XInfixAt (halfExpr l) k2) :
    EndOK .expr (tailExpr l) (fun T s' => Runs (Host.addrOf k2) s' T) (fun _ _ k => k) := by
  intro T s ids g k i ra F hcx hic hle hcap hn ⟨hpk, hlim⟩ hlm hS hia hna hal hdf hstk hup hgp
  have w3 := hia.2.2.1
  have n2 : WrOK (ids.ex.base - 536868800#64) (4 * ids.xl) := hia.xm
  simp only [Kind.map, Kind.cnt] at hle hn hup hgp
  have go : ∀ (s1 : MachineData) (Q1 : MachineData → Prop), s1.regs.rdx.toBitVec = ids.ex.base → s1.regs.rax = s.regs.rax → s1.regs.rcx = s.regs.rcx → s1.regs.rsp = s.regs.rsp →
      Kraken.X64.SysV.SavedRegs s s1 → s1.df = s.df → Kept s s1 →
      wpS (halfExpr l) Q1 (fun a s' => Runs a s' T) s1 (Satisfies ((s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ IdCells s1.regs.r14.toBitVec { ids with exm := ids.exm.set i k } ∗
        ((s1.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗ ((s1.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ F)) := by
    intro s1 Q1 e0 e4 e1 e2 hsv e3 hk
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
    have back : ∀ st, Back s1 st → Back s st := fun st hb => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hb.saved
      exact ⟨by rw [hb.rsp, e2], ⟨c1.trans b1, c2.trans b2, c3.trans b3, c4.trans b4, c5.trans b5, c6.trans b6⟩, hb.df, ConLecheX86.Prove.F1.Apply.Kept.trans' hk hb.kept⟩
    refine halfExpr_runs hgap l (ids := { ids with exm := ids.exm.set i k }) (i := i) (by rw [e1]; exact hcx) e0 hic hle hcap w3 hn (by rw [b5]; exact hS) (by rw [e2]; exact hal) (e3.trans hdf)
      (by rw [e2]; exact hstk) (fun e st hb hm => ?_) (fun e st hb hm => ?_)
    · rw [e2, b5, e4] at hm; exact hup e st (back st hb) hm
    · rw [e2, b5, e4] at hm; exact hgp e st (back st hb) hm
  simp only [tailExpr, IdCells, MaskCells, xmB]
  xstep 3
  ·
    have hge : ids.xl ≤ i := by
      have h := ‹s.regs.rcx.toBitVec.ult (BitVec.ofNat 64 ids.xl) = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
      lia
    refine exit_goto hk2 (label_head hk2 rfl) (wpS_conseq (M' := Satisfies _) (fun m hm => ?_)
      (go _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)))
    refine Satisfies.mono ?_ hm
    simp only [IdCells, MaskCells, xmB]
    rw [List.set_eq_of_length_le (l := ids.exm) (by rw [hpk]; exact hge)]
    xent
  ·
    have hlt : s.regs.rcx.toBitVec.toNat < ids.xl := by
      have h := ‹s.regs.rcx.toBitVec.ult (BitVec.ofNat 64 ids.xl) = true›
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
      lia
    have hlt' : s.regs.rcx.toBitVec.toNat < ids.exm.length := by rw [hpk]; exact hlt
    have hwm : WrOK (ids.ex.base + s.regs.rcx.toBitVec * 4#64 - 536868800#64) 4 := wr_under n2 (Nat.le_trans hlim (by decide)) hlt
    refine ConLecheX86.Prove.F1.Given.wpS_wr (under_wr (b := ids.ex.base) (K := 536868800#64) (v := k) (by xent) hlt') (fun gw => ?_)
    xstep 2
    refine nil_goto hk2 (wpS_conseq (M' := Satisfies _) (fun m hm => ?_)
      (go _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)))
    refine Satisfies.mono ?_ hm
    simp only [IdCells, MaskCells, xmB]
    rw [hcx]
    xent

/-- **The end of a bound variable or of a literal**: the same with the mask 0. -/
theorem end_leaf (hgap : gapC.Meets 0 (Kraken.Labels.label! "pa_gap")) {l : String} {k2 : Nat} (hk2 : XInfixAt (halfExpr l) k2) :
    EndOK .expr (tailLeaf l) (fun T s' => Runs (Host.addrOf k2) s' T) (fun _ _ _ => 0#32) := by
  intro T s ids g k i ra F hcx hic hle hcap hn ⟨hpk, hlim⟩ hlm hS hia hna hal hdf hstk hup hgp
  have w3 := hia.2.2.1
  have n2 : WrOK (ids.ex.base - 536868800#64) (4 * ids.xl) := hia.xm
  simp only [Kind.map, Kind.cnt] at hle hn hup hgp
  have go : ∀ (s1 : MachineData) (Q1 : MachineData → Prop), s1.regs.rdx.toBitVec = ids.ex.base → s1.regs.rax = s.regs.rax → s1.regs.rcx = s.regs.rcx → s1.regs.rsp = s.regs.rsp →
      Kraken.X64.SysV.SavedRegs s s1 → s1.df = s.df → Kept s s1 →
      wpS (halfExpr l) Q1 (fun a s' => Runs a s' T) s1 (Satisfies ((s1.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ IdCells s1.regs.r14.toBitVec { ids with exm := ids.exm.set i 0#32 } ∗
        ((s1.regs.r14.toBitVec + 3696#64) ↦₃₂ g) ∗ ((s1.regs.r14.toBitVec + 4032#64) ↦₃₂ k) ∗ F)) := by
    intro s1 Q1 e0 e4 e1 e2 hsv e3 hk
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
    have back : ∀ st, Back s1 st → Back s st := fun st hb => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hb.saved
      exact ⟨by rw [hb.rsp, e2], ⟨c1.trans b1, c2.trans b2, c3.trans b3, c4.trans b4, c5.trans b5, c6.trans b6⟩, hb.df, ConLecheX86.Prove.F1.Apply.Kept.trans' hk hb.kept⟩
    refine halfExpr_runs hgap l (ids := { ids with exm := ids.exm.set i 0#32 }) (i := i) (by rw [e1]; exact hcx) e0 hic hle hcap w3 hn (by rw [b5]; exact hS) (by rw [e2]; exact hal) (e3.trans hdf)
      (by rw [e2]; exact hstk) (fun e st hb hm => ?_) (fun e st hb hm => ?_)
    · rw [e2, b5, e4] at hm; exact hup e st (back st hb) hm
    · rw [e2, b5, e4] at hm; exact hgp e st (back st hb) hm
  simp only [tailLeaf, IdCells, MaskCells, xmB]
  xstep 3
  ·
    have hge : ids.xl ≤ i := by
      have h := ‹s.regs.rcx.toBitVec.ult (BitVec.ofNat 64 ids.xl) = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
      lia
    refine exit_goto hk2 (label_head hk2 rfl) (wpS_conseq (M' := Satisfies _) (fun m hm => ?_)
      (go _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)))
    refine Satisfies.mono ?_ hm
    simp only [IdCells, MaskCells, xmB]
    rw [List.set_eq_of_length_le (l := ids.exm) (by rw [hpk]; exact hge)]
    xent
  ·
    have hlt : s.regs.rcx.toBitVec.toNat < ids.xl := by
      have h := ‹s.regs.rcx.toBitVec.ult (BitVec.ofNat 64 ids.xl) = true›
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
      lia
    have hlt' : s.regs.rcx.toBitVec.toNat < ids.exm.length := by rw [hpk]; exact hlt
    have hwm : WrOK (ids.ex.base + s.regs.rcx.toBitVec * 4#64 - 536868800#64) 4 := wr_under n2 (Nat.le_trans hlim (by decide)) hlt
    refine ConLecheX86.Prove.F1.Given.wpS_wr (under_wr (b := ids.ex.base) (K := 536868800#64) (v := 0#32) (by xent) hlt') (fun gw => ?_)
    xstep 1
    refine nil_goto hk2 (wpS_conseq (M' := Satisfies _) (fun m hm => ?_)
      (go _ _ (by rfl) (by rfl) (by rfl) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by rfl) (by exact ⟨rfl, rfl, rfl, rfl⟩)))
    refine Satisfies.mono ?_ hm
    simp only [IdCells, MaskCells, xmB]
    rw [hcx]
    xent

end ConLecheX86.F2.Prove.F1.IdTail

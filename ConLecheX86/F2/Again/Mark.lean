import ConLecheX86.Prove.Cap16.ZeroSide.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.F2.Again

def m0 : Program := ⸨prog|
cl_mark:
  xorl %ecx, %ecx⸩

def m1 : Program := ⸨prog|
cl_mark__w:
  movq (%r14,%rcx), %rax
  movq %rax, 57737216(%r14,%rcx)
  addq $8, %rcx
  cmpq $4096, %rcx
  jne cl_mark__w
  movq 2184(%r14), %rax
  movq %rax, 57741312(%r14)
  jmp cap_tiers⸩

def codeMark : Program := m0 ++ m1

/-- The first `i` words of `src`, then `dst` from there on. -/
def pre (i : Nat) (src dst : List (BitVec 64)) : List (BitVec 64) := src.take i ++ dst.drop i

theorem pre_length {i : Nat} {src dst : List (BitVec 64)} (h : src.length = dst.length) (hi : i ≤ src.length) : (pre i src dst).length = src.length := by
  simp only [pre, List.length_append, List.length_take, List.length_drop]; omega

theorem pre_zero (src dst : List (BitVec 64)) : pre 0 src dst = dst := by simp [pre]

theorem pre_full {src dst : List (BitVec 64)} (h : src.length = dst.length) : pre src.length src dst = src := by
  unfold pre
  rw [List.take_length, h, List.drop_length, List.append_nil]

theorem pre_succ {i : Nat} {src dst : List (BitVec 64)} (h : src.length = dst.length) (hi : i < src.length) :
    (pre i src dst).set i (src.getD i 0#64) = pre (i + 1) src dst := by
  apply List.ext_getElem (by rw [List.length_set, pre_length h (by omega), pre_length h (by omega)])
  intro n h1 h2
  rw [List.length_set, pre_length h (by omega)] at h1
  simp only [pre, List.getElem_set, List.getElem_append, List.length_take]
  by_cases e : i = n
  · subst e
    rw [ite_eq_left rfl, dite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; simp
  · rw [ite_eq_right e]
    by_cases o : n < i
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]; simp
    · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [List.getElem_drop]
      congr 1; omega

structure MarkArgs where
  S : BitVec 64
  /-- the state block's words -/
  ws : List (BitVec 64)
  /-- what stood at the copy's place -/
  old : List (BitVec 64)
  /-- what stood at the flag's place -/
  f : BitVec 64

variable [XHost]

/-- The memory that `cl_mark` works on. -/
def MarkArgs.pre (x : MarkArgs) : SepProp := (x.S ↦₆₄* x.ws) ∗ ((x.S + 57737216#64) ↦₆₄* x.old) ∗ ((x.S + 57741312#64) ↦₆₄ x.f)

/-- The memory that it leaves: the block kept, the copy made, the flag the block's word at `2184`. -/
def MarkArgs.post (x : MarkArgs) : SepProp := (x.S ↦₆₄* x.ws) ∗ ((x.S + 57737216#64) ↦₆₄* x.ws) ∗ ((x.S + 57741312#64) ↦₆₄ x.ws.getD 273 0#64)

/-- What it asks for. -/
structure MarkArgs.OK (x : MarkArgs) (t : MachineData) : Prop where
  len : x.ws.length = 512
  lenOld : x.old.length = 512
  r14 : t.regs.r14.toBitVec = x.S
  rd : RdOK x.S 4096
  wr : WrOK (x.S + 57737216#64) 4096
  wrFlag : WrOK (x.S + 57741312#64) 8

/-- **Where a run from `cl_mark` in the state `t` comes**: to `cap_tiers`. -/
def MarkEnd (x : MarkArgs) (R : SepProp) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "cap_tiers" ∧ st.data.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t st.data ∧ st.data.df = false ∧ st.data.dmem ⊨ x.post ∗ R

inductive MCut | entry | loop (i : Nat)

def mcuts (x : MarkArgs) (R : SepProp) (t : MachineData) : Cuts MCut where
  lab | .entry => "cl_mark" | .loop _ => "cl_mark__w"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ x.OK s
    | .loop i => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ x.OK s ∧ s.regs.rcx.toBitVec = BitVec.ofNat 64 (8 * i) ∧ i < 512
  mem
    | .entry => fun _ => SepProp.Satisfies (x.pre ∗ R)
    | .loop i => fun s => SepProp.Satisfies (((s.regs.r14.toBitVec ↦₆₄* x.ws) ∗ ((s.regs.r14.toBitVec + 57737216#64) ↦₆₄* pre i x.ws x.old) ∗ ((s.regs.r14.toBitVec + 57741312#64) ↦₆₄ x.f)) ∗ R)
  meas
    | .entry => fun _ => 513
    | .loop i => fun _ => 512 - i

theorem mr_entry {k : Nat} (hk : XInfixAt codeMark k) (x : MarkArgs) (R : SepProp) (t : MachineData) :
    (mcuts x R t).Region (MarkEnd x R t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hok⟩ := hpre
  xrun hk
  xcut (.loop 0)
  · exact ⟨hsp, hsaved, hdf, ⟨hok.len, hok.lenOld, hok.r14, hok.rd, hok.wr, hok.wrFlag⟩, by simp⟩
  · rw [pre_zero, hok.r14]
    exact hm

set_option maxHeartbeats 1000000 in
theorem mr_loop {k : Nat} (hk : XInfixAt codeMark k) (x : MarkArgs) (R : SepProp) (t : MachineData) (i : Nat) :
    (mcuts x R t).Region (MarkEnd x R t) (.loop i) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, ⟨hl, hlo, h14, a1, a2, a3⟩, hcx, hi⟩ := hpre
  have hlen : (pre i x.ws x.old).length = 512 := by rw [pre_length (hl.trans hlo.symm) (by omega), hl]
  have b1 : RdOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact a1
  have b3 : WrOK (s.regs.r14.toBitVec + 57741312#64) 8 := by rw [h14]; exact a3
  have hcn : s.regs.rcx.toBitVec.toNat = 8 * i := by rw [hcx, BitVec.toNat_ofNat]; omega
  have oC : (s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 57737216#64 - (s.regs.r14.toBitVec + 57737216#64)).toNat = 8 * i := by
    rw [← hcn]; bv_omega
  have wC : WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec + 57737216#64) 8 := by
    rw [← h14] at a2; exact a2.within (by rw [oC]; omega)
  generalize hC : s.regs.r14.toBitVec + 57737216#64 = C at oC ⊢
  have hj : s.regs.rcx.toBitVec.toNat / 8 = i := by omega
  have hb : s.regs.rcx.toBitVec.toNat / 8 < x.ws.length := by omega
  have hb' : 8 * i / 8 < (pre i x.ws x.old).length := by omega
  have hset : (pre i x.ws x.old).set (8 * i / 8) (x.ws.getD i 0#64) = pre (i + 1) x.ws x.old := by
    rw [show 8 * i / 8 = i by omega]; exact pre_succ (hl.trans hlo.symm) (by omega)
  have hnx : (s.regs.rcx.toBitVec + 8#64).toNat = 8 * (i + 1) := by rw [BitVec.toNat_add, hcn, BitVec.toNat_ofNat]; omega
  xrun hk
  ·
    rename_i hne
    have hi' : i + 1 < 512 := by
      have : (s.regs.rcx.toBitVec + 8#64).toNat ≠ 4096 := fun e => by
        have := BitVec.eq_of_toNat_eq (x := s.regs.rcx.toBitVec + 8#64) (y := 4096#64) (by rw [e]; rfl)
        simp [this] at hne
      omega
    xcut (.loop (i + 1))
    · exact ⟨hsp, hsaved, hdf, ⟨hl, hlo, h14, a1, a2, a3⟩, BitVec.eq_of_toNat_eq (by rw [hnx, BitVec.toNat_ofNat]; omega), hi'⟩
    · rw [oC, hj, hset] at hm
      rw [hC]
      xsep hm
    · omega
  ·
    rename_i heq
    have hi' : i + 1 = 512 := by
      have := congrArg BitVec.toNat heq
      rw [hnx] at this
      have e : (4096#64 : BitVec 64).toNat = 4096 := rfl
      omega
    xend
    rw [oC, hj, hset, hi', ← hl, pre_full (hl.trans hlo.symm)] at hm
    refine ⟨rfl, hsp, hsaved, hdf, ?_⟩
    unfold MarkArgs.post
    rw [← h14, hC]
    refine SepProp.Satisfies.mono ?_ hm
    xent

/-- **From `cl_mark` every run comes to `cap_tiers`**, at every placement of its text. -/
theorem mark_runs {k : Nat} (hk : XInfixAt codeMark k) {x : MarkArgs} {R : SepProp} {t : MachineData} (h : x.OK t) (hdf : t.df = false) (hm : t.dmem ⊨ x.pre ∗ R) :
    Runs (Kraken.Labels.label! "cl_mark") t (MarkEnd x R t) :=
  (mcuts x R t).runs_label (fun | .entry => mr_entry hk x R t | .loop i => mr_loop hk x R t i) .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, h⟩ hm

end ConLecheX86.F2.Again

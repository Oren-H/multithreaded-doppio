import ConLecheX86.F2.Prove.Walk.LrTopPool

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Hand.Lx.PoolIntern (ult_t ult_f)

namespace ConLecheX86.F2.Prove.Walk.LrTopIdl

/-- The ghosts: the state at `inst_lr__idl`, the count, the names, the levels, each level node's tag and second word, the four
words saved above the frame, the memory. -/
structure IA where
  t : MachineData
  n : Nat
  ks : List Handle
  us : List Handle
  tag : Nat → BitVec 8
  par : Nat → BitVec 32
  s13 : BitVec 64
  s12 : BitVec 64
  sbp : BitVec 64
  sbx : BitVec 64
  M : SepProp

/-- The registers the loop leaves as they were (`rcx r8` and the status flags are free). -/
def Kept (t s : MachineData) : Prop :=
  s.regs.rax = t.regs.rax ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rdi = t.regs.rdi ∧
    s.regs.rsi = t.regs.rsi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 ∧
    s.regs.rsp = t.regs.rsp ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.zmms = t.zmms ∧ s.df = t.df

theorem Kept.r9 {t s : MachineData} (h : Kept t s) : s.regs.r9 = t.regs.r9 := h.2.2.2.2.2.1
theorem Kept.r10 {t s : MachineData} (h : Kept t s) : s.regs.r10 = t.regs.r10 := h.2.2.2.2.2.2.1
theorem Kept.r11 {t s : MachineData} (h : Kept t s) : s.regs.r11 = t.regs.r11 := h.2.2.2.2.2.2.2.1
theorem Kept.rsp {t s : MachineData} (h : Kept t s) : s.regs.rsp = t.regs.rsp := h.2.2.2.2.2.2.2.2.1
theorem Kept.r15 {t s : MachineData} (h : Kept t s) : s.regs.r15 = t.regs.r15 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Kept.refl (t : MachineData) : Kept t t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pair `j` stands for itself: its level is the parameter of its name. -/
def Self (a : IA) (j : Nat) : Prop := a.tag j = 20#8 ∧ a.par j = BitVec.ofNat 32 (a.ks.getD j 0)

variable [XHost]

/-- The address of the level node of pair `i`. -/
def nodeAt (a : IA) (i : Nat) : BitVec 64 :=
  a.t.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (a.us.getD i 0)) * 4#64

/-- What the loop reads. -/
structure Facts (a : IA) : Prop where
  n1 : 1 ≤ a.n
  r10 : a.t.regs.r10.toBitVec.toNat = a.n
  us : ∀ (i : Nat) (w : BitVec 64), i < a.n → w.toNat = i → RdOK (a.t.regs.r11.toBitVec + w * 4#64) 4 ∧
    MemRd (Satisfies a.M) (a.t.regs.r11.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.us.getD i 0))
  ks : ∀ (i : Nat) (w : BitVec 64), i < a.n → w.toNat = i → RdOK (a.t.regs.r9.toBitVec + w * 4#64) 4 ∧
    MemRd (Satisfies a.M) (a.t.regs.r9.toBitVec + w * 4#64) .W32 (BitVec.ofNat 32 (a.ks.getD i 0))
  tag : ∀ i, i < a.n → RdOK (nodeAt a i) 1 ∧ MemRd (Satisfies a.M) (nodeAt a i) .W8 (a.tag i)
  par : ∀ i, i < a.n → a.tag i = 20#8 → RdOK (nodeAt a i + 8#64) 4 ∧ MemRd (Satisfies a.M) (nodeAt a i + 8#64) .W32 (a.par i)
  s13 : RdOK (a.t.regs.rsp.toBitVec + 136#64) 8 ∧ MemRd (Satisfies a.M) (a.t.regs.rsp.toBitVec + 136#64) .W64 a.s13
  s12 : RdOK (a.t.regs.rsp.toBitVec + 144#64) 8 ∧ MemRd (Satisfies a.M) (a.t.regs.rsp.toBitVec + 144#64) .W64 a.s12
  sbp : RdOK (a.t.regs.rsp.toBitVec + 152#64) 8 ∧ MemRd (Satisfies a.M) (a.t.regs.rsp.toBitVec + 152#64) .W64 a.sbp
  sbx : RdOK (a.t.regs.rsp.toBitVec + 160#64) 8 ∧ MemRd (Satisfies a.M) (a.t.regs.rsp.toBitVec + 160#64) .W64 a.sbx

/-- The registers at `inst_lr__rev`: the frame is down. -/
def Down (a : IA) (s : MachineData) : Prop :=
  s.regs.rdi = a.t.regs.rdi ∧ s.regs.rsi = a.t.regs.rsi ∧ s.regs.rdx = a.t.regs.rdx ∧
    s.regs.rsp.toBitVec = a.t.regs.rsp.toBitVec + 168#64 ∧ s.regs.r13.toBitVec = a.s13 ∧ s.regs.r12.toBitVec = a.s12 ∧
    s.regs.rbp.toBitVec = a.sbp ∧ s.regs.rbx.toBitVec = a.sbx ∧ s.regs.r14 = a.t.regs.r14 ∧ s.regs.r15 = a.t.regs.r15 ∧
    s.zmms = a.t.zmms ∧ s.df = a.t.df

/-- The loop's two ends. -/
def post (a : IA) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "inst_lr__names" ∧ Kept a.t st.data ∧ Satisfies a.M st.data.dmem ∧ ∃ j, j < a.n ∧ ¬ Self a j) ∨
    (st.pc = Kraken.Labels.label! "inst_lr__rev" ∧ Down a st.data ∧ Satisfies a.M st.data.dmem ∧ ∀ j, j < a.n → Self a j)

inductive Cut
  | idl (i : Nat)

def cuts (a : IA) : Cuts Cut where
  lab _ := "inst_lr__idl"
  pre | .idl i => fun s => Kept a.t s ∧ s.regs.r8.toBitVec.toNat = i ∧ i < a.n ∧ ∀ j, j < i → Self a j
  mem _ := fun _ => Satisfies a.M
  meas | .idl i => fun _ => a.n - i

variable {k : Nat} (hk : XInfixAt LrTopCode.code_inst_lr k) (a : IA) (hf : Facts a)
include hk hf

theorem r_idl (i : Nat) : (cuts a).Region (post a) (.idl i) := by
  xenter hk
  obtain ⟨hK, h8, hi, hself⟩ := hpre
  obtain ⟨hn1, h10, hus, hks, htag, hpar, ⟨ho1, hr1⟩, ⟨ho2, hr2⟩, ⟨ho3, hr3⟩, ⟨ho4, hr4⟩⟩ := hf
  obtain ⟨houS, hrdU⟩ := hus i _ hi h8
  obtain ⟨hokK, hrdK⟩ := hks i _ hi h8
  obtain ⟨hokT, hrdT⟩ := htag i hi
  rw [← hK.r11] at houS hrdU
  rw [← hK.r9] at hokK hrdK
  unfold nodeAt at hokT hrdT hpar
  rw [← hK.r15] at hokT hrdT hpar
  rw [← hK.rsp] at ho1 hr1 ho2 hr2 ho3 hr3 ho4 hr4
  have h8b := s.regs.r8.toBitVec.isLt
  have h10s : s.regs.r10.toBitVec.toNat = a.n := by rw [hK.r10]; exact h10
  have hkept : ∀ s' : MachineData, s'.regs.rax = s.regs.rax ∧ s'.regs.rbx = s.regs.rbx ∧ s'.regs.rdx = s.regs.rdx ∧
      s'.regs.rdi = s.regs.rdi ∧ s'.regs.rsi = s.regs.rsi ∧ s'.regs.r9 = s.regs.r9 ∧ s'.regs.r10 = s.regs.r10 ∧
      s'.regs.r11 = s.regs.r11 ∧ s'.regs.rsp = s.regs.rsp ∧ s'.regs.rbp = s.regs.rbp ∧ s'.regs.r12 = s.regs.r12 ∧
      s'.regs.r13 = s.regs.r13 ∧ s'.regs.r14 = s.regs.r14 ∧ s'.regs.r15 = s.regs.r15 ∧ s'.zmms = s.zmms ∧ s'.df = s.df →
      Kept a.t s' := by
    rintro s' ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hK
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
      b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16⟩
  by_cases ht : a.tag i = 20#8
  · obtain ⟨hokP, hrdP⟩ := hpar i hi ht
    rw [ht] at hrdT
    xrun hk stops ["inst_lr__names", "inst_lr__rev"]
    ·
      rename_i hne
      xend
      refine Or.inl ⟨rfl, hkept _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm,
        i, hi, fun h => (beq_eq_false_iff_ne.1 hne) h.2⟩
    ·
      rename_i heq hc
      have hc' := ult_t hc
      have h' : (s.regs.r8.toBitVec + 1#64).toNat = i + 1 := by
        rw [BitVec.toNat_add, h8]; simp only [BitVec.toNat_ofNat]; omega
      rw [h', h10s] at hc'
      xcut (.idl (i + 1))
      · refine ⟨hkept _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h', hc', fun j hj => ?_⟩
        by_cases h : j < i
        · exact hself j h
        · have : j = i := by omega
          rw [this]; exact ⟨ht, heq⟩
      · exact hm
      · show a.n - (i + 1) < a.n - i; omega
    ·
      rename_i heq hc
      have hc' := ult_f hc
      have h' : (s.regs.r8.toBitVec + 1#64).toNat = i + 1 := by
        rw [BitVec.toNat_add, h8]; simp only [BitVec.toNat_ofNat]; omega
      rw [h', h10s] at hc'
      have hall : ∀ j, j < a.n → Self a j := fun j hj => by
        by_cases h : j < i
        · exact hself j h
        · have : j = i := by omega
          rw [this]; exact ⟨ht, heq⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hK
      xend
      refine Or.inr ⟨rfl, ⟨a4, a5, a3, ?_, rfl, rfl, rfl, rfl, a13, a14, a15, a16⟩, hm, hall⟩
      show s.regs.rsp.toBitVec + _ = a.t.regs.rsp.toBitVec + 168#64
      rw [a9]
  ·
    xstep 4
    all_goals first
      | (rename_i hq; exact absurd (by simpa using hq) ht)
      | (xrun hk stops ["inst_lr__names", "inst_lr__rev"]
         xend
         exact Or.inl ⟨rfl, hkept _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hm,
           i, hi, fun h => ht h.1⟩)

/-- **Do the names stand for themselves.** From `inst_lr__idl` with `r8 = 0`: every run reaches `inst_lr__names` with a pair that
does not, memory and the registers of `Kept` as they were, or `inst_lr__rev` with the frame down, every pair standing for itself. -/
theorem idl_runs (h8 : a.t.regs.r8.toBitVec = 0#64) (hmem : Satisfies a.M a.t.dmem) {Q : MachineState → Prop}
    (hn : ∀ s : MachineData, Kept a.t s → Satisfies a.M s.dmem → (∃ j, j < a.n ∧ ¬ Self a j) →
      Runs (Kraken.Labels.label! "inst_lr__names") s Q)
    (hr : ∀ s : MachineData, Down a s → Satisfies a.M s.dmem → (∀ j, j < a.n → Self a j) →
      Runs (Kraken.Labels.label! "inst_lr__rev") s Q) :
    Runs (Kraken.Labels.label! "inst_lr__idl") a.t Q := by
  refine runs_trans ((cuts a).runs_label (fun | .idl i => r_idl hk a hf i) (.idl 0) rfl
    ⟨Kept.refl _, by rw [h8]; rfl, hf.n1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hmem) ?_
  rintro ⟨d, pc⟩ (⟨hpc, hkd, hm, hx⟩ | ⟨hpc, hkd, hm, hx⟩)
  · simp only at hpc hkd hm ⊢
    rw [hpc]; exact hn d hkd hm hx
  · simp only at hpc hkd hm ⊢
    rw [hpc]; exact hr d hkd hm hx

end ConLecheX86.F2.Prove.Walk.LrTopIdl

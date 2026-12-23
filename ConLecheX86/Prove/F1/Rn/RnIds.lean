import ConLecheX86.Prove.F1.Rn.Table
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.Rn.RnIds

/-- `rn_ids:` the head. -/
def b0 : Program := ⸨prog|
rn_ids:
  leaq -1(%rdx), %r9
  shlq $22, %r9
  leaq 54525952(%r14,%r9), %r9
  xorl %ecx, %ecx⸩

/-- `rn_ids__loop:` one word. -/
def b1 : Program := ⸨prog|
rn_ids__loop:
  cmpq %rsi, %rcx
  jae rn_ids__done
  movq (%rdi,%rcx,8), %rax
  cmpq $1048576, %rax
  jae rn_ids__none
  movl (%r9,%rax,4), %eax
  subq $1, %rax
  movq %rax, (%rdi,%rcx,8)
  addq $1, %rcx
  jmp rn_ids__loop⸩

/-- `rn_ids__none:` a number beyond the table. -/
def b2 : Program := ⸨prog|
rn_ids__none:
  movq $-1, (%rdi,%rcx,8)
  addq $1, %rcx
  jmp rn_ids__loop⸩

/-- `rn_ids__done:` the return. -/
def b3 : Program := ⸨prog|
rn_ids__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

/-- The ghost value of a call: the kind, its table, the words at `rdi`. -/
structure Args where
  k : Nat
  T : List (BitVec 32)
  ids : List (BitVec 64)

/-- The list after `i` words are replaced. -/
def part (x : Args) (i : Nat) : List (BitVec 64) := (x.ids.map (wordOf x.T)).take i ++ x.ids.drop i

variable [XHost]

/-- **The contract of `rn_ids`.** -/
def rnIdsC : Contract Args where
  pre x t := ConLecheX86.Prove.Store.pointsToWords32 (tabAt t.regs.r14.toBitVec x.k) x.T ∗ (t.regs.rdi.toBitVec ↦₆₄* x.ids)
  args x t := t.regs.rsi.toBitVec.toNat = x.ids.length ∧ t.regs.rdx.toBitVec = BitVec.ofNat 64 x.k ∧
    1 ≤ x.k ∧ x.k ≤ 3 ∧ x.T.length = tabLen ∧ x.ids.length < 2 ^ 61
  post x t _ := ConLecheX86.Prove.Store.pointsToWords32 (tabAt t.regs.r14.toBitVec x.k) x.T ∗
    (t.regs.rdi.toBitVec ↦₆₄* x.ids.map (wordOf x.T))
  ends _ _ _ _ := False
  acc x t := RdOK (tabAt t.regs.r14.toBitVec x.k) (4 * tabLen) ∧ WrOK t.regs.rdi.toBitVec (8 * x.ids.length)

omit [XHost] in
theorem part_length (x : Args) {i : Nat} (hi : i ≤ x.ids.length) : (part x i).length = x.ids.length := by
  simp only [part, List.length_append, List.length_take, List.length_drop, List.length_map]; omega

omit [XHost] in
theorem part_zero (x : Args) : part x 0 = x.ids := by simp [part]

omit [XHost] in
theorem part_full (x : Args) : part x x.ids.length = x.ids.map (wordOf x.T) := by
  simp [part, List.take_of_length_le]

omit [XHost] in
theorem part_getD_self (x : Args) {i : Nat} (hi : i < x.ids.length) :
    (part x i).getD i 0#64 = x.ids.getD i 0#64 := by
  have ht : ((x.ids.map (wordOf x.T)).take i).length = i := by simp; omega
  simp only [part, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), ht, Nat.sub_self, List.getElem?_drop, Nat.add_zero]

omit [XHost] in
theorem part_succ (x : Args) {i : Nat} (hi : i < x.ids.length) :
    part x (i + 1) = (part x i).set i (wordOf x.T (x.ids.getD i 0#64)) := by
  have ht : ((x.ids.map (wordOf x.T)).take i).length = i := by simp; omega
  have hi' : i < (x.ids.map (wordOf x.T)).length := by rw [List.length_map]; exact hi
  simp only [part]
  rw [List.set_append_right _ _ (by omega), ht, Nat.sub_self, List.drop_eq_getElem_cons hi, List.set_cons_zero,
    List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.append_assoc, List.singleton_append]
  congr 2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

omit [XHost] in
theorem mul4_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 62) : (v * 4#64).toNat = 4 * v.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem mul8_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 61) : (v * 8#64).toNat = 8 * v.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The address the head computes is the kind's table. -/
theorem tab_addr (S : BitVec 64) {k : Nat} (h1 : 1 ≤ k) (h3 : k ≤ 3) :
    S + (BitVec.ofNat 64 k - 1#64) <<< 22 + 54525952#64 = tabAt S k := by
  unfold tabAt
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
  · rw [BitVec.add_assoc]; rfl

inductive Cut | entry | loop

/-- The memory at the loop's head: the table at `r9`, the list at `rdi` with `rcx` words replaced. -/
def LoopMem (x : Args) (s : MachineData) : SepProp :=
  ConLecheX86.Prove.Store.pointsToWords32 s.regs.r9.toBitVec x.T ∗ (s.regs.rdi.toBitVec ↦₆₄* part x s.regs.rcx.toBitVec.toNat)

/-- The registers at the loop's head. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    t.regs.rsi.toBitVec.toNat = x.ids.length ∧ x.T.length = tabLen ∧ x.ids.length < 2 ^ 61 ∧
    RdOK (tabAt t.regs.r14.toBitVec x.k) (4 * tabLen) ∧ WrOK t.regs.rdi.toBitVec (8 * x.ids.length) ∧
    RdOK s.regs.rsp.toBitVec 8 ∧ s.regs.r9.toBitVec = tabAt t.regs.r14.toBitVec x.k ∧
    s.regs.rcx.toBitVec.toNat ≤ x.ids.length

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "rn_ids" | .loop => "rn_ids__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
        rnIdsC.args x t ∧ rnIdsC.acc x t ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (rnIdsC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LoopMem x s ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.ids.length - s.regs.rcx.toBitVec.toNat

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (rnIdsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, ⟨hlen, hkd, hk1, hk3, hT, hn32⟩,
    ⟨hTab, hWr⟩, hrS⟩ := hpre
  simp only [rnIdsC]
  xrun hk
  have hr9 : s.regs.r14.toBitVec + (s.regs.rdx.toBitVec - 1#64) <<< 22 + 54525952#64 =
      tabAt t.regs.r14.toBitVec x.k := by
    rw [h14, hdx, hkd]; exact tab_addr _ hk1 hk3
  xcut .loop
  · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hlen, hT, hn32, hTab, hWr, hrS, hr9, by simp⟩
  · simp only [LoopMem, BitVec.toNat_ofNat, Nat.zero_mod, part_zero]
    rw [hr9, hdi]
    xsep hm
  · simp; omega

/-- A return of `rn_ids`: what the contract's outcome asks, from the registers and the memory. -/
theorem ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((ConLecheX86.Prove.Store.pointsToWords32 (tabAt t.regs.r14.toBitVec x.k) x.T ∗
        (t.regs.rdi.toBitVec ↦₆₄* x.ids.map (wordOf x.T))) ∗ R)) :
    rnIdsC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [rnIdsC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) hm

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (rnIdsC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hlen, hT, hn32, hTab, hWr, hrS, hr9, hcle⟩ := hpre
  simp only [LoopMem]
  have hpl : (part x s.regs.rcx.toBitVec.toNat).length = x.ids.length := part_length x hcle
  have hTab' : RdOK s.regs.r9.toBitVec (4 * tabLen) := hr9 ▸ hTab
  have hWr' : WrOK s.regs.rdi.toBitVec (8 * x.ids.length) := hdi ▸ hWr
  have hlen' : s.regs.rsi.toBitVec.toNat = x.ids.length := hsi ▸ hlen
  have hTl : x.T.length = 1048576 := hT
  unfold tabLen at hTab'
  xrun hk
  · have hlt : s.regs.rcx.toBitVec.ult s.regs.rsi.toBitVec = true := by assumption
    have hi : s.regs.rcx.toBitVec.toNat < x.ids.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
    have he : (BitVec.toNat (s.regs.rcx.toBitVec * 8#64)) / 8 = s.regs.rcx.toBitVec.toNat := by
      rw [mul8_toNat (by omega)]; omega
    have hrc1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨v, hv⟩ : ∃ v, x.ids.getD s.regs.rcx.toBitVec.toNat 0#64 = v := ⟨_, rfl⟩
    have hsucc : ∀ w, w = wordOf x.T v → (part x s.regs.rcx.toBitVec.toNat).set s.regs.rcx.toBitVec.toNat w =
        part x (s.regs.rcx.toBitVec + 1#64).toNat := by
      intro w hw
      rw [hrc1, part_succ x hi, hv, hw]
    xrun hk
    · have hult : ((part x s.regs.rcx.toBitVec.toNat).getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8)
          0#64).ult 1048576#64 = true := by assumption
      rw [he, part_getD_self x hi, hv] at hult ⊢
      have hvt : v.toNat < 1048576 := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hult; omega
      have hv4 : (v * 4#64).toNat = 4 * v.toNat := mul4_toNat (by omega)
      have q3 : 4 * v.toNat / 4 = v.toNat := by omega
      xrun hk
      xcut .loop
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hlen, hT, hn32, hTab, hWr, hrS, hr9,
          by rw [hrc1]; omega⟩
      · simp only [LoopMem]
        rw [he, hv4, q3, hsucc _ (by unfold wordOf; rw [ite_eq_left (show v.toNat < tabLen from hvt)])] at hm
        xsep hm
      · rw [hrc1]; omega
    · have hult : ((part x s.regs.rcx.toBitVec.toNat).getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8)
          0#64).ult 1048576#64 = false := by assumption
      rw [he, part_getD_self x hi, hv] at hult
      have hvt : ¬ v.toNat < 1048576 := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hult; omega
      xcut .loop
      · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hlen, hT, hn32, hTab, hWr, hrS, hr9,
          by rw [hrc1]; omega⟩
      · simp only [LoopMem]
        rw [he, hsucc _ (by unfold wordOf; rw [ite_eq_right (show ¬ v.toNat < tabLen from hvt)])] at hm
        xsep hm
      · rw [hrc1]; omega
  · have hge : s.regs.rcx.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    have hik : s.regs.rcx.toBitVec.toNat = x.ids.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; omega
    xend
    rw [hik, part_full, hr9, hsp, hdi] at hm
    refine ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ?_
    show m ⊨ _
    xsep hm

/-- **`rn_ids` meets its contract**: the code above, placed anywhere in any host program. -/
theorem rn_ids_meets_code {k : Nat} (hk : XInfixAt code k) :
    rnIdsC.Meets 0 (Kraken.Labels.label! "rn_ids") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.Prove.F1.Rn.RnIds

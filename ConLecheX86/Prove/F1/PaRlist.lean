import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.IdMaps
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaRlist

open ConLecheX86.Prove.F1.Apply

/-- `pa_rlist:` the head (3 instructions). -/
def b0 : Program := ⸨prog|
pa_rlist:
  movq 1048(%r14), %rdx
  movq 1024(%r14), %r8
  xorl %ecx, %ecx⸩

/-- `pa_rlist__loop:` the loop (9 instructions). -/
def b1 : Program := ⸨prog|
pa_rlist__loop:
  cmpq %rsi, %rcx
  jae pa_rlist__done
  movq (%rdi,%rcx,8), %rax
  cmpq %rdx, %rax
  jae cl_reject
  movl (%r8,%rax,4), %eax
  movq %rax, (%rdi,%rcx,8)
  addq $1, %rcx
  jmp pa_rlist__loop⸩

/-- `pa_rlist__done:` the return. -/
def b2 : Program := ⸨prog|
pa_rlist__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The ghost value of a call: the id maps, the `k` ids at `rdi`, the model's NAME map. -/
structure Args where
  m : IdImg
  ids : List (BitVec 64)
  names : Array Handle

/-- The list after the call: NAMEMAP's cell at each id, zero-extended. -/
def rlOut (x : Args) : List (BitVec 64) :=
  x.ids.map (fun id => BitVec.setWidth 64 (x.m.nm.cells.getD id.toNat 0#32))

/-- The list after `i` words are resolved. -/
def rlPart (x : Args) (i : Nat) : List (BitVec 64) := (rlOut x).take i ++ x.ids.drop i

variable [XHost]

/-- **The contract of `pa_rlist`.** -/
def rlC : Contract Args where
  pre x t := IdCells t.regs.r14.toBitVec x.m ∗ (t.regs.rdi.toBitVec ↦₆₄* x.ids)
  args x t := t.regs.rsi.toBitVec.toNat = x.ids.length ∧ MapOK x.names x.m.nm x.m.nn x.m.cap ∧
    x.m.cap ≤ 2 ^ 32 ∧ x.ids.length < 2 ^ 32
  post x t _ := ⌜∀ i (hi : i < x.ids.length), (x.ids[i]).toNat < x.m.nn⌝ ∗
    IdCells t.regs.r14.toBitVec x.m ∗ (t.regs.rdi.toBitVec ↦₆₄* rlOut x)
  ends _ t a s := GiveUpAt t a s
  acc x t := WrOK t.regs.r14.toBitVec 4096 ∧ RdOK x.m.nm.base (4 * x.m.cap) ∧
    WrOK t.regs.rdi.toBitVec (8 * x.ids.length)

omit [XHost] in
theorem rlOut_length (x : Args) : (rlOut x).length = x.ids.length := by simp [rlOut]

omit [XHost] in
theorem rlPart_length (x : Args) {i : Nat} (hi : i ≤ x.ids.length) : (rlPart x i).length = x.ids.length := by
  simp only [rlPart, List.length_append, List.length_take, List.length_drop, rlOut_length]; omega

omit [XHost] in
theorem rlPart_zero (x : Args) : rlPart x 0 = x.ids := by simp [rlPart]

omit [XHost] in
theorem rlPart_full (x : Args) : rlPart x x.ids.length = rlOut x := by
  simp [rlPart, List.take_of_length_le (Nat.le_of_eq (rlOut_length x))]

omit [XHost] in
theorem rlPart_getD_self (x : Args) {i : Nat} (hi : i < x.ids.length) :
    (rlPart x i).getD i 0#64 = x.ids.getD i 0#64 := by
  have ht : ((rlOut x).take i).length = i := by simp [rlOut_length]; omega
  simp only [rlPart, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), ht, Nat.sub_self, List.getElem?_drop, Nat.add_zero]

omit [XHost] in
theorem rlPart_succ (x : Args) {i : Nat} (hi : i < x.ids.length) :
    rlPart x (i + 1) = (rlPart x i).set i (BitVec.setWidth 64 (x.m.nm.cells.getD (x.ids.getD i 0#64).toNat 0#32)) := by
  have ht : ((rlOut x).take i).length = i := by simp [rlOut_length]; omega
  have hi' : i < (rlOut x).length := by rw [rlOut_length]; exact hi
  simp only [rlPart]
  rw [List.set_append_right _ _ (by omega), ht, Nat.sub_self, List.drop_eq_getElem_cons hi, List.set_cons_zero,
    List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.append_assoc, List.singleton_append]
  congr 2
  simp [rlOut, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

omit [XHost] in
theorem mul4_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 62) : (v * 4#64).toNat = 4 * v.toNat := by
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

/-- A return of `pa_rlist`: what the contract's outcome asks, from the result and the memory. -/
theorem rl_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : ∀ i (hi : i < x.ids.length), (x.ids[i]).toNat < x.m.nn)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((IdCells t.regs.r14.toBitVec x.m ∗ (t.regs.rdi.toBitVec ↦₆₄* rlOut x)) ∗ R)) :
    rlC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [rlC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro hres

inductive Cut | entry | loop

/-- The memory at the loop's head: the maps (NAMEMAP at `r8`), the list at `rdi` with `rcx` words resolved. -/
def LoopMem (x : Args) (t s : MachineData) : SepProp :=
  ((t.regs.r14.toBitVec + 1024#64) ↦₆₄ x.m.nm.base) ∗ ((t.regs.r14.toBitVec + 1032#64) ↦₆₄ x.m.lv.base) ∗
  ((t.regs.r14.toBitVec + 1040#64) ↦₆₄ x.m.ex.base) ∗ ((t.regs.r14.toBitVec + 1048#64) ↦₆₄ BitVec.ofNat 64 x.m.nn) ∗
  ((t.regs.r14.toBitVec + 1056#64) ↦₆₄ BitVec.ofNat 64 x.m.nl) ∗
  ((t.regs.r14.toBitVec + 1064#64) ↦₆₄ BitVec.ofNat 64 x.m.ne) ∗
  ((t.regs.r14.toBitVec + 1072#64) ↦₆₄ BitVec.ofNat 64 x.m.cap) ∗
  ConLecheX86.Prove.Store.pointsToWords32 s.regs.r8.toBitVec x.m.nm.cells ∗
  ConLecheX86.Prove.Store.pointsToWords32 x.m.lv.base x.m.lv.cells ∗
  ConLecheX86.Prove.Store.pointsToWords32 x.m.ex.base x.m.ex.cells ∗
  (s.regs.rdi.toBitVec ↦₆₄* rlPart x s.regs.rcx.toBitVec.toNat)

/-- The registers at the loop's head. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    rlC.args x s ∧ rlC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    s.regs.rdx.toBitVec = BitVec.ofNat 64 x.m.nn ∧ s.regs.r8.toBitVec = x.m.nm.base ∧
    s.regs.rcx.toBitVec.toNat ≤ x.ids.length ∧
    ∀ i, i < s.regs.rcx.toBitVec.toNat → (x.ids.getD i 0#64).toNat < x.m.nn

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_rlist" | .loop => "pa_rlist__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        rlC.args x s ∧ rlC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (rlC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (LoopMem x t s ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => x.ids.length - s.regs.rcx.toBitVec.toNat

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (rlC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hc32, hk32⟩,
    ⟨hS, hNM, hID⟩, hrS⟩ := hpre
  simp only [rlC, IdCells]
  rw [← h14, ← hdi]
  xrun hk
  xcut .loop
  · exact ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hc32, hk32⟩,
      ⟨hS, hNM, hID⟩, hrS, rfl, rfl, by simp, fun i hi => by simp at hi⟩
  · rw [h14] at hm
    simp only [LoopMem, BitVec.toNat_ofNat, Nat.zero_mod, rlPart_zero]
    xsep hm
  · simp; omega

set_option maxHeartbeats 1000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (rlC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hc32, hk32⟩,
    ⟨hS, hNM, hID⟩, hrS, hdx, hr8, hcle, hpref⟩ := hpre
  simp only [LoopMem]
  have hpl : (rlPart x s.regs.rcx.toBitVec.toNat).length = x.ids.length := rlPart_length x hcle
  have hNM' : RdOK s.regs.r8.toBitVec (4 * x.m.cap) := hr8 ▸ hNM
  have hcl : x.m.nm.cells.length = x.m.cap := hmap.len
  have hnn : x.m.nn ≤ x.m.cap := hmap.le
  xrun hk
  · have hlt : s.regs.rcx.toBitVec.ult s.regs.rsi.toBitVec = true := by assumption
    have hi : s.regs.rcx.toBitVec.toNat < x.ids.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; omega
    have he : (BitVec.toNat (s.regs.rcx.toBitVec * 8#64)) / 8 = s.regs.rcx.toBitVec.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    xrun hk
    · xend
      exact Or.inr ⟨⟨by first | exact ConLecheX86.Prove.Exit.GiveUp.reject | exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_mem hm⟩
    · have hult : ((rlPart x s.regs.rcx.toBitVec.toNat).getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8)
          0#64).ult s.regs.rdx.toBitVec = true := by
        assumption
      rw [he, rlPart_getD_self x hi] at hult ⊢
      have hid : (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat < x.m.nn := by
        simp only [BitVec.ult, decide_eq_true_eq, hdx, BitVec.toNat_ofNat] at hult; omega
      have hid4 : (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64 * 4#64).toNat =
          4 * (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat := mul4_toNat (by omega)
      have hrc1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      xrun hk
      xcut .loop
      · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, ⟨hlen, hmap, hc32, hk32⟩,
          ⟨hS, hNM, hID⟩, hrS, hdx, hr8, ?_, ?_⟩
        · rw [hrc1]; omega
        · intro i hi'
          rw [hrc1] at hi'
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with h | h
          · exact hpref i h
          · subst h; exact hid
      · simp only [LoopMem]
        rw [hrc1, rlPart_succ x hi]
        have q3 : 4 * (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat / 4 =
            (x.ids.getD s.regs.rcx.toBitVec.toNat 0#64).toNat := by omega
        rw [he, hid4, q3] at hm
        xsep hm
      · rw [hrc1]; omega
  · have hge : s.regs.rcx.toBitVec.ult s.regs.rsi.toBitVec = false := by assumption
    have hik : s.regs.rcx.toBitVec.toNat = x.ids.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; omega
    xend
    rw [hik, rlPart_full, hr8, hsp, hdi] at hm
    refine rl_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ?_ ?_
    · intro i hi
      have := hpref i (by omega)
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using this
    · show m ⊨ _
      simp only [IdCells]
      xsep hm

theorem pa_rlist_meets_code {k : Nat} (hk : XInfixAt code k) :
    rlC.Meets 0 (Kraken.Labels.label! "pa_rlist") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.pa_rlist := by rfl

/-- **`pa_rlist`, the pinned text.** The code the reader reads from the pinned text of `pa_rlist`, placed anywhere in any host program, meets `rlC`. -/
theorem pa_rlist_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.pa_rlist k) :
    rlC.Meets 0 (Kraken.Labels.label! "pa_rlist") :=
  pa_rlist_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PaRlist

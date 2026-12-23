import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.F1Ind

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PvNParams

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
pv_nparams:
  xorl %eax, %eax
  testq %rsi, %rsi
  jz pv_nparams__ret
  movq 104(%rdi), %rax⸩

def b1 : Program := ⸨prog|
pv_nparams__loop:
  testq %rsi, %rsi
  jz pv_nparams__ret
  cmpq 104(%rdi), %rax
  jnz cl_decline
  addq $160, %rdi
  subq $1, %rsi
  jmp pv_nparams__loop⸩

def b2 : Program := ⸨prog|
pv_nparams__ret:
  ret⸩

def code : Program := b0 ++ b1 ++ b2

theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pv_nparams := by rfl

/-- The ghost values of a call: INDBUF (base, words), the word offset of the first TYPE block, the type records. -/
structure Args where
  ib : BitVec 64
  IW : List (BitVec 64)
  o : Nat
  tys : List IndTypeRec

def ArgsOK (x : Args) (rdi rsi : BitVec 64) : Prop :=
  rdi = x.ib + BitVec.ofNat 64 (8 * x.o) ∧ rsi = BitVec.ofNat 64 x.tys.length ∧
  x.o + 20 * x.tys.length ≤ x.IW.length ∧ 8 * x.IW.length < 2 ^ 64 ∧
  ∀ i (hi : i < x.tys.length), wn x.IW (x.o + 20 * i + 13) = x.tys[i].numParams

/-- validateIndH's `nPd`: the first type's numParams, `0` for no type. -/
def nPd (x : Args) : Nat := (x.tys.map (·.numParams)).head?.getD 0

variable [XHost]

def pvNParamsC : Contract Args where
  pre x _ := x.ib ↦₆₄* x.IW
  args x t := ArgsOK x t.regs.rdi.toBitVec t.regs.rsi.toBitVec
  acc x _ := X86WP.RdOK x.ib (8 * x.IW.length)
  post x _ _ := x.ib ↦₆₄* x.IW
  res x _ s := s.regs.rax.toBitVec.toNat = nPd x ∧ (x.tys.map (·.numParams)).all (· == nPd x) = true
  ends _ t a s := GiveUpAt t a s

inductive Cut | entry | loop

/-- At the loop head: `rax` the first type's word 13, `i` types done, each with that numParams. -/
def LoopRegs (x : Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  x.o + 20 * x.tys.length ≤ x.IW.length ∧ 8 * x.IW.length < 2 ^ 64 ∧
  (∀ i (hi : i < x.tys.length), wn x.IW (x.o + 20 * i + 13) = x.tys[i].numParams) ∧
  X86WP.RdOK s.regs.rsp.toBitVec 8 ∧ x.tys ≠ [] ∧ s.regs.rax.toBitVec = x.IW.getD (x.o + 13) 0#64 ∧
  ∃ i, i ≤ x.tys.length ∧ s.regs.rdi.toBitVec = x.ib + BitVec.ofNat 64 (8 * (x.o + 20 * i)) ∧
    s.regs.rsi.toBitVec = BitVec.ofNat 64 (x.tys.length - i) ∧
    X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.IW.length - (x.o + 20 * i))) ∧
    ∀ j (hj : j < i) (hj' : j < x.tys.length), x.tys[j].numParams = wn x.IW (x.o + 13)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pv_nparams" | .loop => "pv_nparams__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        pvNParamsC.args x s ∧ pvNParamsC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((x.ib ↦₆₄* x.IW) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rsi.toBitVec.toNat

/-- A return of `pv_nparams`: what the contract's outcome asks, from the result and the memory. -/
theorem nparams_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = nPd x ∧ (x.tys.map (·.numParams)).all (· == nPd x) = true)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((x.ib ↦₆₄* x.IW) ∗ R)) :
    pvNParamsC.Outcome 0 x R ra t ⟨st, ra⟩ :=
  Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by omega) (ret_mem0 hm)⟩, hkept, hres⟩

omit [XHost] in
/-- With a first type, `nPd` is its numParams. -/
theorem nPd_of_ne {x : Args} (hne : 0 < x.tys.length) : nPd x = x.tys[0].numParams := by
  unfold nPd
  rw [List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem hne]
  rfl

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvNParamsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hlen, h64, hnp⟩, hacc, hrs⟩ := hpre
  have hrd : X86WP.RdOK s.regs.rdi.toBitVec (8 * (x.IW.length - (x.o + 20 * 0))) := by
    rw [hdi]
    exact hacc.within (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; omega)
  have hn64 : x.tys.length < 2 ^ 64 := by omega
  xrun hk
  all_goals first
    |
      (have hnz : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
       rw [hsi] at hnz
       have hne : 0 < x.tys.length := by have := bne_zero_of (by omega) hnz; omega
       have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.ib ↦₆₄* x.IW ∗ R) (by xent)
         (x.o + 13) (by omega) (addr := s.regs.rdi.toBitVec + 104#64)
         (by rw [hdi, show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, addr_add,
           show 8 * x.o + 104 = 8 * (x.o + 13) by omega])
       xrun hk
       xcut .loop
       · refine ⟨hsp, hsaved, hdf, hkept, hlen, h64, hnp, hrs, ?_, rfl, 0, Nat.zero_le _, by simpa using hdi,
           by simpa using hsi, hrd, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
         intro h; rw [h] at hne; exact absurd hne (by decide)
       · exact hm
       · show s.regs.rsi.toBitVec.toNat < 2 ^ 64 + 1
         have := s.regs.rsi.toBitVec.isLt
         omega)
    |
      (have hz : s.regs.rsi.toBitVec = 0#64 := by assumption
       rw [hsi] at hz
       have hin : x.tys.length = 0 := eq_zero_of (by omega) hz
       have hnil : x.tys = [] := List.length_eq_zero_iff.mp hin
       xend
       refine nparams_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_
         (by rw [← hsp]; exact hm)
       simp [nPd, hnil])

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (pvNParamsC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hlen, h64, hnp, hrs, hne, hax, i, hi, hdi, hsi, hrd, hdone⟩ := hpre
  have hn64 : x.tys.length < 2 ^ 64 := by omega
  have hpos : 0 < x.tys.length := List.length_pos_iff.mpr hne
  have h0 : nPd x = wn x.IW (x.o + 13) := by rw [nPd_of_ne hpos, ← hnp 0 hpos]
  xrun hk
  ·
    have hnz : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
    rw [hsi] at hnz
    have hlt : i < x.tys.length := by have := bne_zero_of (by omega) hnz; omega
    have r0 := rd_word (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ x.ib ↦₆₄* x.IW ∗ R) (by xent)
      (x.o + 20 * i + 13) (by omega) (addr := s.regs.rdi.toBitVec + 104#64)
      (by rw [hdi, show (104#64 : BitVec 64) = BitVec.ofNat 64 104 from rfl, addr_add,
        show 8 * (x.o + 20 * i) + 104 = 8 * (x.o + 20 * i + 13) by omega])
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨Or.inl rfl, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
    ·
      have heq : s.regs.rax.toBitVec = x.IW.getD (x.o + 20 * i + 13) 0#64 := by assumption
      have hmi : x.tys[i].numParams = wn x.IW (x.o + 13) := by
        rw [← hnp i hlt]; unfold wn; rw [← heq, hax]
      xcut .loop
      · refine ⟨hsp, hsaved, hdf, hkept, hlen, h64, hnp, hrs, hne, hax, i + 1, hlt, ?_, ?_, ?_, ?_⟩
        · show s.regs.rdi.toBitVec + 160#64 = _
          rw [hdi, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl, addr_add,
            show 8 * (x.o + 20 * i) + 160 = 8 * (x.o + 20 * (i + 1)) by omega]
        · show s.regs.rsi.toBitVec - 1#64 = _
          rw [hsi, sub_one_ofNat (by omega) (by omega),
            show x.tys.length - i - 1 = x.tys.length - (i + 1) by omega]
        · exact hrd.within (by
            rw [X86WP.bv_add_sub_cancel_left, show (160#64 : BitVec 64).toNat = 160 from rfl]; omega)
        · intro j hj hj'
          rcases Nat.lt_or_ge j i with h | h
          · exact hdone j h hj'
          · have e : j = i := by omega
            subst e; exact hmi
      · exact hm
      · show (s.regs.rsi.toBitVec - 1#64).toNat < s.regs.rsi.toBitVec.toNat
        rw [hsi, sub_one_ofNat (by omega) (by omega), ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
        omega
  ·
    have hz : s.regs.rsi.toBitVec = 0#64 := by assumption
    rw [hsi] at hz
    have hin : i = x.tys.length := by have := eq_zero_of (by omega) hz; omega
    xend
    refine nparams_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ⟨?_, ?_⟩
      (by rw [← hsp]; exact hm)
    · show s.regs.rax.toBitVec.toNat = _
      rw [hax, h0]
    · rw [List.all_eq_true]
      intro v hv
      obtain ⟨tt, ht, rfl⟩ := List.mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      simp [hdone j (by omega) hj, h0]

/-- **`pv_nparams` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pvNParams_meets_code {k : Nat} (hk : XInfixAt code k) :
    pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`pv_nparams`, the pinned text**, placed anywhere in any host program, meets `pvNParamsC`. -/
theorem pv_nparams_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pv_nparams k) :
    pvNParamsC.Meets 0 (Kraken.Labels.label! "pv_nparams") :=
  pvNParams_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PvNParams

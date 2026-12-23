import ConLecheX86.Prove.F1.DeclView
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86Text.Pa1
import X86WP.Heap.Store
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (end_mem)

namespace ConLecheX86.Prove.F1.PaPush

/-- `pa_push:` (13 instructions). -/
def code : Program := ⸨prog|
pa_push:
  movq 1088(%r14), %rax
  cmpq 1096(%r14), %rax
  jae cl_exhausted
  movq %rax, %r8
  shlq $5, %r8
  addq 1080(%r14), %r8
  movq %rdi, (%r8)
  movq %rsi, 8(%r8)
  movq %rdx, 16(%r8)
  movq %rcx, 24(%r8)
  leaq 1(%rax), %r9
  movq %r9, 1088(%r14)
  retq⸩

/-- The ghost value of a call: the declaration area's image. -/
structure Args where
  d : DeclImg

/-- The image after the push of the words `w0 .. w3`. -/
def pushed (d : DeclImg) (w0 w1 w2 w3 : BitVec 64) : DeclImg :=
  { d with dw := setRec d.dw d.n w0 w1 w2 w3, n := d.n + 1 }

variable [XHost]

/-- **The contract of `pa_push`.** -/
def pushC : Contract Args where
  pre x t := DeclCells t.regs.r14.toBitVec x.d
  args x _ := x.d.dw.length = 4 * x.d.cap ∧ x.d.n ≤ x.d.cap ∧ x.d.cap < 2 ^ 58
  post x t s := ⌜s.regs.rax.toBitVec.toNat = x.d.n ∧ x.d.n < x.d.cap⌝ ∗
    DeclCells t.regs.r14.toBitVec
      (pushed x.d t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rcx.toBitVec)
  ends _ t a s := GiveUpAt t a s
  acc x t := DeclAcc t.regs.r14.toBitVec x.d

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pa_push"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
        pushC.args x s ∧ pushC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pushC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- A return of `pa_push`: what the contract's outcome asks, from the result and the memory. -/
theorem push_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.toNat = x.d.n ∧ x.d.n < x.d.cap)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (DeclCells t.regs.r14.toBitVec
        (pushed x.d t.regs.rdi.toBitVec t.regs.rsi.toBitVec t.regs.rdx.toBitVec t.regs.rcx.toBitVec) ∗ R)) :
    pushC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [pushC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact SepProp.pure_intro hres

omit [XHost] in
theorem idx_c {n : Nat} (h : n < 2 ^ 58) (c : Nat) (hc : c < 32) :
    (BitVec.ofNat 64 n <<< 5 + BitVec.ofNat 64 c).toNat / 8 = 4 * n + c / 8 := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] in
theorem slot_toNat {n : Nat} (h : n < 2 ^ 58) : (BitVec.ofNat 64 n <<< 5).toNat = 32 * n := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pushC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hcx, ⟨hlen, hnle, hcap⟩,
    ⟨hS, hDB, hBB⟩, hrS⟩ := hpre
  simp only [pushC, DeclCells]
  rw [← h14]
  xrun hk
  ·
    xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, end_mem hm⟩
  · have hult : (BitVec.ofNat 64 x.d.n).ult (BitVec.ofNat 64 x.d.cap) = true := by assumption
    have hn : x.d.n < x.d.cap := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hult; omega
    have hsl := slot_toNat (n := x.d.n) (by omega)
    have hnl : 4 * x.d.n + 3 < x.d.dw.length := by omega
    have hcap' : x.d.n < 2 ^ 58 := by omega
    xrun hk
    xend
    have h0 : (BitVec.ofNat 64 x.d.n <<< 5).toNat / 8 = 4 * x.d.n := by rw [hsl]; omega
    rw [h0, idx_c hcap' 8 (by omega), idx_c hcap' 16 (by omega),
      idx_c hcap' 24 (by omega)] at hm
    have hset : (((x.d.dw.set (4 * x.d.n) s.regs.rdi.toBitVec).set (4 * x.d.n + 8 / 8)
        s.regs.rsi.toBitVec).set (4 * x.d.n + 16 / 8) s.regs.rdx.toBitVec).set (4 * x.d.n + 24 / 8)
        s.regs.rcx.toBitVec = setRec x.d.dw x.d.n t.regs.rdi.toBitVec t.regs.rsi.toBitVec
          t.regs.rdx.toBitVec t.regs.rcx.toBitVec := by
      rw [hdi, hsi, hdx, hcx]; rfl
    rw [hset] at hm
    refine push_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨by rw [BitVec.toNat_ofNat]; omega, hn⟩ ?_
    show m ⊨ _
    simp only [DeclCells, pushed]
    rw [hsp, h14] at hm
    have hn1 : BitVec.ofNat 64 x.d.n + 1#64 = BitVec.ofNat 64 (x.d.n + 1) := by
      rw [BitVec.ofNat_add]
    rw [hn1] at hm
    xsep hm

/-- **`pa_push` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pa_push_meets_code {k : Nat} (hk : XInfixAt code k) :
    pushC.Meets 0 (Kraken.Labels.label! "pa_push") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The block above is the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Pa1.fn.pa_push := by rfl

/-- **`pa_push`, the pinned text.** The code the reader reads from the pinned text of `pa_push`,
placed anywhere in any host program, meets `pushC`. -/
theorem pa_push_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pa1.fn.pa_push k) :
    pushC.Meets 0 (Kraken.Labels.label! "pa_push") :=
  pa_push_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.PaPush

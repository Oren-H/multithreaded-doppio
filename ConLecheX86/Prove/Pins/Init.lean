import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Pins.Init

def b0 : Program := ⸨prog|
pn_init:
  movq %rdi, 1416(%r14)
  movq %rsi, 1424(%r14)
  movq $0, 848(%r14)
  movq $0, 856(%r14)
  retq⸩

def code : Program := b0

/-- The ghost values of a call: the four words' old values and the pin buffer's length. -/
structure Args where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  d : BitVec 64
  n : Nat

variable [XHost]

def initC : Contract Args where
  pre x t := ((t.regs.r14.toBitVec + 1416#64) ↦₆₄ x.a) ∗ ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ x.b) ∗
    ((t.regs.r14.toBitVec + 848#64) ↦₆₄ x.c) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ x.d)
  args x t := t.regs.rsi.toNat = x.n
  post x t _ := ((t.regs.r14.toBitVec + 1416#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
    ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ BitVec.ofNat 64 x.n) ∗ ((t.regs.r14.toBitVec + 848#64) ↦₆₄ 0#64) ∗
    ((t.regs.r14.toBitVec + 856#64) ↦₆₄ 0#64)
  res _ t s := s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r14 = t.regs.r14
  ends _ _ _ _ := False
  acc _ t := X86WP.WrOK (t.regs.r14.toBitVec + 1416#64) 16 ∧ X86WP.WrOK (t.regs.r14.toBitVec + 848#64) 16

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pn_init"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        initC.args x s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        initC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (initC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

theorem initC_pre (x : Args) (t : MachineData) :
    initC.pre x t = (((t.regs.r14.toBitVec + 1416#64) ↦₆₄ x.a) ∗ ((t.regs.r14.toBitVec + 1424#64) ↦₆₄ x.b) ∗
      ((t.regs.r14.toBitVec + 848#64) ↦₆₄ x.c) ∗ ((t.regs.r14.toBitVec + 856#64) ↦₆₄ x.d)) := rfl

/-- A return of `pn_init`: what the contract's outcome asks, from the registers and the memory. -/
theorem init_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hdi : st.regs.rdi = t.regs.rdi) (hsi : st.regs.rsi = t.regs.rsi)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      (initC.post x t.noMem st.noMem ∗ R)) :
    initC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hdi, hsi, hsaved.2.2.2.2.1⟩
  apply sysv_ret_mem (by omega)
  simp only [BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (initC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hsi, hdi0, hsi0, ⟨hw0, hw1⟩, hrS⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [initC_pre, ← h14]
  xrun hk
  xend
  have hv : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.n := by
    rw [← (show s.regs.rsi.toNat = x.n from hsi)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt64.toNat, Nat.mod_eq_of_lt s.regs.rsi.toBitVec.isLt]
  refine init_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
    hdi0 hsi0 ?_
  show m ⊨ _
  simp only [initC]
  rw [hsp, hv, h14, hdi0] at hm
  xsep hm

/-- **`pn_init` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem pn_init_meets_code {k : Nat} (hk : XInfixAt code k) :
    initC.Meets 0 (Kraken.Labels.label! "pn_init") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, rfl, rfl, hacc,
      hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The hand-written block is the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Pins1b.fn.pn_init := by rfl

/-- **`pn_init`, the pinned text.** The code the reader reads from the pinned text of `pn_init`,
placed anywhere in any host program, meets `initC`: for every state block `S = r14` whose four pin words are
writable, every caller's frame and return address, the call returns with the System V registers kept, `rdi`,
`rsi`, `r14` kept, and `[S+1416] = rdi`, `[S+1424] = rsi`, `[S+848] = 0`, `[S+856] = 0`. -/
theorem pn_init_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Pins1b.fn.pn_init k) :
    initC.Meets 0 (Kraken.Labels.label! "pn_init") :=
  pn_init_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Pins.Init

import X86WP.Loop.Tactic
import ConLecheX86Text.F1Ind
import ConLecheX86.Prove.F1.Line
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.Desc

def b0 : Program := ⸨prog|
pi_desc:
  cmpl $1, %edi
  je pi_desc__type
  cmpl $2, %edi
  je pi_desc__ctor
  cmpl $3, %edi
  je pi_desc__rec
  cmpl $4, %edi
  je pi_desc__rule
  leaq pi_desc__tab_ind(%rip), %rax
  retq⸩

def b1 : Program := ⸨prog|
pi_desc__type:
  leaq pi_desc__tab_type(%rip), %rax
  retq⸩

def b2 : Program := ⸨prog|
pi_desc__ctor:
  leaq pi_desc__tab_ctor(%rip), %rax
  retq⸩

def b3 : Program := ⸨prog|
pi_desc__rec:
  leaq pi_desc__tab_rec(%rip), %rax
  retq⸩

def b4 : Program := ⸨prog|
pi_desc__rule:
  leaq pi_desc__tab_rule(%rip), %rax
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-- The label of the descriptor of kind `k` (pi_desc.s: 1 TYPE, 2 CTOR, 3 REC, 4 RULE, anything else IND). -/
def descLab (k : Nat) : String :=
  if k = 1 then "pi_desc__tab_type" else if k = 2 then "pi_desc__tab_ctor" else
  if k = 3 then "pi_desc__tab_rec" else if k = 4 then "pi_desc__tab_rule" else "pi_desc__tab_ind"

variable [XHost]

/-- The address of the descriptor of kind `k`. -/
def descAddr (k : Nat) : BitVec 64 := (Kraken.Labels.label! (descLab k)).toBitVec

/-- **`pi_desc`'s contract**: the ghost value is `k`, the low 32 bits of `rdi`; nothing handed over in memory; the
result `rax = descAddr k`; no end other than the return. -/
def descC : Contract Nat where
  pre _ _ := emp
  args k t := t.regs.rdi.toBitVec.toNat % 2 ^ 32 = k
  post _ _ _ := emp
  res k _ s := s.regs.rax.toBitVec = descAddr k

inductive Cut | entry

def cuts (k : Nat) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pi_desc"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        descC.args k s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (descC.pre k t.noMem ∗ R))
  meas
    | .entry => fun _ => 1

/-- A return of `pi_desc` with `rax` the descriptor's address. -/
theorem pd_ret {k : Nat} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = descAddr k)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    descC.Outcome 0 k R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [descC, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
/-- `cmpl $c, %edi` set ZF: the low 32 bits of `rdi` are `c`. -/
theorem k_of_eq {r : BitVec 64} {c : Nat} (hc : c < 2 ^ 32) (h : BitVec.setWidth 32 r = BitVec.ofNat 32 c) :
    r.toNat % 2 ^ 32 = c := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
  exact this

omit [XHost] in
/-- `cmpl $c, %edi` cleared ZF: the low 32 bits of `rdi` are not `c`. -/
theorem k_of_ne {r : BitVec 64} {c : Nat} (hc : c < 2 ^ 32)
    (h : (BitVec.setWidth 32 r == BitVec.ofNat 32 c) = false) : r.toNat % 2 ^ 32 ≠ c := by
  intro e; apply absurd h
  have : BitVec.setWidth 32 r = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, e]
  simp [this]

theorem r_entry {kc : Nat} (hk : XInfixAt code kc) (k : Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts k R ra t).Region (descC.Outcome 0 k R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hrS⟩ := hpre
  simp only [descC] at hmem hargs
  xrun hk
  all_goals
    xend
    rw [hsp] at hm
    refine pd_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    show _ = descAddr k
  ·
    have h1 : (BitVec.setWidth 32 s.regs.rdi.toBitVec == 1#32) = false := by assumption
    have h2 : (BitVec.setWidth 32 s.regs.rdi.toBitVec == 2#32) = false := by assumption
    have h3 : (BitVec.setWidth 32 s.regs.rdi.toBitVec == 3#32) = false := by assumption
    have h4 : (BitVec.setWidth 32 s.regs.rdi.toBitVec == 4#32) = false := by assumption
    have e1 := k_of_ne (by decide) h1
    have e2 := k_of_ne (by decide) h2
    have e3 := k_of_ne (by decide) h3
    have e4 := k_of_ne (by decide) h4
    rw [hargs] at e1 e2 e3 e4
    simp only [descAddr, descLab, e1, e2, e3, e4, ↓reduceIte]
  · have h : BitVec.setWidth 32 s.regs.rdi.toBitVec = 1#32 := by assumption
    have e := k_of_eq (by decide) h
    rw [hargs] at e; subst e; rfl
  · have h : BitVec.setWidth 32 s.regs.rdi.toBitVec = 2#32 := by assumption
    have e := k_of_eq (by decide) h
    rw [hargs] at e; subst e; rfl
  · have h : BitVec.setWidth 32 s.regs.rdi.toBitVec = 3#32 := by assumption
    have e := k_of_eq (by decide) h
    rw [hargs] at e; subst e; rfl
  · have h : BitVec.setWidth 32 s.regs.rdi.toBitVec = 4#32 := by assumption
    have e := k_of_eq (by decide) h
    rw [hargs] at e; subst e; rfl

/-- **`pi_desc` meets its contract** on every host that holds its code, at every placement `kc`. -/
theorem piDesc_meets_code {kc : Nat} (hk : XInfixAt code kc) :
    descC.Meets 0 (Kraken.Labels.label! "pi_desc") := by
  intro x R ra t hcall hargs _hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The hand-written blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F1Ind.fn.pi_desc := by rfl

/-- **`pi_desc` meets its contract**: the code the reader reads from the pinned text of `pi_desc`, placed anywhere
in any host program. -/
theorem pi_desc_meets {kc : Nat} (hk : XInfixAt ConLecheX86.Text.F1Ind.fn.pi_desc kc) :
    descC.Meets 0 (Kraken.Labels.label! "pi_desc") :=
  piDesc_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.Desc

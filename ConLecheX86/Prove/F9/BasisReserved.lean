import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Store
import ConLecheX86.Prove.F9.PinView
import ConLecheX86.M1.LinkHC
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.F9.BasisReserved

/-! ## The code -/

def b0 : Program := ⸨prog|
basis_reserved:
  cmpl 8192(%r14), %edi
  je basis_reserved__yes
  cmpl 8196(%r14), %edi
  je basis_reserved__yes
  cmpl 8200(%r14), %edi
  je basis_reserved__yes
  cmpl 8204(%r14), %edi
  je basis_reserved__yes
  cmpl 8208(%r14), %edi
  je basis_reserved__yes
  cmpl 8212(%r14), %edi
  je basis_reserved__yes
  cmpl 8216(%r14), %edi
  je basis_reserved__yes
  cmpl 8220(%r14), %edi
  je basis_reserved__yes
  cmpl 8224(%r14), %edi
  je basis_reserved__yes
  cmpl 8228(%r14), %edi
  je basis_reserved__yes
  cmpl 8232(%r14), %edi
  je basis_reserved__yes
  cmpl 8236(%r14), %edi
  je basis_reserved__yes
  cmpl 8240(%r14), %edi
  je basis_reserved__yes
  cmpl 8244(%r14), %edi
  je basis_reserved__yes
  cmpl 8248(%r14), %edi
  je basis_reserved__yes
  cmpl 8252(%r14), %edi
  je basis_reserved__yes
  xorl %eax, %eax
  retq⸩

def b1 : Program := ⸨prog|
basis_reserved__yes:
  movl $1, %eax
  retq⸩

def code : Program := b0 ++ b1

/-! ## The contract -/

/-- The ghost values of a call: the state block `S` (`r14`) and the H area's u32 cells. -/
structure Args where
  S : BitVec 64
  hs : List (BitVec 32)

/-- The caller-saved registers `basis_reserved` does not write (it writes `rax` and the flags only). -/
def Untouched (t s : MachineData) : Prop :=
  s.regs.rcx = t.regs.rcx ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
  s.regs.r8 = t.regs.r8 ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The contract of `basis_reserved` (System V: `edi` the name handle, `r14 = S`). -/
def basisReservedC [XHost] : Contract Args where
  pre x _ := (x.S + 8192#64) ↦₃₂* x.hs
  args x t := t.regs.r14.toBitVec = x.S ∧ 16 ≤ x.hs.length
  post x _ _ := (x.S + 8192#64) ↦₃₂* x.hs
  res x t s := s.regs.rax.toBitVec =
      (if (x.hs.take 16).contains (t.regs.rdi.toBitVec.setWidth 32) then 1#64 else 0#64) ∧ Untouched t s
  acc x _ := X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length)

/-! ## The cut table -/

inductive Cut | entry

variable [XHost]

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "basis_reserved"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ s.regs.r14.toBitVec = x.S ∧ 16 ≤ x.hs.length ∧
        X86WP.RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- The access fact of slot `i` of the H area, from the area's. The region proof gives the 16 slots' facts to the
stepping tactic as hypotheses: its access check is then an assumption, not an `omega` proof over the offset. -/
theorem acc_slot {r : BitVec 64} {n : Nat} (h : X86WP.RdOK (r + 8192#64) (4 * n)) (i : Nat) (hi : i < n) :
    X86WP.RdOK (r + BitVec.ofNat 64 (8192 + 4 * i)) 4 := by
  have := h.sub (4 * i) 4 (by omega)
  rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at this

omit [XHost] in
/-- A cell among the first 16 is in `hs.take 16`. -/
theorem take16_yes {hs : List (BitVec 32)} {v : BitVec 32} (hl : 16 ≤ hs.length)
    (h : ∃ k, v = hs.getD k 0#32 ∧ k < 16) : (hs.take 16).contains v = true := by
  obtain ⟨k, he, hk⟩ := h
  rw [List.contains_iff_mem, he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some]
  exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩

omit [XHost] in
/-- No cell among the first 16 is `v`. -/
theorem take16_no {hs : List (BitVec 32)} {v : BitVec 32} (hl : 16 ≤ hs.length)
    (h : ∀ k, k < 16 → (v == hs.getD k 0#32) = false) : (hs.take 16).contains v = false := by
  rw [Bool.eq_false_iff]
  intro hc
  rw [List.contains_iff_mem] at hc
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hc
  rw [List.length_take] at hk
  have hk16 : k < 16 := by omega
  have := h k hk16
  rw [List.getElem_take] at he
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← he] at this
  simp at this

/-- A return of `basis_reserved`. -/
theorem br_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec =
      if (x.hs.take 16).contains (t.regs.rdi.toBitVec.setWidth 32) then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((x.S + 8192#64) ↦₃₂* x.hs) ∗ R)) :
    basisReservedC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [basisReservedC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

theorem br_yes {k : Nat} (hk : XInfixAt code k) {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    {T : MachineState → Prop} (hT : ∀ q, basisReservedC.Outcome 0 x R ra t q → T q)
    (hsp : st.regs.rsp = t.regs.rsp) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hun : Untouched t st) (h14 : st.regs.r14.toBitVec = x.S) (h16 : 16 ≤ x.hs.length)
    (hrS : X86WP.RdOK st.regs.rsp.toBitVec 8)
    (hhit : ∃ i, BitVec.setWidth 32 st.regs.rdi.toBitVec = x.hs.getD i 0#32 ∧ i < 16) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "basis_reserved__yes") st
      (SepProp.Satisfies ((st.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((st.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ R))) := by
  have hc := take16_yes h16 hhit
  xrun hk
  refine exit_runs fun m hm => X86WP.Runs.done (hT _ ?_)
  rw [h14, hsp] at hm
  refine br_ret (by show st.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
  show (1#64 : BitVec 64) = _
  rw [← show st.regs.rdi = t.regs.rdi from hun.2.2.2.1]
  simp only [hc, ↓reduceIte]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (basisReservedC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, h14, h16, hrH, hrS⟩ := hpre
  have hdi : s.regs.rdi = t.regs.rdi := hun.2.2.2.1
  have rd : ∀ i c, i < 16 → c = 8192 + 4 * i → X86WP.MemRd (SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ R))) (s.regs.r14.toBitVec + BitVec.ofNat 64 c) .W32 (x.hs.getD i 0#32) := by
    rintro i c hi rfl
    have h := X86WP.Heap.MemRd.of_words32_in (P := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ R)) (a := s.regs.r14.toBitVec + 8192#64) (vs := x.hs)
      (ea := s.regs.r14.toBitVec + BitVec.ofNat 64 (8192 + 4 * i)) (off := 4 * i) (by xent)
      (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by omega) (by omega)
    rwa [show 4 * i / 4 = i by omega] at h
  have ac : ∀ i c, i < 16 → c = 8192 + 4 * i → X86WP.RdOK (s.regs.r14.toBitVec + BitVec.ofNat 64 c) 4 := by
    rintro i c hi rfl
    exact acc_slot hrH i (by omega)
  have yes := fun st hsp' hdf' hsaved' hkept' hun' h14' hrS' hhit => br_yes hk (x := x) (R := R) (ra := ra) (t := t) (st := st)
    (T := (cuts x R ra t).Tgt (basisReservedC.Outcome 0 x R ra t) ((cuts x R ra t).meas .entry s)) (fun _ h => Or.inl h)
    hsp' hdf' hsaved' hkept' hun' h14' h16 hrS' hhit
  clear hrH
  xstep 1
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 0 8192 (by decide) rfl) (ac 0 8192 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨0, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 1 8196 (by decide) rfl) (ac 1 8196 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨1, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 2 8200 (by decide) rfl) (ac 2 8200 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨2, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 3 8204 (by decide) rfl) (ac 3 8204 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨3, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 4 8208 (by decide) rfl) (ac 4 8208 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨4, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 5 8212 (by decide) rfl) (ac 5 8212 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨5, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 6 8216 (by decide) rfl) (ac 6 8216 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨6, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 7 8220 (by decide) rfl) (ac 7 8220 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨7, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 8 8224 (by decide) rfl) (ac 8 8224 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨8, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 9 8228 (by decide) rfl) (ac 9 8228 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨9, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 10 8232 (by decide) rfl) (ac 10 8232 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨10, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 11 8236 (by decide) rfl) (ac 11 8236 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨11, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 12 8240 (by decide) rfl) (ac 12 8240 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨12, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 13 8244 (by decide) rfl) (ac 13 8244 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨13, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 14 8248 (by decide) rfl) (ac 14 8248 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨14, by assumption, by decide⟩
  refine X86WP.wpS_cmp X86WP.RdM.reg32 (X86WP.OpRdM.of_rm (X86WP.RdM.mem X86WP.AddrEq.base_disp (rd 15 8252 (by decide) rfl) (ac 15 8252 (by decide) rfl))) ?_
  xstep 1
  · exact yes _ hsp hdf hsaved hkept hun h14 hrS ⟨15, by assumption, by decide⟩
  xrun hk
  xend
  rw [h14, hsp] at hm
  refine br_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
  rw [← hdi]
  show (0#64 : BitVec 64) = _
  have hc := take16_no h16 fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- **`basis_reserved` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem basisReserved_meets_code {k : Nat} (hk : XInfixAt code k) :
    basisReservedC.Meets 0 (Kraken.Labels.label! "basis_reserved") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨h14, h16⟩ := hargs
  have h14' : t.regs.r14.toBitVec = x.S := h14
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h14', h16, by rw [h14']; exact hacc, hstk.ret (by decide)⟩
    (by show t.dmem ⊨ _ ∗ _ ∗ (((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗ R)
        rw [h14']; exact hmem)

/-! ## The meaning: the 16 compares are con-leche's `reservedBasisNames.contains` -/

end ConLecheX86.Prove.F9.BasisReserved

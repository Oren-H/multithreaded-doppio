import ConLecheX86.F2.Prove.Env.InstallCvDefs
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.Prove.Env.InstallCv
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Env.LitRes (litSlots hsl Keeps leaf_ret)
open ConLecheX86.F2.Prove.Env.LitRes (litResC litWord)
open ConLecheX86.Prove.Env.InstallCv (or_shl_pack or_shl_pack' sw32_ofNat zext32_toNat six_sets cells0 low_bit bit_odd bit_even rdx_last rdx_next set_step pad_step tail_words idx4 exit_tail Cut Base)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.Store (pack)

namespace ConLecheX86.F2.Prove.Env.InstallCv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
env_install_cv:
  movl (%rsi), %r11d
  addq $2, %r11
  shrq %r11
  addq $6, %r11
  movq 1264(%r14), %r10
  movq 1256(%r14), %rax
  subq %rax, %r10
  shrq $3, %r10
  cmpq %r11, %r10
  jb cl_exhausted
  movq %r9, 24(%rax)
  movq $0, 32(%rax)
  movq $0, 40(%rax)
  movl %ecx, %ecx
  shlq $32, %r8
  orq %r8, %rcx
  movq %rcx, 16(%rax)
  movl %edx, %edx
  movq %r11, %rcx
  shlq $32, %rcx
  orq %rdx, %rcx
  movq %rcx, 0(%rax)
  movq %rax, %r10
  subq 1248(%r14), %r10
  shrq $3, %r10
  leaq 6(%r10), %rcx
  shlq $32, %rcx
  movl %edi, %edx
  orq %rdx, %rcx
  movq %rcx, 8(%rax)
  leaq (%rax,%r11,8), %rcx
  movq %rcx, 1256(%r14)
  movl %r10d, 16(%r15,%rdi,4)
  movl (%rsi), %r8d
  addq $1, %r8
  xorl %edx, %edx⸩

def b1 : Program := ⸨prog|
env_install_cv__copy:
  movl (%rsi,%rdx,4), %ecx
  movl %ecx, 48(%rax,%rdx,4)
  addq $1, %rdx
  cmpq %r8, %rdx
  jne env_install_cv__copy
  testb $1, %dl
  je env_install_cv__lit
  movl $0, 48(%rax,%rdx,4)⸩

def b2 : Program := ⸨prog|
env_install_cv__lit:
  jmp env_lit_res⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The ghost values and what the code computes -/

/-! ## The contract -/

variable [XHost]

open X86WP.Heap.SepProp

theorem top_sub (x : Args) (h : 8 * x.et < 2 ^ 64) : (top x - x.eb) >>> 3 = BitVec.ofNat 64 x.et := by
  apply BitVec.eq_of_toNat_eq
  unfold top
  rw [show x.eb + BitVec.ofNat 64 (8 * x.et) - x.eb = BitVec.ofNat 64 (8 * x.et) by
      rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  omega

theorem lim_shr (x : Args) (h : 8 * x.fr.length < 2 ^ 64) : ((lim x - top x) >>> 3).toNat = x.fr.length := by
  unfold lim
  rw [show top x + BitVec.ofNat 64 (8 * x.fr.length) - top x = BitVec.ofNat 64 (8 * x.fr.length) by
      rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
  omega

theorem r11_eq (x : Args) : ((BitVec.setWidth 64 (x.ls.getD 0 0#32) + 2#64) >>> 1 + 6#64) = BitVec.ofNat 64 (size x) := by
  apply BitVec.eq_of_toNat_eq
  have hv := (x.ls.getD 0 0#32).isLt
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat]
  unfold size cnt
  omega

theorem size_lt (x : Args) : size x < 2 ^ 32 := by
  have hv := (x.ls.getD 0 0#32).isLt
  unfold size cnt; omega

theorem r8_toNat (x : Args) : (BitVec.setWidth 64 (x.ls.getD 0 0#32) + 1#64).toNat = cnt x + 1 := by
  have hv := (x.ls.getD 0 0#32).isLt
  rw [BitVec.toNat_add, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat]
  unfold cnt; omega

theorem room_ult (x : Args) (h8 : 8 * x.fr.length < 2 ^ 64) {b : Bool}
    (h : ((lim x - top x) >>> 3).ult ((BitVec.setWidth 64 (x.ls.getD 0 0#32) + 2#64) >>> 1 + 6#64) = b) :
    decide (x.fr.length < size x) = b := by
  rw [r11_eq] at h
  rw [BitVec.ult_eq_decide] at h
  rw [lim_shr x h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (size_lt x) (by decide))] at h
  exact h

theorem cells_even (x : Args) (h : cnt x + 1 ≤ x.ls.length) : (cells x).length % 2 = 0 := by
  unfold cells
  split <;> simp only [List.length_append, List.length_take, List.length_cons, List.length_nil] <;> omega

theorem cells_len (x : Args) (h : cnt x + 1 ≤ x.ls.length) : (cells x).length = 2 * (size x - 6) := by
  unfold cells size
  split <;> simp only [List.length_append, List.length_take, List.length_cons, List.length_nil] <;> omega

theorem cells_odd (x : Args) (hc : cnt x % 2 = 1) (h : cnt x + 1 ≤ x.ls.length) :
    x.ls.take (cnt x + 1) ++ (halves (x.fr.drop 6)).drop (cnt x + 1) = cells x ++ halves (x.fr.drop (size x)) := by
  have e : cnt x + 1 = 2 * (size x - 6) := by unfold size; omega
  unfold cells
  rw [if_neg (by omega), List.append_nil, e, halves_drop, List.drop_drop]
  congr 3; unfold size; omega

/-- The same with the pad (`p` even). -/
theorem cells_pad (x : Args) (hc : cnt x % 2 = 0) (h : cnt x + 1 ≤ x.ls.length) (hr : size x ≤ x.fr.length) :
    (x.ls.take (cnt x + 1) ++ (halves (x.fr.drop 6)).drop (cnt x + 1)).set (cnt x + 1) 0#32 =
      cells x ++ halves (x.fr.drop (size x)) := by
  have hl : (x.ls.take (cnt x + 1)).length = cnt x + 1 := by simp only [List.length_take]; omega
  have e : cnt x + 2 = 2 * (size x - 6) := by unfold size; omega
  have hp := pad_step (x.ls.take (cnt x + 1)) ((halves (x.fr.drop 6)).drop (cnt x + 1)) 0#32
    (by rw [List.length_drop, length_halves, List.length_drop]; unfold size at hr; omega)
  rw [hl] at hp
  rw [hp]
  unfold cells
  rw [if_pos hc, List.drop_drop, show cnt x + 1 + 1 = 2 * (size x - 6) by omega, halves_drop, List.drop_drop]
  congr 3; unfold size; omega

def copyMem (x : Args) (t s : MachineData) (j : Nat) : SepProp :=
  (s.regs.r15.toBitVec ↦₃₂* nameSet x.us x.n x.et) ∗ ((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
    ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr) ∗ ((s.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
    ((s.regs.r14.toBitVec + 1256#64) ↦₆₄ (top x + BitVec.ofNat 64 (8 * size x))) ∗
    ((s.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x) ∗ (s.regs.rax.toBitVec ↦₆₄* hdr t x) ∗
    ((s.regs.rax.toBitVec + 48#64) ↦₃₂* (x.ls.take j ++ (halves (x.fr.drop 6)).drop j)) ∗
    (s.regs.rsi.toBitVec ↦₃₂* x.ls)

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "env_install_cv" | .copy => "env_install_cv__copy"
  pre
    | .entry => fun s => Base t s ∧ (s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8) ∧
        envCvC.args x s ∧ envCvC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .copy => fun s => Base t s ∧ envCvC.args x s ∧ envCvC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rax.toBitVec = top x ∧
        s.regs.r8.toBitVec.toNat = cnt x + 1 ∧ s.regs.rdx.toBitVec.toNat < cnt x + 1 ∧ size x ≤ x.fr.length ∧
        WrOK (s.regs.rax.toBitVec + 48#64) (4 * (halves (x.fr.drop 6)).length) ∧
        WrOK s.regs.rax.toBitVec (8 * (hdr t x).length)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (envCvC.pre x s.noMem ∗ R))
    | .copy => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (copyMem x t s s.regs.rdx.toBitVec.toNat ∗ R))
  meas
    | .entry => fun _ => cnt x + 2
    | .copy => fun s => cnt x + 1 - s.regs.rdx.toBitVec.toNat

/-- An end at `cl_exhausted` (ENV full): the contract's give-up, the caller's frame unchanged. -/
theorem exh_out {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hk : Kept t st)
    (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    envCvC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- An outcome of `env_lit_res` entered by the tail jump in `s` (frame `R'`) is an outcome of `env_install_cv` entered
in `t` (frame `R`), when `s` keeps what `Ret` and `Kept` read of `t` and the memory and registers carry over. -/
theorem outcome_lit {y : ConLecheX86.F2.Prove.Env.LitRes.Args} {R' R : SepProp} {x : Args} {ra : Int64} {t s : MachineData}
    {st : MachineState} (h : litResC.Outcome 0 y R' ra s st) (hsp : s.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hmem : ∀ m, m ⊨ (litResC.post y s.noMem st.data.noMem ∗ R') → m ⊨ (envCvC.post x t.noMem st.data.noMem ∗ R))
    (hres : Keeps s st.data → envCvC.res x t.noMem st.data.noMem) : envCvC.Outcome 0 x R ra t st := by
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres'⟩ | ⟨he, _⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
      b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, hres hres'⟩
    rw [← hsp]
    exact Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m h => hmem m h) h) hr4
  · exact he.elim

theorem exit_lit (hlit : litResC.Meets 0 (Kraken.Labels.label! "env_lit_res")) {x : Args} {R : SepProp} {ra : Int64}
    {t s : MachineData} {M : DataMem → Prop} {T : MachineState → Prop} (hb : Base t s)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hax : s.regs.rax.toBitVec = top x)
    (hroom : size x ≤ x.fr.length) (hargs : envCvC.args x s) (hacc : envCvC.acc x s)
    (hmem : ∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((s.regs.r15.toBitVec ↦₃₂* nameSet x.us x.n x.et) ∗ ((s.regs.r14.toBitVec + 8192#64) ↦₃₂* x.hs) ∗
        ((s.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr) ∗
        (((s.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
          ((s.regs.r14.toBitVec + 1256#64) ↦₆₄ (top x + BitVec.ofNat 64 (8 * size x))) ∗
          ((s.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x) ∗ (s.regs.rax.toBitVec ↦₆₄* hdr t x) ∗
          ((s.regs.rax.toBitVec + 48#64) ↦₃₂* (cells x ++ halves (x.fr.drop (size x)))) ∗
          (s.regs.rsi.toBitVec ↦₃₂* x.ls) ∗ R)))
    (hT : ∀ st, envCvC.Outcome 0 x R ra t st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "env_lit_res") s M := by
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hsi, hdi', h9⟩ := hb
  obtain ⟨hdi, hn, hnw, hl, hS, hcl, hgeo, het, hls⟩ := hargs
  obtain ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrL, hwN⟩ := hacc
  have hlen : (nameSet x.us x.n x.et).length = x.us.length := by unfold nameSet; exact List.length_set
  refine exit_tail hlit (x := ⟨nameSet x.us x.n x.et, x.hs, x.lr, x.n⟩) (ra := ra)
    (R := ((s.regs.r14.toBitVec + 1248#64) ↦₆₄ x.eb) ∗
          ((s.regs.r14.toBitVec + 1256#64) ↦₆₄ (top x + BitVec.ofNat 64 (8 * size x))) ∗
          ((s.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x) ∗ (s.regs.rax.toBitVec ↦₆₄* hdr t x) ∗
          ((s.regs.rax.toBitVec + 48#64) ↦₃₂* (cells x ++ halves (x.fr.drop (size x)))) ∗
          (s.regs.rsi.toBitVec ↦₃₂* x.ls) ∗ R) (by decide) ?_ hal hdf
    ⟨hdi, hn, hl, fun i hi => by rw [hlen]; exact hS i hi⟩ ⟨by rw [hlen]; exact hwB, hrH, hwL⟩ hstk ?_
  · intro m hm
    have := hmem m hm
    rw [BitVec.sub_zero, memRegion_zero, emp_sepConj, ConLecheX86.F2.Prove.Env.LitRes.litResC_pre]
    xsep this
  · intro m st _ ho
    refine hT st (outcome_lit ho hsp hsaved hkept ?_ ?_)
    · intro m' hm'
      rw [ConLecheX86.F2.Prove.Env.LitRes.litResC_post] at hm'
      show m' ⊨ cellsPost x t ∗ R
      have e := tail_words (top x) (hdr t x) rfl (cells x) (cells_even x hcl) (x.fr.drop (size x))
      unfold cellsPost
      simp only [crec]
      rw [← e, ← h14, ← h15, ← hsi]
      rw [hax] at hm'
      xsep hm'
    · rintro ⟨k1, k2, k3, k4, k5, k6, k7⟩
      exact ⟨by rw [k1]; exact hax, k2.trans hsi, k3.trans hdi', k5.trans h9, hroom⟩

set_option maxHeartbeats 4000000 in
theorem wpS_crecHdr {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P F : SepProp} {us ls : List (BitVec 32)} {h : List (BitVec 64)} {eb tp : BitVec 64}
    (hP : P ⊢ (u.regs.r15.toBitVec ↦₃₂* us) ∗ ((u.regs.r14.toBitVec + 1248#64) ↦₆₄ eb) ∗
      ((u.regs.r14.toBitVec + 1256#64) ↦₆₄ tp) ∗ (u.regs.rax.toBitVec ↦₆₄* h) ∗ (u.regs.rsi.toBitVec ↦₃₂* ls) ∗ F)
    (hwB : RdOK u.regs.r15.toBitVec (4 * us.length)) (hrEB : RdOK (u.regs.r14.toBitVec + 1248#64) 8)
    (hwET : WrOK (u.regs.r14.toBitVec + 1256#64) 8) (hwH : WrOK u.regs.rax.toBitVec (8 * h.length))
    (hwN : WrOK (u.regs.r15.toBitVec + u.regs.rdi.toBitVec * 4#64 + 16#64) 4)
    (hrL : RdOK u.regs.rsi.toBitVec (4 * ls.length)) (h6 : h.length = 6) (hl : 0 < ls.length)
    (hn : u.regs.rdi.toBitVec.toNat + 5 ≤ us.length) (hn32 : u.regs.rdi.toBitVec.toNat < 2 ^ 32)
    (k : ∀ st, wpS rest Q E { u with
        regs := { u.regs with
          rcx := .ofBitVec (u.regs.rax.toBitVec + u.regs.r11.toBitVec * 8#64)
          rdx := .ofBitVec 0#64
          r8 := .ofBitVec (BitVec.setWidth 64 (ls.getD 0 0#32) + 1#64)
          r10 := .ofBitVec ((u.regs.rax.toBitVec - eb) >>> 3) }
        status := st }
      (Satisfies ((u.regs.r15.toBitVec ↦₃₂* us.set (u.regs.rdi.toBitVec.toNat + 4)
            (BitVec.setWidth 32 ((u.regs.rax.toBitVec - eb) >>> 3))) ∗ ((u.regs.r14.toBitVec + 1248#64) ↦₆₄ eb) ∗
        ((u.regs.r14.toBitVec + 1256#64) ↦₆₄ (u.regs.rax.toBitVec + u.regs.r11.toBitVec * 8#64)) ∗
        (u.regs.rax.toBitVec ↦₆₄* [u.regs.r11.toBitVec <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 u.regs.rdx.toBitVec),
          ((u.regs.rax.toBitVec - eb) >>> 3 + 6#64) <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 u.regs.rdi.toBitVec),
          BitVec.setWidth 64 (BitVec.setWidth 32 u.regs.rcx.toBitVec) ||| u.regs.r8.toBitVec <<< 32, u.regs.r9.toBitVec, 0#64, 0#64]) ∗
        (u.regs.rsi.toBitVec ↦₃₂* ls) ∗ F))) :
    wpS (⸨prog|
      movq %r9, 24(%rax)
      movq $0, 32(%rax)
      movq $0, 40(%rax)
      movl %ecx, %ecx
      shlq $32, %r8
      orq %r8, %rcx
      movq %rcx, 16(%rax)
      movl %edx, %edx
      movq %r11, %rcx
      shlq $32, %rcx
      orq %rdx, %rcx
      movq %rcx, 0(%rax)
      movq %rax, %r10
      subq 1248(%r14), %r10
      shrq $3, %r10
      leaq 6(%r10), %rcx
      shlq $32, %rcx
      movl %edi, %edx
      orq %rdx, %rcx
      movq %rcx, 8(%rax)
      leaq (%rax,%r11,8), %rcx
      movq %rcx, 1256(%r14)
      movl %r10d, 16(%r15,%rdi,4)
      movl (%rsi), %r8d
      addq $1, %r8
      xorl %edx, %edx⸩ ++ rest) Q E u (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono hP hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 26
  rw [six_sets _ h6]
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) (k _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (envCvC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hb, ⟨hdx, hcx, h8⟩, ⟨hdi, hn, hnw, hl, hS, hcl, hgeo, het, hls⟩,
    ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrL, hwN⟩, hrS⟩ := hpre
  rw [envCvC_pre]
  unfold cellsPre
  have h8f : 8 * x.fr.length < 2 ^ 64 := by omega
  have h8e : 8 * x.et < 2 ^ 64 := by omega
  have hl0 : 0 < x.ls.length := by omega
  xstep 11
  ·
    obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hstk, hsi, hdi', h9⟩ := hb
    xend
    exact exh_out h14 h15 hdf hkept hm
  · have hroom : size x ≤ x.fr.length := by
      have := room_ult x h8f (by assumption)
      simp only [decide_eq_false_iff_not] at this
      omega
    have h6 : (x.fr.take 6).length = 6 := by simp only [List.length_take]; unfold size at hroom; omega
    have hwH : WrOK (top x) (8 * (x.fr.take 6).length) := by
      rw [h6]; have := hwF.sub 0 48 (by unfold size at hroom; omega); simpa using this
    have hwT : WrOK (top x + 48#64) (4 * (halves (x.fr.drop 6)).length) := by
      rw [length_halves, List.length_drop]
      exact hwF.sub 48 _ (by unfold size at hroom; omega)
    rw [show x.fr = x.fr.take 6 ++ x.fr.drop 6 from (List.take_append_drop 6 x.fr).symm, WordList.words_append,
      words_halves (top x + _) (x.fr.drop 6), h6, show BitVec.ofNat 64 (8 * 6) = 48#64 from rfl]
    refine wpS_crecHdr (us := x.us) (ls := x.ls) (h := x.fr.take 6) (eb := x.eb) (tp := top x) (F := ?FF) (by xent) hwB hrEB hwET hwH
      (by rw [show (16#64) = BitVec.ofNat 64 16 from rfl, ConLecheX86.Prove.Store.unit_adr hdi]; exact hwN) hrL h6 hl0 (by show s.regs.rdi.toBitVec.toNat + 5 ≤ _; omega) (by show s.regs.rdi.toBitVec.toNat < _; omega) ?_
    intro st
    xrun hk
    obtain ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hstk, hsi, hdi', h9⟩ := hb
    xcut .copy
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hstk, hsi, hdi', h9⟩,
        ⟨hdi, hn, hnw, hl, hS, hcl, hgeo, het, hls⟩, ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrL, hwN⟩, hrS, h14, h15, rfl,
        r8_toNat x, by simp, hroom, hwT, by rw [h6] at hwH; exact hwH⟩
    · have e0 : (BitVec.ofNat 64 (size x) <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) =
          pack (t.regs.rdx.toBitVec.toNat % 2 ^ 32) (size x) :=
        or_shl_pack (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (size_lt x) (by decide)))
          (by rw [zext32_toNat, hdx]) (Nat.mod_lt _ (by decide)) (size_lt x)
      have e1 : ((BitVec.ofNat 64 x.et + 6#64) <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) =
          pack x.n (x.et + 6) :=
        or_shl_pack (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
          (by rw [zext32_toNat, hdi]; exact Nat.mod_eq_of_lt hn) hn (by unfold size at hroom; omega)
      have e2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec) ||| s.regs.r8.toBitVec <<< 32) =
          pack (t.regs.rcx.toBitVec.toNat % 2 ^ 32) (t.regs.r8.toBitVec.toNat % 2 ^ 32) :=
        or_shl_pack' (by rw [h8]) (by rw [zext32_toNat, hcx]) (Nat.mod_lt _ (by decide))
      rw [top_sub x h8e, sw32_ofNat, r11_eq, e1, e0, WordList.ofNat_mul8, hdi, h9] at hm
      rw [e2] at hm
      simp only [copyMem, cells0, nameSet, hdr]
      xsep hm
    · omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_copy {k : Nat} (hk : XInfixAt code k) (hlit : litResC.Meets 0 (Kraken.Labels.label! "env_lit_res")) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (envCvC.Outcome 0 x R ra t) .copy := by
  xenter hk
  obtain ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hstk, hsi, hdi', h9⟩,
    ⟨hdi, hn, hnw, hl, hS, hcl, hgeo, het, hls⟩, ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrL, hwN⟩, hrS, h14', h15', hax,
    hr8, hdx, hroom, hwT, hwH⟩ := hpre
  have hX : (halves (x.fr.drop 6)).length = 2 * (x.fr.length - 6) := by rw [length_halves, List.length_drop]
  have hsz : 2 * (size x - 6) ≤ 2 * (x.fr.length - 6) := by omega
  have hcs : cnt x + 1 ≤ 2 * (size x - 6) := by unfold size; omega
  have hlen : (x.ls.take s.regs.rdx.toBitVec.toNat ++ (halves (x.fr.drop 6)).drop s.regs.rdx.toBitVec.toNat).length =
      2 * (x.fr.length - 6) := by
    simp only [List.length_append, List.length_take, List.length_drop, hX]; omega
  have hwT' : WrOK (s.regs.rax.toBitVec + 48#64)
      (4 * (x.ls.take s.regs.rdx.toBitVec.toNat ++ (halves (x.fr.drop 6)).drop s.regs.rdx.toBitVec.toNat).length) := by
    rw [hlen, ← hX]; exact hwT
  unfold copyMem
  xstep 8
  ·
    have ⟨hd1, hd2⟩ := rdx_next (by assumption) hr8 hdx
    xcut .copy
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hstk, hsi, hdi', h9⟩,
        ⟨hdi, hn, hnw, hl, hS, hcl, hgeo, het, hls⟩, ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrL, hwN⟩, hrS, h14', h15', hax,
        hr8, by rw [hd1]; exact hd2, hroom, hwT, hwH⟩
    · have hj : s.regs.rdx.toBitVec.toNat < 2 ^ 62 := by have := (x.ls.getD 0 0#32).isLt; unfold cnt at hdx; omega
      rw [idx4 _ _ hj, set_step _ _ _ _ (by omega) (by rw [hX]; omega)] at hm
      simp only [copyMem]
      rw [hd1]
      xsep hm
    · rw [hd1]; omega
  ·
    have hlast := rdx_last (by assumption) hr8 hdx
    have hevn := bit_even (by assumption)
    have hr1 : (s.regs.rdx.toBitVec + 1#64).toNat = cnt x + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := (x.ls.getD 0 0#32).isLt; unfold cnt at hlast ⊢; omega
    have hod : cnt x % 2 = 1 := by omega
    have hj : s.regs.rdx.toBitVec.toNat < 2 ^ 62 := by have := (x.ls.getD 0 0#32).isLt; unfold cnt at hdx; omega
    xrun hk
    refine exit_lit hlit ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hstk, hsi, hdi', h9⟩ h14' h15' hax hroom
      ⟨hdi, hn, hnw, hl, hS, hcl, hgeo, het, hls⟩ ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrL, hwN⟩ ?_ (fun st h => Or.inl h)
    intro m hm
    rw [idx4 _ _ hj, set_step _ _ _ _ (by omega) (by rw [hX]; omega), hlast, cells_odd x hod hcl] at hm
    xsep hm
  ·
    have hlast := rdx_last (by assumption) hr8 hdx
    have hodd := bit_odd (by assumption)
    have hr1 : (s.regs.rdx.toBitVec + 1#64).toNat = cnt x + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := (x.ls.getD 0 0#32).isLt; unfold cnt at hlast ⊢; omega
    have hev : cnt x % 2 = 0 := by omega
    have hpad : cnt x + 1 < 2 * (x.fr.length - 6) := by unfold size at hroom; omega
    have hj : s.regs.rdx.toBitVec.toNat < 2 ^ 62 := by have := (x.ls.getD 0 0#32).isLt; unfold cnt at hdx; omega
    have hj' : (s.regs.rdx.toBitVec + 1#64).toNat < 2 ^ 62 := by have := (x.ls.getD 0 0#32).isLt; unfold cnt at hr1; omega
    rw [idx4 _ _ hj, set_step _ _ _ _ (by omega) (by rw [hX]; omega), hlast]
    have hlen2 : (x.ls.take (cnt x + 1) ++ (halves (x.fr.drop 6)).drop (cnt x + 1)).length = 2 * (x.fr.length - 6) := by
      simp only [List.length_append, List.length_take, List.length_drop, hX]; omega
    have hwT2 : WrOK (s.regs.rax.toBitVec + 48#64)
        (4 * (x.ls.take (cnt x + 1) ++ (halves (x.fr.drop 6)).drop (cnt x + 1)).length) := by
      rw [hlen2, ← hX]; exact hwT
    xrun hk
    refine exit_lit hlit ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hal, hstk, hsi, hdi', h9⟩ h14' h15' hax hroom
      ⟨hdi, hn, hnw, hl, hS, hcl, hgeo, het, hls⟩ ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrL, hwN⟩ ?_ (fun st h => Or.inl h)
    intro m hm
    rw [idx4 _ _ hj', hr1, cells_pad x hev hcl hroom] at hm
    xsep hm

/-! ## The contract is met -/

/-- **`env_install_cv` meets its contract** on every host that holds its code, at every placement `k`, whenever
`env_lit_res` (its tail) meets `litResC` (`LitRes.env_lit_res_meets`). -/
theorem env_install_cv_meets_code {k : Nat} (hk : XInfixAt code k)
    (hlit : litResC.Meets 0 (Kraken.Labels.label! "env_lit_res")) :
    envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .copy => r_copy hk hlit x R ra t)
    .entry rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hstk, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.Env.InstallCv

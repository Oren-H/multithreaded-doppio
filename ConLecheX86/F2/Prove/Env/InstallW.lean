import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.InstallCv
import ConLecheX86.Prove.Env.InstallW

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt RdOK WrOK)
open ConLecheX86.Prove.Env.Halves
open ConLecheX86.Prove.Env.LitRes (litSlots hsl)
open ConLecheX86.F2.Prove.Env.LitRes (litWord)
open ConLecheX86.F2.Prove.Env.InstallCv (envCvC top lim cnt size nameSet cells cellsPre cellsPost hdr crec
  envCvC_pre)
open ConLecheX86.Prove.Env.InstallCv (exit_tail zext32_toNat)
open ConLecheX86.Prove.Env.InstallW (codeAx codeThm codeOp codeDefn Kind kAx kThm kDefn hintB Base hi32_mul8
  defn_rdx defn_r8 defn_r9)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.Store (pack)

namespace ConLecheX86.F2.Prove.Env.InstallW

theorem codeAx_eq_text : codeAx = ConLecheX86.Text.F2.fn.env_install_axiom := by rfl
theorem codeThm_eq_text : codeThm = ConLecheX86.Text.F2.fn.env_install_thm := by rfl
theorem codeOp_eq_text : codeOp = ConLecheX86.Text.F2.fn.env_install_opaque := by rfl
theorem codeDefn_eq_text : codeDefn = ConLecheX86.Text.F2.fn.env_install_defn := by rfl

/-! ## The ghost values and the contract -/

structure Args where
  cv : ConLecheX86.F2.Prove.Env.InstallCv.Args
  rw : List (BitVec 64)
  bb : BitVec 64
  bw : List (BitVec 64)

def wd (x : Args) (j : Nat) : BitVec 64 := x.rw.getD j 0#64

/-- The lps list's word offset in BLOCK: `w1`'s high half. -/
def off (x : Args) : Nat := (wd x 1).toNat / 2 ^ 32

/-- The CREC header a wrapper's install writes. -/
def hdrW (K : Kind) (x : Args) : List (BitVec 64) :=
  [pack (K.c0 x.rw) (size x.cv), pack x.cv.n (x.cv.et + 6), pack ((wd x 2).toNat % 2 ^ 32) (K.val x.rw), K.c3 x.rw,
    0#64, 0#64]

/-- The cells before the call. -/
def preW (x : Args) (t : MachineData) : SepProp :=
  X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.cv.us ∗ ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.cv.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.cv.lr) ∗ ((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.cv.eb) ∗
    ((t.regs.r14.toBitVec + 1256#64) ↦₆₄ top x.cv) ∗ ((t.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x.cv) ∗
    (top x.cv ↦₆₄* x.cv.fr) ∗ ((t.regs.r14.toBitVec + 1112#64) ↦₆₄ x.bb) ∗ (x.bb ↦₆₄* x.bw) ∗
    (t.regs.rdi.toBitVec ↦₆₄* x.rw)

/-- The cells after a successful install. -/
def postW (K : Kind) (x : Args) (t : MachineData) : SepProp :=
  X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (nameSet x.cv.us x.cv.n x.cv.et) ∗
    ((t.regs.r14.toBitVec + 8192#64) ↦₃₂* x.cv.hs) ∗
    ((t.regs.r14.toBitVec + 704#64) ↦₆₄ litWord x.cv.lr (nameSet x.cv.us x.cv.n x.cv.et) x.cv.hs x.cv.n) ∗
    ((t.regs.r14.toBitVec + 1248#64) ↦₆₄ x.cv.eb) ∗
    ((t.regs.r14.toBitVec + 1256#64) ↦₆₄ (top x.cv + BitVec.ofNat 64 (8 * size x.cv))) ∗
    ((t.regs.r14.toBitVec + 1264#64) ↦₆₄ lim x.cv) ∗
    (top x.cv ↦₆₄* (hdrW K x ++ join32 (cells x.cv) ++ x.cv.fr.drop (size x.cv))) ∗
    ((t.regs.r14.toBitVec + 1112#64) ↦₆₄ x.bb) ∗ (x.bb ↦₆₄* x.bw) ∗ (t.regs.rdi.toBitVec ↦₆₄* x.rw)

variable [XHost]

def wC (K : Kind) : Contract Args where
  pre x t := preW x t
  args x _ := x.rw.length = 4 ∧ x.cv.n = (wd x 1).toNat % 2 ^ 32 ∧ x.cv.ls = halves (x.bw.drop (off x)) ∧
    off x ≤ x.bw.length ∧ x.bb.toNat + 8 * x.bw.length < 2 ^ 64 ∧
    x.cv.n + 5 ≤ x.cv.us.length ∧ 101 ≤ x.cv.hs.length ∧ (∀ i ∈ litSlots, hsl x.cv.hs i + 5 ≤ x.cv.us.length) ∧
    cnt x.cv + 1 ≤ x.cv.ls.length ∧ 8 * (x.cv.et + x.cv.fr.length) < 2 ^ 64 ∧
    x.cv.et + x.cv.fr.length ≤ 2 ^ 32
  post x t _ := postW K x t
  res x _ s := s.regs.rax.toBitVec = top x.cv ∧ size x.cv ≤ x.cv.fr.length
  ends _ t a s := GiveUpAt t a s
  acc x t := WrOK t.regs.r15.toBitVec (4 * x.cv.us.length) ∧
    RdOK (t.regs.r14.toBitVec + 8192#64) (4 * x.cv.hs.length) ∧
    WrOK (t.regs.r14.toBitVec + 704#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1248#64) 8 ∧
    WrOK (t.regs.r14.toBitVec + 1256#64) 8 ∧ RdOK (t.regs.r14.toBitVec + 1264#64) 8 ∧
    WrOK (top x.cv) (8 * x.cv.fr.length) ∧ RdOK (t.regs.r14.toBitVec + 1112#64) 8 ∧
    RdOK x.bb (8 * x.bw.length) ∧ RdOK t.regs.rdi.toBitVec (8 * x.rw.length)

theorem wC_pre (K : Kind) (x : Args) (u : MachineData) : (wC K).pre x u = preW x u := rfl

open X86WP.Heap.SepProp

def cuts (K : Kind) (l : String) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts ConLecheX86.Prove.Env.InstallW.Cut where
  lab | .entry => l
  pre | .entry => fun s => Base t s ∧ (wC K).args x s ∧ (wC K).acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((wC K).pre x s.noMem ∗ R))
  meas | .entry => fun _ => 0

/-- The access facts of the entry cut, stated at the function's entry. -/
theorem acc_of_base {K : Kind} {x : Args} {t s : MachineData} (hb : Base t s) (h : (wC K).acc x s) :
    (wC K).acc x t := by
  obtain ⟨_, ⟨_, _, _, _, h14, h15⟩, _, _, _, _, hdi⟩ := hb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  rw [h15] at a1
  rw [h14] at a2 a3 a4 a5 a6 a8
  rw [hdi] at a10
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩

omit [XHost] in
/-- BLOCK's words split at the lps list: the words before it, and the list as u32 cells. -/
theorem block_split (x : Args) (h : off x ≤ x.bw.length) :
    (x.bb ↦₆₄* x.bw) = (x.bb ↦₆₄* x.bw.take (off x)) ∗
      ((x.bb + BitVec.ofNat 64 (8 * off x)) ↦₃₂* halves (x.bw.drop (off x))) := by
  have hl : (x.bw.take (off x)).length = off x := by rw [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop (off x) x.bw]
  rw [WordList.words_append, hl, words_halves (x.bb + BitVec.ofNat 64 (8 * off x)) (x.bw.drop (off x))]

/-! ## The tail jump into `env_install_cv` -/

/-- **The tail jump to `env_install_cv`**: at the jump the registers hold its arguments from the
record, the cells are the wrapper's pre (BLOCK split at the list), and every outcome of `envCvC` is one of `wC K`. -/
theorem exit_cv (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) {K : Kind} {x : Args} {R : SepProp}
    {ra : Int64} {t u : MachineData} {M : DataMem → Prop} {T : MachineState → Prop}
    (hsp : u.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t u) (hdf : u.df = false)
    (hkept : Kept t u) (hal : Kraken.X64.Stack.EntryAligned u) (hstk : StackOK 0 u)
    (hdi : u.regs.rdi.toBitVec.toNat = x.cv.n) (hsi : u.regs.rsi.toBitVec = x.bb + BitVec.ofNat 64 (8 * off x))
    (hdx : u.regs.rdx.toBitVec.toNat % 2 ^ 32 = K.c0 x.rw)
    (hcx : u.regs.rcx.toBitVec.toNat % 2 ^ 32 = (wd x 2).toNat % 2 ^ 32)
    (h8 : u.regs.r8.toBitVec.toNat % 2 ^ 32 = K.val x.rw) (h9 : u.regs.r9.toBitVec = K.c3 x.rw)
    (hargs : (wC K).args x t) (hacc : (wC K).acc x t)
    (hmem : ∀ m, M m → m ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (preW x t ∗ R))
    (hT : ∀ st, (wC K).Outcome 0 x R ra t st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "env_install_cv") u M := by
  obtain ⟨hl4, hn, hls, hoff, hbb, hnw, hhs, hS, hcl, hgeo, het⟩ := hargs
  obtain ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrBB, hrBW, hrR⟩ := hacc
  have hsv := hsaved
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsv
  have hlsl : x.cv.ls.length = 2 * (x.bw.length - off x) := by rw [hls, length_halves, List.length_drop]
  have hn32 : x.cv.n < 2 ^ 32 := by rw [hn]; exact Nat.mod_lt _ (by decide)
  have hrL : RdOK u.regs.rsi.toBitVec (4 * x.cv.ls.length) := by
    rw [hsi, hlsl]
    exact hrBW.sub (8 * off x) _ (by omega)
  refine exit_tail hcv (x := x.cv) (ra := ra)
    (R := ((t.regs.r14.toBitVec + 1112#64) ↦₆₄ x.bb) ∗ (x.bb ↦₆₄* x.bw.take (off x)) ∗
      (t.regs.rdi.toBitVec ↦₆₄* x.rw) ∗ R) (by decide) ?_ hal hdf
    ⟨hdi, hn32, hnw, hhs, hS, hcl, hgeo, het, by omega⟩
    ⟨by rw [a6]; exact hwB, by rw [a5]; exact hrH, by rw [a5]; exact hwL, by rw [a5]; exact hrEB,
      by rw [a5]; exact hwET, by rw [a5]; exact hrEL, hwF, hrL⟩ hstk ?_
  · intro m hm
    have h := hmem m hm
    unfold preW at h
    rw [block_split x hoff] at h
    rw [BitVec.sub_zero, memRegion_zero, emp_sepConj, envCvC_pre]
    unfold cellsPre
    rw [a5, a6, hsi, hls]
    xsep h
  · intro m st _ ho
    apply hT st
    rcases ho with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres⟩ | ⟨⟨hg, h14', h15', hdf', hk'⟩, hm'⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
      obtain ⟨k1, _, _, _, k5⟩ := hres
      refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
        b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, k1, k5⟩
      rw [← hsp]
      refine Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m h => ?_) h) hr4
      show m ⊨ postW K x t ∗ R
      have ehd : hdr u.noMem x.cv = hdrW K x := by
        unfold hdr hdrW
        simp only [hdx, hcx, h8, h9, wd]
      have h' : m ⊨ cellsPost x.cv u.noMem ∗ _ := h
      unfold cellsPost at h'
      simp only [crec] at h'
      rw [ehd, a5, a6, hsi, hls] at h'
      unfold postW
      rw [block_split x hoff]
      xsep h'
    · refine Or.inr ⟨⟨hg, h14'.trans a5, h15'.trans a6, hdf', ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩, ?_⟩
      rw [← SepProp.sepConj_assoc, ← SepProp.sepConj_assoc, ← SepProp.sepConj_assoc] at hm'
      exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm'

/-! ## The regions -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_ax {k : Nat} (hk : XInfixAt codeAx k) (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts kAx "env_install_axiom" x R ra t).Region ((wC kAx).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hb, hargs, hacc, hrS⟩ := hpre
  have hacc' := acc_of_base hb hacc
  have hargs' := hargs
  obtain ⟨hl4, hn, hls, hoff, hbb, hnw, hhs, hS, hcl, hgeo, het⟩ := hargs'
  obtain ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrBB, hrBW, hrR⟩ := hacc
  have hb' := hb
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi'⟩ := hb'
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [wC_pre]
  unfold preW
  xrun hk
  exact exit_cv hcv hsp hsaved hdf hkept hal hstk (by rw [hn]; exact zext32_toNat _) (by rw [hi32_mul8]; rfl) rfl
    (by rw [zext32_toNat, Nat.mod_mod]; rfl) rfl rfl hargs hacc'
    (fun m hm => by unfold preW; rw [← h14, ← h15, ← hdi']; exact hm) (fun st h => Or.inl h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_thm {k : Nat} (hk : XInfixAt codeThm k) (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts kThm "env_install_thm" x R ra t).Region ((wC kThm).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hb, hargs, hacc, hrS⟩ := hpre
  have hacc' := acc_of_base hb hacc
  have hargs' := hargs
  obtain ⟨hl4, hn, hls, hoff, hbb, hnw, hhs, hS, hcl, hgeo, het⟩ := hargs'
  obtain ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrBB, hrBW, hrR⟩ := hacc
  have hb' := hb
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi'⟩ := hb'
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [wC_pre]
  unfold preW
  xrun hk
  exact exit_cv hcv hsp hsaved hdf hkept hal hstk (by rw [hn]; exact zext32_toNat _) (by rw [hi32_mul8]; rfl) rfl
    (by rw [zext32_toNat, Nat.mod_mod]; rfl) rfl rfl hargs hacc'
    (fun m hm => by unfold preW; rw [← h14, ← h15, ← hdi']; exact hm) (fun st h => Or.inl h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_op {k : Nat} (hk : XInfixAt codeOp k) (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts kAx "env_install_opaque" x R ra t).Region ((wC kAx).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hb, hargs, hacc, hrS⟩ := hpre
  have hacc' := acc_of_base hb hacc
  have hargs' := hargs
  obtain ⟨hl4, hn, hls, hoff, hbb, hnw, hhs, hS, hcl, hgeo, het⟩ := hargs'
  obtain ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrBB, hrBW, hrR⟩ := hacc
  have hb' := hb
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi'⟩ := hb'
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [wC_pre]
  unfold preW
  xrun hk
  exact exit_cv hcv hsp hsaved hdf hkept hal hstk (by rw [hn]; exact zext32_toNat _) (by rw [hi32_mul8]; rfl) rfl
    (by rw [zext32_toNat, Nat.mod_mod]; rfl) rfl rfl hargs hacc'
    (fun m hm => by unfold preW; rw [← h14, ← h15, ← hdi']; exact hm) (fun st h => Or.inl h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_defn {k : Nat} (hk : XInfixAt codeDefn k) (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts kDefn "env_install_defn" x R ra t).Region ((wC kDefn).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hb, hargs, hacc, hrS⟩ := hpre
  have hacc' := acc_of_base hb hacc
  have hargs' := hargs
  obtain ⟨hl4, hn, hls, hoff, hbb, hnw, hhs, hS, hcl, hgeo, het⟩ := hargs'
  obtain ⟨hwB, hrH, hwL, hrEB, hwET, hrEL, hwF, hrBB, hrBW, hrR⟩ := hacc
  have hb' := hb
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hstk, hdi'⟩ := hb'
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rw [wC_pre]
  unfold preW
  xrun hk
  exact exit_cv hcv hsp hsaved hdf hkept hal hstk (by rw [hn]; exact zext32_toNat _) (by rw [hi32_mul8]; rfl)
    (defn_rdx _) (by rw [zext32_toNat, Nat.mod_mod]; rfl) (defn_r8 _) (defn_r9 _ _) hargs hacc'
    (fun m hm => by unfold preW; rw [← h14, ← h15, ← hdi']; exact hm) (fun st h => Or.inl h)

/-! ## The contracts are met -/

theorem env_install_axiom_meets_code {k : Nat} (hk : XInfixAt codeAx k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kAx).Meets 0 (Kraken.Labels.label! "env_install_axiom") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts kAx "env_install_axiom" x R ra t).runs_label (fun | .entry => r_ax hk hcv x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hstk, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem
theorem env_install_thm_meets_code {k : Nat} (hk : XInfixAt codeThm k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kThm).Meets 0 (Kraken.Labels.label! "env_install_thm") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts kThm "env_install_thm" x R ra t).runs_label (fun | .entry => r_thm hk hcv x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hstk, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem
theorem env_install_opaque_meets_code {k : Nat} (hk : XInfixAt codeOp k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kAx).Meets 0 (Kraken.Labels.label! "env_install_opaque") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts kAx "env_install_opaque" x R ra t).runs_label (fun | .entry => r_op hk hcv x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hstk, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem
theorem env_install_defn_meets_code {k : Nat} (hk : XInfixAt codeDefn k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kDefn).Meets 0 (Kraken.Labels.label! "env_install_defn") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts kDefn "env_install_defn" x R ra t).runs_label (fun | .entry => r_defn hk hcv x R ra t) .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hstk, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

theorem env_install_axiom_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_axiom k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kAx).Meets 0 (Kraken.Labels.label! "env_install_axiom") :=
  env_install_axiom_meets_code (codeAx_eq_text ▸ hk) hcv

theorem env_install_thm_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_thm k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kThm).Meets 0 (Kraken.Labels.label! "env_install_thm") :=
  env_install_thm_meets_code (codeThm_eq_text ▸ hk) hcv

theorem env_install_opaque_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_opaque k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kAx).Meets 0 (Kraken.Labels.label! "env_install_opaque") :=
  env_install_opaque_meets_code (codeOp_eq_text ▸ hk) hcv

theorem env_install_defn_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_install_defn k)
    (hcv : envCvC.Meets 0 (Kraken.Labels.label! "env_install_cv")) :
    (wC kDefn).Meets 0 (Kraken.Labels.label! "env_install_defn") :=
  env_install_defn_meets_code (codeDefn_eq_text ▸ hk) hcv

end ConLecheX86.F2.Prove.Env.InstallW

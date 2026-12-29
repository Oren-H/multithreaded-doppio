import ConLecheX86.F2.Prove.F9.ArmsDTO
import ConLecheX86.Prove.F9.DeclKindX
import DoppioParModel.Record
import DoppioParAsm.Counter

/-!
# `rg_decl_kind` of a worker

The text is `checker/par/asm/rg_decl_kind.s`. While the counter at 2560 is not 0 it counts down, and it sends a theorem, an
ordinary definition or an ordinary opaque with a name that is not declared yet straight to the install; every other record
goes the way of the release, to its check by kind. `declKind_cnt`: this is the function `recordM` of the model.

What it asks of the arms' view is in `RecView`: how a name node says whether the name is declared, and that the cursor
goes on over the terms of the record without a change in memory (in a checked record `names_pass` moves it).
-/

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.DTO
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclRd DeclCells RecAt declTag)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.ArmX (withTbl kindXC withTbl_pre)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells TblAcc)
open ConLecheX86.Prove ConLecheX86.Prove.F9

namespace Doppio.Par

noncomputable section

/-! ## The text -/

def kb0 : Program := ⸨prog|
rg_decl_kind:
  movl %edi, %eax
  shlq $5, %rax
  addq 1080(%r14), %rax
  movq %rax, %rcx
  movzbl (%rax), %eax
  cmpq $0, 2560(%r14)
  jne rg_decl_kind__before⸩

def kb1 : Program := ⸨prog|
rg_decl_kind__check:
  cmpl $3, %eax
  je check_thm_val
  cmpl $2, %eax
  je check_defn_val
  cmpl $6, %eax
  je ib_check_ind_decl
  cmpl $1, %eax
  je check_axiom
  cmpl $4, %eax
  je check_opaque_val
  cmpl $5, %eax
  je check_quot
  jmp cl_exhausted⸩

def kb2 : Program := ⸨prog|
rg_decl_kind__before:
  subq $1, 2560(%r14)
  movl %eax, %edx
  subl $2, %edx
  cmpl $2, %edx
  ja rg_decl_kind__check
  movl 8(%rcx), %edx
  cmpl $0, 16(%r15,%rdx,4)
  jne rg_decl_kind__check
  cmpl $3, %eax
  je rg_decl_kind__thm
  cmpl $2, %eax
  je rg_decl_kind__defn
  cmpl 8420(%r14), %edx
  je rg_decl_kind__check
  cmpl 8424(%r14), %edx
  je rg_decl_kind__check
  movq %rcx, %rdi
  jmp env_install_opaque⸩

def kb3 : Program := ⸨prog|
rg_decl_kind__defn:
  movzbl 20(%r15,%rdx,4), %edx
  andl $31, %edx
  cmpl $8, %edx
  jae rg_decl_kind__check
  movq %rcx, %rdi
  jmp env_install_defn⸩

def kb4 : Program := ⸨prog|
rg_decl_kind__thm:
  movq %rcx, %rdi
  jmp env_install_thm⸩

/-- The directives of `checker/par/asm/rg_decl_kind.s`. -/
def kindCode : Program := kb0 ++ kb1 ++ kb2 ++ kb3 ++ kb4

/-! ## What is asked of the view -/

variable [XHost] (A : ArmsIR)

/-- **What the recording needs of the arms' view.** -/
structure RecView : Prop where
  /-- Word 2 of a name node: its lower half is 0 where the name is not declared, and its flag number is the name's class. -/
  word : ∀ S B σ g n, LiveNR A σ n → (∃ (m : Mem 64) (R : SepProp), Satisfies (A.V S B σ g ∗ R) m) →
    ∃ (w : BitVec 64) (F : SepProp), A.V S B σ g = (((B + BitVec.ofNat 64 (4 * n + 16)) ↦₆₄ w) ∗ F) ∧
      NFlagOK (A.fv σ g).wk n w ∧ (σ.env.declared (A.C.store σ.core) n = false ↔ w.toNat % 2 ^ 32 = 0) ∧
      (A.Acc S B → RdOK (B + BitVec.ofNat 64 (4 * n + 16)) 8)
  /-- The cursor goes on over a record's terms, in the same memory. -/
  mark : ∀ S B σ g (cv : CValH) (v : Handle), LiveER A σ cv.type → LiveER A σ v → A.CurOK σ g →
    A.V S B σ g ⊢ ∃∗ g' : A.G, ⌜A.Grows σ g (markM A.C cv v σ) g'⌝ ∗ A.V S B (markM A.C cv v σ) g'

/-- What the view's fact of a name says, on the names that `recordM` leaves to the check by kind. -/
theorem natOpNameH_flag {wk : Wk} {n : Handle} {w : BitVec 64} (h : NFlagOK wk n w) :
    natOpNameH wk n = true ↔ 8 ≤ flagNum w := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  unfold natOpNameH
  simp only [Bool.or_eq_true, h1, h2, h3, h4]
  omega

variable {A}

/-! ## Outcomes -/

/-- An outcome of a callee that was entered by a tail jump, with the part `F` of the caller's cells in its frame. -/
theorem outcome_tailF {α β : Type} {c : Contract α} {c' : Contract β} {x : α} {y : β} {F R : SepProp}
    {ra : Int64} {t s : MachineData} {st : MachineState} (h : c.Outcome 0 x (F ∗ R) ra s st)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hpost : ∀ v, c.post x s.noMem v ∗ F ⊢ c'.post y t.noMem v)
    (hres : ∀ v, c.res x s.noMem v → c'.res y t.noMem v)
    (hends : ∀ a v, c.ends x s.noMem a v → c'.ends y t.noMem a v) : c'.Outcome 0 y R ra t st := by
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres'⟩ | ⟨he, hm⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4,
      b5.trans a5, b6.trans a6⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, hres _ hres'⟩
    rw [← hsp]
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => Satisfies.mono ?_ h) h) hr4
    rw [← sepConj_assoc]
    exact sepConj_mono_left (hpost _)
  · exact Or.inr ⟨hends _ _ he, any_absorb hm⟩

/-- An existential part of the memory is opened under a WP judgement. -/
theorem wpS_ex {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {φ : α → Prop} {C : α → SepProp} (hP : P ⊢ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (C a ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  have hm' : m ⊨ emp ∗ emp ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F) := by
    rw [emp_sepConj, emp_sepConj]; exact Satisfies.mono hP hm
  obtain ⟨a, hφ, hm''⟩ := sat_open1 hm'
  rw [emp_sepConj, emp_sepConj] at hm''
  exact h a hφ m hm''

inductive KCut | entry | before | check

/-- The recording function of the arms' view. -/
abbrev recA (A : ArmsIR) : DeclH → AM A.C Unit := recordM A.C A.P.kind

variable {hb : BasisStable A.toIface (recA A)}

theorem acells_cntK (S B : BitVec 64) (d : DeclImg) (s : DS A.C × BitVec 64) (g : A.G) :
    Cells (cntI A.toIface (recA A) hb) S B d s g = ACellsR A S B d s.1 g ∗ CntCell S s.2 :=
  cells_cnt A.toIface (recA A) hb S B d s g

theorem sel_full {c : BitVec 64} {r : DeclH} {σ : DS A.C} (h : c ≠ 0#64 → recA A r σ = A.P.kind r σ) :
    (if c = 0#64 then A.P.kind r else recA A r) σ = A.P.kind r σ := by
  by_cases hc : c = 0#64
  · exact congrFun (ite_eq_left hc) σ
  · exact (congrFun (ite_eq_right hc) σ).trans (h hc)

theorem sel_rec {c : BitVec 64} {r : DeclH} {σ : DS A.C} (hc : c ≠ 0#64) :
    (if c = 0#64 then A.P.kind r else recA A r) σ = recA A r σ := by
  exact congrFun (ite_eq_right hc) σ

def kcuts (x : KArgs (cntI A.toIface (recA A) hb)) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts KCut where
  lab | .entry => "rg_decl_kind" | .before => "rg_decl_kind__before" | .check => "rg_decl_kind__check"
  pre
    | .entry => fun s => s = t ∧ s.df = false
    | .before => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 (declTag x.r) ∧
        s.regs.rcx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.k) ∧ x.σ.2 ≠ 0#64
    | .check => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 (declTag x.r) ∧
        (x.σ.2 ≠ 0#64 → recA A x.r x.σ.1 = A.P.kind x.r x.σ.1)
  mem
    | .entry | .before => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ACellsR A x.S x.B x.d x.σ.1 x.g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗
          (CntCell x.S x.σ.2 ∗ R))
    | .check => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ACellsR A x.S x.B x.d x.σ.1 x.g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗
          (CntCell x.S (cntDec x.σ.2) ∗ R))
  meas | .entry => fun _ => 3 | .before => fun _ => 2 | .check => fun _ => 1

section Region

variable {k : Nat} (hk : XInfixAt kindCode k) (ha : Kind.ArmsX A.toIface 0) (hfv : AtDeclR A) (hV : RecView A)
  (hI2 : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn"))
  (hI3 : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm"))
  (hI4 : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque"))
  (x : KArgs (cntI A.toIface (recA A) hb)) (R : SepProp) (ra : Int64) (t : MachineData)
  (hargs : (kindXC (cntI A.toIface (recA A) hb) none).args x t.noMem)
  (hacc : (kindXC (cntI A.toIface (recA A) hb) none).acc x t.noMem)
  (hal : Kraken.X64.Stack.EntryAligned t)

omit [XHost] in
theorem declTag_of {r : DeclH} {v : BitVec 32} {c : Nat} (hc : c < 2 ^ 32) (h : v = BitVec.ofNat 32 (declTag r))
    (h' : v = BitVec.ofNat 32 c) : declTag r = c := by
  have h1 := congrArg BitVec.toNat (h.symm.trans h')
  have h2 : declTag r < 7 := by cases r <;> simp [declTag]
  simp only [BitVec.toNat_ofNat] at h1
  omega

include hk ha hargs hacc hal in
set_option maxHeartbeats 4000000 in
/-- The check by kind, as in the release: the counter rides in the frame. -/
theorem kind_check : (kcuts x R ra t).Region ((kindXC (cntI A.toIface (recA A) hb) none).Outcome 0 x R ra t) .check := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, htag, hsem⟩ := hpre
  obtain ⟨⟨h14t, h15t, hdit, hkn, hk32, hsh, hat, hl, hlo, hneed, hcur⟩, -⟩ := hargs
  obtain ⟨⟨hD, hsa⟩, htb⟩ := hacc
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hal' : Kraken.X64.Stack.EntryAligned s := by
    have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this ⊢; rw [hsp]; exact this
  xrun hk
  all_goals first
    | (rename_i hbr
       refine exit_tail (c := kindXC A.toIface (some _))
         (x := (⟨x.S, x.B, x.d, x.σ.1, x.g, x.k, x.r, x.lo⟩ : KArgs A.toIface))
         (R := CntCell x.S (cntDec x.σ.2) ∗ R) (ra := ra)
         (by first | exact ha.thm | exact ha.defn | exact ha.ind | exact ha.ax | exact ha.opq | exact ha.quot) (by decide)
         (fun m hm => ?_) hal' hdf ⟨⟨h14'.symm ▸ h14t, h15'.symm ▸ h15t, hdi.symm ▸ hdit, hkn, hk32, hsh, hat, hl, hlo,
           hsp.symm ▸ hneed, hcur⟩, ?_⟩ ⟨⟨hD, hsp.symm ▸ hsa⟩, htb⟩
         ((show StackArea x.lo s.regs.rsp.toBitVec from hsp.symm ▸ hsa).guard (by lia))
         (fun m st _ h => Or.inl (outcome_tailF h hsp hsaved hkept (fun v => ?_) (fun _ _ => trivial)
           (ends_tail h14' h15' hkept)))
       · show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((ACellsR A x.S x.B x.d x.σ.1 x.g ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells) ∗
            (CntCell x.S (cntDec x.σ.2) ∗ R))
         rw [memRegion_zero, emp_sepConj]
         exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
       · rintro b ⟨⟩
         exact declTag_of (by decide) htag hbr
       · show ((∃∗ p : DS A.C × A.G, ⌜A.P.kind x.r x.σ.1 = .ok ((), p.1) ∧ A.Grows x.σ.1 x.g p.1 p.2⌝ ∗
            (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells) ∗
              CntCell x.S (cntDec x.σ.2) ⊢
          (∃∗ p : (DS A.C × BitVec 64) × A.G,
            ⌜(cntP A.P (recA A)).kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ.1 x.g p.1.1 p.2⌝ ∗
            (Cells (cntI A.toIface (recA A) hb) x.S x.B x.d p.1 p.2 ∗
              memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells
         rw [sepConj_assoc, sepConj_comm NatOpTblCells, ← sepConj_assoc]
         refine sepConj_mono_left ?_
         rw [sepExists_sepConj]
         refine sepExists_elim fun p => ?_
         rw [sepConj_assoc]
         refine pure_elim fun hp => ?_
         refine entails_trans ?_ (sepExists_intro (((p.1, cntDec x.σ.2), p.2) : (DS A.C × BitVec 64) × A.G))
         refine entails_trans ?_ (pure_intro ⟨cntP_kind.mpr ⟨(sel_full hsem).trans hp.1, rfl⟩, hp.2⟩)
         rw [acells_cntK, hsp]
         exact Entails.of_eq (by ac_rfl))
    | skip
  xend
  exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' hdf hkept, by xdrop hm⟩

/-- **The tail jump to an install**: the record's terms are passed over first (`RecView.mark`), without a step. -/
theorem install_exit {tag : Nat} {e : Int64} (hV : RecView A) (hI : (installCR A tag).Meets 0 e)
    (hargs : (kindXC (cntI A.toIface (recA A) hb) none).args x t.noMem)
    (hacc : (kindXC (cntI A.toIface (recA A) hb) none).acc x t.noMem)
    (hal : Kraken.X64.Stack.EntryAligned t) {s : MachineData} {M : DataMem → Prop} {n : Nat}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false) (hkept : Kept t s)
    (hdi : s.regs.rdi.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.k))
    (hM : ∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d x.σ.1 x.g ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S (cntDec x.σ.2) ∗ R))
    {cv : CValH} {v : Handle} {ci : CInfoH} (htag : declTag x.r = tag) (hci : installCI x.r = some ci)
    (hname : ci.cv.name = cv.name) (hlt : LiveER A x.σ.1 cv.type) (hlv : LiveER A x.σ.1 v)
    (hfr : x.σ.1.env.declared (A.C.store x.σ.1.core) cv.name = false) (hc : x.σ.2 ≠ 0#64)
    (hsem : recA A x.r x.σ.1 = installH A.C ci (markM A.C cv v x.σ.1)) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s'
      ((kcuts x R ra t).Tgt ((kindXC (cntI A.toIface (recA A) hb) none).Outcome 0 x R ra t) n)) e s M := by
  obtain ⟨⟨h14t, h15t, -, hkn, hk32, hsh, hat, hl, hlo, hneed, hcur⟩, -⟩ := hargs
  obtain ⟨⟨⟨hA, hD⟩, hsa⟩, htb⟩ := hacc
  change A.RL x.σ.1 x.g x.r at hl
  change A.CurOK x.σ.1 x.g at hcur
  change A.LoOK x.g x.lo at hlo
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  refine X86WP.Loop.exit_runs fun m hm => ?_
  have h1 := hM m hm
  have h2 : m ⊨ ((∃∗ g' : A.G, ⌜A.Grows x.σ.1 x.g (markM A.C cv v x.σ.1) g'⌝ ∗ A.V x.S x.B (markM A.C cv v x.σ.1) g') ∗
      ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ DeclCells x.S x.d ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S (cntDec x.σ.2) ∗ R))) := by
    refine Satisfies.mono ?_ h1
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono_left (hV.mark x.S x.B x.σ.1 x.g cv v hlt hlv hcur))
    simp only [ACellsR]; ac_rfl
  obtain ⟨g', hg, h4⟩ := sat_open1 (A := emp) (B := emp) (by rw [emp_sepConj, emp_sepConj]; exact h2)
  rw [emp_sepConj, emp_sepConj] at h4
  have hl' : A.RL (markM A.C cv v x.σ.1) g' x.r := A.rl_kind _ _ _ _ _ hl hg
  have hal' : Kraken.X64.Stack.EntryAligned s := by
    have := hal; simp only [Kraken.X64.Stack.EntryAligned] at this ⊢; rw [hsp]; exact this
  have hsa' : StackArea x.lo s.regs.rsp.toBitVec := hsp.symm ▸ hsa
  have hneed' : x.lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat := hsp.symm ▸ hneed
  refine hI.use (x := (⟨x.S, x.B, x.d, markM A.C cv v x.σ.1, g', x.lo, ⟨x.k, x.r⟩⟩ : AArgsR A RecK))
    (R := NatOpTblCells ∗ (CntCell x.S (cntDec x.σ.2) ∗ R)) (ra := ra) (t := { s with dmem := m })
    ⟨hal', hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h) (sat_split_retCell ?_)⟩
    ⟨h14'.symm ▸ h14t, h15'.symm ▸ h15t, ⟨⟨hdi, hk32, ⟨hkn, hsh, hat.1, rl_liveR A hl'⟩⟩, htag, ?_, A.rl_dec hl'⟩,
      A.lo_grows _ _ _ _ _ hg hlo, ?_⟩ ⟨⟨hA, hD⟩, hsa'⟩ (hsa'.guard (by lia)) (fun st h => Eventually.done _ (Or.inl ?_))
  · show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((ACellsR A x.S x.B x.d (markM A.C cv v x.σ.1) g' ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
        (NatOpTblCells ∗ (CntCell x.S (cntDec x.σ.2) ∗ R)))
    rw [memRegion_zero, emp_sepConj]
    refine Satisfies.mono (Entails.of_eq ?_) h4
    simp only [ACellsR]; ac_rfl
  · intro c hc'
    rw [hci] at hc'
    obtain rfl := Option.some.inj hc'
    rw [hname]; exact hfr
  · show x.lo.toNat + calleeNeed ≤ _
    simp only [calleeNeed]; lia
  · rw [← sepConj_assoc] at h
    refine outcome_tailF (F := NatOpTblCells ∗ CntCell x.S (cntDec x.σ.2)) h hsp hsaved hkept (fun u => ?_)
      (fun _ _ => trivial) (ends_tail h14' h15' hkept)
    show (∃∗ u : Unit, ∃∗ p : DS A.C × A.G, ⌜(match installCI x.r with
          | some ci => installH A.C ci (markM A.C cv v x.σ.1)
          | none => .error .exhausted) = .ok (u, p.1) ∧ True ∧ A.Grows (markM A.C cv v x.σ.1) g' p.1 p.2⌝ ∗
        (ACellsR A x.S x.B x.d p.1 p.2 ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗
          (NatOpTblCells ∗ CntCell x.S (cntDec x.σ.2)) ⊢
      (∃∗ p : (DS A.C × BitVec 64) × A.G,
        ⌜(cntP A.P (recA A)).kind x.r x.σ = .ok ((), p.1) ∧ A.Grows x.σ.1 x.g p.1.1 p.2⌝ ∗
        (Cells (cntI A.toIface (recA A) hb) x.S x.B x.d p.1 p.2 ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))) ∗ NatOpTblCells
    rw [sepConj_comm NatOpTblCells, ← sepConj_assoc]
    refine sepConj_mono_left ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun u => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun p => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hp => ?_
    obtain ⟨hp1, -, hp2⟩ := hp
    rw [hci] at hp1
    refine entails_trans ?_ (sepExists_intro (((p.1, cntDec x.σ.2), p.2) : (DS A.C × BitVec 64) × A.G))
    refine entails_trans ?_ (pure_intro ⟨cntP_kind.mpr ⟨(sel_rec hc).trans (hsem.trans hp1), rfl⟩,
      A.grows_trans hg hp2⟩)
    rw [acells_cntK, hsp]
    exact Entails.of_eq (by ac_rfl)

include hk hargs hacc hal in
set_option maxHeartbeats 4000000 in
theorem kind_entry : (kcuts x R ra t).Region ((kindXC (cntI A.toIface (recA A) hb) none).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf⟩ := hpre
  obtain ⟨⟨h14t, h15t, hdi, hkn, hk32, hsh, hat, hl, hlo, hneed, hcur⟩, -⟩ := hargs
  obtain ⟨⟨⟨hA, hwS, hwD, hwB⟩, hsa⟩, htb⟩ := hacc
  change s.regs.r14.toBitVec = x.S at h14t
  change s.regs.rdi.toBitVec = BitVec.ofNat 64 (x.k + 2 ^ 32 * x.σ.1.cur) at hdi
  have hw : 4 * x.k < x.d.dw.length := by
    obtain ⟨h1, h2, h3⟩ := hsh; lia
  have hsh5 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 = BitVec.ofNat 64 (32 * x.k) := by
    rw [hdi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    lia
  have hea : x.d.db + BitVec.ofNat 64 (8 * (4 * x.k)) =
      BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 + x.d.db := by
    rw [hsh5, BitVec.add_comm]; congr 2; lia
  have hr1080 : X86WP.RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by
    rw [h14t]; exact X86WP.RdOK.of_wr (hwS.sub 1080 8 (by lia))
  have hr2560 : X86WP.RdOK (s.regs.r14.toBitVec + 2560#64) 8 := by
    rw [h14t]; exact X86WP.RdOK.of_wr (hwS.sub 2560 8 (by lia))
  have hrb : X86WP.RdOK (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) <<< 5 + x.d.db) 1 := by
    rw [← hea]; exact hwD.sub _ 1 (by lia)
  have htag : (x.d.dw.getD (4 * x.k) 0#64).toNat % 256 = declTag x.r := hat.1.tag
  have hbyte : ∀ a b : BitVec 64, BitVec.setWidth 32 (BitVec.setWidth 8
      (x.d.dw.getD (4 * x.k) 0#64 >>> (8 * (a + b - (b + a)).toNat))) = BitVec.ofNat 32 (declTag x.r) := by
    intro a b
    rw [BitVec.add_comm a b, BitVec.sub_self, ← htag]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
    simp
  have hsplit := cells_split A.toIface x.S x.B x.d x.σ.1 x.g (4 * x.k) hw _ hea
  change ACellsR A x.S x.B x.d x.σ.1 x.g = _ at hsplit
  rw [hsplit, ← h14t]
  simp only [CntCell]
  xrun hk
  · rename_i hc
    have hc0 : x.σ.2 ≠ 0#64 := by simpa using hc
    xcut .before
    · refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_, hc0⟩
      · exact hbyte _ _
      · rw [hsh5]
    · rw [← h14t]
      show m ⊨ _ ∗ ACellsR A s.regs.r14.toBitVec x.B x.d x.σ.1 x.g ∗ _
      rw [h14t, hsplit, ← h14t]
      simp only [CntCell]
      xsep hm
  · rename_i hc
    have hc0 : x.σ.2 = 0#64 := by simpa using hc
    xcut .check
    · refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_⟩
      · exact hbyte _ _
      · exact fun h => absurd hc0 h
    · rw [show cntDec x.σ.2 = x.σ.2 by rw [cntDec, ite_eq_left hc0, hc0], ← h14t]
      show m ⊨ _ ∗ ACellsR A s.regs.r14.toBitVec x.B x.d x.σ.1 x.g ∗ _
      rw [h14t, hsplit, ← h14t]
      simp only [CntCell]
      xsep hm

include hk hfv hV hI2 hI3 hI4 hargs hacc hal in
set_option maxHeartbeats 8000000 in
theorem kind_before : (kcuts x R ra t).Region ((kindXC (cntI A.toIface (recA A) hb) none).Outcome 0 x R ra t) .before := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, htag, hrcx, hc⟩ := hpre
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨⟨h14t, h15t, hdit, hkn, hk32, hsh, hat, hl, hlo, hneed, hcur⟩, -⟩ := hargs
  obtain ⟨⟨⟨hA, hwS, hwD, hwB⟩, hsa⟩, htb⟩ := hacc
  change A.RL x.σ.1 x.g x.r at hl
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hdec : cntDec x.σ.2 = x.σ.2 - 1#64 := by rw [cntDec, ite_eq_right hc]
  have hw2560 : X86WP.WrOK (s.regs.r14.toBitVec + 2560#64) 8 := by
    rw [h14S]; exact hwS.sub 2560 8 (by lia)
  have hrec : RecAt x.d.dw x.d.bw x.d.top x.k x.r := hat.1
  -- a record of another kind goes to the check
  have hother : (declTag x.r < 2 ∨ 4 < declTag x.r) → recA A x.r x.σ.1 = A.P.kind x.r x.σ.1 := by
    intro h
    cases hr : x.r <;> rw [hr] at h <;> simp only [declTag] at h <;> first | rfl | omega
  have htg7 : declTag x.r < 7 := by cases x.r <;> simp [declTag]
  have hult : BitVec.ult 2#32 (BitVec.setWidth 32 s.regs.rax.toBitVec - 2#32) = true ↔
      (declTag x.r < 2 ∨ 4 < declTag x.r) := by
    rw [htag, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  -- the exit to the check, from every place
  have hcheck : ∀ (M : DataMem → Prop) (s' : MachineData), s'.regs.rsp = s.regs.rsp → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.regs.rdi = s.regs.rdi → s'.regs.rax = s.regs.rax → s'.df = s.df → Kept s s' →
      recA A x.r x.σ.1 = A.P.kind x.r x.σ.1 →
      (∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d x.σ.1 x.g ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S (x.σ.2 - 1#64) ∗ R)) →
      X86WP.ExitS (fun a s' => X86WP.Runs a s'
        ((kcuts x R ra t).Tgt ((kindXC (cntI A.toIface (recA A) hb) none).Outcome 0 x R ra t) 2))
        (Kraken.Labels.label! "rg_decl_kind__check") s' M := by
    intro M s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hk' hsem hM
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    refine X86WP.Loop.exit_cut (C := kcuts x R ra t) .check rfl (fun m hm => ⟨?_, ?_, Nat.lt_succ_self 1⟩)
    · exact ⟨e1.trans hsp, ⟨e2.trans a1, e3.trans a2, e4.trans a3, e5.trans a4, e6.trans a5, e7.trans a6⟩, e10.trans hdf,
        ConLecheX86.Prove.Exit.kept_trans hkept hk', e8.trans hdi, by rw [← htag]; exact congrArg (fun r => BitVec.setWidth 32 r.toBitVec) e9,
        fun _ => hsem⟩
    · have := hM m hm
      show m ⊨ (s'.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d x.σ.1 x.g ∗
        memRegion x.lo (s'.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S (cntDec x.σ.2) ∗ R)
      rw [e1, hdec]; exact this
  simp only [CntCell]
  rw [← h14S]
  xstep 6
  case ht =>
    rename_i hb1
    xrun hk
    refine hcheck _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hother (hult.mp hb1)) (fun m hm => ?_)
    simp only [CntCell]; rw [← h14S]; xsep hm
  rename_i hb1
  have h24 : 2 ≤ declTag x.r ∧ declTag x.r ≤ 4 := by
    have : ¬ (declTag x.r < 2 ∨ 4 < declTag x.r) := fun h => by rw [hult.mpr h] at hb1; exact Bool.noConfusion hb1
    omega
  -- the three kinds that are recorded
  have hlive : RecLiveR A x.σ.1 x.r := rl_liveR A hl
  obtain ⟨cv, v, hnm, hlvn, hlvt, hlvv, hr3⟩ : ∃ cv v, (x.d.dw.getD (4 * x.k + 1) 0#64).toNat % 2 ^ 32 = cv.name ∧
      LiveNR A x.σ.1 cv.name ∧ LiveER A x.σ.1 cv.type ∧ LiveER A x.σ.1 v ∧
      (x.r = .thmDecl cv v ∨ (∃ h, x.r = .defnDecl cv v h) ∨ x.r = .opaqueDecl cv v) := by
    cases hr : x.r with
    | thmDecl cv v =>
      rw [hr] at hrec hlive
      obtain ⟨-, ⟨hname, -, -⟩, -⟩ := hrec
      exact ⟨cv, v, hname, hlive.1.1, hlive.1.2, hlive.2, .inl rfl⟩
    | defnDecl cv v h =>
      rw [hr] at hrec hlive
      obtain ⟨-, ⟨hname, -, -⟩, -⟩ := hrec
      exact ⟨cv, v, hname, hlive.1.1, hlive.1.2, hlive.2, .inr (.inl ⟨h, rfl⟩)⟩
    | opaqueDecl cv v =>
      rw [hr] at hrec hlive
      obtain ⟨-, ⟨hname, -, -⟩, -⟩ := hrec
      exact ⟨cv, v, hname, hlive.1.1, hlive.1.2, hlive.2, .inr (.inr rfl)⟩
    | _ => rw [hr] at h24; simp [declTag] at h24
  have hlen : 4 * x.k + 3 < x.d.dw.length := by obtain ⟨h1, h2, h3⟩ := hsh; lia
  have e8 : (BitVec.ofNat 64 (32 * x.k) + 8#64).toNat / 8 = 4 * x.k + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  simp only [ACellsR, DeclCells]
  have hrcx' : s.regs.rcx = { toBitVec := x.d.db + BitVec.ofNat 64 (32 * x.k) } := by
    rw [← hrcx]
  rw [hrcx']
  xstep 1
  rw [e8]
  obtain ⟨nw, hnw⟩ : ∃ nw, BitVec.setWidth 32 (x.d.dw.getD (4 * x.k + 1) 0#64) = nw := ⟨_, rfl⟩
  rw [hnw]
  have hnwN : nw.toNat = cv.name := by rw [← hnw, BitVec.toNat_setWidth]; exact hnm
  have hnlt := A.live_lt hlvn.1
  have hz12 : BitVec.setWidth 64 nw = BitVec.ofNat 64 cv.name := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hnwN]
  refine wpS_mem (fun mm hmm => ?_)
  have hsat : ∃ (m : Mem 64) (R : SepProp), Satisfies (A.V s.regs.r14.toBitVec x.B x.σ.1 x.g ∗ R) m :=
    ⟨mm, _, Satisfies.mono (by xent) hmm⟩
  obtain ⟨wf, Ff, hVf, hNF, hdecl, hRdf⟩ := hV.word _ _ _ _ cv.name hlvn hsat
  obtain ⟨hs, FV, hVh, hHOK, hHrd⟩ := A.harea _ _ _ _ hsat
  have hwk : (A.fv x.σ.1 x.g).wk = x.σ.1.wk := congrArg EnvV.wk (hfv x.σ.1 x.g)
  rw [hwk] at hNF hHOK
  rw [h14S] at hRdf hHrd
  have hR := hRdf hA
  have hea0 : x.B + BitVec.ofNat 64 (4 * cv.name + 16) + BitVec.ofNat 64 0 =
      s.regs.r15.toBitVec + BitVec.setWidth 64 nw * 4#64 + 16#64 := by
    rw [hz12, h15S]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hea4 : x.B + BitVec.ofNat 64 (4 * cv.name + 16) + BitVec.ofNat 64 4 =
      s.regs.r15.toBitVec + BitVec.setWidth 64 nw * 4#64 + 20#64 := by
    rw [hz12, h15S]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrd0 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 nw * 4#64 + 16#64) 4 :=
    hea0 ▸ hR.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrd4 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 nw * 4#64 + 20#64) 1 :=
    hea4 ▸ hR.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xnorm
  refine wpS_rd _ .W32 _ (rd64at (F := ?Fr) (v := wf) 0 .W32 ?hP (by decide) hea0) (fun hr0 => ?_)
  case hP => rw [hVf]; xent
  refine wpS_rd _ .W8 _ (rd64at (F := ?Fr) (v := wf) 4 .W8 ?hP (by decide) hea4) (fun hr4 => ?_)
  case hP => rw [hVf]; xent
  have hrd57 : RdOK (s.regs.r14.toBitVec + 8420#64) 4 := by
    rw [h14S]
    exact (hHrd hA).within (by
      have := (hHOK .reduceNatName).1; simp only [WkN.idx] at this
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hrd58 : RdOK (s.regs.r14.toBitVec + 8424#64) 4 := by
    rw [h14S]
    exact (hHrd hA).within (by
      have := (hHOK .reduceBoolName).1; simp only [WkN.idx] at this
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  -- the exits to the installs
  have hinst : ∀ (M : DataMem → Prop) (s' : MachineData) (tag : Nat) (e : Int64) (ci : CInfoH), s'.regs.rsp = s.regs.rsp →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rdi.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.k) → s'.df = s.df → Kept s s' →
      (installCR A tag).Meets 0 e → declTag x.r = tag → installCI x.r = some ci → ci.cv.name = cv.name →
      x.σ.1.env.declared (A.C.store x.σ.1.core) cv.name = false →
      recA A x.r x.σ.1 = installH A.C ci (markM A.C cv v x.σ.1) →
      (∀ m, M m → m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d x.σ.1 x.g ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S (x.σ.2 - 1#64) ∗ R)) →
      X86WP.ExitS (fun a s' => X86WP.Runs a s'
        ((kcuts x R ra t).Tgt ((kindXC (cntI A.toIface (recA A) hb) none).Outcome 0 x R ra t) 2)) e s' M := by
    intro M s' tag e ci e1 e2 e3 e4 e5 e6 e7 e8 e10 hk' hI ht hci hcn hfr hsem hM
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    refine install_exit x R ra t hV hI hargs0 hacc0 hal (e1.trans hsp)
      ⟨e2.trans a1, e3.trans a2, e4.trans a3, e5.trans a4, e6.trans a5, e7.trans a6⟩ (e10.trans hdf)
      (ConLecheX86.Prove.Exit.kept_trans hkept hk') e8 (fun m hm => ?_) ht hci hcn hlvt hlvv hfr hc hsem
    rw [e1, hdec]; exact hM m hm
  xstep 2
  case ht =>
    rename_i hb2
    have hd : x.σ.1.env.declared (A.C.store x.σ.1.core) cv.name = true := by
      rw [← Bool.not_eq_false, hdecl]
      intro h0
      have : BitVec.setWidth 32 (wf >>> 0) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.ushiftRight_zero, h0]; rfl
      rw [this] at hb2; revert hb2; decide
    refine hcheck _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ?_ (fun m hm => ?_)
    · rcases hr3 with hr | ⟨h, hr⟩ | hr <;> rw [hr] <;> exact ite_eq_left (α := Except Exit (Unit × DS A.C)) hd
    · simp only [CntCell, ACellsR, DeclCells]; rw [← h14S]; xsep hm
  rename_i hb2
  have hd : x.σ.1.env.declared (A.C.store x.σ.1.core) cv.name = false := by
    rw [hdecl]
    have : BitVec.setWidth 32 (wf >>> 0) = 0#32 := by simpa using hb2
    have := congrArg BitVec.toNat this
    rwa [BitVec.toNat_setWidth, BitVec.ushiftRight_zero] at this
  xstep 2
  case ht =>
    rename_i hb3
    have ht3 : declTag x.r = 3 := declTag_of (by decide) htag (by simpa using hb3)
    obtain hr : x.r = .thmDecl cv v := by
      rcases hr3 with hr | ⟨h, hr⟩ | hr
      · exact hr
      · rw [hr] at ht3; simp [declTag] at ht3
      · rw [hr] at ht3; simp [declTag] at ht3
    xrun hk
    refine hinst _ _ 3 _ (.thmInfo cv) rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hI3 ht3 (by rw [hr]; rfl) rfl hd
      ?_ (fun m hm => ?_)
    · rw [hr]; simp only [recA, recordM, hd, Bool.false_eq_true, ↓reduceIte]
    · simp only [CntCell, ACellsR, DeclCells]; rw [← h14S]; xsep hm
  rename_i hb3
  xstep 2
  case ht =>
    rename_i hb4
    have ht2 : declTag x.r = 2 := declTag_of (by decide) htag (by simpa using hb4)
    obtain ⟨hh, hr⟩ : ∃ h, x.r = .defnDecl cv v h := by
      rcases hr3 with hr | hr | hr
      · rw [hr] at ht2; simp [declTag] at ht2
      · exact hr
      · rw [hr] at ht2; simp [declTag] at ht2
    xrun hk
    · rename_i hb5
      have hf8 : 8 ≤ flagNum wf := flag_ge (c := 8#32) (by simpa using hb5)
      have hnat := (natOpNameH_flag hNF).mpr hf8
      refine hcheck _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ ?_ (fun m hm => ?_)
      · rw [hr]; simp only [recA, recordM, hd, hnat, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [CntCell, ACellsR, DeclCells]; rw [← h14S]; xsep hm
    · rename_i hb5
      have hf8 : flagNum wf < 8 := flag_lt' (c := 8#32) (by simpa using hb5)
      have hnat : natOpNameH x.σ.1.wk cv.name = false := by
        rw [← Bool.not_eq_true, natOpNameH_flag hNF]; omega
      refine hinst _ _ 2 _ (.defnInfo cv v hh) rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hI2 ht2
        (by rw [hr]; rfl) rfl hd ?_ (fun m hm => ?_)
      · rw [hr]; simp only [recA, recordM, hd, hnat, Bool.false_eq_true, ↓reduceIte]
      · simp only [CntCell, ACellsR, DeclCells]; rw [← h14S]; xsep hm
  rename_i hb4
  obtain hr : x.r = .opaqueDecl cv v := by
    rcases hr3 with hr | ⟨h, hr⟩ | hr
    · rw [hr] at htag; simp [declTag] at htag; simp [htag] at hb3
    · rw [hr] at htag; simp [declTag] at htag; simp [htag] at hb4
    · exact hr
  have hl57 := hHOK .reduceNatName
  have hl58 := hHOK .reduceBoolName
  simp only [WkN.idx] at hl57 hl58
  obtain ⟨hl57, hv57⟩ := hl57
  obtain ⟨hl58, hv58⟩ := hl58
  have hyes : reduceOpNamesH x.σ.1.wk cv.name = true → recA A x.r x.σ.1 = A.P.kind x.r x.σ.1 := by
    intro h
    rw [hr]; simp only [recA, recordM, hd, h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hVh]
  xrun hk
  · rename_i hb5
    refine hcheck _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hyes ?_) (fun m hm => ?_)
    · rw [reduceOp_iff]; left
      have := congrArg BitVec.toNat (show nw = hs.getD 57 0#32 by simpa using hb5)
      rw [hnwN] at this; exact this.trans hv57
    · simp only [CntCell, ACellsR, DeclCells]; rw [← h14S, hVh]; xsep hm
  · rename_i hb5 hb6
    refine hcheck _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (hyes ?_) (fun m hm => ?_)
    · rw [reduceOp_iff]; right
      have := congrArg BitVec.toNat (show nw = hs.getD 58 0#32 by simpa using hb6)
      rw [hnwN] at this; exact this.trans hv58
    · simp only [CntCell, ACellsR, DeclCells]; rw [← h14S, hVh]; xsep hm
  · rename_i hb5 hb6
    have h57 : ¬ nw = hs.getD 57 0#32 := by simpa using hb5
    have h58 : ¬ nw = hs.getD 58 0#32 := by simpa using hb6
    have hno : reduceOpNamesH x.σ.1.wk cv.name = false := by
      rw [← Bool.not_eq_true, reduceOp_iff]
      rintro (h | h)
      · exact h57 (BitVec.eq_of_toNat_eq (by rw [hnwN, hv57]; exact h))
      · exact h58 (BitVec.eq_of_toNat_eq (by rw [hnwN, hv58]; exact h))
    refine hinst _ _ 4 _ (.axiomInfo cv) rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hI4 (by rw [hr]; rfl)
      (by rw [hr]; rfl) rfl hd ?_ (fun m hm => ?_)
    · rw [hr]; simp only [recA, recordM, hd, hno, Bool.false_eq_true, ↓reduceIte]
    · simp only [CntCell, ACellsR, DeclCells]; rw [← h14S, hVh]; xsep hm

end Region

/-- **`rg_decl_kind` of a worker meets its contract with the counter**, on every host that holds its code: the arms of the
release, the three installs, and what is asked of the view. -/
theorem declKind_cnt {k : Nat} (hk : XInfixAt kindCode k) (ha : Kind.ArmsX A.toIface 0) (hfv : AtDeclR A) (hV : RecView A)
    (hI2 : (installCR A 2).Meets 0 (Kraken.Labels.label! "env_install_defn"))
    (hI3 : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm"))
    (hI4 : (installCR A 4).Meets 0 (Kraken.Labels.label! "env_install_opaque")) :
    (kindXC (cntI A.toIface (recA A) hb) none).Meets 0 (Kraken.Labels.label! "rg_decl_kind") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [show memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 = emp from memRegion_zero _, emp_sepConj] at hmem
  have hmem' : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ACellsR A x.S x.B x.d x.σ.1 x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ NatOpTblCells ∗ (CntCell x.S x.σ.2 ∗ R) := by
    refine Satisfies.mono ?_ hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((Cells (cntI A.toIface (recA A) hb) x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ NatOpTblCells) ∗ R ⊢ _
    rw [acells_cntK x.S x.B x.d x.σ x.g]
    exact Entails.of_eq (by ac_rfl)
  exact (kcuts x R ra t).runs_label
    (fun
      | .entry => kind_entry hk x R ra t hargs hacc hal
      | .before => kind_before hk hfv hV hI2 hI3 hI4 x R ra t hargs hacc hal
      | .check => kind_check hk ha x R ra t hargs hacc hal) .entry
    rfl ⟨rfl, hdf⟩ hmem'

end

#print axioms declKind_cnt

end Doppio.Par

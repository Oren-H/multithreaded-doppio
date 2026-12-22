import ConLecheX86.Prove.F11.G4.P3Spec
import ConLecheX86.Prove.F11.G4Callees
import ConLecheX86Text.F11Gen1
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import ConLecheX86.Prove.Store.WordsSub
import Kraken.X64.Parser

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4.P3.ClassesNfs

def b0 : Program := ⸨prog|
ib_classes_nfs:
  pushq %rbx
  pushq %rbp
  pushq %r12
  subq $48, %rsp
  movq %rdi, 0(%rsp)
  movq %rsi, 8(%rsp)
  movq %rdx, 16(%rsp)
  movq %rcx, 24(%rsp)
  movl 4(%r8), %ebp
  movq 24(%r8), %rbx
  movq %rbp, %rdi
  shlq $6, %rdi
  callq ib_alloc
  movq %rax, 32(%rsp)
  movq %rax, %r12⸩

def b1 : Program := ⸨prog|
ib_classes_nfs__class:
  testq %rbp, %rbp
  je ib_classes_nfs__ret
  xorl %ecx, %ecx⸩

def b2 : Program := ⸨prog|
ib_classes_nfs__copy:
  cmpq $64, %rcx
  jae ib_classes_nfs__copied
  movq 0(%rbx,%rcx), %rdx
  movq %rdx, 0(%r12,%rcx)
  addq $8, %rcx
  jmp ib_classes_nfs__copy⸩

def b3 : Program := ⸨prog|
ib_classes_nfs__copied:
  movq 0(%rsp), %rdi
  movq 8(%rsp), %rsi
  movq %rbx, %rdx
  movq 16(%rsp), %rcx
  movq 24(%rsp), %r8
  callq ib_target_major_nfs
  movq %rax, 40(%r12)
  movl %edx, 60(%r12)
  addq $64, %rbx
  addq $64, %r12
  subq $1, %rbp
  jmp ib_classes_nfs__class⸩

def b4 : Program := ⸨prog|
ib_classes_nfs__ret:
  movq 32(%rsp), %rax
  addq $48, %rsp
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

theorem code_eq_text : code = ConLecheX86.Text.F11Gen1.fn.ib_classes_nfs := by rfl

/-! ## The model, one class at a time -/

theorem cn_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (es : List NestCtorNf) (M : TargetMajor) (ms : List TargetMajor) :
    @classesNfs RState I mode fe p fts es (M :: ms) = (do
      let e ← @targetMajorNfs RState I mode fe p fts M.pfvs M.lvls M.ds M.ctors es
      let rest ← @classesNfs RState I mode fe p fts es ms
      pure ({ M with nfs := e } :: rest)) := rfl

/-- What the loop has done after `i` classes, `vs` the classes made: every continuation of the model from `σi` on
the rest is a run of the whole model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (es : List NestCtorNf) (ms : List TargetMajor) (σ0 : RState) (i : Nat) (σi : RState) (vs : List TargetMajor) :
    Prop :=
  ∀ v σ', @classesNfs RState I mode fe p fts es (ms.drop i) σi = .ok (v, σ') →
    @classesNfs RState I mode fe p fts es ms σ0 = .ok (vs ++ v, σ')

theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (fts : List Handle)
    (es : List NestCtorNf) (ms : List TargetMajor) (σ0 : RState) : Done I mode fe p fts es ms σ0 0 σ0 [] := by
  intro v σ' h; simpa using h

theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {es : List NestCtorNf} {ms : List TargetMajor} {σ0 σi σj : RState} {i : Nat}
    {vs : List TargetMajor} {e : List NestCtorNf} (hi : i < ms.length) (hd : Done I mode fe p fts es ms σ0 i σi vs)
    (hc : @targetMajorNfs RState I mode fe p fts (ms[i]).pfvs (ms[i]).lvls (ms[i]).ds (ms[i]).ctors es σi =
      .ok (e, σj)) :
    Done I mode fe p fts es ms σ0 (i + 1) σj (vs ++ [{ ms[i] with nfs := e }]) := by
  intro v σ' h
  have ed : ms.drop i = ms[i] :: ms.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h2 : @classesNfs RState I mode fe p fts es (ms.drop i) σi = .ok ({ ms[i] with nfs := e } :: v, σ') := by
    rw [ed, cn_cons]
    show (do let q ← @targetMajorNfs RState I mode fe p fts (ms[i]).pfvs (ms[i]).lvls (ms[i]).ds (ms[i]).ctors es σi; _) = _
    rw [hc]
    show (do let q ← @classesNfs RState I mode fe p fts es (ms.drop (i + 1)) σj; _) = _
    rw [h]; rfl
  rw [hd _ _ h2, List.append_assoc]; rfl

theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {fts : List Handle} {es : List NestCtorNf} {ms : List TargetMajor} {σ0 σn : RState} {vs : List TargetMajor}
    (hd : Done I mode fe p fts es ms σ0 ms.length σn vs) :
    @classesNfs RState I mode fe p fts es ms σ0 = .ok (vs, σn) := by
  have := hd [] σn (by rw [List.drop_length]; rfl)
  simpa using this

/-- A run of a bind of the model monad that answers splits into its two runs. -/
theorem am_bind_ok {α β : Type} {x : AM RState α} {f : α → AM RState β} {σ σ' : RState} {r : β}
    (h : (x >>= f) σ = .ok (r, σ')) : ∃ a σ1, x σ = .ok (a, σ1) ∧ f a σ1 = .ok (r, σ') := by
  change (do let q ← x σ; f q.1 q.2 : Except Exit (β × RState)) = _ at h
  rcases hx : x σ with e | ⟨a, σ1⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; exact ⟨a, σ1, rfl, h⟩

/-- `targetMajorNfs` keeps a sublist of the table: no more entries than the table. -/
theorem tmn_length (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape)
    (fts pfvs : List Handle) (us : Handle) (ds : List Handle) (ctors : List (CValH × Nat)) :
    ∀ (es : List NestCtorNf) (σ σ' : RState) (v : List NestCtorNf),
      @targetMajorNfs RState I mode fe p fts pfvs us ds ctors es σ = .ok (v, σ') → v.length ≤ es.length
  | [], σ, σ', v, h => by
    have : (Except.ok ([], σ) : Except Exit (List NestCtorNf × RState)) = .ok (v, σ') := h
    cases this; simp
  | e :: es, σ, σ', v, h => by
    obtain ⟨rest, σ1, h1, h2⟩ := am_bind_ok h
    have ih := tmn_length I mode fe p fts pfvs us ds ctors es σ σ1 rest h1
    split at h2
    · obtain ⟨b, σ2, -, h3⟩ := am_bind_ok h2
      split at h3
      · cases h3; simp; omega
      · cases h3; simp; omega
    · cases h2; simp; omega

/-! ## The memory: read-only copies, the MS split, the frame -/

variable [XHost]

omit [XHost] in
theorem ro_w32 (a : BitVec 64) (vs : List (BitVec 32)) : ROPlain (a ↦₃₂ᵣ* vs) := by
  induction vs generalizing a with
  | nil => exact ROPlain.emp
  | cons v vs ih =>
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]; exact (ROPlain.pointsTo32RO a v).sepConj (ih _)

theorem ro_HsRO (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ro_w32 _ _)

theorem tmaj_dup (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64)) :
    TmajROw a M tm ⊢ TmajROw a M tm ∗ (a ↦₆₄ᵣ* tm) := by
  have hro : ROPlain (a ↦₆₄ᵣ* tm) := ROPlain.pointsToWords64RO _ _
  have e1 : TmajROw a M tm = (⌜TmOK M tm ∧ RdOK a 64⌝ ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗
      CsRO (tmCtors tm) M.ctors ∗ NfsTblRO (tmNfs tm) M.nfs) ∗ (a ↦₆₄ᵣ* tm) := by
    unfold TmajROw; ac_rfl
  rw [e1]
  refine SepProp.entails_trans (sepConj_mono_right (Lend.dup hro)) ?_
  exact Entails.of_eq (by ac_rfl)

/-- **Opening a TMAJ read-only** in a `wpS` goal: its words `tm`, their facts, a copy of the words beside the
record. -/
theorem wpS_tmaj {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {A : BitVec 64} {M : TargetMajor} (hP : P ⊢ TmajRO A M ∗ F)
    (h : ∀ tm : List (BitVec 64), TmOK M tm → RdOK A 64 →
      wpS p Q E s (SepProp.Satisfies ((TmajROw A M tm ∗ (A ↦₆₄ᵣ* tm)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  unfold TmajRO at h1
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨tm, htm⟩ := holds_sepExists_iff.1 hP1
  have hf : TmOK M tm ∧ RdOK A 64 := by
    obtain ⟨h1, h2, -, -, h1p, -⟩ := htm
    unfold TmajROw at h1p
    rw [pure_sepConj] at h1p
    exact h1p.1
  exact h tm hf.1 hf.2 m (Satisfies.mono (sepConj_mono_left (tmaj_dup A M tm)) ⟨hh, htm, hk⟩)

/-- **Opening a TMAJ read-only with its words**: its facts, a copy of the words. -/
theorem wpS_tmajw {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {A : BitVec 64} {M : TargetMajor} {tm : List (BitVec 64)} (hP : P ⊢ TmajROw A M tm ∗ F)
    (h : TmOK M tm → RdOK A 64 →
      wpS p Q E s (SepProp.Satisfies ((TmajROw A M tm ∗ (A ↦₆₄ᵣ* tm)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  obtain ⟨hh, htm, hk⟩ := h1
  have hf : TmOK M tm ∧ RdOK A 64 := by
    obtain ⟨h1, h2, -, -, h1p, -⟩ := htm
    unfold TmajROw at h1p
    rw [pure_sepConj] at h1p
    exact h1p.1
  exact h hf.1 hf.2 m (Satisfies.mono (sepConj_mono_left (tmaj_dup A M tm)) ⟨hh, htm, hk⟩)

omit [XHost] in
/-- Eight-word cells as a word list. -/
theorem cells_words (a : BitVec 64) (k : Nat) :
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  induction k generalizing a with
  | zero => exact Entails.sepExists_right [] (SepProp.pure_intro rfl)
  | succ k ih =>
    rw [cells_succ]
    refine Entails.sepExists_elim (fun v => ?_)
    refine SepProp.entails_trans (sepConj_mono_right (ih (a + 8#64))) ?_
    rw [sepConj_sepExists]
    refine Entails.sepExists_elim (fun ws => ?_)
    rw [sepConj_pure_left_comm]
    intro h hh
    rw [pure_sepConj] at hh
    obtain ⟨hl, hh⟩ := hh
    exact Entails.sepExists_right (v :: ws) (SepProp.pure_intro (by simp [hl])) h hh

/-- **A record slot of 64 bytes** in a `wpS` goal: its eight words, any. -/
theorem wpS_slot {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {A : BitVec 64} (hP : P ⊢ memRegion A 64 ∗ F)
    (h : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64,
      wpS p Q E s (SepProp.Satisfies ((A ↦₆₄* [x0, x1, x2, x3, x4, x5, x6, x7]) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [show (64 : Nat) = 8 * 8 from rfl, memRegion_cells A 8 (by decide)] at h1
  have h2 := Satisfies.mono (sepConj_mono_left (cells_words A 8)) h1
  rw [sepExists_sepConj_left] at h2
  obtain ⟨hh, hP1, hk⟩ := h2
  obtain ⟨ws, hws⟩ := holds_sepExists_iff.1 hP1
  rw [sepConj_assoc, pure_sepConj] at hws
  obtain ⟨hl, hws⟩ := hws
  match ws, hl with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ => exact h x0 x1 x2 x3 x4 x5 x6 x7 m ⟨hh, hws, hk⟩

/-- **Opening an existential with a fact** in a `wpS` goal. -/
theorem wpS_exP {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {φ : α → Prop} {G : α → SepProp} (hP : P ⊢ (∃∗ x, ⌜φ x⌝ ∗ G x) ∗ F)
    (h : ∀ x, φ x → wpS p Q E s (SepProp.Satisfies (G x ∗ F))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨x, hx⟩ := holds_sepExists_iff.1 hP1
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h x hx.1 m ⟨hh, hx.2, hk⟩

theorem msRO_cons (a : BitVec 64) (M : TargetMajor) (ms : List TargetMajor) :
    msRO a (M :: ms) = TmajRO a M ∗ msRO (a + 64#64) ms := rfl

theorem msROw_cons (a : BitVec 64) (M : TargetMajor) (ms : List TargetMajor) (w : List (BitVec 64))
    (msw : List (List (BitVec 64))) : msROw a (M :: ms) (w :: msw) = TmajROw a M w ∗ msROw (a + 64#64) ms msw := rfl

omit [XHost] in
theorem tm8 {M : TargetMajor} {tm : List (BitVec 64)} (h : TmOK M tm) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, tm = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  have hl := h.len
  unfold tmWords at hl
  match tm, hl with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

omit [XHost] in
/-- At most one heap. -/
def Precise (P : SepProp) : Prop := ∀ h1 h2, P.holds h1 → P.holds h2 → h1 = h2

omit [XHost] in
theorem Precise.sepConj {P Q : SepProp} (hP : Precise P) (hQ : Precise Q) : Precise (P ∗ Q) := by
  intro h h' ⟨a1, a2, _, e1, p1, q1⟩ ⟨b1, b2, _, e2, p2, q2⟩
  rw [e1, e2, hP _ _ p1 p2, hQ _ _ q1 q2]

omit [XHost] in
theorem precise_ro8 (a : BitVec 64) (v : BitVec 8) : Precise (pointsTo8RO a v) :=
  fun _ _ h1 h2 => h1.trans h2.symm

omit [XHost] in
theorem precise_ro64 (a v : BitVec 64) : Precise (a ↦₆₄ᵣ v) := by
  unfold pointsTo64RO
  exact (precise_ro8 _ _).sepConj ((precise_ro8 _ _).sepConj ((precise_ro8 _ _).sepConj ((precise_ro8 _ _).sepConj
    ((precise_ro8 _ _).sepConj ((precise_ro8 _ _).sepConj ((precise_ro8 _ _).sepConj (precise_ro8 _ _)))))))

omit [XHost] in
theorem Precise.merge {P : SepProp} (hP : Precise P) : P ∗ P ⊢ P := by
  intro h ⟨h1, h2, _, e, p1, p2⟩
  rw [e, hP _ _ p2 p1, Lend.union_self]; exact p1

omit [XHost] in
theorem words8RO (a w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (a ↦₆₄ᵣ* [w0, w1, w2, w3, w4, w5, w6, w7]) = ((a ↦₆₄ᵣ w0) ∗ ((a + 8#64) ↦₆₄ᵣ w1) ∗ ((a + 16#64) ↦₆₄ᵣ w2) ∗
      ((a + 24#64) ↦₆₄ᵣ w3) ∗ ((a + 32#64) ↦₆₄ᵣ w4) ∗ ((a + 40#64) ↦₆₄ᵣ w5) ∗ ((a + 48#64) ↦₆₄ᵣ w6) ∗
      ((a + 56#64) ↦₆₄ᵣ w7)) := by
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, BitVec.add_assoc]; rfl

theorem tmaj_undup (a : BitVec 64) (M : TargetMajor) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    TmajROw a M [w0, w1, w2, w3, w4, w5, w6, w7] ∗ ((a ↦₆₄ᵣ w0) ∗ ((a + 8#64) ↦₆₄ᵣ w1) ∗ ((a + 16#64) ↦₆₄ᵣ w2) ∗
      ((a + 24#64) ↦₆₄ᵣ w3) ∗ ((a + 32#64) ↦₆₄ᵣ w4) ∗ ((a + 40#64) ↦₆₄ᵣ w5) ∗ ((a + 48#64) ↦₆₄ᵣ w6) ∗
      ((a + 56#64) ↦₆₄ᵣ w7)) ⊢ TmajROw a M [w0, w1, w2, w3, w4, w5, w6, w7] := by
  have hp : Precise (a ↦₆₄ᵣ* [w0, w1, w2, w3, w4, w5, w6, w7]) := by
    rw [words8RO]
    exact (precise_ro64 _ _).sepConj ((precise_ro64 _ _).sepConj ((precise_ro64 _ _).sepConj
      ((precise_ro64 _ _).sepConj ((precise_ro64 _ _).sepConj ((precise_ro64 _ _).sepConj
      ((precise_ro64 _ _).sepConj (precise_ro64 _ _)))))))
  rw [← words8RO]
  unfold TmajROw
  have e : ∀ (X W Y : SepProp), (X ∗ W ∗ Y) ∗ W = X ∗ (W ∗ W) ∗ Y := by intro X W Y; ac_rfl
  rw [e]
  exact sepConj_mono_right (sepConj_mono_left hp.merge)

omit [XHost] in
theorem lo32_ext (w : BitVec 64) : w.extractLsb' 0 32 = BitVec.setWidth 32 w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]

/-- **The class made**: its words (word 5 the NFS address `T`, word 7's high half the count `d`), the NFS words
the callee made, linked to the table `tas` / `tbl`. -/
theorem tmaj_made_intro (A q : BitVec 64) (n : Nat) (M : TargetMajor) (v : List NestCtorNf)
    (tas : List (BitVec 64)) (tbl : List NestCtorNf)
    {w5 : BitVec 64} (w0 w1 w2 w3 w4 w6 w7 T : BitVec 64) (d : BitVec 32) (as' : List (BitVec 64))
    (hok : TmOK M [w0, w1, w2, w3, w4, w5, w6, w7]) (hd : d.toNat = v.length)
    (hT : T.toNat = q.toNat + 8 * (n - v.length)) (has : as'.length = v.length)
    (hsub : List.Sublist (as'.zip v) (tas.zip tbl)) :
    ((A ↦₆₄ w0) ∗ ((A + 8#64) ↦₆₄ w1) ∗ ((A + 16#64) ↦₆₄ w2) ∗ ((A + 24#64) ↦₆₄ w3) ∗ ((A + 32#64) ↦₆₄ w4) ∗
      ((A + 40#64) ↦₆₄ T) ∗ ((A + 48#64) ↦₆₄ w6) ∗ ((A + 56#64) ↦₃₂ w7.extractLsb' 0 32) ∗ ((A + 60#64) ↦₃₂ d) ∗
      memRegion q (8 * (n - v.length)) ∗ (T ↦₆₄* as')) ⊢
      TmajMade A { M with nfs := v } [w0, w1, w2, w3, w4, w5, w6, w7] q n tas tbl := by
  have hok' : TmOK { M with nfs := v } [w0, w1, w2, w3, w4, T, w6, d ++ w7.extractLsb' 0 32] := by
    refine ⟨rfl, hok.ind, hok.lvls, hok.npc, hok.nidx, hok.member, hok.npfvs, ?_, ?_, hok.nds⟩
    · have h := hok.nctors
      unfold TmNCtors at h ⊢
      show (BitVec.setWidth 32 (d ++ w7.extractLsb' 0 32)).toNat = M.ctors.length
      rw [ConLecheX86.Prove.Store.lo32_hi_append, lo32_ext]; exact h
    · unfold TmNNfs
      show (BitVec.setWidth 32 ((d ++ w7.extractLsb' 0 32) >>> 32)).toNat = v.length
      rw [ConLecheX86.Prove.Store.hi32_hi_append]; exact hd
  have hkept : TmKept [w0, w1, w2, w3, w4, w5, w6, w7] [w0, w1, w2, w3, w4, T, w6, d ++ w7.extractLsb' 0 32] := by
    refine ⟨fun k h5 h7 => ?_, ?_⟩
    · match k, h5, h7 with
      | 0, _, _ => rfl
      | 1, _, _ => rfl
      | 2, _, _ => rfl
      | 3, _, _ => rfl
      | 4, _, _ => rfl
      | 5, h, _ => exact absurd rfl h
      | 6, _, _ => rfl
      | 7, _, h => exact absurd rfl h
      | k + 8, _, _ => rfl
    · show BitVec.setWidth 32 (d ++ w7.extractLsb' 0 32) = BitVec.setWidth 32 w7
      rw [ConLecheX86.Prove.Store.lo32_hi_append, lo32_ext]
  refine Entails.sepExists_right [w0, w1, w2, w3, w4, T, w6, d ++ w7.extractLsb' 0 32] ?_
  refine SepProp.entails_trans ?_ (SepProp.pure_intro ⟨hok', hkept⟩)
  have hN : (memRegion q (8 * (n - v.length)) ∗ (T ↦₆₄* as')) ⊢ NfsMade q n T v tas tbl :=
    Entails.sepExists_right as' (SepProp.pure_intro ⟨hT, has, hsub⟩)
  show _ ⊢ (A ↦₆₄* [w0, w1, w2, w3, w4, T, w6, d ++ w7.extractLsb' 0 32]) ∗ NfsMade q n T v tas tbl
  refine SepProp.entails_trans ?_ (sepConj_mono_right hN)
  have e7 : (A + 56#64 + 4#64) = A + 60#64 := by rw [BitVec.add_assoc]; rfl
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  rw [pointsTo64_halves (A + 56#64), BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left, e7]
  exact Entails.of_eq (by ac_rfl)

/-- **Opening `ib_target_major_nfs`'s answer** in a `wpS` goal: the kept cells' addresses and the facts. -/
theorem wpS_mout {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P F : SepProp} {y : MajorNfs.Args} {v : List NestCtorNf} {st : MachineData} {rt rt' : BitVec 64}
    (hP : P ⊢ MajorNfs.out y v st rt rt' ∗ F)
    (h : ∀ as' : List (BitVec 64), rt'.toNat = rt.toNat + 8 * y.es.length →
      st.regs.rax.toBitVec.toNat = rt.toNat + 8 * (y.es.length - v.length) → as'.length = v.length →
      List.Sublist (as'.zip v) (y.tas.zip y.es) →
      wpS p Q E s (SepProp.Satisfies ((memRegion rt (8 * (y.es.length - v.length)) ∗
        (st.regs.rax.toBitVec ↦₆₄* as')) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_exP (φ := fun as' => rt'.toNat = rt.toNat + 8 * y.es.length ∧
      st.regs.rax.toBitVec.toNat = rt.toNat + 8 * (y.es.length - v.length) ∧ as'.length = v.length ∧
      List.Sublist (as'.zip v) (y.tas.zip y.es))
    (G := fun as' => memRegion rt (8 * (y.es.length - v.length)) ∗ (st.regs.rax.toBitVec ↦₆₄* as'))
    (by unfold MajorNfs.out at hP; exact hP) (fun as' hx => h as' hx.1 hx.2.1 hx.2.2.1 hx.2.2.2)

omit [XHost] in
theorem mr64 (a : BitVec 64) (j : Nat) (h : 64 * (j + 1) ≤ 2 ^ 64) :
    memRegion a (64 * (j + 1)) = memRegion a 64 ∗ memRegion (a + 64#64) (64 * j) := by
  rw [show 64 * (j + 1) = 64 + 64 * j by omega, memRegion_split a 64 (64 * j) (by omega)]

omit [XHost] in
theorem allLive_ext {st st' : Store} (hx : st.Ext st') {hs : List Handle} (h : AllLiveH st hs) : AllLiveH st' hs :=
  fun x hm => (h x hm).ext hx

omit [XHost] in
theorem node?_ext {st st' : Store} (hx : st.Ext st') {q : Handle} {n : Node} (h : st.node? q = some n) :
    st'.node? q = some n := by
  unfold Store.node? at h ⊢
  cases he : st.nodes[q]? with
  | none => rw [he] at h; cases h
  | some ent => rw [hx.nodes _ _ he]; rw [he] at h; exact h

omit [XHost] in
theorem paramLvls_ext {st st' : Store} (hx : st.Ext st') {lps : List Handle} {lv : Handle}
    (h : ParamLvlsAt st lps lv) : ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hlv⟩ := h
  exact ⟨us, hl, fun q hm => node?_ext hx (hq q hm), node?_ext hx hlv⟩

omit [XHost] in
theorem addr_succ (A : BitVec 64) (c k : Nat) :
    A + BitVec.ofNat 64 c + BitVec.ofNat 64 (c * k) = A + BitVec.ofNat 64 (c * (k + 1)) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; rw [Nat.mul_succ, Nat.add_comm]

theorem msRO_append (a : BitVec 64) (l1 l2 : List TargetMajor) :
    msRO a (l1 ++ l2) = msRO a l1 ∗ msRO (a + BitVec.ofNat 64 (64 * l1.length)) l2 := by
  induction l1 generalizing a with
  | nil => simp [msRO, emp_sepConj]
  | cons M l1 ih =>
    simp only [List.cons_append, msRO, List.length_cons, ih, sepConj_assoc]
    rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, addr_succ]

theorem msROw_append (a : BitVec 64) (l1 l2 : List TargetMajor) (w1 w2 : List (List (BitVec 64)))
    (hl : l1.length = w1.length) :
    msROw a (l1 ++ l2) (w1 ++ w2) = msROw a l1 w1 ∗ msROw (a + BitVec.ofNat 64 (64 * l1.length)) l2 w2 := by
  induction l1 generalizing a w1 with
  | nil =>
    cases w1 with
    | nil => simp [msROw, emp_sepConj]
    | cons _ _ => simp at hl
  | cons M l1 ih =>
    cases w1 with
    | nil => simp at hl
    | cons w w1 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.cons_append, msROw, List.length_cons, ih _ _ hl, sepConj_assoc]
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, addr_succ]

theorem msMade_append (tas : List (BitVec 64)) (tbl : List NestCtorNf) (A q : BitVec 64) (n : Nat)
    (vs : List TargetMajor) (M : TargetMajor)
    (ws : List (List (BitVec 64))) (w : List (BitVec 64)) (hl : vs.length = ws.length) :
    msMade tas tbl A q n (vs ++ [M]) (ws ++ [w]) = msMade tas tbl A q n vs ws ∗
      TmajMade (A + BitVec.ofNat 64 (64 * vs.length)) M w (q + BitVec.ofNat 64 (8 * n * vs.length)) n tas tbl := by
  induction vs generalizing A q ws with
  | nil =>
    cases ws with
    | nil => simp [msMade, sepConj_emp, emp_sepConj]
    | cons _ _ => simp at hl
  | cons V vs ih =>
    cases ws with
    | nil => simp at hl
    | cons w0 ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.cons_append, msMade, List.length_cons, ih _ _ _ hl, sepConj_assoc]
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, addr_succ, addr_succ]

omit [XHost] in
theorem mr8 (a : BitVec 64) (k : Nat) (hk : 8 * (k + 1) ≤ 2 ^ 64) :
    memRegion a (8 * (k + 1)) = memRegion a 8 ∗ memRegion (a + 8#64) (8 * k) := by
  rw [show 8 * (k + 1) = 8 + 8 * k by omega, memRegion_split a 8 (8 * k) (by omega)]

omit [XHost] in
/-- The stack area at the entry, the frame of nine words below `r` split off. -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  rw [show (72 : Nat) = 8 * (8 + 1) from rfl, mr8 _ 8 (by decide), mr8 _ 7 (by decide), mr8 _ 6 (by decide),
    mr8 _ 5 (by decide), mr8 _ 4 (by decide), mr8 _ 3 (by decide), mr8 _ 2 (by decide), mr8 _ 1 (by decide),
    show 8 * 1 = 8 from rfl]
  have e0 : r - BitVec.ofNat 64 (8 * (8 + 1)) = r - 72#64 := rfl
  have e1 : r - 72#64 + 8#64 = r - 64#64 := by bv_omega
  have e2 : r - 64#64 + 8#64 = r - 56#64 := by bv_omega
  have e3 : r - 56#64 + 8#64 = r - 48#64 := by bv_omega
  have e4 : r - 48#64 + 8#64 = r - 40#64 := by bv_omega
  have e5 : r - 40#64 + 8#64 = r - 32#64 := by bv_omega
  have e6 : r - 32#64 + 8#64 = r - 24#64 := by bv_omega
  have e7 : r - 24#64 + 8#64 = r - 16#64 := by bv_omega
  have e8 : r - 16#64 + 8#64 = r - 8#64 := by bv_omega
  have e9 : r.toNat - 8 * (8 + 1) - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  simp only [sepConj_assoc]

omit [XHost] in
theorem round8_64 (n : Nat) : round8 (64 * n) = 64 * n := by
  unfold round8; omega

omit [XHost] in
theorem rbp_val (n : Nat) (h : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

omit [XHost] in
theorem rdi_val (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 6).toNat = 64 * n := by
  rw [BitVec.toNat_shiftLeft, rbp_val n h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## The call of `ib_alloc` -/

/-- **The call rule of `ib_alloc`**: the room at `S` (= `r14`) handed in, the
return slot from below the stack pointer; back: the room with its top `round8 rdi` higher and the bytes taken. -/
theorem wpS_callA {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ibAllocC.Meets 0 f) (y : AllocArgs) (S : BitVec 64)
    (hmem : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (IbRoom S y.base y.top y.lim ∗ F))
    (h14 : s.regs.r14.toBitVec = S) (hroom : IbRoomOK y.base y.top y.lim) (hracc : IbRoomAcc S y.top y.lim)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hstk : StackAt 0 (s.regs.rsp.toBitVec - 8#64))
    (hret : ∀ s' : MachineData, s'.regs.rax.toBitVec = y.top →
      s.regs.rdi.toBitVec.toNat ≤ y.lim.toNat - y.top.toNat →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        ((IbRoom S y.base (y.top + BitVec.ofNat 64 (round8 s.regs.rdi.toBitVec.toNat)) y.lim ∗
          memRegion y.top (round8 s.regs.rdi.toBitVec.toNat)) ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := F7.callEntry_rsp s 0
  have h14' : (callEntry s 0).noMem.regs.r14.toBitVec = S := by rw [F7.callEntry_r14]; exact h14
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf hroom ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      (IbRoom (callEntry s 0).noMem.regs.r14.toBitVec y.base y.top y.lim ∗ F)
    rw [h14']
    exact SepProp.entails_refl _
  · intro s' hres mm hmm
    have hax : s'.regs.rax.toBitVec = y.top := hres.1
    change SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((⌜(callEntry s 0).noMem.regs.rdi.toBitVec.toNat ≤ y.lim.toNat - y.top.toNat ∧
          (afterCall s s').noMem.regs.rax.toBitVec = y.top⌝ ∗
        (IbRoom (callEntry s 0).noMem.regs.r14.toBitVec y.base
          (y.top + BitVec.ofNat 64 (round8 (callEntry s 0).noMem.regs.rdi.toBitVec.toNat)) y.lim ∗
          memRegion y.top (round8 (callEntry s 0).noMem.regs.rdi.toBitVec.toNat))) ∗ F)) mm at hmm
    rw [h14', sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hmm
    obtain ⟨h, ⟨⟨hle, -⟩, hh⟩, hk⟩ := hmm
    exact hret s' hax hle mm ⟨h, hh, hk⟩
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  · show IbRoomAcc (callEntry s 0).noMem.regs.r14.toBitVec y.top y.lim
    rw [h14']; exact hracc
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact hstk

/-! ## The cuts -/

variable (T : TierI)

/-- The ghost of the class loop head after `i` classes: the model state, the image, the fuel word, the classes
made. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  vs : List TargetMajor

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The room's top after the MS' and `i` calls of `ib_target_major_nfs`. -/
def rtAt (a : IArgs T Args) (i : Nat) : BitVec 64 :=
  a.rt + BitVec.ofNat 64 (64 * a.a.ms.length + 8 * a.a.es.length * i)

/-- The facts of the class loop head (registers and ghost) after `g.i` classes. -/
def LoopRegs (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 ∧
    s.regs.rbx.toBitVec = a.a.msA + BitVec.ofNat 64 (64 * g.i) ∧
    s.regs.rbp.toBitVec.toNat = a.a.ms.length - g.i ∧ g.i ≤ a.a.ms.length ∧
    s.regs.r12.toBitVec = a.rt + BitVec.ofNat 64 (64 * g.i) ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
    s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (nfsC T nd).args a s0 ∧ (nfsC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    Done T.I a.a.mode a.fe a.a.p a.a.fts a.a.es a.a.ms a.σ g.i g.σ g.vs ∧ g.vs.length = g.i ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧
    (rtAt T a g.i).toNat = a.rt.toNat + 64 * a.a.ms.length + 8 * a.a.es.length * g.i ∧
    IbRoomOK a.rb (rtAt T a g.i) a.rl

def cuts (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_classes_nfs" | .loop _ => "ib_classes_nfs__class"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (nfsC T nd).args a s ∧ (nfsC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((nfsC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 40#64) 8 ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ a.rt) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 a.a.es.length) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.a.tA) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.ftA) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.pA) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (rtAt T a g.i) a.rl ∗
        ShapeRO a.a.pA a.a.hdr a.a.mw ∗ HsRO a.a.ftA a.a.fts ∗
        ((a.a.rdA + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 a.a.ms.length) ∗ ((a.a.rdA + 24#64) ↦₆₄ᵣ a.a.msA) ∗
        msROw a.a.msA (a.a.ms.take g.i) (a.a.msw.take g.i) ∗
        msROw s.regs.rbx.toBitVec (a.a.ms.drop g.i) (a.a.msw.drop g.i) ∗
        ⌜a.a.tas.length = a.a.es.length ∧ RdOK a.a.tA (8 * a.a.tas.length)⌝ ∗ (a.a.tA ↦₆₄ᵣ* a.a.tas) ∗
        nfsCellsRO a.a.tas a.a.es ∗
        msMade a.a.tas a.a.es a.rt (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length)) a.a.es.length g.vs
          (a.a.msw.take g.i) ∗
        memRegion s.regs.r12.toBitVec (64 * (a.a.ms.length - g.i)) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.ms.length - g.i

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((nfsC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hnms, hnes, hrest⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hr4, hr24⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 80) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  simp only [nfsC, sig]
  delta ibC MachineData.noMem
  dsimp only
  unfold ClassesNfs.cells
  rw [← hsp, frame9 h72, ← h8]
  rw [← h8] at hr4 hr24
  xrun hk
  have hr := s.regs.rsp.toBitVec.isLt
  have e72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e80 : (s.regs.rsp.toBitVec - 72#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 80 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 72#64 - 8#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 72#64 - 8#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), e72, e80,
      show s.regs.rsp.toBitVec.toNat - 72 - 8 - a.lo.toNat = s.regs.rsp.toBitVec.toNat - 80 - a.lo.toNat by omega]
  rw [hsplit]
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hn := hnms
  have hdi' := rdi_val _ hnms
  refine wpS_callA (F := ?F) (by xtgt) hal0 ⟨a.rb, a.rt, a.rl⟩ a.S ?hmem ?h14 hroom hra ?hal ?hdf ?hstk ?hret ?hend
  case hmem => xent
  case h14 => exact h14
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [e72]; omega
  case hdf => exact hdf
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8#64)
    have h1 := harea.below (n := 80) (by omega)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by bv_omega] at h1
    exact StackArea.guard (slack := 0) h1 (by rw [e80]; omega)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · iterate 9 apply any_absorb
      exact hm'
  case hret =>
    intro s1 hax hle
    have hle' : 64 * a.a.ms.length ≤ a.rl.toNat - a.rt.toNat := by rw [← hdi']; exact hle
    rw [show (BitVec.setWidth 64 (BitVec.ofNat 32 a.a.ms.length) <<< 6).toNat = 64 * a.a.ms.length from hdi',
      round8_64]
    xrun hk
    have hle2 := hroom.le2
    have hrl := a.rl.isLt
    have hrt64 : (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length)).toNat = a.rt.toNat + 64 * a.a.ms.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 * a.a.ms.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    have rt0 : rtAt T a 0 = a.rt + BitVec.ofNat 64 (64 * a.a.ms.length) := by
      unfold rtAt; rw [Nat.mul_zero, Nat.add_zero]
    have hjoin : memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 80#64).toNat - a.lo.toNat) =
        memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) := by
      rw [hsplit, show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 by bv_omega]
    have hcx' : s.regs.rcx.toBitVec = BitVec.ofNat 64 a.a.es.length := by
      apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    xcut (.loop ⟨0, a.σ, a.x, a.φ, []⟩)
    · unfold LoopRegs
      refine ⟨?_, ?_, ?_, Nat.zero_le _, ?_, h13, h14', h15', ?_, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, Done.zero _ _ _ _ _ _ _ _, rfl, hrep, IGeom.refl T _, hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, ?_, ?_⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 + 72#64
        rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show a.a.msA = a.a.msA + BitVec.ofNat 64 (64 * 0); simp
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 a.a.ms.length)).toNat = a.a.ms.length - 0
        rw [rbp_val _ hnms]; rfl
      · show s1.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (64 * 0); rw [hax]; simp
      · first | rfl | exact hdf
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · rw [rt0, hrt64, Nat.mul_zero, Nat.add_zero]
      · rw [rt0]
        exact ⟨by rw [hrt64]; have := hroom.le1; omega, by rw [hrt64]; omega,
          by rw [hrt64]; have := hroom.al_top; omega, hroom.al_lim⟩
    · rw [hax, hcx', hdx, hsi, hdi, h12, hbp, hbx, h8] at hm
      show m ⊨ _
      simp only [List.take_zero, List.drop_zero, msROw, msMade, Nat.sub_zero, rt0, hax]
      rw [← hjoin]
      xsep hm
    · show a.a.ms.length - 0 < 2 ^ 64; omega

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hmn : (MajorNfs.majorNfsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((nfsC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, hi, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hdone,
    hlen, hrep, hgeo, hka, hext, hφ, hrtA, hroom⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, hnms, hnes, hmswl, hhl, hshk, hshl, hmsn, hfl, hpl, hfts, hmsl, hesl⟩, -, hφt,
    hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hr4, hr24⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  xrun hk
  case ht =>
    have hz' : s.regs.rbp.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.ms.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz']; rfl
      omega
    have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
    rw [hts] at hsr hsw
    xrun hk
    xend
    have hd' : Done T.I a.a.mode a.fe a.a.p a.a.fts a.a.es a.a.ms a.σ a.a.ms.length g.σ g.vs := hiN ▸ hdone
    have hrtle : a.rt.toNat ≤ (rtAt T a g.i).toNat := by rw [hrtA]; omega
    have hout : (BitVec.ofNat 64 0 + a.rt = a.rt ∨ True) ∧
        (rtAt T a g.i).toNat = a.rt.toNat + 64 * a.a.ms.length + 8 * a.a.es.length * a.a.ms.length := by
      refine ⟨Or.inr trivial, ?_⟩; rw [hrtA, hiN]
    refine ibC.out_ret T g.vs g.σ g.x g.φ (rtAt T a g.i) ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
      ⟨Done.last hd', trivial, hrep, hgeo, hka, hext, hφ, hrtle, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (SepProp.pure_intro ⟨rfl, hout.2⟩ : msMade a.a.tas a.a.es a.rt (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length))
            a.a.es.length g.vs a.a.msw ⊢ ClassesNfs.out a.a g.vs _ a.rt (rtAt T a g.i))))))))) ?_
      have hwt : a.a.msw.take a.a.ms.length = a.a.msw := by rw [← hmswl]; exact List.take_length
      have hwd : a.a.msw.drop a.a.ms.length = [] := by rw [← hmswl]; exact List.drop_length
      simp only [hiN, Nat.sub_self, Nat.mul_zero, memRegion_zero, List.drop_length, List.take_length, hwt, hwd,
        msROw, emp_sepConj] at hm
      have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))) hm
      have hX : a.lo.toNat + 72 ≤ (s.regs.rsp.toBitVec + 72#64).toNat := by rw [← htsp]; omega
      rw [htsp, frame9 hX]
      have f0 : s.regs.rsp.toBitVec + 72#64 - 72#64 = s.regs.rsp.toBitVec := by bv_omega
      have f1 : s.regs.rsp.toBitVec + 72#64 - 64#64 = s.regs.rsp.toBitVec + 8#64 := by bv_omega
      have f2 : s.regs.rsp.toBitVec + 72#64 - 56#64 = s.regs.rsp.toBitVec + 16#64 := by bv_omega
      have f3 : s.regs.rsp.toBitVec + 72#64 - 48#64 = s.regs.rsp.toBitVec + 24#64 := by bv_omega
      have f4 : s.regs.rsp.toBitVec + 72#64 - 40#64 = s.regs.rsp.toBitVec + 32#64 := by bv_omega
      have f5 : s.regs.rsp.toBitVec + 72#64 - 32#64 = s.regs.rsp.toBitVec + 40#64 := by bv_omega
      have f6 : s.regs.rsp.toBitVec + 72#64 - 24#64 = s.regs.rsp.toBitVec + 48#64 := by bv_omega
      have f7 : s.regs.rsp.toBitVec + 72#64 - 16#64 = s.regs.rsp.toBitVec + 56#64 := by bv_omega
      have f8 : s.regs.rsp.toBitVec + 72#64 - 8#64 = s.regs.rsp.toBitVec + 64#64 := by bv_omega
      rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, hiN]
      show m ⊨ _ ∗ ((_ ∗ _ ∗ _ ∗ ClassesNfs.cells a.a ∗ _) ∗ R)
      unfold ClassesNfs.cells
      xsep hm'
  case h.hf.h.h.hf =>
    have hnz : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hnz
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : g.i < a.a.ms.length := by omega
    have hcs : a.a.ms.drop g.i = a.a.ms[g.i] :: a.a.ms.drop (g.i + 1) := List.drop_eq_getElem_cons hlt
    have hn1 : a.a.ms.length - g.i = (a.a.ms.length - (g.i + 1)) + 1 := by omega
    have hle2 := hroom.le2
    have hrl := a.rl.isLt
    have hw12 : WrOK s.regs.r12.toBitVec 64 := by
      rw [h12]
      refine hra.2.2.2.sub (64 * g.i) 64 ?_
      have : 64 * (g.i + 1) ≤ 64 * a.a.ms.length := Nat.mul_le_mul_left _ hlt
      omega
    have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
    rw [hts] at hsr hsw
    obtain ⟨tm, hcw⟩ : ∃ tm, a.a.msw.drop g.i = tm :: a.a.msw.drop (g.i + 1) :=
      ⟨_, List.drop_eq_getElem_cons (by omega)⟩
    have htm : a.a.msw.take (g.i + 1) = a.a.msw.take g.i ++ [tm] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      have h2 := hcw
      rw [List.drop_eq_getElem_cons (by omega)] at h2
      rw [(List.cons.inj h2).1]
    rw [hcs, hcw, msROw_cons, hn1, mr64 _ _ (by omega)]
    refine wpS_tmajw (A := s.regs.rbx.toBitVec) (M := a.a.ms[g.i]) (tm := tm) (F := ?F1) (by xent)
      (fun hok hrd => ?_)
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := tm8 hok
    refine wpS_slot (A := s.regs.r12.toBitVec) (F := ?F2) (by xent) (fun x0 x1 x2 x3 x4 x5 x6 x7 => ?_)
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xrun hk
    have hMm : a.a.ms[g.i] ∈ a.a.ms := List.getElem_mem hlt
    have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have := hsr
      have : (t.regs.rsp.toBitVec - 72#64).toNat = t.regs.rsp.toBitVec.toNat - 72 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
      rw [hts] at this
      omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    have hrtle : a.rt.toNat ≤ (rtAt T a g.i).toNat := by rw [hrtA]; omega
    xcallI hmn with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, rtAt T a g.i, a.rl,
        ⟨a.a.mode, a.a.p, a.a.lv, a.a.pA, a.a.hdr, a.a.mw, a.a.ftA, a.a.fts, s.regs.rbx.toBitVec, a.a.ms[g.i],
          [w0, w1, w2, w3, w4, w5, w6, w7], a.a.tA, a.a.es, a.a.tas⟩⟩ : IArgs T MajorNfs.Args) (frame := F3)
    case hmem =>
      delta IAt MajorNfs.sig MajorNfs.cells
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, rfl, rfl, rfl, ?_, (by omega : a.a.es.length < 2 ^ 61), hhl, hshk, hshl, hmsn, hfl, paramLvls_ext hext hpl,
        ConLecheX86.Link.isSome_decodeLs_ext hext (hmsl _ hMm).1, allLive_ext hext hfts,
        allLive_ext hext (hmsl _ hMm).2.1, allLive_ext hext (hmsl _ hMm).2.2,
        fun e he => ⟨ConLecheX86.Link.isSome_decodeLs_ext hext (hesl e he).1, allLive_ext hext (hesl e he).2⟩⟩
      show (BitVec.ofNat 64 a.a.es.length).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrtle hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 25 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres hrep1 hgeo1 hka1 hext1 hφ1 hrt1 hroom1
      delta IAt MajorNfs.sig MajorNfs.cells
      dsimp only
      refine wpS_mout (F := ?F4) (by xent) (fun as' hrt' hax hasl hsub => ?_)
      rw [pointsTo64_halves (s.regs.r12.toBitVec + 56#64) w7]
      xrun hk
      have hv : v.length ≤ a.a.es.length := tmn_length T.I a.a.mode a.fe a.a.p a.a.fts _ _ _ _ a.a.es g.σ σ1 v hM1
      have hrdx : s1.regs.rdx.toBitVec.toNat = v.length := hres
      have hd : (BitVec.setWidth 32 s1.regs.rdx.toBitVec).toNat = v.length := by
        rw [BitVec.toNat_setWidth, hrdx, Nat.mod_eq_of_lt (by omega)]
      have hax' : s1.regs.rax.toBitVec.toNat = (rtAt T a g.i).toNat + 8 * (a.a.es.length - v.length) := hax
      have hrt'' : rt1.toNat = (rtAt T a g.i).toNat + 8 * a.a.es.length := hrt'
      have hle1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
      have hsucc : 8 * a.a.es.length * (g.i + 1) = 8 * a.a.es.length * g.i + 8 * a.a.es.length := Nat.mul_succ _ _
      have hrtN : (rtAt T a (g.i + 1)).toNat = a.rt.toNat + 64 * a.a.ms.length + 8 * a.a.es.length * (g.i + 1) := by
        unfold rtAt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hrt1eq : rt1 = rtAt T a (g.i + 1) := BitVec.eq_of_toNat_eq (by omega)
      xcut (.loop ⟨g.i + 1, σ1, x1, φ1, g.vs ++ [{ a.a.ms[g.i] with nfs := v }]⟩)
      · unfold LoopRegs
        refine ⟨htsp, ?_, ?_, show g.i + 1 ≤ _ by omega, ?_, h13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
          hal, Done.step hlt hdone hM1, by simp [hlen], hrep1, IGeom.trans T hgeo hgeo1, hka1,
          ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
            hext1.cap.trans hext.cap⟩, Nat.le_trans hφ1 hφ, hrtN, hrt1eq ▸ hroom1⟩
        · show s.regs.rbx.toBitVec + 64#64 = _
          rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show (s.regs.rbp.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rbp.toBitVec.isLt
          omega
        · show s.regs.r12.toBitVec + 64#64 = _
          rw [h12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · first | rfl | exact hdf
      · have ht : a.a.ms.take (g.i + 1) = a.a.ms.take g.i ++ [a.a.ms[g.i]] := List.take_succ_eq_append_getElem hlt
        have hlt' : (a.a.ms.take g.i).length = g.i := by rw [List.length_take]; omega
        have hq : a.rt + BitVec.ofNat 64 (64 * a.a.ms.length) + BitVec.ofNat 64 (8 * a.a.es.length * g.i) =
            rtAt T a g.i := by
          unfold rtAt; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        rw [hrt1eq] at hm
        have hm2 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left
          (tmaj_undup s.regs.rbx.toBitVec a.a.ms[g.i] w0 w1 w2 w3 w4 w5 w6 w7))) hm
        have hm3 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left
          (tmaj_made_intro s.regs.r12.toBitVec (rtAt T a g.i) a.a.es.length a.a.ms[g.i] v a.a.tas a.a.es
            w0 w1 w2 w3 w4 w6 w7 s1.regs.rax.toBitVec (BitVec.setWidth 32 s1.regs.rdx.toBitVec) as' hok hd hax' hasl
            hsub))) hm2
        show m ⊨ _
        have hwl : (a.a.msw.take g.i).length = g.i := by rw [List.length_take]; omega
        have hl1 : (a.a.ms.take g.i).length = (a.a.msw.take g.i).length := by rw [hlt', hwl]
        have hl2 : g.vs.length = (a.a.msw.take g.i).length := by rw [hwl, hlen]
        rw [ht, htm, msROw_append a.a.msA (a.a.ms.take g.i) [a.a.ms[g.i]] (a.a.msw.take g.i)
            [[w0, w1, w2, w3, w4, w5, w6, w7]] hl1,
          msMade_append a.a.tas a.a.es a.rt (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length)) a.a.es.length g.vs
            { a.a.ms[g.i] with nfs := v } (a.a.msw.take g.i) [w0, w1, w2, w3, w4, w5, w6, w7] hl2,
          hlt', hlen, ← hrbx, ← h12, hq]
        simp only [msROw, sepConj_emp]
        xsep hm3
      · show a.a.ms.length - (g.i + 1) < a.a.ms.length - (g.i + 1) + 1; omega

/-- **`ib_classes_nfs` meets its contract** on every host that holds the file's code, at every placement `k`. -/
theorem nfs_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmn : (MajorNfs.majorNfsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs")) :
    (nfsC T nd).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd halloc x R ra t | .loop g => r_loop T hk nd hmn x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem ib_classes_nfs_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F11Gen1.fn.ib_classes_nfs k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmn : (MajorNfs.majorNfsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs")) :
    (nfsC T nd).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") :=
  nfs_meets_code T (code_eq_text ▸ hk) nd halloc hmn

end ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof

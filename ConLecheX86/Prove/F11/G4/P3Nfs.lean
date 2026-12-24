import ConLecheX86.Prove.F11.G4.P3Spec
import ConLecheX86.Prove.F11.G4Callees
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import ConLecheX86.Prove.Store.WordsSub
import Kraken.X64.Parser

open Kraken.X64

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

/-- A run of a bind of the model monad that answers splits into its two runs. -/
theorem am_bind_ok {α β : Type} {x : AM RState α} {f : α → AM RState β} {σ σ' : RState} {r : β}
    (h : (x >>= f) σ = .ok (r, σ')) : ∃ a σ1, x σ = .ok (a, σ1) ∧ f a σ1 = .ok (r, σ') := by
  change (do let q ← x σ; f q.1 q.2 : Except Exit (β × RState)) = _ at h
  rcases hx : x σ with e | ⟨a, σ1⟩
  · rw [hx] at h; cases h
  · rw [hx] at h; exact ⟨a, σ1, rfl, h⟩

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
  rw [show 64 * (j + 1) = 64 + 64 * j by lia, memRegion_split a 64 (64 * j) (by lia)]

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
  rw [show 8 * (k + 1) = 8 + 8 * k by lia, memRegion_split a 8 (8 * k) (by lia)]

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
  have e1 : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 64#64 + 8#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 40#64 + 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 32#64 + 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 24#64 + 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 16#64 + 8#64 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r.toNat - 8 * (8 + 1) - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
  simp only [sepConj_assoc]

omit [XHost] in
theorem round8_64 (n : Nat) : round8 (64 * n) = 64 * n := by
  unfold round8; lia

omit [XHost] in
theorem rbp_val (n : Nat) (h : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by lia)]

omit [XHost] in
theorem rdi_val (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 6).toNat = 64 * n := by
  rw [BitVec.toNat_shiftLeft, rbp_val n h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia)]; lia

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
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by lia) (by decide) ?_ hal hdf hroom ?_ ?_ ?_ ?_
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

end ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof

import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.PinsC.NatOpCertifyModel
import ConLecheX86.Prove.F9.ArmsRead
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)

namespace ConLecheX86.Prove.F9.PinsC.NatOpCertify

/-! ## The code -/

def b0 : Program := ⸨prog|
nat_op_certify:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $72, %rsp
  movl %edi, %ebx
  callq nat_op_guard
  testl %eax, %eax
  je cl_decline
  movl 12(%rdx), %r12d
  addq %r14, %r12
  movl (%r12), %r13d
  cmpl $7, %r13d
  ja cl_exhausted
  shlq $5, %rbx
  addq 1080(%r14), %rbx
  xorl %ebp, %ebp⸩

def b1 : Program := ⸨prog|
nat_op_certify__subst:
  cmpl %r13d, %ebp
  jae nat_op_certify__certs
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 4(%r12,%rbp,8), %edx
  callq subst_const0
  movl %eax, (%rsp,%rbp,8)
  movl 8(%rbx), %edi
  movl 20(%rbx), %esi
  movl 8(%r12,%rbp,8), %edx
  callq subst_const0
  movl %eax, 4(%rsp,%rbp,8)
  addl $1, %ebp
  jmp nat_op_certify__subst⸩

def b2 : Program := ⸨prog|
nat_op_certify__certs:
  xorl %ebp, %ebp⸩

def b3 : Program := ⸨prog|
nat_op_certify__cert:
  cmpl %r13d, %ebp
  jae nat_op_certify__done
  movl (%rsp,%rbp,8), %edi
  movl 4(%rsp,%rbp,8), %esi
  movl $2, %edx
  callq defeq
  testl %eax, %eax
  je cl_decline
  addl $1, %ebp
  jmp nat_op_certify__cert⸩

def b4 : Program := ⸨prog|
nat_op_certify__done:
  addq $72, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## Hypotheses of the theorem that are not callee contracts -/

/-- A call that changes only the core's state keeps the layout's view. -/
def FvLiftQ [XHost] (A : ArmsI) : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

/-! ## Word lists and regions -/

theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons w ws ih =>
    simp only [List.length_cons] at h ⊢
    rw [pointsToWords64_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by lia,
      memRegion_split a 8 (8 * ws.length) (by lia)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ (by lia))

theorem cells_words (a : BitVec 64) (k : Nat) :
    cells a k ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  induction k generalizing a with
  | zero =>
    rw [cells_zero]
    refine entails_trans ?_ (sepExists_intro [])
    rw [pointsToWords64_nil]
    exact pure_intro rfl
  | succ k ih =>
    rw [cells_succ]
    refine sepExists_elim (fun v => ?_)
    refine entails_trans (sepConj_mono_right (ih _)) ?_
    rw [sepConj_sepExists]
    refine sepExists_elim (fun ws => ?_)
    refine entails_trans ?_ (sepExists_intro (v :: ws))
    rw [pointsToWords64_cons, sepConj_left_comm, pure_sepConj, pure_sepConj]
    intro h ⟨hl, hh⟩
    exact ⟨by simp [hl], hh⟩

/-- A 72-byte region is 9 words. -/
theorem region_words (a : BitVec 64) (k : Nat) (h : 8 * k ≤ 2 ^ 64) :
    memRegion a (8 * k) ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = k⌝ ∗ (a ↦₆₄* ws) := by
  rw [memRegion_cells a k h]; exact cells_words a k

/-! ## The cut table -/

variable [XHost] (A : ArmsI)

def FrameOK (fw : List (BitVec 64)) (ps : List (Handle × Handle)) : Prop :=
  fw.length = 9 ∧ ∀ i, i < ps.length → (fw.getD i 0#64).toNat % 2 ^ 32 = (ps.getD i (0, 0)).1 ∧
    (fw.getD i 0#64).toNat / 2 ^ 32 = (ps.getD i (0, 0)).2

inductive Cut (St G : Type)
  | entry
  | subst (N : Name) (j : Nat) (σ : St) (g : G) (ps : List (Handle × Handle)) (fw : List (BitVec 64))
  | cert (N : Name) (j : Nat) (σ1 σ : St) (g : G) (ps : List (Handle × Handle)) (e : Nat) (fw : List (BitVec 64))

/-! ## Small facts -/

omit [XHost] in
theorem core_trans {C : CoreI} {σ0 σ σ' : DS C} (h1 : σ = { σ0 with core := σ.core })
    (h2 : σ' = { σ with core := σ'.core }) : σ' = { σ0 with core := σ'.core } := by
  have h3 : ({ σ with core := σ'.core } : DS C) = { σ0 with core := σ'.core } := by rw [h1]
  exact h2.trans h3

omit [XHost] in
theorem lo_half (w : BitVec 64) : (BitVec.setWidth 64 (w.setWidth 32)).toNat = w.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
theorem hi_half (w : BitVec 64) : (BitVec.setWidth 64 ((w >>> 32).setWidth 32)).toNat = w.toNat / 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have := w.isLt
  rw [Nat.shiftRight_eq_div_pow]; lia

omit [XHost] in
theorem getD_mem {ps : List (Handle × Handle)} {e : Nat} (he : e < ps.length) : ps.getD e (0, 0) ∈ ps := by
  rw [getD_of_lt _ _ he]; exact List.getElem_mem he

omit [XHost] in
/-- A frame word after the two u32 stores of one pair: its low half the first, its high half the second. -/
theorem putW_pair (w0 : BitVec 64) (u0 u1 : BitVec 32) :
    (putW (putW w0 0 .W32 u0) 4 .W32 u1).toNat % 2 ^ 32 = u0.toNat ∧
    (putW (putW w0 0 .W32 u0) 4 .W32 u1).toNat / 2 ^ 32 = u1.toNat := by
  have h1 := toNat_putW w0 0 .W32 u0 (by decide)
  have h2 := toNat_putW (putW w0 0 .W32 u0) 4 .W32 u1 (by decide)
  have hb : Width.bytes .W32 = 4 := rfl
  rw [hb] at h1 h2
  have hP := (putW w0 0 .W32 u0).isLt
  have h0 := u0.isLt
  have h1' := u1.isLt
  have hw := w0.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add] at h1 h2
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow] at h1 h2 hP h0 h1' hw ⊢
  constructor <;> lia

omit [XHost] in
/-- The frame after the pair `(a, b)` is stored at index `ps.length`. -/
theorem frameOK_snoc {fw : List (BitVec 64)} {ps : List (Handle × Handle)} (h : FrameOK fw ps)
    (hp : ps.length < 9) (u0 u1 : BitVec 32) (a b : Handle) (ha : u0.toNat = a) (hb : u1.toNat = b) :
    FrameOK (fw.set ps.length (putW (putW (fw.getD ps.length 0#64) 0 .W32 u0) 4 .W32 u1)) (ps ++ [(a, b)]) := by
  obtain ⟨hl, hf⟩ := h
  refine ⟨by rw [List.length_set, hl], fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i ps.length with hlt | hge
  · have hne : ps.length ≠ i := by lia
    have := hf i hlt
    simp only [List.getD_eq_getElem?_getD] at this ⊢
    rw [List.getElem?_set_ne hne, List.getElem?_append_left hlt]
    exact this
  · have he : i = ps.length := by lia
    subst he
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_self (by lia), Option.getD_some, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    simp only [List.getElem?_cons_zero, Option.getD_some]
    obtain ⟨h1, h2⟩ := putW_pair (fw.getD ps.length 0#64) u0 u1
    exact ⟨h1.trans ha, h2.trans hb⟩

/-! ## Windows into word lists -/

/-- Two u32 cells as one 64-bit word (little-endian). -/
def pack : List (BitVec 32) → List (BitVec 64)
  | u0 :: u1 :: rest => BitVec.ofNat 64 (u0.toNat + u1.toNat * 2 ^ 32) :: pack rest
  | _ => []

omit [XHost] in
theorem pack_lo (u0 u1 : BitVec 32) :
    (BitVec.ofNat 64 (u0.toNat + u1.toNat * 2 ^ 32)).extractLsb' 0 32 = u0 := by
  apply BitVec.eq_of_toNat_eq
  have h0 := u0.isLt; have h1 := u1.isLt
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have e : (u0.toNat + u1.toNat * 2 ^ 32) % 2 ^ 64 = u0.toNat + u1.toNat * 2 ^ 32 := Nat.mod_eq_of_lt (by lia)
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]

omit [XHost] in
theorem pack_hi (u0 u1 : BitVec 32) :
    (BitVec.ofNat 64 (u0.toNat + u1.toNat * 2 ^ 32)).extractLsb' 32 32 = u1 := by
  apply BitVec.eq_of_toNat_eq
  have h0 := u0.isLt; have h1 := u1.isLt
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have e : (u0.toNat + u1.toNat * 2 ^ 32) % 2 ^ 64 = u0.toNat + u1.toNat * 2 ^ 32 := Nat.mod_eq_of_lt (by lia)
  rw [e, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add, Nat.mod_eq_of_lt h1]

omit [XHost] in
theorem words32_pack (a : BitVec 64) (us : List (BitVec 32)) (h : us.length % 2 = 0) :
    X86WP.Heap.pointsToWords32 a us = (a ↦₆₄* pack us) := by
  induction us using pack.induct generalizing a with
  | case1 u0 u1 rest ih =>
    simp only [List.length_cons] at h
    rw [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, pack, pointsToWords64_cons,
      pointsTo64_halves, pack_lo, pack_hi, ← ih (a + 8#64) (by lia), sepConj_assoc]
    congr 3
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  | case2 us hne =>
    cases us with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil => simp at h
      | cons u1 rest => exact absurd rfl (hne u u1 rest)

omit [XHost] in
theorem pack_length (us : List (BitVec 32)) : (pack us).length = us.length / 2 := by
  induction us using pack.induct with
  | case1 u0 u1 rest ih => simp only [pack, List.length_cons, ih]; lia
  | case2 us hne =>
    cases us with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil => simp [pack]
      | cons u1 rest => exact absurd rfl (hne u u1 rest)

omit [XHost] in
theorem pack_getD (us : List (BitVec 32)) (m : Nat) (hm : 2 * m + 1 < us.length) :
    ((pack us).getD m 0#64).toNat = (us.getD (2 * m) 0#32).toNat + (us.getD (2 * m + 1) 0#32).toNat * 2 ^ 32 := by
  induction us using pack.induct generalizing m with
  | case1 u0 u1 rest ih =>
    cases m with
    | zero =>
      have := u0.isLt; have := u1.isLt
      simp only [pack, List.getD_cons_zero, Nat.mul_zero, Nat.zero_add, List.getD_cons_succ, BitVec.toNat_ofNat]
      lia
    | succ m =>
      simp only [List.length_cons] at hm
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by lia]
      simp only [pack, List.getD_cons_succ]
      exact ih m (by lia)
  | case2 us hne =>
    cases us with
    | nil => simp at hm
    | cons u rest =>
      cases rest with
      | nil => simp at hm
      | cons u1 rest => exact absurd rfl (hne u u1 rest)

omit [XHost] in
theorem words32_window (a : BitVec 64) (hs : List (BitVec 32)) (b n : Nat) (h : b + 2 * n ≤ hs.length)
    (w : BitVec 64) (hw : a + BitVec.ofNat 64 (4 * b) = w) :
    X86WP.Heap.pointsToWords32 a hs = X86WP.Heap.pointsToWords32 a (hs.take b) ∗
      (w ↦₆₄* pack ((hs.drop b).take (2 * n))) ∗
      X86WP.Heap.pointsToWords32 (w + BitVec.ofNat 64 (8 * n)) (hs.drop (b + 2 * n)) := by
  have hsplit : hs = hs.take b ++ ((hs.drop b).take (2 * n) ++ hs.drop (b + 2 * n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [X86WP.Heap.WordList.words32_append, X86WP.Heap.WordList.words32_append,
    List.length_take_of_le (by lia), List.length_take_of_le (by rw [List.length_drop]; lia), hw,
    words32_pack w ((hs.drop b).take (2 * n)) (by rw [List.length_take_of_le (by rw [List.length_drop]; lia)]; lia),
    show 4 * (2 * n) = 8 * n by lia]

omit [XHost] in
theorem words64_window (a : BitVec 64) (ws : List (BitVec 64)) (i n : Nat) (h : i + n ≤ ws.length)
    (w : BitVec 64) (hw : a + BitVec.ofNat 64 (8 * i) = w) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take i) ∗ (w ↦₆₄* (ws.drop i).take n) ∗
      ((w + BitVec.ofNat 64 (8 * n)) ↦₆₄* ws.drop (i + n)) := by
  have hsplit : ws = ws.take i ++ ((ws.drop i).take n ++ ws.drop (i + n)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [WordList.words_append, WordList.words_append, List.length_take_of_le (by lia),
    List.length_take_of_le (by rw [List.length_drop]; lia), hw]

omit [XHost] in
theorem nodeE_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ w, st.node? h = some (.e w) := by
  rw [Store.decodeE] at hd
  cases hv : st.viewE? h with
  | none => simp [hv] at hd
  | some w =>
    refine ⟨w, ?_⟩
    simp only [Store.viewE?] at hv
    split at hv
    · rename_i v hn
      simp only [Option.some.injEq] at hv
      rw [hn, hv]
    · simp at hv

omit [XHost] in
theorem node_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ ent, st.nodes[h]? = some ent := by
  obtain ⟨w, hw⟩ := nodeE_of_decodeE hd
  obtain ⟨ent, he, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hw
  exact ⟨ent, he⟩

omit [XHost] in
theorem getD_take_drop {α : Type} (l : List α) (i n m : Nat) (d : α) (hm : m < n) (hl : i + n ≤ l.length) :
    ((l.drop i).take n).getD m d = l.getD (i + m) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hm, List.getElem?_drop]

omit [XHost] in
theorem node?_ext {st st' : Store} (hx : st.Ext st') {h : Handle} {n : Node} (hn : st.node? h = some n) :
    st'.node? h = some n := by
  obtain ⟨ent, he, rfl⟩ := ConLecheX86.Prove.Store.node?_eq_some hn
  simp only [Store.node?, hx.nodes h ent he, Option.map_some]

/-! ## Opening the word list a region stands for -/

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (h : P ⊢ P') (k : X86WP.wpS p Q E s (Satisfies P')) :
    X86WP.wpS p Q E s (Satisfies P) :=
  fun m hm => k m (Satisfies.mono h hm)

omit [XHost] in
/-- **The `dat` slot of the entry `j < 7`** (u32 word `12 j + 3` of `nat_op_tbl`, the one `movl 12(%rdx), %r12d`
reads): the byte offset from `S` of the op's EQN area, `14336 + 64 j`. -/
theorem tbl_dat {j : Nat} (hj : j < 7) : (natOpWords.getD (12 * j + 3) 0#32).toNat = 14336 + 64 * j := by
  revert j; decide +kernel

/-! ## The regions -/

section Regions

variable {A} {T : Tables} {k : Nat} (hk : XInfixAt code k)
  (hK : ∀ wk V ci, A.K.natOpArmH wk V ci = NatPins.natOpArmH A.C V ci ci.cv.name)
  (hP : PinsCI A T) (hL : CoreLaws A.C) (hFL : FvLiftQ A) (hGS : GuardSpec A.C T)
  (hVal : ∀ x : AArgs A RecK, RecOK A x.d x.σ x.a → ∀ cv v hh, x.a.r = .defnDecl cv v hh →
    ((stO A x.σ).decodeE v).isSome)
  (hG : (natOpGuardC T).Meets 0 (Kraken.Labels.label! "nat_op_guard"))
  (hS : (substConst0C T).Meets 0 (Kraken.Labels.label! "subst_const0"))
  (hD : (defeqDC A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgs A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (hrec : x.a.r = .defnDecl cv v hh)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (natOpC A).args x t) (hacc : (natOpC A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (htr : RdOK tblAddr (4 * natOpWords.length))

end Regions

omit [XHost] in
/-- A region is monotone in the function's end. -/
theorem region_mono [XHost] {ι : Type} {C : X86WP.Loop.Cuts ι} {post post' : MachineState → Prop} {i : ι}
    (h : C.Region post i) (hp : ∀ st, post st → post' st) : C.Region post' i :=
  fun s hs m hm => Runs.mono (h s hs m hm) (fun st hst => Or.imp (hp st) id hst)

end ConLecheX86.Prove.F9.PinsC.NatOpCertify

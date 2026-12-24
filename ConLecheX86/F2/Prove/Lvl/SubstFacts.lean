import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.MakerTail
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M1.LinkBase
import ConLecheX86.M3a.LevelInstLink
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Link2WF2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F5.MkAppNTables2
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.F2.Prove.F5c (SubstArgs lvlSubstC)
open ConLecheX86.Prove.Store.MakerTail (call0_of_sat bit9_setWidth)

namespace ConLecheX86.F2.Prove.Lvl.Subst
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

abbrev LOK (L : ConLecheX86.Prove.F5c.LPLists) (st : Store) (img : StoreImg2) (n : Nat) : Prop :=
  ConLecheX86.F2.Prove.F5c.LPLists.OK L st img n

/-! ## The code (the reader's reading of the pinned text, by `rfl`) -/

def b0 : Program := ⸨prog|
lvl_subst:
  movl %ecx, %eax
  cmpb $20, 0(%r15,%rax,4)
  jnz lvl_subst__np
  testq %rdx, %rdx
  jz lvl_subst__ret0
  movl 8(%r15,%rax,4), %r9d
  xorl %r8d, %r8d⸩

def bw1 : Program := ⸨prog|
lvl_subst__look:
  cmpl (%rdi, %r8, 4), %r9d
  jz lvl_subst__found
  addq $1, %r8
  cmpq %rdx, %r8
  jnz lvl_subst__look⸩

def bw2 : Program := ⸨prog|
lvl_subst__ret0:
  ret⸩

def bw3 : Program := ⸨prog|
lvl_subst__found:
  movl (%rsi, %r8, 4), %eax
  ret⸩

def bwn : Program := ⸨prog|
lvl_subst__np:
  testl $512, 0(%r15,%rax,4)
  jz lvl_subst__ret0⸩

def bw4 : Program := ⸨prog|
lvl_subst__full:
  pushq %rbx
  pushq %rbp
  pushq %r12
  movq %rdi, %rbx
  movq %rsi, %rbp
  movq %rdx, %r12
  movl %ecx, %edi
  call lvl_subst_go
  popq %r12
  popq %rbp
  popq %rbx
  ret⸩

def b1 : Program := ⸨prog|
lvl_subst_go:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  cmpb $20, 0(%r15,%rdi,4)
  jz lvl_subst_go__param
  testl $512, (%r15, %rdi, 4)
  jz lvl_subst_go__self
  movzbl (%r15, %rdi, 4), %ecx
  cmpl $17, %ecx
  jz lvl_subst_go__succ
  cmpl $18, %ecx
  jz lvl_subst_go__bin
  cmpl $19, %ecx
  jz lvl_subst_go__bin
  cmpl $16, %ecx
  jz lvl_subst_go__self
  jmp cl_exhausted⸩

def b2 : Program := ⸨prog|
lvl_subst_go__param:
  movl 8(%r15, %rdi, 4), %eax
  xorl %ecx, %ecx
  testq %r12, %r12
  jz lvl_subst_go__self⸩

def b3 : Program := ⸨prog|
lvl_subst_go__look:
  cmpl (%rbx, %rcx, 4), %eax
  jz lvl_subst_go__found
  addq $1, %rcx
  cmpq %r12, %rcx
  jnz lvl_subst_go__look⸩

def b4 : Program := ⸨prog|
lvl_subst_go__found:
  movl (%rbp, %rcx, 4), %eax
  ret⸩

def b5 : Program := ⸨prog|
lvl_subst_go__self:
  movl %edi, %eax
  ret⸩

def b6 : Program := ⸨prog|
lvl_subst_go__succ:
  pushq %r13
  movl %edi, %r13d
  movl 8(%r15, %rdi, 4), %edi
  call lvl_subst_go
  cmpl 8(%r15, %r13, 4), %eax
  jz lvl_subst_go__succ_same
  movl %eax, %edi
  popq %r13
  jmp st_mk_lsucc⸩

def b7 : Program := ⸨prog|
lvl_subst_go__succ_same:
  movl %r13d, %eax
  popq %r13
  ret⸩

def b8 : Program := ⸨prog|
lvl_subst_go__bin:
  pushq %r13
  subq $16, %rsp
  movl %edi, %r13d
  movl 8(%r15, %rdi, 4), %edi
  call lvl_subst_go
  movl %eax, (%rsp)
  movl 12(%r15, %r13, 4), %edi
  call lvl_subst_go
  movl %eax, %esi
  movl (%rsp), %edi
  movzbl (%r15, %r13, 4), %ecx
  cmpl 8(%r15, %r13, 4), %edi
  jnz lvl_subst_go__mk
  cmpl 12(%r15, %r13, 4), %esi
  jnz lvl_subst_go__mk
  movl %r13d, %eax
  addq $16, %rsp
  popq %r13
  ret⸩

def b9 : Program := ⸨prog|
lvl_subst_go__mk:
  addq $16, %rsp
  popq %r13
  cmpl $18, %ecx
  jnz lvl_subst_go__mkimax
  jmp st_mk_lmax⸩

def b10 : Program := ⸨prog|
lvl_subst_go__mkimax:
  jmp st_mk_limax⸩

def code : Program := b0 ++ bw1 ++ bw2 ++ bw3 ++ bwn ++ bw4 ++ b1 ++ b2 ++ b3 ++ b5 ++ b4 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10

/-! ## The contract of `lvl_subst_go` -/

/-- The ghost values of a walk call: the store, its arena image and the other tables' image, the two lists, their
length `n` (`r12`), the limit word, the stack area's bottom, the handle. -/
structure GArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  L : LPLists
  n : Nat
  lim : BitVec 64
  lo : BitVec 64
  h : Nat

/-- The memory of a call (arena `B`, state block `S`, entry `rsp` = `r`) at the images `img`, `vi`:
`lvlSubstC`'s `pre`. -/
def GCells (V : Tables2) (L : LPLists) (lim lo B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) : SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ L.cells ∗ LimitCell S lim ∗ StackCells lo r

def GoPhi (V : Tables2) (x : GArgs V) (S : BitVec 64) (r : Nat) (st' : Store) (img' : StoreImg2) (vi' : V.Img) :
    Prop :=
  substLWF2 x.st x.L.ksL x.L.vsL x.h = some (r, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧
    StoreStep2 x.st st' x.img img' ∧ x.st.Ext st' ∧ (st'.decodeL r).isSome = true

/-- The static facts of a walk call. -/
def GStat (V : Tables2) (x : GArgs V) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ LOK x.L x.st x.img x.n ∧ (x.st.decodeL x.h).isSome = true ∧
    x.lo.toNat + 32 ≤ x.lim.toNat

variable [XHost]

/-- **The contract of `lvl_subst_go`** (the walk; System V apart from its pins `rbx` = ks, `rbp` = vs, `r12` = n,
which it keeps; reservation 0, the frames in the stack area of `pre`): `rdi` a level handle that decodes
(zero-extended); the call returns `substLW st ksL vsL h = some (rax, st')` with the images of `st'` in memory, or
gives up (`cl_exhausted`: the stack guard, a maker's give-up). -/
def goC (V : Tables2) : Contract (GArgs V) where
  pre x t := GCells V x.L x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi
  args x t := GStat V x ∧ t.regs.rbx.toBitVec = x.L.ks.addr t.regs.r15.toBitVec x.L.xb ∧
    t.regs.rbp.toBitVec = x.L.vs.addr t.regs.r15.toBitVec x.L.xb ∧ t.regs.r12.toBitVec.toNat = x.n ∧
    t.regs.rdi.toBitVec.toNat = x.h
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜GoPhi V x t.regs.r14.toBitVec s.regs.rax.toBitVec.toNat st' img' vi'⌝ ∗
    GCells V x.L x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi'
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    x.L.acc ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The contract for handles below `n` (the induction: every call goes to a smaller handle). -/
def goBelow (V : Tables2) (n : Nat) : Contract (GArgs V) :=
  { goC V with args := fun x t => (goC V).args x t ∧ x.h < n }

/-! ## The store: images grow, store steps -/

omit [XHost] in
theorem grow_refl (img : StoreImg2) : Grow2 img img := Grow2.refl img

omit [XHost] in
theorem grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := Grow2.trans h1 h2

omit [XHost] in
theorem ext_refl (st : Store) : st.Ext st := ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩

omit [XHost] in
theorem step_refl (st : Store) (img : StoreImg2) : StoreStep2 st st img img := by
  refine StoreStep2.mk' (grow_refl img) ?_ rfl rfl rfl (ConLecheX86.Prove.View.StoreStepR.refl st)
  intro _ _ h1 h2; rw [h1] at h2; cases h2

omit [XHost] in
/-- An old record word is kept by a growth step. -/
theorem old_u64 {img img' : StoreImg2} (hg : Grow2 img img') {j : Nat} (hj : j + 2 ≤ img.top) :
    u64At img'.us j = u64At img.us j :=
  u64At_congr (fun m hm => hg.old m (by lia))

omit [XHost] in
/-- An old header unit is kept by a growth step. -/
theorem old_hdr {img img' : StoreImg2} (hg : Grow2 img img') {j : Nat} (hj : j < img.top) :
    hdrAt img'.us j = hdrAt img.us j := by
  unfold hdrAt; rw [hg.old j hj]

omit [XHost] in
/-- The cache words of a node lie inside the node. -/
theorem cacheWords_lt (v : Node) (w : Nat) (hw : w ∈ cacheWords2 v) : 2 * w + 1 < v.units := by
  unfold cacheWords2 at hw
  unfold Node.units
  by_cases hs : v.small = true
  · simp [hs] at hw
  · simp only [hs, Bool.false_eq_true, if_false] at hw ⊢
    have : w < v.words := by
      rcases v with (e | l | us | nn | str | b)
      · cases e <;> simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢ <;> (try split) <;> lia
      · simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢; lia
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
      · cases nn <;> simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢ <;> lia
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
    lia

omit [XHost] in
/-- Two store steps in a row (the middle store well formed, its image standing for it, the second step growing
the store; the first step's store extension `hx12` composes the result bits). -/
theorem step_trans {st1 st2 st3 : Store} {img1 img2 img3 : StoreImg2} (h12 : StoreStep2 st1 st2 img1 img2)
    (h23 : StoreStep2 st2 st3 img2 img3) (hok2 : StoreImgOK2 st2 img2) (hx : st2.Ext st3) (hx12 : st1.Ext st2) :
    StoreStep2 st1 st3 img1 img3 := by
  refine StoreStep2.mk' (grow_trans h12.grow h23.grow) ?_ (h23.decl'.trans h12.decl')
    (h23.natRes.trans h12.natRes) (h23.strRes.trans h12.strRes)
    (ConLecheX86.Prove.View.StoreStepR.trans hx12 h12.decl' h12.natRes h12.strRes h12.rbits h23.rbits)
  intro h ent h3 h1 w hw
  rcases h2 : st2.nodes[h]? with _ | e2
  · exact h23.fresh h ent h3 h2 w hw
  · have he : ent = e2 := by rw [hx.nodes h e2 h2] at h3; exact (Option.some.inj h3).symm
    subst he
    have hsp := (hok2.wf2.span h ent h2).2
    have hlt := cacheWords_lt ent.node w hw
    rw [u64At_congr (fun m hm => h23.grow.old m (by rw [hok2.top]; simp only [Handle] at hsp ⊢; lia))]
    exact h12.fresh h ent h2 h1 w hw

omit [XHost] in
/-- An intern of a level node (a maker), with its image grown and the new node's cache word 0: a store step. -/
theorem step_intern {st st' : Store} {img img' : StoreImg2} {v : NodeL} {r : Nat} (hok : StoreImgOK2 st img)
    (hi : st.intern2 (.l v) = some (r, st')) (hg : Grow2 img img') (hf : Fresh02 img img' r 2)
    (hk : st.KidsOK (.l v)) :
    StoreStep2 st st' img img' := by
  have hR := ConLecheX86.Prove.View.storeStepR_intern2 hok.wf hk rfl hi
  rcases intern2_cases hi with ⟨_, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · refine StoreStep2.mk' hg ?_ rfl rfl rfl hR
    intro _ _ h1 h2; rw [h1] at h2; cases h2
  · refine StoreStep2.mk' hg ?_ rfl rfl rfl hR
    intro h ent h3 h1 w hw
    rw [addNode2_nodes] at h3
    split at h3
    · rename_i e
      subst e
      obtain rfl := Option.some.inj h3
      have hw2 : w = 2 := by
        cases v <;> simpa [cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords] using hw
      subst hw2
      exact hf (by rw [hok.top]; exact top_le_place _ _)
    · rw [h3] at h1; cases h1

omit [XHost] in
/-- The lists stay what they are along a store step: their arena units lie below the old top. -/
theorem lok_step {L : LPLists} {st st' : Store} {img img' : StoreImg2} {n : Nat} (hL : LOK L st img n)
    (hg : Grow2 img img') (hx : st.Ext st') : LOK L st' img' n := by
  obtain ⟨hn, hks, hvs, hdec, hxb⟩ := hL
  have hH : ∀ (l : ULoc) (Ls : List Handle), ConLecheX86.F2.Prove.F5c.ULoc.Holds img.us img.top L.xws n Ls l →
      ConLecheX86.F2.Prove.F5c.ULoc.Holds img'.us img'.top L.xws n Ls l := by
    intro l Ls hl
    cases l with
    | arena q =>
      obtain ⟨hq, hi⟩ := hl
      exact ⟨Nat.le_trans hq hg.top, fun i hi' => by rw [hg.old _ (by lia)]; exact hi i hi'⟩
    | ext q => exact hl
    | ro a ws q => exact hl
    | buf a cs => exact hl
  refine ⟨hn, hH _ _ hks, hH _ _ hvs, ?_, hxb⟩
  intro v hv
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp (hdec v hv)
  rw [decodeL_ext hx hU]; rfl

/-! ## The model: `substLW` by cases, `lpLookupS` -/

omit [XHost] in
theorem substLW_noLP {st : Store} {ks us : List Handle} {h : Handle} (hlp : st.hasLP h = false) :
    substLWF2 st ks us h = some (h, st) := by
  rw [substLWF2]; simp [hlp]

omit [XHost] in
theorem substLW_zero {st : Store} {ks us : List Handle} {h : Handle} (hlp : st.hasLP h = true)
    (hv : st.viewL? h = some .zero) : substLWF2 st ks us h = some (h, st) := by
  rw [substLWF2]; simp [hlp, hv]

omit [XHost] in
theorem substLW_param {st : Store} {ks us : List Handle} {h nm : Handle} (hlp : st.hasLP h = true)
    (hv : st.viewL? h = some (.param nm)) : substLWF2 st ks us h = some ((lpLookupS ks us nm).getD h, st) := by
  rw [substLWF2]; simp [hlp, hv]

omit [XHost] in
theorem substLW_succ {st st1 : Store} {ks us : List Handle} {h u u' : Handle} (hlp : st.hasLP h = true)
    (hv : st.viewL? h = some (.succ u)) (hu : u < h) (h1 : substLWF2 st ks us u = some (u', st1)) :
    substLWF2 st ks us h = st1.mkLSucc2 u' := by
  rw [substLWF2]; simp [hlp, hv, hu, h1]

omit [XHost] in
theorem substLW_max {st st1 st2 : Store} {ks us : List Handle} {h u v u' v' : Handle} (hlp : st.hasLP h = true)
    (hv : st.viewL? h = some (.max u v)) (hu : u < h) (hv' : v < h) (h1 : substLWF2 st ks us u = some (u', st1))
    (h2 : substLWF2 st1 ks us v = some (v', st2)) : substLWF2 st ks us h = st2.mkLMax2 u' v' := by
  rw [substLWF2]; simp [hlp, hv, hu, hv', h1, h2]

omit [XHost] in
theorem substLW_imax {st st1 st2 : Store} {ks us : List Handle} {h u v u' v' : Handle} (hlp : st.hasLP h = true)
    (hv : st.viewL? h = some (.imax u v)) (hu : u < h) (hv' : v < h) (h1 : substLWF2 st ks us u = some (u', st1))
    (h2 : substLWF2 st1 ks us v = some (v', st2)) : substLWF2 st ks us h = st2.mkLIMax2 u' v' := by
  rw [substLWF2]; simp [hlp, hv, hu, hv', h1, h2]

omit [XHost] in
/-- The first `i` with `ks[i] = nm` (inside both lists): the lookup gives `us[i]`. -/
theorem look_found {nm : Handle} :
    ∀ (ks us : List Handle) (i : Nat), i < ks.length → i < us.length → (∀ j, j < i → ks.getD j 0 ≠ nm) →
      ks.getD i 0 = nm → lpLookupS ks us nm = some (us.getD i 0)
  | [], _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | k :: ks, u :: us, 0, _, _, _, hk => by
    simp only [List.getD_cons_zero] at hk
    simp [lpLookupS, hk]
  | k :: ks, u :: us, i + 1, h1, h2, hne, hk => by
    have h0 := hne 0 (Nat.succ_pos _)
    simp only [List.getD_cons_zero] at h0
    simp only [lpLookupS, beq_iff_eq, h0, ite_false, List.getD_cons_succ]
    exact look_found ks us i (by simp at h1; lia) (by simp at h2; lia)
      (fun j hj => by have := hne (j + 1) (by lia); simpa using this) (by simpa using hk)

omit [XHost] in
/-- No `ks[i] = nm` inside both lists: the lookup gives nothing. -/
theorem look_none {nm : Handle} :
    ∀ (ks us : List Handle), (∀ j, j < min ks.length us.length → ks.getD j 0 ≠ nm) → lpLookupS ks us nm = none
  | [], _, _ => by simp [lpLookupS]
  | _ :: _, [], _ => by simp [lpLookupS]
  | k :: ks, u :: us, hne => by
    have h0 := hne 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    simp only [lpLookupS, beq_iff_eq, h0, ite_false]
    exact look_none ks us (fun j hj => by
      have := hne (j + 1) (by simp only [List.length_cons]; lia); simpa using this)

omit [XHost] in
theorem getD_mem_take {us : List Handle} {i n : Nat} (hi : i < n) (hn : n ≤ us.length) :
    us.getD i 0 ∈ us.take n := by
  have h1 : i < (us.take n).length := by simp; lia
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia : i < us.length), Option.getD_some]
  exact List.mem_iff_getElem.mpr ⟨i, h1, by simp⟩

/-! ## The post: putting it together -/

omit [XHost] in
theorem goPost_intro {V : Tables2} {x : GArgs V} {S B r : BitVec 64} {rax : Nat} {st' : Store} {img' : StoreImg2}
    {vi' : V.Img} (hφ : GoPhi V x S rax st' img' vi') :
    GCells V x.L x.lim x.lo B S r img' vi' ⊢ ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
      ⌜GoPhi V x S rax st' img' vi'⌝ ∗ GCells V x.L x.lim x.lo B S r img' vi' :=
  entails_trans (pure_intro hφ)
    (entails_trans (sepExists_intro (P := fun vi' => ⌜GoPhi V x S rax st' img' vi'⌝ ∗
        GCells V x.L x.lim x.lo B S r img' vi') vi')
      (entails_trans (sepExists_intro (P := fun img' => ∃∗ vi', ⌜GoPhi V x S rax st' img' vi'⌝ ∗
          GCells V x.L x.lim x.lo B S r img' vi') img')
        (sepExists_intro (P := fun st' => ∃∗ img', ∃∗ vi', ⌜GoPhi V x S rax st' img' vi'⌝ ∗
          GCells V x.L x.lim x.lo B S r img' vi') st')))

/-! ## The tail jump to a maker -/

/-- **The tail jump to a level maker** (`jmp st_mk_lsucc` etc. from the walk's entry frame): the maker's outcome
(the `mkVC` form, cache word 2) entered at the jump state `s` with the images `img2`, `vi2` is an outcome of the
walk entered at `t`, when every answer of the maker is one of the walk's (`hconv`). -/
theorem tail_go {V : Tables2} {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {lab : Int64}
    (hmk : (mkVC2 V need model [2]).Meets 0 lab) {m : Nat} {x : GArgs V} {R : SepProp} {ra : Int64}
    {t s : MachineData} {st2 : Store} {img2 : StoreImg2} {vi2 : V.Img}
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hsp : s.regs.rsp = t.regs.rsp)
    (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hok : StoreImgOK2 st2 img2) (hV : V.ok st2 img2 vi2) (hneed : need st2 img2 s.noMem)
    (hacc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img2 ∧ V.acc t.regs.r14.toBitVec vi2)
    (hstk : StackOK 0 s)
    (hconv : ∀ r st' img' vi', model st2 s.noMem = some (r, st') → StoreImgOK2 st' img' → V.ok st' img' vi' →
      V.acc t.regs.r14.toBitVec vi' → Grow2 img2 img' → Fresh02 img2 img' r 2 →
      GoPhi V x t.regs.r14.toBitVec r st' img' vi')
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GCells V x.L x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img2 vi2 ∗ R)) :
    Runs lab s ((goBelow V m).Outcome 0 x R ra t) := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hm' : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((mkVC2 V need model [2]).pre ⟨st2, img2, vi2⟩ s.noMem ∗
        (x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ StackCells x.lo t.regs.rsp.toBitVec ∗ R)) := by
    simp only [mkVC2, GCells] at hm ⊢
    rw [h14, h15]
    simp only [sepConj_emp, sepConj_assoc] at hm ⊢
    exact hm
  refine Contract.Meets.use hmk (x := ⟨st2, img2, vi2⟩) (call0_of_sat hal hdf hm') ⟨hok, hV, hneed⟩
    ⟨by simp only [MachineData.noMem]; rw [h14, h15]; exact hacc.1,
      by simp only [MachineData.noMem]; rw [h14]; exact hacc.2, trivial⟩ hstk ?_
  intro st hst
  refine Eventually.done _ ?_
  rcases hst with ⟨hpc, ⟨hrsp, hdf', hsv, hmem⟩, hk, -⟩ | ⟨he, hmem⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
    refine Or.inl ⟨hpc, ⟨by rw [hrsp, hsp], hdf', ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13,
      b5.trans h14, b6.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hkept hk, trivial⟩
    rw [hsp] at hmem
    refine Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m2 hm2 => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m3 hm3 => ?_) hm2) hmem
    refine SepProp.Satisfies.mono ?_ hm3
    simp only [mkVC2, goBelow, goC, MachineData.noMem]
    rw [sepExists_sepConj]; refine sepExists_elim (fun st' => ?_)
    rw [sepExists_sepConj]; refine sepExists_elim (fun img' => ?_)
    rw [sepExists_sepConj]; refine sepExists_elim (fun vi' => ?_)
    rw [sepConj_assoc]; refine pure_elim (fun hφ => ?_)
    obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := hφ
    have p4' : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact p4
    refine entails_trans ?_ (sepConj_mono_left (goPost_intro
      (hconv _ st' img' vi' p1 p2 p3 p4' p5 (p6 2 (List.mem_singleton_self _)))))
    simp only [GCells]
    rw [h14, h15]
    simp only [sepConj_emp, sepConj_assoc]
    exact entails_refl _
  · refine Or.inr ⟨?_, ?_⟩
    · obtain ⟨ha, -, e14, e15, edf, ek⟩ := he
      exact ⟨ha ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted, e14.trans h14, e15.trans h15, edf,
        ConLecheX86.Prove.Exit.kept_trans hkept ek⟩
    · refine SepProp.Satisfies.mono ?_ hmem
      rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
      exact sepConj_mono_left (entails_anyHeap _)

/-! ## Returns and give-ups of the walk -/

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {V : Tables2} {m : Nat} {x : GArgs V} {R : SepProp} {ra : Int64} {t s : MachineData} {mm : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : mm ⊨ anyHeap ∗ R) :
    (goBelow V m).Outcome 0 x R ra t ⟨{ s with dmem := mm }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- **A return of the walk** to `ra` from its entry frame: the System V return with the post (the answer and the
images `img'`, `vi'` of `st'`, `hφ`) and the stack area whole. -/
theorem ret_go {V : Tables2} {m : Nat} {x : GArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : GoPhi V x t.regs.r14.toBitVec st.regs.rax.toBitVec.toNat st' img' vi')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (GCells V x.L x.lim x.lo t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' ∗ R)) :
    (goBelow V m).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (goPost_intro hφ))) hm

omit [XHost] in
/-- The `testl $512` of a header unit: bit 9 (F_LPARAM). -/
theorem and512 (w : BitVec 32) :
    w &&& 512#32 = if w.toNat.testBit 9 then 512#32 else 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have h5 : (512#32).toNat = (2 ^ 1 - 1) <<< 9 := by decide
  rw [BitVec.toNat_and, h5, and_mask]
  have hb : w.toNat / 2 ^ 9 % 2 ^ 1 = (if w.toNat.testBit 9 then 1 else 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : w.toNat / 2 ^ 9 % 2 = 1
    · simp [h]
    · have h0 : w.toNat / 2 ^ 9 % 2 = 0 := by lia
      simp [h0]
  rw [hb]
  split <;> simp

/-! ## Reading a level node in the arena -/

omit [XHost] in
/-- A level node `h` of the store: the tag in the low byte of unit `h`, its fields at units (`FieldsOK2`), six units
inside the arena. -/
theorem lnode {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat} {v : NodeL}
    (hv : st.viewL? h = some v) :
    h + 6 ≤ us.length ∧ fld (hdrAt us h) 0 8 = tagOf (.l v) ∧ FieldsOK2 us h (.l v) :=
  ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hwf har hv

omit [XHost] in
/-- The tag byte (`movzbl (%r15,%rdi,4), %ecx` and the 32-bit compares), as the normaliser writes it. -/
theorem tagY {ws : List (BitVec 32)} {i c : Nat} (ht : fld (hdrAt ws i) 0 8 = c) (hc : c < 256 := by decide) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD i 0#32)) = BitVec.ofNat 32 c :=
  tagXu ht hc

omit [XHost] in
/-- A live handle lies inside the arena and below `2^32`. -/
theorem kid_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  lia

omit [XHost] in
/-- Bit 9 of a live node's header unit is the `lp` of its derived header. -/
theorem kidHdr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : (hdrAt img.us h).toNat.testBit 9 = (st.hdrD h).lp := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have HH := (hok.arena.node h ent hent).1
  have hd : st.hdrD h = ent.hdr := by unfold Store.hdrD Store.hdr?; rw [hent]; rfl
  rw [hd]
  exact bool_eq_of (by rw [← fld1_iff]; exact HH.lp)

omit [XHost] in
theorem tagNe {X : BitVec 32} {c : Nat} (hX : X = BitVec.ofNat 32 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 32 ∧ d < 2 ^ 32 := by decide) : X ≠ BitVec.ofNat 32 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
/-- The tag byte (`cmpb $c, 0(%r15,%rdi,4)`: the low byte of the header unit `h`), as the unit rule writes it. -/
theorem tag8 {us : List (BitVec 32)} {r : BitVec 64} {h c : Nat} (hr : r.toNat = h)
    (ht : fld (hdrAt us h) 0 8 = c) :
    BitVec.setWidth 8 (us.getD r.toNat 0#32) = BitVec.ofNat 8 c := by
  rw [hr]
  have h1 := tag32u us h
  rw [ht] at h1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1 ⊢
  lia

omit [XHost] in
theorem tagNe8 {X : BitVec 8} {c : Nat} (hX : X = BitVec.ofNat 8 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 8 ∧ d < 2 ^ 8 := by decide) : X ≠ BitVec.ofNat 8 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
/-- The tag byte of a live level node whose `hasLP` is false is not `L_PARAM` (20). -/
theorem noLP_ne20 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {r : BitVec 64} {h : Nat}
    (hr : r.toNat = h) (hdh : (st.decodeL h).isSome = true) (hlp : st.hasLP h = false) :
    BitVec.setWidth 8 (img.us.getD r.toNat 0#32) ≠ BitVec.ofNat 8 20 := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdh
  have hp := ConLecheX86.Link.hasLP_specL hok.wf2.toWF hU
  rw [hlp] at hp
  have har := hok.arena
  rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
  · have hv := decodeL_inv hU
    obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
    simp only [tagOf] at htag
    exact tagNe8 (tag8 (us := img.us) hr htag) 20
  · obtain ⟨a, hv, -, -⟩ := decodeL_inv hU
    obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
    simp only [tagOf] at htag
    exact tagNe8 (tag8 (us := img.us) hr htag) 20
  · obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
    obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
    simp only [tagOf] at htag
    exact tagNe8 (tag8 (us := img.us) hr htag) 20
  · obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
    obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
    simp only [tagOf] at htag
    exact tagNe8 (tag8 (us := img.us) hr htag) 20
  · simp [Level.hasParam] at hp

omit [XHost] in
theorem u32Of_lt (W : List (BitVec 64)) (m : Nat) : u32Of W m < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-! ## Opening the walk's post -/

omit [XHost] in
theorem sat_open3 {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : Mem 64} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

theorem wpS_open3 {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3 hm; h a b c hφ m hm'

/-! ## The cut table of the walk -/

inductive Cut | entry | param | look | succ | bin

/-- Past the guard (`rsp` = the entry's): the entry's facts, `hasLP h`, `lim ≤ rsp`. -/
def AtRegs (V : Tables2) (nb : Nat) (x : GArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelow V nb).args x s ∧ (goBelow V nb).acc x s ∧
  StackAt 0 s.regs.rsp.toBitVec ∧ x.st.hasLP x.h = true ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat

/-- At the loop head `lvl_subst_go__look`: the handle `h` (a `param nm` node) still in `rdi`, the name `nm` in
`eax`, the index `i < n` in `rcx`, no name `ks[j]` below `i` equal to `nm`. -/
def LookRegs (V : Tables2) (nb : Nat) (x : GArgs V) (t s : MachineData) : Prop :=
  AtRegs V nb x t s ∧ ∃ nm i : Nat, x.st.viewL? x.h = some (.param nm) ∧ nm < 2 ^ 32 ∧
    s.regs.rax.toBitVec.toNat = nm ∧ s.regs.rcx.toBitVec.toNat = i ∧ i < x.n ∧ ∀ j, j < i → x.L.ksL.getD j 0 ≠ nm

def cuts (V : Tables2) (nb : Nat) (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lvl_subst_go" | .param => "lvl_subst_go__param" | .look => "lvl_subst_go__look"
      | .succ => "lvl_subst_go__succ" | .bin => "lvl_subst_go__bin"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (goBelow V nb).args x s ∧ (goBelow V nb).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .param => fun s => AtRegs V nb x t s ∧ ∃ nm, x.st.viewL? x.h = some (.param nm) ∧ nm < x.h
    | .look => fun s => LookRegs V nb x t s
    | .succ => fun s => AtRegs V nb x t s ∧ ∃ a, x.st.viewL? x.h = some (.succ a)
    | .bin => fun s => AtRegs V nb x t s ∧
        ∃ a b, x.st.viewL? x.h = some (.max a b) ∨ x.st.viewL? x.h = some (.imax a b)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((goBelow V nb).pre x t.noMem ∗ R))
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((goBelow V nb).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .look => fun s => x.n - s.regs.rcx.toBitVec.toNat
    | _ => fun _ => 2 ^ 64 + 1

/-! ## Values the loop reads -/

omit [XHost] in
/-- A 4-byte load at the u32 cell `m` of a word list (`(%rbx,%rcx,4)`), as the normaliser writes it. -/
theorem rd32 {W : List (BitVec 64)} {B ea : BitVec 64} {m : Nat} (h : (ea - B).toNat = 4 * m) :
    BitVec.setWidth 32 (W.getD ((ea - B).toNat / 8) 0#64 >>> (8 * ((ea - B).toNat % 8))) =
      BitVec.ofNat 32 (u32Of W m) := by
  rw [h]
  have e1 : 4 * m / 8 = m / 2 := by lia
  have e2 : 8 * (4 * m % 8) = 32 * (m % 2) := by lia
  rw [e1, e2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u32Of, Nat.shiftRight_eq_div_pow]
  have : (W.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  lia

omit [XHost] in
/-- A 4-byte load at unit `m` of the arena's unit list (`(%rbx,%rcx,4)` with `rbx` inside the arena), as the
load rule `MemRd.of_words32_in` writes it: the list's handle `i` as a 32-bit value. -/
theorem rd32u {us : List (BitVec 32)} {B ea : BitVec 64} {m i : Nat} {L : List Handle} (h : (ea - B).toNat = 4 * m)
    (hv : (us.getD m 0).toNat = L.getD i 0) :
    us.getD ((ea - B).toNat / 4) 0#32 = BitVec.ofNat 32 (L.getD i 0) := by
  rw [h, show 4 * m / 4 = m by lia]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← hv]
  exact (Nat.mod_eq_of_lt (us.getD m 0).isLt).symm

omit [XHost] in
/-- A 64-bit compare that came out unequal, as numbers. -/
theorem ne_of_beqF {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro he; simp [BitVec.eq_of_toNat_eq he] at h

omit [XHost] in
/-- A 64-bit compare that came out equal, as numbers. -/
theorem eq_of_beqT {a b : BitVec 64} (h : a = b) : a.toNat = b.toNat := congrArg BitVec.toNat h

omit [XHost] in
/-- A 32-bit compare of `eax` (holding `nm`) with a u32 value `k`. -/
theorem eq32 {r : BitVec 64} {nm k : Nat} (hr : r.toNat = nm) (hnm : nm < 2 ^ 32) (hk : k < 2 ^ 32) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 k ↔ nm = k := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    lia
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia

omit [XHost] in
/-- The self return's post (no maker called: the store as it was). -/
theorem self_phi {V : Tables2} {x : GArgs V} {S : BitVec 64} {r : Nat} (hok : StoreImgOK2 x.st x.img)
    (hV : V.ok x.st x.img x.vi) (hVA : V.acc S x.vi) (hm : substLWF2 x.st x.L.ksL x.L.vsL x.h = some (r, x.st))
    (hd : (x.st.decodeL r).isSome = true) : GoPhi V x S r x.st x.img x.vi :=
  ⟨hm, hok, hV, hVA, step_refl _ _, ext_refl _, hd⟩

omit [XHost] in
/-- A 32-bit value, zero-extended to 64 bits, as a number. -/
theorem setW_ofNat {k : Nat} (hk : k < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- A 4-byte load at the cell `i` of a read-only u32 cell list (a `ULoc.buf`, after `words32RO_splitB` has put
the cell at the effective address): the element read is the list's handle `i`, as a 32-bit value. -/
theorem rd32buf {cs : List (BitVec 32)} {L : List Handle} {i : Nat} (h : (cs.getD i 0).toNat = L.getD i 0) :
    cs.getD i 0#32 = BitVec.ofNat 32 (L.getD i 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt (cs.getD i 0).isLt).symm

/-! ## The read of a list's cell -/

omit [XHost] in
/-- The word at which a list's cell `i` lies, counted from the base of its word list or cell list. -/
theorem uloc_off {b c : BitVec 64} {q i N : Nat} (hc : c.toNat = i) (hi : 4 * (q + i) < N) (hN : N ≤ 2 ^ 64) :
    (b + BitVec.ofNat 64 (4 * q) + c * 4#64 - b).toNat = 4 * (q + i) := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia

omit [XHost] in
/-- **The load of a list's cell `i`**, at each of the four places a list can lie (`ULoc`): in the arena, in the
caller's extra word list, in a read-only word list of its own, in a buffer of u32 cells. The memory gives the arena, the
extra word list and the list's own cells; the 32-bit value read is the list's handle `i`. -/
theorem uloc_rd {us : List (BitVec 32)} {top n i : Nat} {xws : List (BitVec 64)} {L : List Handle} {l : ULoc}
    {B xb r c : BitVec 64} {P F1 F2 F3 : SepProp}
    (h1 : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F1) (h2 : P ⊢ (xb ↦₆₄ᵣ* xws) ∗ F2) (h3 : P ⊢ l.cells ∗ F3)
    (hH : ConLecheX86.F2.Prove.F5c.ULoc.Holds us top xws n L l)
    (htop : top ≤ us.length) (hus : us.length ≤ 2 ^ 32) (hxb : xb.toNat + 8 * xws.length ≤ 2 ^ 64)
    (hr : r = l.addr B xb) (hc : c.toNat = i) (hi : i < n) :
    X86WP.MemRd (Satisfies P) (r + c * 4#64) .W32 (BitVec.ofNat 32 (L.getD i 0)) := by
  subst hr
  cases l with
  | arena q =>
    obtain ⟨hq, hv⟩ := hH
    have ho := uloc_off (b := B) (q := q) (N := 2 ^ 64) hc (by lia) (Nat.le_refl _)
    have h := X86WP.Heap.MemRd.of_words32_in h1 ho (by lia) (by lia)
    rw [← ho, rd32u ho (hv i hi)] at h
    exact h
  | ext q =>
    obtain ⟨hq, hv⟩ := hH
    have ho := uloc_off (b := xb) (q := q) (N := 2 ^ 64) hc (by lia) (Nat.le_refl _)
    have h := MemRd.of_words64RO_in_at (w := .W32) h2 ho (by show _ + 4 ≤ 8; lia) (by lia)
    rw [← ho] at h
    exact (rd32 ho).trans (by rw [hv i hi]) ▸ h
  | ro a ws q =>
    obtain ⟨hq, ha, hv⟩ := hH
    have ho := uloc_off (b := a) (q := q) (N := 2 ^ 64) hc (by lia) (Nat.le_refl _)
    have h := MemRd.of_words64RO_in_at (w := .W32) (ws := ws) h3 ho (by show _ + 4 ≤ 8; lia) (by lia)
    rw [← ho] at h
    exact (rd32 ho).trans (by rw [hv i hi]) ▸ h
  | buf a cs =>
    obtain ⟨hq, ha, hv⟩ := hH
    have hcl : c.toNat < cs.length := by lia
    have h : P ⊢ ConLecheX86.Prove.F9.pointsToWords32RO a cs ∗ F3 := h3
    rw [ConLecheX86.Prove.F9.words32RO_splitB a c cs hcl] at h
    rw [← rd32buf (hv i hi), ← hc]
    rw [sepConj_assoc, sepConj_left_comm, sepConj_assoc] at h
    exact MemRd.of_pts32RO h

/-- The access of the load of a list's cell `i`, at each of the four places. -/
theorem uloc_acc {us : List (BitVec 32)} {top n i : Nat} {xws : List (BitVec 64)} {L : List Handle} {l : ULoc}
    {B xb r c : BitVec 64} (hB : RdOK B (4 * us.length)) (hX : RdOK xb (8 * xws.length)) (hL : l.acc)
    (hH : ConLecheX86.F2.Prove.F5c.ULoc.Holds us top xws n L l)
    (htop : top ≤ us.length) (hus : us.length ≤ 2 ^ 32) (hxb : xb.toNat + 8 * xws.length ≤ 2 ^ 64)
    (hr : r = l.addr B xb) (hc : c.toNat = i) (hi : i < n) : RdOK (r + c * 4#64) 4 := by
  subst hr
  cases l with
  | arena q =>
    have hq := hH.1
    exact hB.within (by
      show (B + BitVec.ofNat 64 (4 * q) + c * 4#64 - B).toNat + 4 ≤ _
      rw [uloc_off (N := 2 ^ 64) hc (by lia) (Nat.le_refl _)]; lia)
  | ext q =>
    have hq := hH.1
    exact hX.within (by
      show (xb + BitVec.ofNat 64 (4 * q) + c * 4#64 - xb).toNat + 4 ≤ _
      rw [uloc_off (N := 2 ^ 64) hc (by lia) (Nat.le_refl _)]; lia)
  | ro a ws q =>
    obtain ⟨hq, ha, -⟩ := hH
    have hL' : RdOK a (8 * ws.length) := hL
    exact hL'.within (by
      show (a + BitVec.ofNat 64 (4 * q) + c * 4#64 - a).toNat + 4 ≤ _
      rw [uloc_off (N := 2 ^ 64) hc (by lia) (Nat.le_refl _)]; lia)
  | buf a cs =>
    obtain ⟨hq, ha, -⟩ := hH
    have hL' : RdOK a (4 * cs.length) := hL
    exact hL'.within (by
      show (a + c * 4#64 - a).toNat + 4 ≤ _
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; lia)

/-- A fact about the memory assertion of a step goal, taken into the context. -/
theorem wpS_have {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} (F : (DataMem → Prop) → Prop) (hF : F M) (h : F M → wpS p Q E s M) : wpS p Q E s M := h hF

omit [XHost] in
/-- A handle of a list lies below `2 ^ 32`: it is read from a 32-bit cell. -/
theorem uloc_lt {us : List (BitVec 32)} {top n i : Nat} {xws : List (BitVec 64)} {L : List Handle} {l : ULoc}
    (hH : ConLecheX86.F2.Prove.F5c.ULoc.Holds us top xws n L l) (hi : i < n) : L.getD i 0 < 2 ^ 32 := by
  cases l with
  | arena q => rw [← hH.2 i hi]; exact BitVec.isLt _
  | ext q => rw [← hH.2 i hi]; exact u32Of_lt _ _
  | ro a ws q => rw [← hH.2.2 i hi]; exact u32Of_lt _ _
  | buf a cs => rw [← hH.2.2 i hi]; exact BitVec.isLt _

/-! ## The words of a node -/

omit [XHost] in
/-- The low half of word 2 of node `h`, unit `h + 2` (`movl 8(%r15,%rdi,4), %eax`), zero-extended. -/
theorem lo_half0 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = a := by
  rw [hr]; exact unit_val (u64At_pack hf ha hb).1 ha

/-! ## The frames of the recursive arms: the stack area split -/

omit [XHost] in
/-- The top 8 bytes of the stack area `[lo, r)` beside the rest `[lo, r - 8)`. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e]

omit [XHost] in
/-- The two frame words of the `succ` arm (the saved `r13`, the call's return cell). -/
theorem split16 {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion lo ((r - 16#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split8 (by lia), split8 (r := r - 8#64) (by lia), e1]

omit [XHost] in
/-- The four frame words of the binary arm and of the wrapper. -/
theorem split32 {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : r - 16#64 - 8#64 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 24#64 - 8#64 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split16 (by lia), split8 (r := r - 16#64) (by lia), e1, split8 (r := r - 24#64) (by lia), e2]

omit [XHost] in
/-- An 8-byte frame slot as its two halves (the `u'` cell of the binary arm, written 4 bytes wide). -/
theorem split44 (a : BitVec 64) : memRegion a 8 = memRegion a 4 ∗ memRegion (a + 4#64) 4 :=
  memRegion_split a 4 4 (by lia)

omit [XHost] in
/-- The frame words of the binary arm once the left answer is in the spill slot: the saved `r13`, a dead word,
the slot's two halves (written 4 bytes wide), the call's return cell. -/
theorem split32s {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 4 ∗ memRegion (r - 20#64) 4) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) := by
  have e : r - 24#64 + 4#64 = r - 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [split32 h, split44 (r - 24#64), e]

/-- `StackAt 0` at a stack pointer `n` bytes inside the area. -/
theorem stackAt0 {lo r r' : BitVec 64} {n : Nat} (h : StackArea lo r) (hn : lo.toNat + n ≤ r.toNat)
    (he : r' = r - BitVec.ofNat 64 n) : StackAt 0 r' := by
  subst he
  exact StackArea.guard (StackArea.below h hn) (by have := (StackArea.below h hn).1; lia)

/-- The stack area at a stack pointer `n` bytes inside it. -/
theorem stackArea_below {lo r r' : BitVec 64} {n : Nat} (h : StackArea lo r) (hn : lo.toNat + n ≤ r.toNat)
    (he : r' = r - BitVec.ofNat 64 n) : StackArea lo r' := he ▸ StackArea.below h hn

omit [XHost] in
/-- `toNat` of a stack pointer `n` bytes down, with `n` inside the area (the normaliser's `rsp - n#64`). -/
theorem toNat_sub_lit {r : BitVec 64} {n : Nat} (hn : n ≤ r.toNat) (hn' : n < 2 ^ 64) :
    (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']
  lia

/-- **Two steps down the stack** (a push and the call's return cell, or a push and a reservation), in the form
the normaliser writes them: the area, `StackAt 0` and the `toNat` of the new stack pointer. -/
theorem stack_down2 {lo r : BitVec 64} {m n : Nat} (h : StackArea lo r)
    (hs : lo.toNat + (m + n) ≤ r.toNat) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    StackArea lo (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n) ∧
      StackAt 0 (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n) ∧
      (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n).toNat = r.toNat - m - n := by
  have h1 : StackArea lo (r - BitVec.ofNat 64 m) := StackArea.below h (by lia)
  have e1 : (r - BitVec.ofNat 64 m).toNat = r.toNat - m := toNat_sub_lit (by lia) hm
  have h2 : StackArea lo (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n) :=
    StackArea.below h1 (by rw [e1]; lia)
  have e2 : (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n).toNat = r.toNat - m - n := by
    rw [toNat_sub_lit (r := r - BitVec.ofNat 64 m) (n := n) (by rw [e1]; lia) hn, e1]
  exact ⟨h2, StackArea.guard (slack := 0) h2 (by rw [e2]; lia), e2⟩

/-! ## The children of a node, and its words in a grown image -/

omit [XHost] in
/-- A handle that decodes still decodes in a bigger store. -/
theorem decodeL_some_ext {st st' : Store} (hx : st.Ext st') {h : Nat}
    (hd : (st.decodeL h).isSome = true) : (st'.decodeL h).isSome = true := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeL_ext hx hU]; rfl

omit [XHost] in
/-- A `succ` node at a handle that decodes: the child is smaller and decodes. -/
theorem succ_kid {st : Store} {h a : Nat} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.succ a)) : a < h ∧ (st.decodeL a).isSome = true := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
  · have hi := decodeL_inv hU; rw [hv] at hi; simp at hi
  · obtain ⟨a', hv', hlt, hda⟩ := decodeL_inv hU
    rw [hv] at hv'; simp only [Option.some.injEq] at hv'; simp at hv'; subst hv'
    exact ⟨hlt, by rw [hda]; rfl⟩
  · obtain ⟨a', b', hv', -, -, -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'
  · obtain ⟨a', b', hv', -, -, -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'
  · obtain ⟨n', hv', -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'

omit [XHost] in
/-- A `max` node at a handle that decodes: both children are smaller and decode. -/
theorem max_kid {st : Store} {h a b : Nat} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.max a b)) :
    a < h ∧ b < h ∧ (st.decodeL a).isSome = true ∧ (st.decodeL b).isSome = true := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
  · have hi := decodeL_inv hU; rw [hv] at hi; simp at hi
  · obtain ⟨a', hv', -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'
  · obtain ⟨a', b', hv', hla, hlb, hda, hdb⟩ := decodeL_inv hU
    rw [hv] at hv'; simp only [Option.some.injEq] at hv'; simp at hv'
    obtain ⟨rfl, rfl⟩ := hv'
    exact ⟨hla, hlb, by rw [hda]; rfl, by rw [hdb]; rfl⟩
  · obtain ⟨a', b', hv', -, -, -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'
  · obtain ⟨n', hv', -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'

omit [XHost] in
/-- An `imax` node at a handle that decodes: both children are smaller and decode. -/
theorem imax_kid {st : Store} {h a b : Nat} (hd : (st.decodeL h).isSome = true)
    (hv : st.viewL? h = some (.imax a b)) :
    a < h ∧ b < h ∧ (st.decodeL a).isSome = true ∧ (st.decodeL b).isSome = true := by
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hd
  rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
  · have hi := decodeL_inv hU; rw [hv] at hi; simp at hi
  · obtain ⟨a', hv', -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'
  · obtain ⟨a', b', hv', -, -, -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'
  · obtain ⟨a', b', hv', hla, hlb, hda, hdb⟩ := decodeL_inv hU
    rw [hv] at hv'; simp only [Option.some.injEq] at hv'; simp at hv'
    obtain ⟨rfl, rfl⟩ := hv'
    exact ⟨hla, hlb, by rw [hda]; rfl, by rw [hdb]; rfl⟩
  · obtain ⟨n', hv', -, -⟩ := decodeL_inv hU; rw [hv] at hv'; simp at hv'

omit [XHost] in
/-- A level node lies below the arena's top: its six units. -/
theorem lnode_top {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeL}
    (hv : st.viewL? h = some v) : h + 6 ≤ img.top := by
  have hn : st.node? h = some (.l v) := node?_of_viewL hv
  unfold Store.node? at hn
  rcases he : st.nodes[h]? with _ | ent
  · rw [he] at hn; simp at hn
  · rw [he] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    have hsp := hok.wf2.span h ent he
    rw [hn] at hsp
    rw [hok.top]
    simpa [Node.units, Node.small, Node.words] using hsp.2

omit [XHost] in
/-- Unit `h + 2` (the low half of word 2), 32 bits wide (`cmpl 8(%r15,%r13,4), %edi`). -/
theorem lo32 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    us.getD (r.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
  rw [hr]; exact (u64At_pack hf ha hb).1

omit [XHost] in
/-- Unit `h + 3` (the high half of word 2), 32 bits wide (`cmpl 12(%r15,%r13,4), %esi`). -/
theorem hi32 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    us.getD (r.toNat + 3) 0#32 = BitVec.ofNat 32 b := by
  rw [hr]
  have := (u64At_pack hf ha hb).2
  rwa [show h + 2 + 1 = h + 3 by lia] at this

omit [XHost] in
/-- Unit `h + 3`, zero-extended (`movl 12(%r15,%r13,4), %edi`). -/
theorem hi_half0 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 3) 0#32)).toNat = b := by
  rw [hr]
  have := (u64At_pack hf ha hb).2
  rw [show h + 2 + 1 = h + 3 by lia] at this
  exact unit_val this hb

end ConLecheX86.F2.Prove.Lvl.Subst

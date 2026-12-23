import ConLecheX86Text.Version14
import ConLecheX86Text.F2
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

/-- The blocks are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.lvl_subst := by rfl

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
theorem ext_refl (st : Store) : st.Ext st := ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩

omit [XHost] in
theorem step_refl (st : Store) (img : StoreImg2) : StoreStep2 st st img img := by
  refine StoreStep2.mk' (grow_refl img) ?_ rfl rfl rfl (ConLecheX86.Prove.View.StoreStepR.refl st)
  intro _ _ h1 h2; rw [h1] at h2; cases h2

omit [XHost] in
/-- An old record word is kept by a growth step. -/
theorem old_u64 {img img' : StoreImg2} (hg : Grow2 img img') {j : Nat} (hj : j + 2 ≤ img.top) :
    u64At img'.us j = u64At img.us j :=
  u64At_congr (fun m hm => hg.old m (by omega))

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
      · cases e <;> simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢ <;> (try split) <;> omega
      · simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢; omega
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
      · cases nn <;> simp [ConLecheX86.Prove.F7.cacheWords, Node.words] at hw ⊢ <;> omega
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
      · simp [ConLecheX86.Prove.F7.cacheWords] at hw
    omega

omit [XHost] in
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
    rw [u64At_congr (fun m hm => h23.grow.old m (by rw [hok2.top]; simp only [Handle] at hsp ⊢; omega))]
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
      exact ⟨Nat.le_trans hq hg.top, fun i hi' => by rw [hg.old _ (by omega)]; exact hi i hi'⟩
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
    exact look_found ks us i (by simp at h1; omega) (by simp at h2; omega)
      (fun j hj => by have := hne (j + 1) (by omega); simpa using this) (by simpa using hk)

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
      have := hne (j + 1) (by simp only [List.length_cons]; omega); simpa using this)

omit [XHost] in
theorem getD_mem_take {us : List Handle} {i n : Nat} (hi : i < n) (hn : n ≤ us.length) :
    us.getD i 0 ∈ us.take n := by
  have h1 : i < (us.take n).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < us.length), Option.getD_some]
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

/-- **The tail jump to a level maker** (`jmp st_mk_lsucc` etc. from the walk's entry frame): the maker's outcome entered at the jump state `s` with the images `img2`, `vi2` is an outcome of the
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
    · have h0 : w.toNat / 2 ^ 9 % 2 = 0 := by omega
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
  omega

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
  omega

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
  omega

omit [XHost] in
theorem tagNe8 {X : BitVec 8} {c : Nat} (hX : X = BitVec.ofNat 8 c) (d : Nat)
    (hcd : c ≠ d ∧ c < 2 ^ 8 ∧ d < 2 ^ 8 := by decide) : X ≠ BitVec.ofNat 8 d := by
  rw [hX]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  omega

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
  have e1 : 4 * m / 8 = m / 2 := by omega
  have e2 : 8 * (4 * m % 8) = 32 * (m % 2) := by omega
  rw [e1, e2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u32Of, Nat.shiftRight_eq_div_pow]
  have : (W.getD (m / 2) 0#64).toNat / 2 ^ (32 * (m % 2)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  omega

omit [XHost] in
/-- A 4-byte load at unit `m` of the arena's unit list (`(%rbx,%rcx,4)` with `rbx` inside the arena), as the
load rule `MemRd.of_words32_in` writes it: the list's handle `i` as a 32-bit value. -/
theorem rd32u {us : List (BitVec 32)} {B ea : BitVec 64} {m i : Nat} {L : List Handle} (h : (ea - B).toNat = 4 * m)
    (hv : (us.getD m 0).toNat = L.getD i 0) :
    us.getD ((ea - B).toNat / 4) 0#32 = BitVec.ofNat 32 (L.getD i 0) := by
  rw [h, show 4 * m / 4 = m by omega]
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
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

omit [XHost] in
/-- The self return's post (no maker called: the store as it was). -/
theorem self_phi {V : Tables2} {x : GArgs V} {S : BitVec 64} {r : Nat} (hok : StoreImgOK2 x.st x.img)
    (hV : V.ok x.st x.img x.vi) (hVA : V.acc S x.vi) (hm : substLWF2 x.st x.L.ksL x.L.vsL x.h = some (r, x.st))
    (hd : (x.st.decodeL r).isSome = true) : GoPhi V x S r x.st x.img x.vi :=
  ⟨hm, hok, hV, hVA, step_refl _ _, ext_refl _, hd⟩

set_option hygiene false in
/-- The memory of a return from the entry frame (the stack area untouched). -/
macro "xret_mem" : tactic => `(tactic| (
  simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
  rw [← h14, ← h15]
  rw [hsp] at hm
  xsep hm))

omit [XHost] in
/-- A 32-bit value, zero-extended to 64 bits, as a number. -/
theorem setW_ofNat {k : Nat} (hk : k < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The four places a u32 list can lie (`ULoc`), as an equation that leaves the goal alone: `rcases` on the
`ULoc` itself would replace `x.L.ks` in the goal, and the memory of the cut names it through `LPLists.cells`. -/
theorem uloc_cases (l : ULoc) : (∃ q, l = .arena q) ∨ (∃ q, l = .ext q) ∨
    (∃ a ws q, l = .ro a ws q) ∨ (∃ a cs, l = .buf a cs) := by
  cases l with
  | arena q => exact Or.inl ⟨q, rfl⟩
  | ext q => exact Or.inr (Or.inl ⟨q, rfl⟩)
  | ro a ws q => exact Or.inr (Or.inr (Or.inl ⟨a, ws, q, rfl⟩))
  | buf a cs => exact Or.inr (Or.inr (Or.inr ⟨a, cs, rfl⟩))

omit [XHost] in
/-- A 4-byte load at the cell `i` of a read-only u32 cell list (a `ULoc.buf`, after `words32RO_splitB` has put
the cell at the effective address): the element read is the list's handle `i`, as a 32-bit value. -/
theorem rd32buf {cs : List (BitVec 32)} {L : List Handle} {i : Nat} (h : (cs.getD i 0).toNat = L.getD i 0) :
    cs.getD i 0#32 = BitVec.ofNat 32 (L.getD i 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt (cs.getD i 0).isLt).symm

set_option hygiene false in
/-- A `ULoc.buf` list of names: its cells split around the cell `rcx`, at the base register (`xsep` and the load
compare addresses as written), with the cell's read permission. `skip` for the three word-list placements. -/
macro "look_split_k" : tactic => `(tactic|
  first
    | (have hrk : RdOK s.regs.rbx.toBitVec (4 * kcs.length) := by rw [hbx]; exact hkacc
       rw [← hbx,
         ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbx.toBitVec s.regs.rcx.toBitVec kcs (by omega)])
    | skip)

set_option hygiene false in
/-- The same for a `ULoc.buf` list of levels (`%rbp`). -/
macro "look_split_v" : tactic => `(tactic|
  first
    | (have hrv : RdOK s.regs.rbp.toBitVec (4 * vcs.length) := by rw [hbp]; exact hvacc
       rw [← hbp,
         ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbp.toBitVec s.regs.rcx.toBitVec vcs (by omega)])
    | skip)

set_option hygiene false in
/-- Undo both splits in the memory hypothesis, back to `ULoc.cells` as the target writes it. -/
macro "look_join" : tactic => `(tactic| (
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbx.toBitVec s.regs.rcx.toBitVec kcs (by omega),
        hbx] at hm
    | skip
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rbp.toBitVec s.regs.rcx.toBitVec vcs (by omega),
        hbp] at hm
    | skip))

set_option hygiene false in
/-- The memory of a return from the entry frame inside `r_look`: the lists' own cells (`ULoc.cells`: `emp` for
`arena` and `ext`, the word list for `ro`, the u32 cells for `buf`) written the way the case split left them. -/
macro "xret_mem_look" : tactic => `(tactic| (
  simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
  simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]
  rw [← h14, ← h15]
  rw [hsp] at hm
  look_join
  xsep hm))

set_option hygiene false in
/-- The loop's body, the same in the sixteen placements of the two lists (`KB`, `VB`: the bases of the word lists
the cells lie in, for the three word-list placements of each list; anything for a `buf`, where the `have`s that
name them are skipped). -/
macro "look_body" KB:term:max VB:term:max : tactic => `(tactic| (
  first
    | (have hbxN : s.regs.rbx.toBitVec.toNat = (BitVec.toNat $KB + 4 * q) % 2 ^ 64 := by
         rw [hbx, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | skip
  have hilt : i < x.n := hin
  have hklt : x.L.ksL.getD i 0 < 2 ^ 32 := by
    rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
  have hvlt : x.L.vsL.getD i 0 < 2 ^ 32 := by
    rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
  look_split_k
  xstep 2
  xstep 1
  ·
    rename_i hb
    first
      | (have hoffK : (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 - $KB).toNat = 4 * (q + i) := by
           simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
         first
           | rw [rd32 hoffK, hkv i hilt] at hb
           | rw [rd32u hoffK (hkv i hilt)] at hb)
      | (rw [hcx, rd32buf (hkv i hilt)] at hb)
    have hkeq : nm = x.L.ksL.getD i 0 := (eq32 hax hnm hklt).mp hb
    try clear hbxN
    try clear hoffK hbx
    first
      | (have hbpN : s.regs.rbp.toBitVec.toNat = (BitVec.toNat $VB + 4 * q') % 2 ^ 64 := by
           rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | skip
    look_split_v
    xrun hk
    xend
    first
      | (have hoffV : (s.regs.rbp.toBitVec + s.regs.rcx.toBitVec * 4#64 - $VB).toNat = 4 * (q' + i) := by
           simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
      | skip
    refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, hV, h14 ▸ hVA, step_refl _ _, ext_refl _, ?_⟩ ?_
    · try dsimp only
      first
        | (rw [rd32 hoffV, hvv i hilt, setW_ofNat hvlt])
        | (rw [rd32u hoffV (hvv i hilt), setW_ofNat hvlt])
        | (rw [hcx, rd32buf (hvv i hilt), setW_ofNat hvlt])
      rw [substLW_param hlp hv,
        look_found _ _ i (by omega) (by omega) (fun j hj => hne j hj) hkeq.symm]
      rfl
    · try dsimp only
      first
        | (rw [rd32 hoffV, hvv i hilt, setW_ofNat hvlt])
        | (rw [rd32u hoffV (hvv i hilt), setW_ofNat hvlt])
        | (rw [hcx, rd32buf (hvv i hilt), setW_ofNat hvlt])
      exact hdec _ (getD_mem_take hilt (by omega))
    · xret_mem_look
  ·
    rename_i hb
    first
      | (have hoffK : (s.regs.rbx.toBitVec + s.regs.rcx.toBitVec * 4#64 - $KB).toNat = 4 * (q + i) := by
           simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
         first
           | rw [rd32 hoffK, hkv i hilt] at hb
           | rw [rd32u hoffK (hkv i hilt)] at hb)
      | (rw [hcx, rd32buf (hkv i hilt)] at hb)
    have hkne : nm ≠ x.L.ksL.getD i 0 := fun h => by
      rw [(eq32 hax hnm hklt).mpr h] at hb; simp at hb
    try clear hbxN
    have hn64 := s.regs.r12.toBitVec.isLt
    xrun hk
    ·
      have hi1 : i + 1 < x.n := by
        rename_i hc
        have h2 := ne_of_beqF hc
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
        omega
      xcut .look
      · refine ⟨hAt, nm, i + 1, hv, hnm, hax, ?_, hi1, ?_⟩
        · try dsimp only
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact hne j hj
          · subst hj; exact fun h => hkne h.symm
      · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          MachineData.noMem]
        simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h14, ← h15]
        look_join
        xsep hm
      · try dsimp only
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    ·
      have hieq : i + 1 = x.n := by
        rename_i hc
        have h2 := eq_of_beqT hc
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
        omega
      xend
      have hax' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
        simp only [BitVec.toNat_setWidth]; omega
      refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
      · try dsimp only
        rw [hax', substLW_param hlp hv, look_none _ _ (fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i + 1 by omega) with hj' | hj'
          · exact hne j hj'
          · subst hj'; exact fun h => hkne h.symm)]; rfl
      · try dsimp only
        rw [hax']; exact hdh
      · xret_mem_look))

set_option hygiene false in
/-- The common start of the sixteen placements of `r_look`: the entry, the assertion's facts, the cut's memory
unfolded, and the two lists' placements (`hksl`, `hvsl`) put into their facts and into the memory. -/
macro "look_pre" : tactic => `(tactic| (
  xenter hk
  obtain ⟨hAt, nm, i, hv, hnm, hax, hcx, hin, hne⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by bv_omega] at this
    exact this
  obtain ⟨hn, hks, hvs, hdec, hxb⟩ := id hL
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  have htop := hok.wf2.top_le
  have htop' := hok.top
  have hh32 := (kid_lt hok (ConLecheX86.Link.isSome_nodes_of_decodeL hdh)).2
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hBw
  have hrx : RdOK x.L.xb (8 * x.L.xws.length) := hLA.1
  have hkacc := hLA.2.1
  have hvacc := hLA.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := x.L.xb.isLt
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ULoc.addr] at hbx hbp
  simp only [ULoc.acc] at hkacc hvacc
  simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]))

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the arena and `vs` in the arena. -/
theorem r_look_aa {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .arena q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the arena and `vs` in the caller's extra word list. -/
theorem r_look_ae {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .ext q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec x.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the arena and `vs` in a read-only word list of its own. -/
theorem r_look_ar {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec va

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the arena and `vs` in a caller's buffer of u32 cells. -/
theorem r_look_ab {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .arena q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the caller's extra word list and `vs` in the arena. -/
theorem r_look_ea {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .arena q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body x.L.xb s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the caller's extra word list and `vs` in the caller's extra word list. -/
theorem r_look_ee {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .ext q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body x.L.xb x.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the caller's extra word list and `vs` in a read-only word list of its own. -/
theorem r_look_er {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body x.L.xb va

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in the caller's extra word list and `vs` in a caller's buffer of u32 cells. -/
theorem r_look_eb {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .ext q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body x.L.xb s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a read-only word list of its own and `vs` in the arena. -/
theorem r_look_ra {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .arena q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body ka s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a read-only word list of its own and `vs` in the caller's extra word list. -/
theorem r_look_re {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .ext q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body ka x.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a read-only word list of its own and `vs` in a read-only word list of its own. -/
theorem r_look_rr {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body ka va

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a read-only word list of its own and `vs` in a caller's buffer of u32 cells. -/
theorem r_look_rb {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .ro ka kws q) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body ka s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a caller's buffer of u32 cells and `vs` in the arena. -/
theorem r_look_ba {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .arena q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a caller's buffer of u32 cells and `vs` in the caller's extra word list. -/
theorem r_look_be {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .ext q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec x.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a caller's buffer of u32 cells and `vs` in a read-only word list of its own. -/
theorem r_look_br {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .ro va vws q') :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec va

set_option maxHeartbeats 100000000 in
/-- `r_look` with `ks` in a caller's buffer of u32 cells and `vs` in a caller's buffer of u32 cells. -/
theorem r_look_bb {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : x.L.ks = .buf ka kcs) (hvsl : x.L.vs = .buf va vcs) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  look_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  look_body s.regs.r15.toBitVec s.regs.r15.toBitVec

/-- The loop's region: the sixteen placements of the two lists (`uloc_cases`, an equation that leaves the goal
alone), each its own theorem. -/
theorem r_look {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .look := by
  rcases uloc_cases x.L.ks with ⟨q, hksl⟩ | ⟨q, hksl⟩ | ⟨ka, kws, q, hksl⟩ | ⟨ka, kcs, hksl⟩ <;>
    rcases uloc_cases x.L.vs with ⟨q', hvsl⟩ | ⟨q', hvsl⟩ | ⟨va, vws, q', hvsl⟩ | ⟨va, vcs, hvsl⟩
  · exact r_look_aa hk V nb x R ra t hksl hvsl
  · exact r_look_ae hk V nb x R ra t hksl hvsl
  · exact r_look_ar hk V nb x R ra t hksl hvsl
  · exact r_look_ab hk V nb x R ra t hksl hvsl
  · exact r_look_ea hk V nb x R ra t hksl hvsl
  · exact r_look_ee hk V nb x R ra t hksl hvsl
  · exact r_look_er hk V nb x R ra t hksl hvsl
  · exact r_look_eb hk V nb x R ra t hksl hvsl
  · exact r_look_ra hk V nb x R ra t hksl hvsl
  · exact r_look_re hk V nb x R ra t hksl hvsl
  · exact r_look_rr hk V nb x R ra t hksl hvsl
  · exact r_look_rb hk V nb x R ra t hksl hvsl
  · exact r_look_ba hk V nb x R ra t hksl hvsl
  · exact r_look_be hk V nb x R ra t hksl hvsl
  · exact r_look_br hk V nb x R ra t hksl hvsl
  · exact r_look_bb hk V nb x R ra t hksl hvsl

/-! ## The entry: the guard, the tag `L_PARAM`, the cutoff, the rest of the dispatch on the tag -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15]
  xstep 2
  xstep 1
  · xend
    exact out_exh (m := nb) h14 h15 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have hrr : RdOK s.regs.rsp.toBitVec 8 := by
      have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by bv_omega] at this
      exact this
    have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
    obtain ⟨hhl, hh32⟩ := kid_lt hok hn
    have hdil : s.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
    have hbit : (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32).toNat.testBit 9 = x.st.hasLP x.h := by
      rw [hdi]
      have e := kidHdr hok hn
      simp only [hdrAt, BitVec.toNat_setWidth] at e
      rw [Nat.mod_eq_of_lt (by have := (x.img.us.getD x.h 0).isLt; omega)] at e
      exact e
    have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; omega
    cases hlp : x.st.hasLP x.h
    ·
      have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32 := by
        rw [and512, hbit, hlp]; rfl
      have m20 := noLP_ne20 hok hdi hdh hlp
      xrun hk
      xend
      refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
      · try dsimp only
        rw [hax]; exact substLW_noLP hlp
      · try dsimp only
        rw [hax]; exact hdh
      · xret_mem
    · have hz : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 512#32 := by
        rw [and512, hbit, hlp]; rfl
      have hz' : x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 ≠ 0#32 := by
        rw [hz]; decide
      have har := hok.arena
      have hAt : AtRegs V nb x t s :=
        ⟨hsp, hsaved, hdf, hkept, hal, hpre0.2.2.2.2.2.1, hpre0.2.2.2.2.2.2.1, hstk, hlp, hg⟩
      obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdh
      rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
      ·
        have hv := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 16) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20; have n17 := tagNe hX 17; have n18 := tagNe hX 18; have n19 := tagNe hX 19
        xrun hk
        xend
        refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
        · try dsimp only
          rw [hax]; exact substLW_zero hlp hv
        · try dsimp only
          rw [hax]; exact hdh
        · xret_mem
      ·
        obtain ⟨a, hv, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 17) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20
        xrun hk
        xcut .succ
        · exact ⟨hAt, a, hv⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm
      ·
        obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 18) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20; have n17 := tagNe hX 17
        xrun hk
        xcut .bin
        · exact ⟨hAt, a, b, Or.inl hv⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm
      ·
        obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX := tagY (ws := x.img.us) (i := s.regs.rdi.toBitVec.toNat) (c := 19) (by rw [hdi]; exact htag)
        have m20 := tagNe8 (tag8 (us := x.img.us) hdi htag) 20; have n17 := tagNe hX 17; have n18 := tagNe hX 18
        xrun hk
        xcut .bin
        · exact ⟨hAt, a, b, Or.inr hv⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm
      ·
        obtain ⟨nh, hv, hlt, -⟩ := decodeL_inv hU
        obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
        simp only [tagOf] at htag
        have hX8 := tag8 (us := x.img.us) hdi htag
        xrun hk
        xcut .param
        · exact ⟨hAt, nh, hv, hlt⟩
        · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
            MachineData.noMem]
          rw [← h14, ← h15]
          xsep hm

/-! ## A parameter: its name, then the loop -/

omit [XHost] in
/-- The low half of word 2 of node `h`, unit `h + 2` (`movl 8(%r15,%rdi,4), %eax`), zero-extended. -/
theorem lo_half0 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 2) 0#32)).toNat = a := by
  rw [hr]; exact unit_val (u64At_pack hf ha hb).1 ha

set_option maxHeartbeats 4000000 in
theorem r_param {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V nb x R ra t).Region ((goBelow V nb).Outcome 0 x R ra t) .param := by
  xenter hk
  obtain ⟨hAt, nm, hv, hlt⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hn
  obtain ⟨hlen, -, hfo⟩ := lnode hok.wf2 hok.arena hv
  simp only [FieldsOK2] at hfo
  have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
  have hnm : nm < 2 ^ 32 := Nat.lt_trans hlt hh32
  have hLn := hL.1
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by bv_omega] at this
    exact this
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, MachineData.noMem]
  rw [← h14, ← h15]
  xrun hk
  ·
    have hnpos : 0 < x.n := by
      rename_i hz
      have h2 := ne_of_beqF hz
      simp only [BitVec.toNat_ofNat] at h2
      omega
    xcut .look
    · refine ⟨hAt, nm, 0, hv, hnm, ?_, rfl, hnpos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      exact lo_half0 hdi hfo hnm (by decide)
    · simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        MachineData.noMem]
      rw [← h14, ← h15]
      xsep hm
    · have := s.regs.r12.toBitVec.isLt
      omega
  ·
    have hn0 : x.n = 0 := by
      rename_i hz
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      omega
    xend
    have hax' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
      simp only [BitVec.toNat_setWidth]; omega
    refine ret_go (by show _ + _ = _; rw [hsp]) hdf hsaved hkept (self_phi hok hV (h14 ▸ hVA) ?_ ?_) ?_
    · try dsimp only
      rw [hax', substLW_param hlp hv, look_none _ _ (fun j hj => absurd hj (by omega))]; rfl
    · try dsimp only
      rw [hax']; exact hdh
    · xret_mem

/-! ## The frames of the recursive arms: the stack area split -/

omit [XHost] in
/-- The top 8 bytes of the stack area `[lo, r)` beside the rest `[lo, r - 8)`. -/
theorem split8 {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := 8) h]
  have e : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]

omit [XHost] in
/-- The two frame words of the `succ` arm (the saved `r13`, the call's return cell). -/
theorem split16 {lo r : BitVec 64} (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion lo ((r - 16#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : r - 8#64 - 8#64 = r - 16#64 := by bv_omega
  rw [split8 (by omega), split8 (r := r - 8#64) (by omega), e1]

omit [XHost] in
/-- The four frame words of the binary arm and of the wrapper. -/
theorem split32 {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e16 : (r - 16#64).toNat = r.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e24 : (r - 24#64).toNat = r.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e1 : r - 16#64 - 8#64 = r - 24#64 := by bv_omega
  have e2 : r - 24#64 - 8#64 = r - 32#64 := by bv_omega
  rw [split16 (by omega), split8 (r := r - 16#64) (by omega), e1, split8 (r := r - 24#64) (by omega), e2]

omit [XHost] in
/-- An 8-byte frame slot as its two halves (the `u'` cell of the binary arm, written 4 bytes wide). -/
theorem split44 (a : BitVec 64) : memRegion a 8 = memRegion a 4 ∗ memRegion (a + 4#64) 4 :=
  memRegion_split a 4 4 (by omega)

omit [XHost] in
/-- The frame words of the binary arm once the left answer is in the spill slot: the saved `r13`, a dead word,
the slot's two halves (written 4 bytes wide), the call's return cell. -/
theorem split32s {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 4 ∗ memRegion (r - 20#64) 4) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) := by
  have e : r - 24#64 + 4#64 = r - 20#64 := by bv_omega
  rw [split32 h, split44 (r - 24#64), e]

/-- `StackAt 0` at a stack pointer `n` bytes inside the area. -/
theorem stackAt0 {lo r r' : BitVec 64} {n : Nat} (h : StackArea lo r) (hn : lo.toNat + n ≤ r.toNat)
    (he : r' = r - BitVec.ofNat 64 n) : StackAt 0 r' := by
  subst he
  exact StackArea.guard (StackArea.below h hn) (by have := (StackArea.below h hn).1; omega)

/-- The stack area at a stack pointer `n` bytes inside it. -/
theorem stackArea_below {lo r r' : BitVec 64} {n : Nat} (h : StackArea lo r) (hn : lo.toNat + n ≤ r.toNat)
    (he : r' = r - BitVec.ofNat 64 n) : StackArea lo r' := he ▸ StackArea.below h hn

omit [XHost] in
/-- `toNat` of a stack pointer `n` bytes down, with `n` inside the area (the normaliser's `rsp - n#64`). -/
theorem toNat_sub_lit {r : BitVec 64} {n : Nat} (hn : n ≤ r.toNat) (hn' : n < 2 ^ 64) :
    (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn']
  omega

/-- **Two steps down the stack** (a push and the call's return cell, or a push and a reservation), in the form
the normaliser writes them: the area, `StackAt 0` and the `toNat` of the new stack pointer. -/
theorem stack_down2 {lo r : BitVec 64} {m n : Nat} (h : StackArea lo r)
    (hs : lo.toNat + (m + n) ≤ r.toNat) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    StackArea lo (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n) ∧
      StackAt 0 (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n) ∧
      (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n).toNat = r.toNat - m - n := by
  have h1 : StackArea lo (r - BitVec.ofNat 64 m) := StackArea.below h (by omega)
  have e1 : (r - BitVec.ofNat 64 m).toNat = r.toNat - m := toNat_sub_lit (by omega) hm
  have h2 : StackArea lo (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n) :=
    StackArea.below h1 (by rw [e1]; omega)
  have e2 : (r - BitVec.ofNat 64 m - BitVec.ofNat 64 n).toNat = r.toNat - m - n := by
    rw [toNat_sub_lit (r := r - BitVec.ofNat 64 m) (n := n) (by rw [e1]; omega) hn, e1]
  exact ⟨h2, StackArea.guard (slack := 0) h2 (by rw [e2]; omega), e2⟩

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
  rwa [show h + 2 + 1 = h + 3 by omega] at this

omit [XHost] in
/-- Unit `h + 3`, zero-extended (`movl 12(%r15,%r13,4), %edi`). -/
theorem hi_half0 {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (r.toNat + 3) 0#32)).toNat = b := by
  rw [hr]
  have := (u64At_pack hf ha hb).2
  rw [show h + 2 + 1 = h + 3 by omega] at this
  exact unit_val this hb

/-! ## A `succ` node: the child by a recursive call, then the maker or the node itself -/

set_option maxHeartbeats 4000000 in
theorem r_succ {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (hrec : (goBelow V nb).Meets 0 (Kraken.Labels.label! "lvl_subst_go"))
    (hmk : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (nb + 1) x R ra t).Region ((goBelow V (nb + 1)).Outcome 0 x R ra t) .succ := by
  xenter hk
  obtain ⟨hAt, u, hv⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  obtain ⟨hult, hdu⟩ := succ_kid hdh hv
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  obtain ⟨hlen3, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
  simp only [FieldsOK2] at hfo
  have htop3 := lnode_top hok hv
  have hu32 : u < 2 ^ 32 := Nat.lt_trans hult hh32
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hBw
  have hr15 : s.regs.r15.toBitVec.toNat < 2 ^ 64 := s.regs.r15.toBitVec.isLt
  have hlenw := hok.arena.len
  have htopw := hok.wf.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    simp only [BitVec.toNat_setWidth]; omega
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  obtain ⟨hsa16, hstk16, e16⟩ :=
    stack_down2 (m := 8) (n := 8) hsa (by omega) (by omega) (by omega)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa (by omega)
  simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  rw [split16 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by omega)]
  have hmk' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome)
      (fun st t => st.mkLSucc2 t.regs.rdi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_lsucc") := hmk
  xrun hk
  xcallHe hrec with (⟨x.st, x.img, x.vi, x.L, x.n, x.lim, x.lo, u⟩ : GArgs V) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    first | xent | xentU
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨⟨hok, hV, hL, hdu, hlim⟩, hbx, hbp, h12n, lo_half0 hdi hfo hu32 (by decide)⟩, by omega⟩
  case hacc =>
    simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa16⟩
  case hstk => exact hstk16
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s' hres
    simp only [goBelow, goC]
    refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmo, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo hVA1 hdec1
    have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
    have hfo1 : u64At img1.us (x.h + 2) = pack u 0 := by
      rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by omega)]; exact hfo
    have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
    have hdil1 : x.h + 3 < img1.us.length := by omega
    have hr32 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 :=
      (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
    have hcmp : img1.us.getD
        ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
        BitVec.ofNat 32 u := lo32 hax hfo1 hu32 (by decide)
    have hwidth : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
        s'.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; omega
    have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
      StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs
    simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
    xrun hk
    all_goals (first
      | xacc
      |
        (rename_i hb
         rw [hcmp] at hb
         have hru : s'.regs.rax.toBitVec.toNat = u := (eq32 rfl hr32 hu32).mp hb
         have hhit : st1.mkLSucc2 s'.regs.rax.toBitVec.toNat = some (x.h, st1) := by
           rw [hru]
           exact intern2_hit hok1.wf (node?_of_viewL (hext1.viewL? hv))
         xend
         refine ret_go (by first
             | (rw [hsp, BitVec.sub_add_cancel])
             | (rw [BitVec.sub_add_cancel, hsp])
             | (show _ + _ = _; rw [hsp])
             | (rw [hsp]; bv_omega)) rfl hsaved hkept
           ⟨?_, hok1, hV1, h14 ▸ hVA1, hstep1, hext1, ?_⟩ ?_
         · try dsimp only
           first
             | (rw [hax, substLW_succ hlp hv hult hmo]; exact hhit)
             | (rw [substLW_succ hlp hv hult hmo, hhit]
                congr 2
                simp only [BitVec.toNat_setWidth]; omega)
         · try dsimp only
           first
             | (rw [hax]; exact decodeL_some_ext hext1 hdh)
             | (rw [show _ = x.h from hax]; exact decodeL_some_ext hext1 hdh)
         · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
           rw [← h14, ← h15]
           try rw [hsp] at hm
           rw [split16 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by omega)]
           xsep hm)
      |
        (refine exit_runs (fun m hm => Runs.mono ?_ (fun st hst => Or.inl hst))
         refine tail_go (V := V) (x := x) (m := nb + 1) hmk' ?_ (by first | rfl | exact hdf | assumption)
           (by first
             | (rw [hsp, BitVec.sub_add_cancel])
             | (rw [BitVec.sub_add_cancel, hsp])
             | (rw [hsp])) hsaved hkept
           hok1 hV1 ?_ ⟨by rw [← h14, ← h15]; exact hsa1, by rw [← h14]; exact hVA1⟩ ?_ ?_ ?_
         · first
             | exact hal
             | (rw [BitVec.sub_add_cancel]; exact hal)
             | (show (s.regs.rsp.toBitVec - 8#64 + 8#64).toNat % 16 = 8
                rw [BitVec.sub_add_cancel]; exact hal)
         · first
             | (show (st1.decodeL _).isSome = true; rw [hwidth]; exact hdec1)
             | (simp only [hwidth]; exact hdec1)
         · first
             | exact hstk
             | (show StackAt 0 (s.regs.rsp.toBitVec - 8#64 + 8#64)
                rw [BitVec.sub_add_cancel]; exact hstk)
             | (simp only [StackOK, BitVec.sub_add_cancel]; exact hstk)
         · intro r2 st2 img2 vi2 hmk2 hok2 hV2 hVA2 hgr2 hf2
           first | rw [hwidth] at hmk2 | simp only [hwidth] at hmk2
           obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hdec1
           obtain ⟨-, hx2, hd2⟩ := ConLecheX86.Link.mkLSucc2_spec hok1.wf hU1 hmk2
           have hi2 : st1.intern2 (.l (.succ s'.regs.rax.toBitVec.toNat)) = some (r2, st2) := hmk2
           have hk2 : st1.KidsOK (.l (.succ s'.regs.rax.toBitVec.toNat)) := by
             simp only [KidsOK, hU1, Option.isSome_some]
           refine ⟨?_, hok2, hV2, hVA2, ?_, ConLecheX86.Model.Store.Ext.trans hext1 hx2, ?_⟩
           · rw [substLW_succ hlp hv hult hmo]; exact hmk2
           · exact step_trans hstep1 (step_intern hok1 hi2 hgr2 hf2 hk2) hok1 hx2 hext1
           · rw [hd2]; rfl
         · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
           try rw [hsp]
           rw [← h14, ← h15]
           try rw [hsp] at hm
           rw [split16 (lo := x.lo) (r := t.regs.rsp.toBitVec) (by omega)]
           xsep hm))

/-! ## A `max` or `imax` node: both children by recursive calls, then the maker or the node itself -/

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt code k) (V : Tables2) (nb : Nat)
    (hrec : (goBelow V nb).Meets 0 (Kraken.Labels.label! "lvl_subst_go"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (x : GArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V (nb + 1) x R ra t).Region ((goBelow V (nb + 1)).Outcome 0 x R ra t) .bin := by
  xenter hk
  obtain ⟨hAt, a, b, hvv⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨⟨hok, hV, hL, hdh, hlim⟩, hbx, hbp, h12n, hdi⟩, hun⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hlp, hg⟩ := id hAt
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hmkm' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_lmax") := hmkm
  have hmki' : (mkVC2 V (fun st _ t => (st.decodeL t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeL t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLIMax2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) [2]).Meets 0
      (Kraken.Labels.label! "st_mk_limax") := hmki
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  have hrb : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hBw
  have hr15 : s.regs.r15.toBitVec.toNat < 2 ^ 64 := s.regs.r15.toBitVec.isLt
  obtain ⟨hsa32, hstk32, e32⟩ :=
    stack_down2 (m := 24) (n := 8) hsa (by omega) (by omega) (by omega)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa (by omega)
  have hlenw := hok.arena.len
  have htopw := hok.wf.top_le
  have hcap := hok.wf2.cap_le
  have htop' := hok.top
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.h := by
    simp only [BitVec.toNat_setWidth]; omega
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  rcases hvv with hv | hv
  ·
    obtain ⟨halt, hblt, hda, hdb⟩ := max_kid hdh hv
    obtain ⟨hlen3, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
    simp only [FieldsOK2] at hfo
    simp only [tagOf] at htag
    have htop3 := lnode_top hok hv
    have ha32 : a < 2 ^ 32 := Nat.lt_trans halt hh32
    have hb32 : b < 2 ^ 32 := Nat.lt_trans hblt hh32
    have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
    simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
      MachineData.noMem]
    rw [← h14, ← h15, ← hsp]
    rw [split32 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with (⟨x.st, x.img, x.vi, x.L, x.n, x.lim, x.lo, a⟩ : GArgs V) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨⟨hok, hV, hL, hda, hlim⟩, hbx, hbp, h12n, lo_half0 hdi hfo ha32 hb32⟩, by omega⟩
    case hacc =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa32⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [goBelow, goC]
      refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hmo1, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo1 hVA1 hdec1
      have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
      have htop1 : x.img.top ≤ img1.top := hstep1.1.top
      have hfo1 : u64At img1.us (x.h + 2) = pack a b := by
        rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by omega)]; exact hfo
      have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
      have hdil1 : x.h + 3 < img1.us.length := by omega
      have hr1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
      have hL1 : LOK x.L st1 img1 x.n := lok_step hL hstep1.1 hext1
      have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
        StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs
      have hdb1 : (st1.decodeL b).isSome = true := decodeL_some_ext hext1 hdb
      simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      xrun hk
      xcallHe hrec with (⟨st1, img1, vi1, x.L, x.n, x.lim, x.lo, b⟩ : GArgs V) (frame := F2)
      case hd => decide
      case hmem =>
        simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        first | xent | xentU
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
      case hdf => rfl
      case hargs =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨⟨hok1, hV1, hL1, hdb1, hlim⟩, hbx, hbp, h12n, hi_half0 hax hfo1 ha32 hb32⟩,
          by omega⟩
      case hacc =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa1, hVA1, hLA, hsa32⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s2 hres2
        simp only [goBelow, goC]
        refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hmo2, hok2, hV2, hVA2, hstep2, hext2, hdec2⟩ := hφ
        simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo2 hVA2 hdec2
        have hlen2 : img2.us.length = img1.us.length := hstep2.1.len
        have hfo2 : u64At img2.us (x.h + 2) = pack a b := by
          rw [old_u64 hstep2.1 (show x.h + 2 + 2 ≤ img1.top by omega)]; exact hfo1
        have htag1 : fld (hdrAt img1.us x.h) 0 8 = 18 := by
          have e : hdrAt img1.us x.h = hdrAt x.img.us x.h :=
            old_hdr hstep1.1 (show x.h < x.img.top by omega)
          rw [e]; exact htag
        have htag2 : fld (hdrAt img2.us x.h) 0 8 = 18 := by
          have e : hdrAt img2.us x.h = hdrAt img1.us x.h :=
            old_hdr hstep2.1 (show x.h < img1.top by omega)
          rw [e]; exact htag1
        have hrb2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hrb1
        have hdil2 : x.h + 3 < img2.us.length := by omega
        have hr2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 :=
          (kid_lt hok2 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec2)).2
        have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
          StoreAcc2.of_geom hsa1 hstep2.1.len hstep2.1.tabs
        have hstep12 : StoreStep2 x.st st2 x.img img2 := step_trans hstep1 hstep2 hok1 hext2 hext1
        have hext12 : x.st.Ext st2 := ConLecheX86.Model.Store.Ext.trans hext1 hext2
        have hd1' : (st2.decodeL s1.regs.rax.toBitVec.toNat).isSome = true :=
          decodeL_some_ext hext2 hdec1
        have hw1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
            s1.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; omega
        have hw2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat =
            s2.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; omega
        have hclo : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
            BitVec.ofNat 32 a := lo32 hax hfo2 ha32 hb32
        have hchi : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32 =
            BitVec.ofNat 32 b := hi32 hax hfo2 ha32 hb32
        have hX := tagY (ws := img2.us)
          (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat) (c := 18)
          (by rw [hax]; exact htag2)
        have n19 := tagNe hX 19
        simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
        xrun hk
        all_goals (first
          | xacc
          |
            (refine exit_runs (fun m hm => Runs.mono ?_ (fun st hst => Or.inl hst))
             refine tail_go (V := V) (x := x) (m := nb + 1) hmkm' ?_ (by first | rfl | exact hdf | assumption)
               (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (rw [hsp])) hsaved hkept
               hok2 hV2 ?_ ⟨by rw [← h14, ← h15]; exact hsa2, by rw [← h14]; exact hVA2⟩ ?_ ?_ ?_
             · first
                 | exact hal
                 | (simp only [BitVec.sub_add_cancel]; exact hal)
                 | (show (s.regs.rsp.toBitVec).toNat % 16 = 8; exact hal)
             · refine ⟨?_, ?_⟩
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw1]; exact hd1')
                   | (simp only [hw1]; exact hd1')
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw2]; exact hdec2)
                   | (simp only [hw2]; exact hdec2)
             · first
                 | exact hstk
                 | (simp only [StackOK, BitVec.sub_add_cancel]; exact hstk)
                 | (show StackAt 0 s.regs.rsp.toBitVec; exact hstk)
             · intro r3 st3 img3 vi3 hmk3 hok3 hV3 hVA3 hgr3 hf3
               first
                 | rw [hw1, hw2] at hmk3
                 | simp only [hw1, hw2] at hmk3
               obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hd1'
               obtain ⟨U2, hU2⟩ := Option.isSome_iff_exists.mp hdec2
               obtain ⟨-, hx3, hd3⟩ := ConLecheX86.Link.mkLMax2_spec hok2.wf hU1 hU2 hmk3
               have hi3 : st2.intern2 (.l (.max s1.regs.rax.toBitVec.toNat
                   s2.regs.rax.toBitVec.toNat)) = some (r3, st3) := hmk3
               have hk3 : st2.KidsOK (.l (.max s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)) := by
                 simp only [KidsOK, hU1, hU2, Option.isSome_some, and_self]
               refine ⟨?_, hok3, hV3, hVA3, ?_, ConLecheX86.Model.Store.Ext.trans hext12 hx3, ?_⟩
               · rw [substLW_max hlp hv halt hblt hmo1 hmo2]; exact hmk3
               · exact step_trans hstep12 (step_intern hok2 hi3 hgr3 hf3 hk3) hok2 hx3 hext12
               · rw [hd3]; rfl
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               try rw [hsp]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by omega)]
               xsep hm)
          |
            (have hra : s1.regs.rax.toBitVec.toNat = a := by
               have key : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 a := by
                 rw [← hclo]; assumption
               exact (eq32 rfl hr1 ha32).mp key
             have hrb' : s2.regs.rax.toBitVec.toNat = b := by
               have key : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 b := by
                 rw [← hchi]; assumption
               exact (eq32 rfl hr2 hb32).mp key
             have hhit : st2.mkLMax2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
                 some (x.h, st2) := by
               rw [hra, hrb']
               exact intern2_hit hok2.wf (node?_of_viewL (hext12.viewL? hv))
             xend
             refine ret_go (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (show _ + _ = _; rw [hsp])
                 | (rw [hsp]; bv_omega)) rfl hsaved hkept
               ⟨?_, hok2, hV2, h14 ▸ hVA2, hstep12, hext12, ?_⟩ ?_
             · try dsimp only
               first
                 | (rw [hax, substLW_max hlp hv halt hblt hmo1 hmo2]; exact hhit)
                 | (rw [substLW_max hlp hv halt hblt hmo1 hmo2, hhit]
                    congr 2
                    simp only [BitVec.toNat_setWidth]; omega)
             · try dsimp only
               first
                 | (rw [hax]; exact decodeL_some_ext hext12 hdh)
                 | (rw [show _ = x.h from hax]; exact decodeL_some_ext hext12 hdh)
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by omega)]
               xsep hm))
  ·
    obtain ⟨halt, hblt, hda, hdb⟩ := imax_kid hdh hv
    obtain ⟨hlen3, htag, hfo⟩ := lnode hok.wf2 hok.arena hv
    simp only [FieldsOK2] at hfo
    simp only [tagOf] at htag
    have htop3 := lnode_top hok hv
    have ha32 : a < 2 ^ 32 := Nat.lt_trans halt hh32
    have hb32 : b < 2 ^ 32 := Nat.lt_trans hblt hh32
    have hdil : s.regs.rdi.toBitVec.toNat + 3 < x.img.us.length := by omega
    simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
      MachineData.noMem]
    rw [← h14, ← h15, ← hsp]
    rw [split32 (lo := x.lo) (r := s.regs.rsp.toBitVec) (by omega)]
    xrun hk
    xcallHe hrec with (⟨x.st, x.img, x.vi, x.L, x.n, x.lim, x.lo, a⟩ : GArgs V) (frame := F3)
    case hd => decide
    case hmem =>
      simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
        callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero]
      first | xent | xentU
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
    case hdf => exact hdf
    case hargs =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨⟨hok, hV, hL, hda, hlim⟩, hbx, hbp, h12n, lo_half0 hdi hfo ha32 hb32⟩, by omega⟩
    case hacc =>
      simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa32⟩
    case hstk => exact hstk32
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s1 hres1
      simp only [goBelow, goC]
      refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
      obtain ⟨hmo1, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo1 hVA1 hdec1
      have hlen1 : img1.us.length = x.img.us.length := hstep1.1.len
      have htop1 : x.img.top ≤ img1.top := hstep1.1.top
      have hfo1 : u64At img1.us (x.h + 2) = pack a b := by
        rw [old_u64 hstep1.1 (show x.h + 2 + 2 ≤ x.img.top by omega)]; exact hfo
      have hrb1 : RdOK s.regs.r15.toBitVec (4 * img1.us.length) := by rw [hlen1]; exact hrb
      have hdil1 : x.h + 3 < img1.us.length := by omega
      have hr1 : s1.regs.rax.toBitVec.toNat < 2 ^ 32 :=
        (kid_lt hok1 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec1)).2
      have hL1 : LOK x.L st1 img1 x.n := lok_step hL hstep1.1 hext1
      have hsa1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 :=
        StoreAcc2.of_geom ⟨hS4, hBw, hTA, hTL, hTP⟩ hstep1.1.len hstep1.1.tabs
      have hdb1 : (st1.decodeL b).isSome = true := decodeL_some_ext hext1 hdb
      simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
      xrun hk
      xcallHe hrec with (⟨st1, img1, vi1, x.L, x.n, x.lim, x.lo, b⟩ : GArgs V) (frame := F4)
      case hd => decide
      case hmem =>
        simp only [goBelow, goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
          callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [memRegion_zero]
        first | xent | xentU
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
      case hdf => rfl
      case hargs =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨⟨⟨hok1, hV1, hL1, hdb1, hlim⟩, hbx, hbp, h12n, hi_half0 hax hfo1 ha32 hb32⟩,
          by omega⟩
      case hacc =>
        simp only [goBelow, goC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨hsa1, hVA1, hLA, hsa32⟩
      case hstk => exact hstk32
      case hend =>
        intro ra' a' s' hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
          any_of (by xent) hm'⟩))
      case hret =>
        intro s2 hres2
        simp only [goBelow, goC]
        refine wpS_open3 (fun st2 img2 vi2 hφ => ?_)
        obtain ⟨hmo2, hok2, hV2, hVA2, hstep2, hext2, hdec2⟩ := hφ
        simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo2 hVA2 hdec2
        have hlen2 : img2.us.length = img1.us.length := hstep2.1.len
        have hfo2 : u64At img2.us (x.h + 2) = pack a b := by
          rw [old_u64 hstep2.1 (show x.h + 2 + 2 ≤ img1.top by omega)]; exact hfo1
        have htag1 : fld (hdrAt img1.us x.h) 0 8 = 19 := by
          have e : hdrAt img1.us x.h = hdrAt x.img.us x.h :=
            old_hdr hstep1.1 (show x.h < x.img.top by omega)
          rw [e]; exact htag
        have htag2 : fld (hdrAt img2.us x.h) 0 8 = 19 := by
          have e : hdrAt img2.us x.h = hdrAt img1.us x.h :=
            old_hdr hstep2.1 (show x.h < img1.top by omega)
          rw [e]; exact htag1
        have hrb2 : RdOK s.regs.r15.toBitVec (4 * img2.us.length) := by rw [hlen2]; exact hrb1
        have hdil2 : x.h + 3 < img2.us.length := by omega
        have hr2 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 :=
          (kid_lt hok2 (ConLecheX86.Link.isSome_nodes_of_decodeL hdec2)).2
        have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img2 :=
          StoreAcc2.of_geom hsa1 hstep2.1.len hstep2.1.tabs
        have hstep12 : StoreStep2 x.st st2 x.img img2 := step_trans hstep1 hstep2 hok1 hext2 hext1
        have hext12 : x.st.Ext st2 := ConLecheX86.Model.Store.Ext.trans hext1 hext2
        have hd1' : (st2.decodeL s1.regs.rax.toBitVec.toNat).isSome = true :=
          decodeL_some_ext hext2 hdec1
        have hw1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
            s1.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; omega
        have hw2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat =
            s2.regs.rax.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; omega
        have hclo : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32 =
            BitVec.ofNat 32 a := lo32 hax hfo2 ha32 hb32
        have hchi : img2.us.getD
            ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32 =
            BitVec.ofNat 32 b := hi32 hax hfo2 ha32 hb32
        have hX := tagY (ws := img2.us)
          (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat) (c := 19)
          (by rw [hax]; exact htag2)
        have n18 := tagNe hX 18
        simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
        xrun hk
        all_goals (first
          | xacc
          |
            (refine exit_runs (fun m hm => Runs.mono ?_ (fun st hst => Or.inl hst))
             refine tail_go (V := V) (x := x) (m := nb + 1) hmki' ?_ (by first | rfl | exact hdf | assumption)
               (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (rw [hsp])) hsaved hkept
               hok2 hV2 ?_ ⟨by rw [← h14, ← h15]; exact hsa2, by rw [← h14]; exact hVA2⟩ ?_ ?_ ?_
             · first
                 | exact hal
                 | (simp only [BitVec.sub_add_cancel]; exact hal)
                 | (show (s.regs.rsp.toBitVec).toNat % 16 = 8; exact hal)
             · refine ⟨?_, ?_⟩
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw1]; exact hd1')
                   | (simp only [hw1]; exact hd1')
               · first
                   | (show (st2.decodeL _).isSome = true; rw [hw2]; exact hdec2)
                   | (simp only [hw2]; exact hdec2)
             · first
                 | exact hstk
                 | (simp only [StackOK, BitVec.sub_add_cancel]; exact hstk)
                 | (show StackAt 0 s.regs.rsp.toBitVec; exact hstk)
             · intro r3 st3 img3 vi3 hmk3 hok3 hV3 hVA3 hgr3 hf3
               first
                 | rw [hw1, hw2] at hmk3
                 | simp only [hw1, hw2] at hmk3
               obtain ⟨U1, hU1⟩ := Option.isSome_iff_exists.mp hd1'
               obtain ⟨U2, hU2⟩ := Option.isSome_iff_exists.mp hdec2
               obtain ⟨-, hx3, hd3⟩ := ConLecheX86.Link.mkLIMax2_spec hok2.wf hU1 hU2 hmk3
               have hi3 : st2.intern2 (.l (.imax s1.regs.rax.toBitVec.toNat
                   s2.regs.rax.toBitVec.toNat)) = some (r3, st3) := hmk3
               have hk3 : st2.KidsOK (.l (.imax s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat)) := by
                 simp only [KidsOK, hU1, hU2, Option.isSome_some, and_self]
               refine ⟨?_, hok3, hV3, hVA3, ?_, ConLecheX86.Model.Store.Ext.trans hext12 hx3, ?_⟩
               · rw [substLW_imax hlp hv halt hblt hmo1 hmo2]; exact hmk3
               · exact step_trans hstep12 (step_intern hok2 hi3 hgr3 hf3 hk3) hok2 hx3 hext12
               · rw [hd3]; rfl
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               try rw [hsp]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by omega)]
               xsep hm)
          |
            (have hra : s1.regs.rax.toBitVec.toNat = a := by
               have key : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 a := by
                 rw [← hclo]; assumption
               exact (eq32 rfl hr1 ha32).mp key
             have hrb' : s2.regs.rax.toBitVec.toNat = b := by
               have key : BitVec.setWidth 32 s2.regs.rax.toBitVec = BitVec.ofNat 32 b := by
                 rw [← hchi]; assumption
               exact (eq32 rfl hr2 hb32).mp key
             have hhit : st2.mkLIMax2 s1.regs.rax.toBitVec.toNat s2.regs.rax.toBitVec.toNat =
                 some (x.h, st2) := by
               rw [hra, hrb']
               exact intern2_hit hok2.wf (node?_of_viewL (hext12.viewL? hv))
             xend
             refine ret_go (by first
                 | (simp only [BitVec.sub_add_cancel]; rw [hsp])
                 | (rw [hsp]; simp only [BitVec.sub_add_cancel])
                 | (show _ + _ = _; rw [hsp])
                 | (rw [hsp]; bv_omega)) rfl hsaved hkept
               ⟨?_, hok2, hV2, h14 ▸ hVA2, hstep12, hext12, ?_⟩ ?_
             · try dsimp only
               first
                 | (rw [hax, substLW_imax hlp hv halt hblt hmo1 hmo2]; exact hhit)
                 | (rw [substLW_imax hlp hv halt hblt hmo1 hmo2, hhit]
                    congr 2
                    simp only [BitVec.toNat_setWidth]; omega)
             · try dsimp only
               first
                 | (rw [hax]; exact decodeL_some_ext hext12 hdh)
                 | (rw [show _ = x.h from hax]; exact decodeL_some_ext hext12 hdh)
             · simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
               rw [← h14, ← h15]
               try rw [hsp] at hm
               rw [split32s (lo := x.lo) (r := t.regs.rsp.toBitVec) (by omega)]
               xsep hm))

/-! ## The walk, by induction on the handle -/

/-- Every call of the walk whose handle is below `n` meets the contract: the recursive calls (on the children of
a `succ`, `max` or `imax` node, smaller handles) are the induction hypothesis. -/
theorem meets_below {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    ∀ n, (goBelow V n).Meets 0 (Kraken.Labels.label! "lvl_subst_go")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk V hmks hmkm hmki n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V (n + 1) x R ra t).runs_label
      (fun | .entry => r_entry hk V (n + 1) x R ra t
           | .param => r_param hk V (n + 1) x R ra t
           | .look => r_look hk V (n + 1) x R ra t
           | .succ => r_succ hk V n hrec hmks x R ra t
           | .bin => r_bin hk V n hrec hmkm hmki x R ra t)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
        hstk⟩ hmem

/-- **`lvl_subst_go` meets `goC`** at every rank: every handle is below some bound. -/
theorem goC_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (goC V).Meets 0 (Kraken.Labels.label! "lvl_subst_go") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk V hmks hmkm hmki (x.h + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc
    hstk

/-- The cuts of `lvl_subst`: its entry, the loop of its parameter arm over the two lists (`lvl_subst__look`), and
its call of the walk (`lvl_subst__full`). Beside `MakerTail.cuts`'s pre (the stack pointer, the callee-saved
registers, the direction flag, `Kept`, the entry alignment, the contract's arguments and access facts,
`StackOK 0`) the entry and the call pin the four argument registers to the caller's state `t`, which
`lvlSubstC`'s post names (`t.regs.rcx` is the handle whose answer the post asks for). At the entry, where the cut
is entered, all four are `rfl`; the code before the call writes only `rax`, `r8`, `r9` and the flags. -/
inductive WCut | entry | look | full

/-- The entry's facts, at a state `s` of the wrapper's own frame. -/
def WPre (V : Tables2) (y : SubstArgs V) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lvlSubstC V).args y s.noMem ∧ (lvlSubstC V).acc y s.noMem ∧
    StackOK 0 s ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rdx = t.regs.rdx

/-- At the loop head `lvl_subst__look`: the handle `u` (`rcx`, a `param nm` node past the cutoff) also in `rax`,
the name `nm` in `r9`, the index `i < n` in `r8`, no name `ks[j]` below `i` equal to `nm`. -/
def WLook (V : Tables2) (y : SubstArgs V) (t s : MachineData) : Prop :=
  WPre V y t s ∧ ∃ nm i : Nat, y.st.hasLP s.regs.rcx.toBitVec.toNat = true ∧
    y.st.viewL? s.regs.rcx.toBitVec.toNat = some (.param nm) ∧ nm < 2 ^ 32 ∧
    s.regs.rax.toBitVec.toNat = s.regs.rcx.toBitVec.toNat ∧ s.regs.r9.toBitVec.toNat = nm ∧
    s.regs.r8.toBitVec.toNat = i ∧ i < s.regs.rdx.toBitVec.toNat ∧ ∀ j, j < i → y.L.ksL.getD j 0 ≠ nm

/-- The cuts of the wrapper. -/
def wcuts (V : Tables2) (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts WCut where
  lab | .entry => "lvl_subst" | .look => "lvl_subst__look" | .full => "lvl_subst__full"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lvlSubstC V).args y s.noMem ∧ (lvlSubstC V).acc y s.noMem ∧
        StackOK 0 s ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx
    | .look => fun s => WLook V y t s
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lvlSubstC V).args y s.noMem ∧ (lvlSubstC V).acc y s.noMem ∧
        StackOK 0 s ∧ s.regs.rcx = t.regs.rcx ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((lvlSubstC V).pre y t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .look => fun s => s.regs.rdx.toBitVec.toNat - s.regs.r8.toBitVec.toNat
    | .full => fun _ => 2 ^ 64 + 1

/-- `lvl_subst` meets its contract when the regions of its cuts hold. -/
theorem wmeets_of_region {V : Tables2}
    (h : ∀ y R ra t (i : WCut), (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) i) :
    (lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst") := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  exact (wcuts V y R ra t).runs_label (fun i => h y R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk,
      rfl, rfl, rfl, rfl⟩ hmem

/-- The ghost of the walk at the wrapper's call: the wrapper's store and lists, the number of pairs from `rdx`
and the handle from `rcx`. -/
def wrapArgs (V : Tables2) (y : SubstArgs V) (n h : Nat) : GArgs V :=
  ⟨y.st, y.img, y.vi, y.L, n, y.lim, y.lo, h⟩

omit [XHost] in
/-- The wrapper's post when no maker is called: the store and its images as they were. -/
theorem wPost_intro {V : Tables2} {y : SubstArgs V} {u r : Nat} {S B rsp : BitVec 64}
    (hφ : substLWF2 y.st y.L.ksL y.L.vsL u = some (r, y.st)) (hok : StoreImgOK2 y.st y.img)
    (hV : V.ok y.st y.img y.vi) (hVA : V.acc S y.vi) :
    (StoreCells2 B S y.img ∗ V.cells S y.vi ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo rsp) ⊢
      ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
        ⌜substLWF2 y.st y.L.ksL y.L.vsL u = some (r, st') ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
          V.acc S vi' ∧ StoreStep2 y.st st' y.img img'⌝ ∗
        (StoreCells2 B S img' ∗ V.cells S vi' ∗ y.L.cells ∗ LimitCell S y.lim ∗ StackCells y.lo rsp) := by
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro y.st)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro y.img)
  refine SepProp.entails_trans ?_ (SepProp.sepExists_intro y.vi)
  exact SepProp.pure_intro ⟨hφ, hok, hV, hVA, step_refl _ _⟩

/-- **A return of `lvl_subst` from its entry frame with no maker called**: the System V return with
`lvlSubstC`'s post (the answer `rax`, the store and its images as at the call). -/
theorem ret_wrap {V : Tables2} {y : SubstArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : substLWF2 y.st y.L.ksL y.L.vsL t.regs.rcx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, y.st))
    (hok : StoreImgOK2 y.st y.img) (hV : V.ok y.st y.img y.vi) (hVA : V.acc t.regs.r14.toBitVec y.vi)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec y.img ∗ V.cells t.regs.r14.toBitVec y.vi ∗ y.L.cells ∗
        LimitCell t.regs.r14.toBitVec y.lim ∗ StackCells y.lo t.regs.rsp.toBitVec) ∗ R)) :
    (lvlSubstC V).Outcome 0 y R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
  rw [memRegion_zero, emp_sepConj]
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, MachineData.noMem]
  exact SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (wPost_intro hφ hok hV hVA))) hm

set_option hygiene false in
/-- The memory of a return of the wrapper from its entry frame (the stack area untouched). -/
macro "xret_wmem" : tactic => `(tactic| (
  simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
  rw [← h14, ← h15]
  rw [hsp] at hm
  xsep hm))

set_option hygiene false in
/-- The memory of a cut of the wrapper reached from its entry frame (`lvlSubstC`'s pre at the caller's state). -/
macro "xcut_wmem" : tactic => `(tactic| (
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15]
  xsep hm))

set_option maxHeartbeats 4000000 in
/-- The wrapper's entry: the cutoff and the parameter test before the frame. -/
theorem r_wentry {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hV, hL0, ⟨hks, hvs, hdx⟩, hdc, hfit⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA0, hLA, hsa⟩, hstk, hcxt, hdit, hsit, hdxt⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hL : ConLecheX86.F2.Prove.F5c.LPLists.OK y.L y.st y.img s.regs.rdx.toBitVec.toNat := hL0
  have hdh : (y.st.decodeL s.regs.rcx.toBitVec.toNat).isSome = true := hdc
  have hVA : V.acc t.regs.r14.toBitVec y.vi := by rw [← h14]; exact hVA0
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by bv_omega] at this
    exact this
  have hn := ConLecheX86.Link.isSome_nodes_of_decodeL hdh
  obtain ⟨hhl, hh32⟩ := kid_lt hok hn
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = s.regs.rcx.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  have hail : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat < y.img.us.length := by omega
  have hbit : (y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32).toNat.testBit 9 =
      y.st.hasLP s.regs.rcx.toBitVec.toNat := by
    rw [hax]
    have e := kidHdr hok hn
    simp only [hdrAt, BitVec.toNat_setWidth] at e
    rw [Nat.mod_eq_of_lt (by have := (y.img.us.getD s.regs.rcx.toBitVec.toNat 0).isLt; omega)] at e
    exact e
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15]
  cases hlp : y.st.hasLP s.regs.rcx.toBitVec.toNat
  ·
    have hz : y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 =
        0#32 := by
      rw [and512, hbit, hlp]; rfl
    have m20 := noLP_ne20 hok hax hdh hlp
    xrun hk
    xend
    refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
    · try dsimp only
      rw [← hcxt, hax]; exact substLW_noLP hlp
    · xret_wmem
  · have hz : y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 =
        512#32 := by
      rw [and512, hbit, hlp]; rfl
    have hz' : y.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat 0#32 &&& 512#32 ≠
        0#32 := by
      rw [hz]; decide
    have har := hok.arena
    obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp hdh
    rcases U with _ | u1 | ⟨u1, u2⟩ | ⟨u1, u2⟩ | p
    ·
      have hv := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xrun hk
      xcut .full
      · exact hpre0
      · xcut_wmem
    ·
      obtain ⟨a, hv, -, -⟩ := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xrun hk
      xcut .full
      · exact hpre0
      · xcut_wmem
    ·
      obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xrun hk
      xcut .full
      · exact hpre0
      · xcut_wmem
    ·
      obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hU
      obtain ⟨-, htag, -⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      have m20 := tagNe8 (tag8 (us := y.img.us) hax htag) 20
      xrun hk
      xcut .full
      · exact hpre0
      · xcut_wmem
    ·
      obtain ⟨nh, hv, hlt, -⟩ := decodeL_inv hU
      obtain ⟨hlen, htag, hfo⟩ := lnode hok.wf2 har hv
      simp only [tagOf] at htag
      simp only [FieldsOK2] at hfo
      have hX8 := tag8 (us := y.img.us) hax htag
      have hail3 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat + 3 < y.img.us.length := by
        omega
      have hnm : nh < 2 ^ 32 := Nat.lt_trans hlt hh32
      have hLn := hL.1
      xrun hk
      ·
        have hnpos : 0 < s.regs.rdx.toBitVec.toNat := by
          first
            | (have h2 := ne_of_beqF ‹(s.regs.rdx.toBitVec == 0#64) = false›
               simp only [BitVec.toNat_ofNat] at h2
               omega)
            | (rename_i hz0
               have h2 := ne_of_beqF hz0
               simp only [BitVec.toNat_ofNat] at h2
               omega)
        xcut .look
        · refine ⟨hpre0, nh, 0, hlp, hv, hnm, hax, ?_, rfl, hnpos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
          exact lo_half0 hax hfo hnm (by decide)
        · xcut_wmem
        · have := s.regs.rdx.toBitVec.isLt
          omega
      ·
        have hn0 : s.regs.rdx.toBitVec.toNat = 0 := by
          first
            | (have := congrArg BitVec.toNat ‹s.regs.rdx.toBitVec = 0#64›
               simp only [BitVec.toNat_ofNat] at this
               omega)
            | (rename_i hz0
               have := congrArg BitVec.toNat hz0
               simp only [BitVec.toNat_ofNat] at this
               omega)
        xend
        refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
        · try dsimp only
          rw [← hcxt, hax, substLW_param hlp hv, look_none _ _ (fun j hj => absurd hj (by omega))]; rfl
        · xret_wmem

set_option hygiene false in
/-- The wrapper's loop: a `ULoc.buf` list of names, its cells split around the cell `r8`, at the base register
`rdi`. `skip` for the three word-list placements. -/
macro "wlook_split_k" : tactic => `(tactic|
  first
    | (have hrk : RdOK s.regs.rdi.toBitVec (4 * kcs.length) := by rw [hbx]; exact hkacc
       rw [← hbx,
         ConLecheX86.Prove.F9.words32RO_splitB s.regs.rdi.toBitVec s.regs.r8.toBitVec kcs (by omega)])
    | skip)

set_option hygiene false in
/-- The same for a `ULoc.buf` list of levels (`%rsi`). -/
macro "wlook_split_v" : tactic => `(tactic|
  first
    | (have hrv : RdOK s.regs.rsi.toBitVec (4 * vcs.length) := by rw [hbp]; exact hvacc
       rw [← hbp,
         ConLecheX86.Prove.F9.words32RO_splitB s.regs.rsi.toBitVec s.regs.r8.toBitVec vcs (by omega)])
    | skip)

set_option hygiene false in
/-- Undo both splits in the memory hypothesis. -/
macro "wlook_join" : tactic => `(tactic| (
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rdi.toBitVec s.regs.r8.toBitVec kcs (by omega),
        hbx] at hm
    | skip
  first
    | rw [← ConLecheX86.Prove.F9.words32RO_splitB s.regs.rsi.toBitVec s.regs.r8.toBitVec vcs (by omega),
        hbp] at hm
    | skip))

set_option hygiene false in
/-- The memory of a return of the wrapper inside its loop. -/
macro "xret_wmem_look" : tactic => `(tactic| (
  simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
  simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]
  rw [← h14, ← h15]
  rw [hsp] at hm
  wlook_join
  xsep hm))

set_option hygiene false in
/-- The wrapper loop's body, the same in the sixteen placements of the two lists (`KB`, `VB` as in `look_body`). -/
macro "wlook_body" KB:term:max VB:term:max : tactic => `(tactic| (
  first
    | (have hbxN : s.regs.rdi.toBitVec.toNat = (BitVec.toNat $KB + 4 * q) % 2 ^ 64 := by
         rw [hbx, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | skip
  have hilt : i < s.regs.rdx.toBitVec.toNat := hin
  have hklt : y.L.ksL.getD i 0 < 2 ^ 32 := by
    rw [← hkv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
  have hvlt : y.L.vsL.getD i 0 < 2 ^ 32 := by
    rw [← hvv i hilt]; first | exact u32Of_lt _ _ | exact BitVec.isLt _
  wlook_split_k
  xstep 2
  xstep 1
  ·
    rename_i hb
    first
      | (have hoffK : (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64 - $KB).toNat = 4 * (q + i) := by
           simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
         first
           | rw [rd32 hoffK, hkv i hilt] at hb
           | rw [rd32u hoffK (hkv i hilt)] at hb)
      | (rw [hcx, rd32buf (hkv i hilt)] at hb)
    have hkeq : nm = y.L.ksL.getD i 0 := (eq32 hr9 hnm hklt).mp hb
    try clear hbxN
    try clear hoffK hbx
    first
      | (have hbpN : s.regs.rsi.toBitVec.toNat = (BitVec.toNat $VB + 4 * q') % 2 ^ 64 := by
           rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | skip
    wlook_split_v
    xrun hk
    xend
    first
      | (have hoffV : (s.regs.rsi.toBitVec + s.regs.r8.toBitVec * 4#64 - $VB).toNat = 4 * (q' + i) := by
           simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)
      | skip
    refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
    · try dsimp only
      first
        | (rw [rd32 hoffV, hvv i hilt, setW_ofNat hvlt])
        | (rw [rd32u hoffV (hvv i hilt), setW_ofNat hvlt])
        | (rw [hcx, rd32buf (hvv i hilt), setW_ofNat hvlt])
      rw [← hcxt, substLW_param hlp hv,
        look_found _ _ i (by omega) (by omega) (fun j hj => hne j hj) hkeq.symm]
      rfl
    · xret_wmem_look
  ·
    rename_i hb
    first
      | (have hoffK : (s.regs.rdi.toBitVec + s.regs.r8.toBitVec * 4#64 - $KB).toNat = 4 * (q + i) := by
           simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
         first
           | rw [rd32 hoffK, hkv i hilt] at hb
           | rw [rd32u hoffK (hkv i hilt)] at hb)
      | (rw [hcx, rd32buf (hkv i hilt)] at hb)
    have hkne : nm ≠ y.L.ksL.getD i 0 := fun h => by
      rw [(eq32 hr9 hnm hklt).mpr h] at hb; simp at hb
    try clear hbxN
    have hn64 := s.regs.rdx.toBitVec.isLt
    xrun hk
    ·
      have hi1 : i + 1 < s.regs.rdx.toBitVec.toNat := by
        rename_i hc
        have h2 := ne_of_beqF hc
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
        omega
      xcut .look
      · refine ⟨hW, nm, i + 1, hlp, hv, hnm, hax, hr9, ?_, hi1, ?_⟩
        · try dsimp only
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact hne j hj
          · subst hj; exact fun h => hkne h.symm
      · simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell,
          StackCells, MachineData.noMem]
        simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]
        rw [← h14, ← h15]
        wlook_join
        xsep hm
      · try dsimp only
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    ·
      have hieq : i + 1 = s.regs.rdx.toBitVec.toNat := by
        rename_i hc
        have h2 := eq_of_beqT hc
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
        omega
      xend
      refine ret_wrap (by show _ + _ = _; rw [hsp]) hdf hsaved hkept ?_ hok hV hVA ?_
      · try dsimp only
        rw [← hcxt, hax, substLW_param hlp hv, look_none _ _ (fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i + 1 by omega) with hj' | hj'
          · exact hne j hj'
          · subst hj'; exact fun h => hkne h.symm)]; rfl
      · xret_wmem_look))

set_option hygiene false in
/-- The common start of the sixteen placements of `r_wlook`. -/
macro "wlook_pre" : tactic => `(tactic| (
  xenter hk
  obtain ⟨hW, nm, i, hlp, hv, hnm, hax, hr9, hcx, hin, hne⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hV, hL0, ⟨hbx0, hbp0, -⟩, hdh0, hfit⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA0, hLA, hsa⟩, hstk, hcxt, hdit, hsit, hdxt⟩ := id hW
  have hL : ConLecheX86.F2.Prove.F5c.LPLists.OK y.L y.st y.img s.regs.rdx.toBitVec.toNat := hL0
  have hbx : s.regs.rdi.toBitVec = ULoc.addr s.regs.r15.toBitVec y.L.xb y.L.ks := hbx0
  have hbp : s.regs.rsi.toBitVec = ULoc.addr s.regs.r15.toBitVec y.L.xb y.L.vs := hbp0
  have hdh : (y.st.decodeL s.regs.rcx.toBitVec.toNat).isSome = true := hdh0
  clear hL0 hbx0 hbp0 hdh0
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hVA : V.acc t.regs.r14.toBitVec y.vi := by rw [← h14]; exact hVA0
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.1; rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 0 = s.regs.rsp.toBitVec by bv_omega] at this
    exact this
  obtain ⟨hn, hks, hvs, hdec, hxb⟩ := id hL
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  have htop := hok.wf2.top_le
  have htop' := hok.top
  have hh32 := (kid_lt hok (ConLecheX86.Link.isSome_nodes_of_decodeL hdh)).2
  have hrb : RdOK s.regs.r15.toBitVec (4 * y.img.us.length) := RdOK.of_wr hBw
  have hrx : RdOK y.L.xb (8 * y.L.xws.length) := hLA.1
  have hkacc := hLA.2.1
  have hvacc := hLA.2.2
  have hr15 := s.regs.r15.toBitVec.isLt
  have hxbl := y.L.xb.isLt
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15]
  rw [hksl] at hks hbx hkacc
  rw [hvsl] at hvs hbp hvacc
  simp only [ULoc.addr] at hbx hbp
  simp only [ULoc.acc] at hkacc hvacc
  simp only [hksl, hvsl, ULoc.cells, emp_sepConj, sepConj_emp]))

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the arena and `vs` in the arena. -/
theorem r_wlook_aa {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : y.L.ks = .arena q) (hvsl : y.L.vs = .arena q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the arena and `vs` in the caller's extra word list. -/
theorem r_wlook_ae {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : y.L.ks = .arena q) (hvsl : y.L.vs = .ext q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec y.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the arena and `vs` in a read-only word list of its own. -/
theorem r_wlook_ar {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : y.L.ks = .arena q) (hvsl : y.L.vs = .ro va vws q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec va

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the arena and `vs` in a caller's buffer of u32 cells. -/
theorem r_wlook_ab {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : y.L.ks = .arena q) (hvsl : y.L.vs = .buf va vcs) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the caller's extra word list and `vs` in the arena. -/
theorem r_wlook_ea {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : y.L.ks = .ext q) (hvsl : y.L.vs = .arena q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body y.L.xb s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the caller's extra word list and `vs` in the caller's extra word list. -/
theorem r_wlook_ee {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {q' : Nat}
    (hksl : y.L.ks = .ext q) (hvsl : y.L.vs = .ext q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body y.L.xb y.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the caller's extra word list and `vs` in a read-only word list of its own. -/
theorem r_wlook_er {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : y.L.ks = .ext q) (hvsl : y.L.vs = .ro va vws q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body y.L.xb va

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in the caller's extra word list and `vs` in a caller's buffer of u32 cells. -/
theorem r_wlook_eb {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : y.L.ks = .ext q) (hvsl : y.L.vs = .buf va vcs) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body y.L.xb s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a read-only word list of its own and `vs` in the arena. -/
theorem r_wlook_ra {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {q' : Nat}
    (hksl : y.L.ks = .ro ka kws q) (hvsl : y.L.vs = .arena q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body ka s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a read-only word list of its own and `vs` in the caller's extra word list. -/
theorem r_wlook_re {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {q' : Nat}
    (hksl : y.L.ks = .ro ka kws q) (hvsl : y.L.vs = .ext q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body ka y.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a read-only word list of its own and `vs` in a read-only word list of its own. -/
theorem r_wlook_rr {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : y.L.ks = .ro ka kws q) (hvsl : y.L.vs = .ro va vws q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body ka va

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a read-only word list of its own and `vs` in a caller's buffer of u32 cells. -/
theorem r_wlook_rb {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kws : List (BitVec 64)} {q : Nat} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : y.L.ks = .ro ka kws q) (hvsl : y.L.vs = .buf va vcs) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body ka s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a caller's buffer of u32 cells and `vs` in the arena. -/
theorem r_wlook_ba {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {q' : Nat}
    (hksl : y.L.ks = .buf ka kcs) (hvsl : y.L.vs = .arena q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec s.regs.r15.toBitVec

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a caller's buffer of u32 cells and `vs` in the caller's extra word list. -/
theorem r_wlook_be {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {q' : Nat}
    (hksl : y.L.ks = .buf ka kcs) (hvsl : y.L.vs = .ext q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec y.L.xb

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a caller's buffer of u32 cells and `vs` in a read-only word list of its own. -/
theorem r_wlook_br {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {va : BitVec 64} {vws : List (BitVec 64)} {q' : Nat}
    (hksl : y.L.ks = .buf ka kcs) (hvsl : y.L.vs = .ro va vws q') :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec va

set_option maxHeartbeats 100000000 in
/-- `r_wlook` with `ks` in a caller's buffer of u32 cells and `vs` in a caller's buffer of u32 cells. -/
theorem r_wlook_bb {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) {ka : BitVec 64} {kcs : List (BitVec 32)} {va : BitVec 64} {vcs : List (BitVec 32)}
    (hksl : y.L.ks = .buf ka kcs) (hvsl : y.L.vs = .buf va vcs) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  wlook_pre
  obtain ⟨hq, hqa, hkv⟩ := hks
  obtain ⟨hq', hqa', hvv⟩ := hvs
  wlook_body s.regs.r15.toBitVec s.regs.r15.toBitVec

/-- The wrapper loop's region: the sixteen placements of the two lists (`uloc_cases`, an equation that leaves the goal
alone), each its own theorem. -/
theorem r_wlook {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .look := by
  rcases uloc_cases y.L.ks with ⟨q, hksl⟩ | ⟨q, hksl⟩ | ⟨ka, kws, q, hksl⟩ | ⟨ka, kcs, hksl⟩ <;>
    rcases uloc_cases y.L.vs with ⟨q', hvsl⟩ | ⟨q', hvsl⟩ | ⟨va, vws, q', hvsl⟩ | ⟨va, vcs, hvsl⟩
  · exact r_wlook_aa hk V y R ra t hksl hvsl
  · exact r_wlook_ae hk V y R ra t hksl hvsl
  · exact r_wlook_ar hk V y R ra t hksl hvsl
  · exact r_wlook_ab hk V y R ra t hksl hvsl
  · exact r_wlook_ea hk V y R ra t hksl hvsl
  · exact r_wlook_ee hk V y R ra t hksl hvsl
  · exact r_wlook_er hk V y R ra t hksl hvsl
  · exact r_wlook_eb hk V y R ra t hksl hvsl
  · exact r_wlook_ra hk V y R ra t hksl hvsl
  · exact r_wlook_re hk V y R ra t hksl hvsl
  · exact r_wlook_rr hk V y R ra t hksl hvsl
  · exact r_wlook_rb hk V y R ra t hksl hvsl
  · exact r_wlook_ba hk V y R ra t hksl hvsl
  · exact r_wlook_be hk V y R ra t hksl hvsl
  · exact r_wlook_br hk V y R ra t hksl hvsl
  · exact r_wlook_bb hk V y R ra t hksl hvsl

set_option maxHeartbeats 4000000 in
theorem r_wrap {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hgo : (goC V).Meets 0 (Kraken.Labels.label! "lvl_subst_go"))
    (y : SubstArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts V y R ra t).Region ((lvlSubstC V).Outcome 0 y R ra t) .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hV, hL, ⟨hks, hvs, hdx⟩, hdc, hfit⟩,
    ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa⟩, hstk, hcxt, hdit, hsit, hdxt⟩ := hpre
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  have hdc' : (y.st.decodeL s.regs.rcx.toBitVec.toNat).isSome = true := hdc
  have hsa' : StackArea y.lo s.regs.rsp.toBitVec := hsa
  have hneed' : y.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hfit.2
  have hnn := ConLecheX86.Link.isSome_nodes_of_decodeL hdc'
  obtain ⟨hhl, hh32⟩ := kid_lt hok hnn
  have hslack : y.lo.toNat + 32 ≤ y.lim.toNat := by
    have := hfit.1; unfold ConLecheX86.Prove.F7.cStackSlack at this; omega
  have hneed := hfit.2
  have hspN : t.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat := by rw [hsp]
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat =
      s.regs.rcx.toBitVec.toNat := by simp only [BitVec.toNat_setWidth]; omega
  obtain ⟨hsa32, hstk32, e32⟩ :=
    stack_down2 (m := 24) (n := 8) hsa' (by omega) (by omega) (by omega)
  obtain ⟨hrdF, hwrF⟩ := StackArea.guard (slack := 32) hsa' (by omega)
  simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells,
    MachineData.noMem]
  rw [← h14, ← h15, ← hsp]
  try rw [memRegion_zero]
  rw [split32 (lo := y.lo) (r := s.regs.rsp.toBitVec) (by omega)]
  xrun hk
  xcallHe hgo with (wrapArgs V y s.regs.rdx.toBitVec.toNat s.regs.rcx.toBitVec.toNat) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [goC, GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells, wrapArgs,
      callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    first | xent | xentU
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [goC, wrapArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hV, hdx ▸ hL, hdc, hslack⟩, hks, hvs, ?_, ?_⟩
    · first | trivial | exact hdx
    · first | exact hcx | trivial
  case hacc =>
    simp only [goC, wrapArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hS4, hBw, hTA, hTL, hTP⟩, hVA, hLA, hsa32⟩
  case hstk => exact hstk32
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
      any_of (by xent) hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [goC, wrapArgs]
    refine wpS_open3 (fun st1 img1 vi1 hφ => ?_)
    obtain ⟨hmo, hok1, hV1, hVA1, hstep1, hext1, hdec1⟩ := hφ
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hmo hVA1
    simp only [GCells, StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
    xrun hk
    xend
    refine Or.inl ⟨rfl, ⟨?_, rfl, ?_, sysv_ret_mem (by decide) ?_⟩, hkept, trivial⟩
    · rw [hsp]
      first | rfl | bv_omega | simp
    · first
        | exact hsaved
        | exact ⟨rfl, rfl, rfl, rfl, by rw [← h14]; rfl, by rw [← h15]; rfl⟩
    · rw [memRegion_zero, emp_sepConj]
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono
        (pointsTo64_memRegion t.regs.rsp.toBitVec ra.toBitVec)
        (SepProp.sepConj_mono_left (show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img1 ∗
          V.cells t.regs.r14.toBitVec vi1 ∗ y.L.cells ∗ LimitCell t.regs.r14.toBitVec y.lim ∗
          StackCells y.lo t.regs.rsp.toBitVec) ⊢ _ from ?post))) ?sat
      case post =>
        simp only [ConLecheX86.F2.Prove.F5c.lvlSubstC, MachineData.noMem]
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro st1)
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro img1)
        refine SepProp.entails_trans ?_ (SepProp.sepExists_intro vi1)
        exact SepProp.pure_intro ⟨by rw [← hcxt]; exact hmo, hok1, hV1,
          by rw [← h14]; exact hVA1, hstep1⟩
      case sat =>
        simp only [StoreCells2, HotCells, LPLists.cells, LimitCell, StackCells]
        rw [← h14, ← h15]
        try rw [hsp] at hm
        rw [split32 (lo := y.lo) (r := t.regs.rsp.toBitVec) (by omega)]
        xsep hm

theorem lvlSubst_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  wmeets_of_region (fun y R ra t i => match i with
    | .entry => r_wentry hk V y R ra t
    | .look => r_wlook hk V y R ra t
    | .full => r_wrap hk V (goC_meets_code hk V hmks hmkm hmki) y R ra t)

theorem lvl_subst_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.lvl_subst k) (V : Tables2)
    (hmks : (mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc"))
    (hmkm : (mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax"))
    (hmki : (mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")) :
    (ConLecheX86.F2.Prove.F5c.lvlSubstC V).Meets 0 (Kraken.Labels.label! "lvl_subst") :=
  lvlSubst_meets_code (code_eq_text ▸ hk) V hmks hmkm hmki

end ConLecheX86.F2.Prove.Lvl.Subst

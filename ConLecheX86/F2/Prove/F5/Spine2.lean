import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Store.StoreLemmas
import X86WP.Heap.FldSimp
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F5.Spine

/-! ## The code -/

/-- `spine_len` (14 instructions), the text's order, labels alone on a line. -/
def code_len : Program := ⸨prog|
spine_len:
  movl %edi, %edx
  xorl %eax, %eax
  cmpb $5, 0(%r15,%rdx,4)
  jne spine_len__done
spine_len__loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne spine_len__one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %rax
  cmpb $5, 0(%r15,%rdx,4)
  je spine_len__loop
spine_len__done:
  retq
spine_len__one:
  leaq 1(%rax), %rax
  retq⸩

/-- `spine_fill` (8 instructions), the text's order, labels alone on a line. -/
def code_fill : Program := ⸨prog|
spine_fill:
  testq %rdx, %rdx
  je spine_fill__done
spine_fill__loop:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne spine_fill__loop
spine_fill__done:
  retq⸩

/-! The same code, one definition per block (the loop layer's form). -/

def lb0 : Program := ⸨prog|
spine_len:
  movl %edi, %edx
  xorl %eax, %eax
  cmpb $5, 0(%r15,%rdx,4)
  jne spine_len__done⸩

def lb1 : Program := ⸨prog|
spine_len__loop:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne spine_len__one
  movl 4(%r15,%rdx,4), %edx
  addq $2, %rax
  cmpb $5, 0(%r15,%rdx,4)
  je spine_len__loop⸩

def lb2 : Program := ⸨prog|
spine_len__done:
  retq⸩

def lb3 : Program := ⸨prog|
spine_len__one:
  leaq 1(%rax), %rax
  retq⸩

def fb0 : Program := ⸨prog|
spine_fill:
  testq %rdx, %rdx
  je spine_fill__done⸩

def fb1 : Program := ⸨prog|
spine_fill__loop:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne spine_fill__loop⸩

def fb2 : Program := ⸨prog|
spine_fill__done:
  retq⸩

def codeL : Program := lb0 ++ lb1 ++ lb2 ++ lb3
def codeF : Program := fb0 ++ fb1 ++ fb2

theorem code_len_eq : code_len = codeL := by rfl
theorem code_fill_eq : code_fill = codeF := by rfl

/-! ## The store: a live expression node, its tag byte, the fields of an app node -/

theorem node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  unfold Store.viewE? at hv
  split at hv
  · rename_i w hw; cases hv; exact hw
  · cases hv

theorem viewE_of_node {st : Store} {h : Handle} {v : NodeE} (hv : st.node? h = some (.e v)) :
    st.viewE? h = some v := by
  unfold Store.viewE?; rw [hv]

/-- Every node takes at least 3 units (a 12-byte node 3, any other twice at least 2 words). -/
theorem three_le_units (v : Node) : 3 ≤ v.units := by
  unfold Node.units
  split
  · exact Nat.le_refl 3
  · have := two_le_words v; omega

/-- A live expression node: its header's tag, its fields, its place in the arena (at least 3 units). -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    fld (hdrAt img.us h) 0 8 = tagOf (.e v) ∧ FieldsOK2 img.us h (.e v) ∧ 2 ≤ h ∧
      h + 3 ≤ img.us.length ∧ h < 2 ^ 32 := by
  have hn := node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨hH, hF⟩ := hok.arena.node h ent hent
  have h1 := hok.wf2.span h ent hent
  have h2 := three_le_units ent.node
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hH hF h2 h1
  refine ⟨hH.tag, hF, h1.1, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> omega

theorem tag_app_iff (v : NodeE) : tagOf (.e v) = 5 ↔ ∃ f a, v = .app f a := by
  cases v <;> simp [tagOf]

/-- The children of a live app node: below it, live. -/
theorem app_kids {st : Store} (hwf : st.WF) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    f < h ∧ a < h ∧ (st.viewE? f).isSome ∧ (st.viewE? a).isSome := by
  have hn := node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  split at hE
  · split at hE
    · obtain ⟨F, A, hF, hA, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
      have hf' : (st.decodeE f).isSome := by rw [hF]; rfl
      have ha' : (st.decodeE a).isSome := by rw [hA]; rfl
      obtain ⟨wf, hwf'⟩ := live_of_decodeE hf'
      obtain ⟨wa, hwa'⟩ := live_of_decodeE ha'
      refine ⟨‹_›, ‹_›, ?_, ?_⟩
      · rw [viewE_of_node hwf']; rfl
      · rw [viewE_of_node hwa']; rfl
    · cases hE
  · cases hE

/-! ## The spine readers, one step -/

theorem numArgsS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (n : Nat) : Red.numArgsS st h n = Red.numArgsS st f (n + 1) := by
  rw [Red.numArgsS, hv]; simp only [hf, ite_true]

theorem numArgsS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (n : Nat) : Red.numArgsS st h n = some n := by
  rw [Red.numArgsS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem appFnS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    Red.appFnS st h = Red.appFnS st f := by
  rw [Red.appFnS, hv]; simp only [hf, ite_true]

theorem appFnS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS st h = some h := by
  rw [Red.appFnS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem appArgsAccS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (acc : List Handle) : Red.appArgsAccS st h acc = Red.appArgsAccS st f (a :: acc) := by
  rw [Red.appArgsAccS, hv]; simp only [hf, ite_true]

theorem appArgsAccS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (acc : List Handle) : Red.appArgsAccS st h acc = some acc := by
  rw [Red.appArgsAccS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

/-! ## Word indices and values in the forms the stepper leaves -/

theorem idx0 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < 2 ^ 32) : (r * 8#64).toNat / 8 = c := by
  rw [BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

theorem idx1 {r : BitVec 64} {c : Nat} (hr : r.toNat = c) (hc : c < 2 ^ 32) :
    (r * 8#64 + 8#64).toNat / 8 = c + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]; omega

theorem tag_byte (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  show _ = (BitVec.setWidth 64 (us.getD j 0#32)).toNat / 2 ^ 0 % 2 ^ 8
  have := (us.getD j 0#32).isLt
  simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  omega

/-- A child unit, zero-extended to 64 bits, is the child's handle. -/
theorem unit_zext {f : Nat} (hf : f < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat = f := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- A live node whose tag byte is 5 is an app node. -/
theorem app_of_tag {us : List (BitVec 32)} {h : Nat} {v : NodeE}
    (htag : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (hb : BitVec.setWidth 8 (us.getD h 0#32) = 5#8) : ∃ f a, v = .app f a := by
  apply (tag_app_iff v).mp
  rw [← htag, ← tag_byte, hb]; rfl

/-- A live node whose tag byte is not 5 is not an app node. -/
theorem not_app_of_tag {us : List (BitVec 32)} {h : Nat} {v : NodeE}
    (htag : ConLecheX86.Prove.Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (hb : (BitVec.setWidth 8 (us.getD h 0#32) == 5#8) = false) : ∀ f a, v ≠ .app f a := by
  rintro f a rfl
  have h8 : BitVec.setWidth 8 (us.getD h 0#32) = 5#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [tag_byte]
    exact htag
  rw [h8] at hb
  exact absurd hb (by decide)

/-! ## The count of a spine, by cases -/

theorem numArgsS_shift {st : Store} : ∀ (h n : Nat),
    Red.numArgsS st h n = (Red.numArgsS st h 0).map (· + n) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n
    cases hv : st.viewE? h with
    | none =>
      have e : ∀ m, Red.numArgsS st h m = none := fun m => by rw [Red.numArgsS, hv]
      rw [e, e]; rfl
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [numArgsS_app hv hf, numArgsS_app hv hf, ih f hf (n + 1), ih f hf (0 + 1), Option.map_map]
          congr 1
          funext y
          simp only [Function.comp]
          omega
        · have e : ∀ m, Red.numArgsS st h m = none := fun m => by rw [Red.numArgsS, hv]; simp [hf]
          rw [e, e]; rfl
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [numArgsS_other hv hna, numArgsS_other hv hna]
        simp

theorem numArgsS_cases {st : Store} {h j : Nat} (hj : Red.numArgsS st h 0 = some j) :
    (∃ v, st.viewE? h = some v ∧ (∀ f a, v ≠ .app f a) ∧ j = 0) ∨
    (∃ f a : Nat, st.viewE? h = some (.app f a) ∧ f < h ∧ 1 ≤ j ∧ Red.numArgsS st f 0 = some (j - 1)) := by
  cases hv : st.viewE? h with
  | none => rw [Red.numArgsS, hv] at hj; cases hj
  | some v =>
    by_cases hav : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hav
      by_cases hf : f < h
      · rw [numArgsS_app hv hf, numArgsS_shift] at hj
        obtain ⟨j', hj', hjj⟩ := Option.map_eq_some_iff.mp hj
        refine Or.inr ⟨f, a, rfl, hf, by omega, ?_⟩
        rw [hj']
        congr 1
        omega
      · rw [Red.numArgsS, hv] at hj
        simp [hf] at hj
    · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
      rw [numArgsS_other hv hna] at hj
      exact Or.inl ⟨v, rfl, hna, (Option.some.inj hj).symm⟩

/-! ## The buffer of `spine_fill`, cell by cell -/

theorem set_mid {α : Type} (l sufm : List α) (y v : α) : (l ++ y :: sufm).set l.length v = l ++ v :: sufm := by
  simp

/-- The cell `j - 1` written: the written suffix grows by one at its front. -/
theorem buf_step (old : List (BitVec 32)) (suf : List (BitVec 32)) (v : BitVec 32) {j : Nat}
    (hj : 1 ≤ j) (hjo : j ≤ old.length) :
    (old.take j ++ suf).set (j - 1) v = old.take (j - 1) ++ (v :: suf) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < old.length := by omega
  have e : old.take (i + 1) = old.take i ++ [old[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  have hl : (old.take i).length = i := by rw [List.length_take]; omega
  rw [Nat.add_sub_cancel, e, List.append_assoc, List.singleton_append]
  have := set_mid (old.take i) suf old[i] v
  rw [hl] at this
  exact this

theorem idx4m {r : BitVec 64} {j : Nat} (hr : r.toNat = j) (h1 : 1 ≤ j) (h4 : 4 * j ≤ 2 ^ 64) :
    (r * 4#64 - 4#64).toNat / 4 = j - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]
  omega

theorem sub1_toNat {r : BitVec 64} {j : Nat} (hr : r.toNat = j) (h1 : 1 ≤ j) : (r - 1#64).toNat = j - 1 := by
  rw [BitVec.toNat_sub, hr, BitVec.toNat_ofNat]
  have := r.isLt
  omega

/-! ## `spine_len`: the cut table -/

variable [XHost]

inductive LCut | entry | loop (cur n : Nat)

/-- What holds at the loop head: `rdx` = the current node `cur`, an APP node (its tag was tested before the jump),
`rax` = the count `n` of arguments passed. -/
def LoopRegs (x : SpArgs) (t : MachineData) (cur n : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.rax.toBitVec.toNat = n ∧
  Red.numArgsS x.st x.e 0 = Red.numArgsS x.st cur n ∧ Red.appFnS x.st x.e = Red.appFnS x.st cur ∧
  (∃ f a, x.st.viewE? cur = some (.app f a)) ∧ n + cur ≤ x.e

def lcuts (x : SpArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts LCut where
  lab | .entry => "spine_len" | .loop _ _ => "spine_len__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        spineLenC2.args x s ∧ spineLenC2.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop cur n => fun s => LoopRegs x t cur n s ∧ StoreImgOK2 x.st x.img ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (spineLenC2.pre x t.noMem ∗ R))
    | .loop _ _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop cur _ => fun _ => cur

/-- A return of `spine_len`: what the contract's outcome asks, from the result and the memory. -/
theorem len_ret {x : SpArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : spineLenC2.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗ R)) :
    spineLenC2.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [spineLenC2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (pointsTo64_memRegion _ _)) hm

set_option maxHeartbeats 1000000 in
theorem l_entry {k : Nat} (hk : XInfixAt codeL k) (x : SpArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (lcuts x R ra t).Region (spineLenC2.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hlive, hdi⟩, hacc, hrS⟩ := hpre
  have hacc' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hacc
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, -, -, h2, h32⟩ := live_facts hok hv
  have hdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.e := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
  simp only [spineLenC2, MachineData.noMem]
  rw [← hsaved.2.2.2.2.2]
  xrun hk
  ·
    have hb : BitVec.setWidth 8
        (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) = 5#8 := by
      assumption
    rw [hdx] at hb
    have h5 : tagOf (.e v) = 5 := by
      rw [← htag, ← tag_byte, hb]; rfl
    obtain ⟨f, a, rfl⟩ := (tag_app_iff v).mp h5
    xcut (.loop x.e 0)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdx, rfl, rfl, rfl, ⟨f, a, hv⟩, by omega⟩, hok, hacc', hrS⟩
    · xsep hm
    · exact Nat.lt_trans h32 (by decide)
  ·
    have hb : (BitVec.setWidth 8
        (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat 0#32) == 5#8) =
        false := by assumption
    rw [hdx] at hb
    have hna : ∀ f a, v ≠ .app f a := by
      rintro f a rfl
      have h8 : BitVec.setWidth 8 (x.img.us.getD x.e 0#32) = 5#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [tag_byte]
        exact htag
      rw [h8] at hb
      exact absurd hb (by decide)
    xend
    refine len_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · exact ⟨0, x.e, numArgsS_other hv hna 0, appFnS_other hv hna, rfl, hdx, hlive⟩
    · show m ⊨ _
      rw [hsp, hsaved.2.2.2.2.2] at hm
      exact hm

set_option maxHeartbeats 1000000 in
theorem l_loop {k : Nat} (hk : XInfixAt codeL k) (x : SpArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (cur n : Nat) (he32 : @LT.lt Nat _ x.e (2 ^ 32)) :
    (lcuts x R ra t).Region (spineLenC2.Outcome 0 x R ra t) (.loop cur n) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdx, hax, hnum, hfn, ⟨f, a, hv⟩, hbd⟩, hok, hacc, hrS⟩ := hpre
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := live_facts hok hvf
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hu1' : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  xrun hk
  have hfv : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      x.img.us.length := by omega
  xrun hk
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact unit_zext (by omega)
    have hb2 : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        x.img.us.length := by omega
    xrun hk
    ·
      have hb' : BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := app_of_tag htagf' hb'
      xcut (.loop f' (n + 1 + 1))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hf'v, ?_, ?_, ?_, ⟨f'', a'', hvf'⟩, by omega⟩, hok, hacc, hrS⟩
        · show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
          rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
          omega
        · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf']
        · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf']
      · xsep hm
      · show f' < cur
        exact Nat.lt_trans hf' hf
    ·
      have hb' : (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := not_app_of_tag htagf' hb'
      xend
      refine len_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
      · refine ⟨n + 1 + 1, f', ?_, ?_, ?_, hf'v, hlf'⟩
        · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf', numArgsS_other hvf' hna]
        · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf', appFnS_other hvf' hna]
        · show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
          rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
          omega
      · show m ⊨ _
        rw [hsp, hsaved.2.2.2.2.2] at hm
        exact hm
  ·
    have hb : (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := not_app_of_tag htagf hb
    xend
    refine len_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · refine ⟨n + 1, f, ?_, ?_, ?_, hfv, hlf⟩
      · rw [hnum, numArgsS_app hv hf, numArgsS_other hvf hna]
      · rw [hfn, appFnS_app hv hf, appFnS_other hvf hna]
      · show (s.regs.rax.toBitVec + 1#64).toNat = n + 1
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
    · show m ⊨ _
      rw [hsp, hsaved.2.2.2.2.2] at hm
      exact hm

/-- `spine_len` meets its contract, on the block form of the code. -/
theorem spine_len_meets_blocks {k : Nat} (hk : XInfixAt codeL k) :
    spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hlive, hdi⟩ := hargs
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have he32 := (live_facts hok hv).2.2.2.2
  exact (lcuts x R ra t).runs_label
    (fun | .entry => l_entry hk x R ra t
         | .loop cur n => l_loop hk x R ra t cur n he32)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hlive, hdi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

theorem spine_len_meets {k : Nat} (hk : XInfixAt code_len k) :
    spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") :=
  spine_len_meets_blocks (code_len_eq ▸ hk)

/-! ## `spine_fill`: the cut table -/

inductive FCut | entry | loop (j cur : Nat) (suf : List Handle)

/-- What holds at the loop head: `rdi` = the current node `cur` with `j` arguments left, `rdx` = `j`; the
arguments `suf` of the nodes above `cur` are in the cells `j ..` of the buffer. -/
def FillRegs (x : FillArgs) (t : MachineData) (j cur : Nat) (suf : List Handle) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec.toNat = cur ∧ s.regs.rdx.toBitVec.toNat = j ∧ s.regs.rsi.toBitVec = x.buf ∧
  1 ≤ j ∧ j + suf.length = x.k ∧ Red.numArgsS x.st cur 0 = some j ∧
  Red.appArgsAccS x.st x.e [] = Red.appArgsAccS x.st cur suf

/-- The buffer at the loop head. -/
abbrev bufAt (x : FillArgs) (j : Nat) (suf : List Handle) : List (BitVec 32) :=
  x.old.take j ++ suf.map (BitVec.ofNat 32)

def fcuts (x : FillArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab | .entry => "spine_fill" | .loop _ _ _ => "spine_fill__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        spineFillC2.args x s ∧ spineFillC2.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop j cur suf => fun s => FillRegs x t j cur suf s ∧ StoreImgOK2 x.st x.img ∧
        x.old.length = x.k ∧ x.buf.toNat + 4 * x.k ≤ 2 ^ 64 ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK s.regs.rsi.toBitVec (4 * x.k) ∧
        RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (spineFillC2.pre x t.noMem ∗ R))
    | .loop j _ suf => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ (X86WP.Heap.pointsToWords32 s.regs.rsi.toBitVec (bufAt x j suf))) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop j _ _ => fun _ => j

omit [XHost] in
/-- The buffer after the loop's store: the cell `j - 1` holds argument `a`, the suffix grows. -/
theorem bufAt_step (x : FillArgs) (j : Nat) (suf : List Handle) (a : Nat) (hj : 1 ≤ j) (hjo : j ≤ x.old.length) :
    (bufAt x j suf).set (j - 1) (BitVec.ofNat 32 a) = bufAt x (j - 1) (a :: suf) := by
  simp only [bufAt, List.map_cons]
  exact buf_step x.old _ _ hj hjo

/-- A return of `spine_fill`: what the contract's outcome asks, from the arguments and the memory. -/
theorem fill_ret {x : FillArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (args : List Handle)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hargs : Red.appArgsAccS x.st x.e [] = some args)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗
      (X86WP.Heap.pointsToWords32 x.buf (args.map (BitVec.ofNat 32)))) ∗ R)) :
    spineFillC2.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [spineFillC2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right args (SepProp.pure_intro hargs)

set_option maxHeartbeats 1000000 in
theorem f_entry {k : Nat} (hk : XInfixAt codeF k) (x : FillArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (fcuts x R ra t).Region (spineFillC2.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hlive, hdi, hsi, hdx, hnum, hol, hbuf⟩, ⟨hacc, hwr⟩, hrS⟩ := hpre
  simp only [spineFillC2, MachineData.noMem]
  rw [← hsaved.2.2.2.2.2]
  have hwr' : WrOK s.regs.rsi.toBitVec (4 * x.k) := by rw [hsi]; exact hwr
  have hall : bufAt x x.k [] = x.old := by
    simp only [bufAt, List.map_nil, List.append_nil]
    rw [← hol, List.take_length]
  xrun hk
  ·
    have hd0 : (s.regs.rdx.toBitVec == 0#64) = false := by assumption
    have hk1 : 1 ≤ x.k := by
      have : x.k ≠ 0 := by
        intro h0; rw [← hdx] at h0
        have : s.regs.rdx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
        rw [this] at hd0; exact absurd hd0 (by decide)
      omega
    xcut (.loop x.k x.e [])
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hsi, hk1, by simp, hnum, rfl⟩, hok, hol, hbuf, hacc, hwr', hrS⟩
    · rw [hall, hsi]
      xsep hm
    · show x.k < 2 ^ 64
      rw [← hdx]; exact BitVec.isLt _
  ·
    have hd0 : s.regs.rdx.toBitVec = 0#64 := by assumption
    have hk0 : x.k = 0 := by rw [← hdx, hd0]; rfl
    obtain (⟨w, hw, hna, -⟩ | ⟨-, -, -, -, h, -⟩) := numArgsS_cases hnum
    · xend
      have hres : Red.appArgsAccS x.st x.e [] = some [] := appArgsAccS_other hw hna []
      have hold : x.old = [] := List.eq_nil_of_length_eq_zero (by rw [hol, hk0])
      refine fill_ret [] (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hres ?_
      show m ⊨ _
      rw [hsp, hsaved.2.2.2.2.2, hold] at hm
      simp only [List.map_nil]
      xsep hm
    · omega

set_option maxHeartbeats 1000000 in
theorem f_loop {k : Nat} (hk : XInfixAt codeF k) (x : FillArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (j cur : Nat) (suf : List Handle) :
    (fcuts x R ra t).Region (spineFillC2.Outcome 0 x R ra t) (.loop j cur suf) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hdx, hsi, hj1, hjk, hnum, hargs⟩, hok, hol, hbuf, hacc, hwr, hrS⟩ := hpre
  obtain (⟨v, -, -, h0⟩ | ⟨f, a, hv, hf, -, hnf⟩) := numArgsS_cases hnum
  · omega
  obtain ⟨htag, ⟨hu1, hu2⟩, h1, h2, h32⟩ := live_facts hok hv
  have hu1' : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  have hu2' : x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 a := hu2
  obtain ⟨-, ha, -, -⟩ := app_kids hok.wf hv
  have hdi' : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hlen : (bufAt x j suf).length = x.k := by simp only [bufAt, List.length_append, List.length_take, List.length_map]; omega
  have hsi' : s.regs.rsi.toBitVec.toNat + 4 * x.k ≤ 2 ^ 64 := by rw [hsi]; exact hbuf
  have hdx' : s.regs.rdx.toBitVec.toNat ≤ x.k := by omega
  have hdx1 : 1 ≤ s.regs.rdx.toBitVec.toNat := by omega
  generalize hc : bufAt x j suf = cells at hmem hlen
  have hj4 : 4 * s.regs.rdx.toBitVec.toNat ≤ 2 ^ 64 := by omega
  have hidx := idx4m hdx hj1 (by omega)
  have hval : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hdi, hu2']
  have hnew : cells.set (j - 1) (BitVec.ofNat 32 a) = bufAt x (j - 1) (a :: suf) := by
    rw [← hc]; exact bufAt_step x j suf a hj1 (by omega)
  xrun hk
  ·
    have hd1 : (s.regs.rdx.toBitVec == 1#64) = false := by assumption
    have hj2 : 2 ≤ j := by
      have : j ≠ 1 := by
        intro h1'; rw [← hdx] at h1'
        have : s.regs.rdx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h1']; rfl)
        rw [this] at hd1; exact absurd hd1 (by decide)
      omega
    xcut (.loop (j - 1) f (a :: suf))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, ?_, ?_, hsi, by omega, by simp only [List.length_cons]; omega, hnf,
        hargs.trans (appArgsAccS_app hv hf suf)⟩, hok, hol, hbuf, hacc, hwr, hrS⟩
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hdi, hu1']
        exact unit_zext (by omega)
      · exact sub1_toNat hdx hj1
    · rw [hidx, hval, hnew] at hm
      xsep hm
    · show j - 1 < j
      omega
  ·
    have hd1 : s.regs.rdx.toBitVec = 1#64 := by assumption
    have hj : j = 1 := by rw [← hdx, hd1]; rfl
    subst hj
    obtain (⟨w, hw, hna, -⟩ | ⟨-, -, -, -, h, -⟩) := numArgsS_cases hnf
    · xend
      have hres : Red.appArgsAccS x.st x.e [] = some (a :: suf) := by
        rw [hargs, appArgsAccS_app hv hf, appArgsAccS_other hw hna]
      refine fill_ret (a :: suf) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hres ?_
      show m ⊨ _
      rw [hidx, hval, hnew, hsp, hsaved.2.2.2.2.2, hsi] at hm
      simp only [bufAt, Nat.sub_self, List.take_zero, List.nil_append] at hm
      xsep hm
    · omega

/-- `spine_fill` meets its contract, on the block form of the code. -/
theorem spine_fill_meets_blocks {k : Nat} (hk : XInfixAt codeF k) :
    spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (fcuts x R ra t).runs_label
    (fun | .entry => f_entry hk x R ra t
         | .loop j cur suf => f_loop hk x R ra t j cur suf)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

theorem spine_fill_meets {k : Nat} (hk : XInfixAt code_fill k) :
    spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") :=
  spine_fill_meets_blocks (code_fill_eq ▸ hk)

end ConLecheX86.F2.Prove.F5.Spine

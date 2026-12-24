-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
import ConLecheX86.Prove.F11.G4.P3SpecSF
import X86WP.Loop.Tactic
import X86WP.Heap.Words
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4.P3.FeR

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.G4.P3.ClassFeR

/-! ## The code -/

def b0 : Program := ⸨prog|
ib_class_fe_r:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq 64(%rdi), %rbx
  movl 8(%rdi), %ebp
  movq %rsi, %r12
  leaq 0(,%rbp,4), %rdi
  callq ib_alloc
  movq %rax, 0(%rsp)
  movq %rax, %r13⸩

def b1 : Program := ⸨prog|
ib_class_fe_r__loop:
  testq %rbp, %rbp
  je ib_class_fe_r__done
  movl $64, %edi
  callq ib_alloc
  movl 0(%r12), %ecx
  movl 4(%r12), %edx
  movq 8(%r12), %rsi
  movl 8(%rbx), %edi
  movl 12(%rbx), %r8d
  shlq $32, %r8
  orq %r8, %rdi
  movq $6, 0(%rax)
  movl %ecx, 8(%rax)
  movl %edx, 12(%rax)
  movq %rsi, 16(%rax)
  movq %rdi, 24(%rax)
  movq $0, 32(%rax)
  movq $0, 40(%rax)
  movq $0, 48(%rax)
  movq $0, 56(%rax)
  movl %ecx, 0(%r13)
  xorl %edi, %edi
  movq %rax, %rsi
  callq ib_crec_make
  movq %rax, %rdi
  callq ovl_push
  addq $48, %rbx
  addq $16, %r12
  addq $4, %r13
  subq $1, %rbp
  jmp ib_class_fe_r__loop⸩

def b2 : Program := ⸨prog|
ib_class_fe_r__done:
  movq 0(%rsp), %rax
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## The model: `classFeR` as a fold of pushes -/

/-- **The pushes of `classFeR.go`**, without its row list: from index `m`, every entry of `z` pushed on the
overlay in order. -/
def pushAll (p : BlockShape) : Nat → List (CValH × Nat) → EnvV → EnvV
  | _, [], fe => fe
  | m, c :: rest, fe =>
    pushAll p (m + 1) rest (fe.push (.recInfo c.1 (p.majorIdxAt m) (p.rulePrefixAt m) false []))

/-- `classFeR.go` is `pushAll` and the entries' names, appended to the rows it was given. -/
theorem go_eq (p : BlockShape) : ∀ (z : List (CValH × Nat)) (m : Nat) (fe : EnvV)
    (prevs : List (Handle × Option CInfoH)),
    classFeR.go p m z fe prevs = (pushAll p m z fe, prevs ++ z.map (fun c => (c.1.name, none)))
  | [], m, fe, prevs => by simp [classFeR.go, pushAll]
  | c :: rest, m, fe, prevs => by
    rw [show classFeR.go p m (c :: rest) fe prevs =
      classFeR.go p (m + 1) rest (fe.push (.recInfo c.1 (p.majorIdxAt m) (p.rulePrefixAt m) false []))
        (prevs ++ [(c.1.name, none)]) from rfl]
    rw [go_eq p rest (m + 1) _ _]
    simp [pushAll]

/-- The pushes of two lists in a row. -/
theorem pushAll_app (p : BlockShape) : ∀ (z1 z2 : List (CValH × Nat)) (m : Nat) (fe : EnvV),
    pushAll p m (z1 ++ z2) fe = pushAll p (m + z1.length) z2 (pushAll p m z1 fe)
  | [], z2, m, fe => by simp [pushAll]
  | c :: rest, z2, m, fe => by
    show pushAll p (m + 1) (rest ++ z2) _ = _
    rw [pushAll_app p rest z2 (m + 1) _]
    show _ = pushAll p (m + (rest.length + 1)) z2 (pushAll p (m + 1) rest _)
    rw [show m + 1 + rest.length = m + (rest.length + 1) by lia]

variable (p : BlockShape) (cvGs : List CValH) (recCls : List Nat) (fe : EnvV)

/-- **The view after the first `i` recursors have been pushed.** -/
def feI (i : Nat) : EnvV := pushAll p 0 ((cvGs.zip recCls).take i) fe

theorem feI_zero : feI p cvGs recCls fe 0 = fe := by simp [feI, pushAll]

/-- One more recursor pushed. -/
theorem feI_succ {i : Nat} (hi : i < cvGs.length) (hl : recCls.length = cvGs.length) :
    feI p cvGs recCls fe (i + 1) =
      (feI p cvGs recCls fe i).push (.recInfo cvGs[i] (p.majorIdxAt i) (p.rulePrefixAt i) false []) := by
  have hz : (cvGs.zip recCls).length = cvGs.length := by
    rw [List.length_zip, hl]; lia
  have hiz : i < (cvGs.zip recCls).length := by lia
  have ht : (cvGs.zip recCls).take (i + 1) = (cvGs.zip recCls).take i ++ [(cvGs.zip recCls)[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hiz]; rfl
  have hg : (cvGs.zip recCls)[i].1 = cvGs[i] := by
    rw [List.getElem_zip]
  have hlen : ((cvGs.zip recCls).take i).length = i := by
    rw [List.length_take]; lia
  rw [feI, feI, ht, pushAll_app, hlen]
  show pushAll p (0 + i) [_] _ = _
  rw [show (0 : Nat) + i = i from Nat.zero_add i]
  show (pushAll p 0 ((cvGs.zip recCls).take i) fe).push
    (.recInfo (cvGs.zip recCls)[i].1 (p.majorIdxAt i) (p.rulePrefixAt i) false []) = _
  rw [hg]

omit p fe in
/-- The displaced rows of the zip are the constants' names. -/
theorem zip_names : ∀ (cv : List CValH) (rc : List Nat), rc.length = cv.length →
    (cv.zip rc).map (fun c => ((c.1.name : Handle), (none : Option CInfoH))) =
      cv.map (fun c => ((c.name : Handle), (none : Option CInfoH)))
  | [], [], _ => rfl
  | c :: cs, r :: rs, h => by
    have ih := zip_names cs rs (by simpa using h)
    simp only [List.zip_cons_cons, List.map_cons, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **`classFeR` in the loop's form**: the view after every recursor is pushed, and the displaced rows are the
recursors' names with no previous row. -/
theorem classFeR_eq (hl : recCls.length = cvGs.length) :
    classFeR p cvGs recCls fe =
      (feI p cvGs recCls fe cvGs.length, cvGs.map (fun cv => (cv.name, none))) := by
  have hz : (cvGs.zip recCls).length = cvGs.length := by rw [List.length_zip, hl]; lia
  have e : classFeR p cvGs recCls fe = classFeR.go p 0 (cvGs.zip recCls) fe [] := rfl
  rw [e, go_eq]
  have ht : (cvGs.zip recCls).take cvGs.length = cvGs.zip recCls := by
    rw [List.take_of_length_le (by lia)]
  refine Prod.ext ?_ ?_
  · show pushAll p 0 (cvGs.zip recCls) fe = _
    rw [feI, ht]
  · show [] ++ (cvGs.zip recCls).map (fun c => (c.1.name, none)) = cvGs.map (fun cv => (cv.name, none))
    rw [List.nil_append, zip_names cvGs recCls hl]

/-! ## Memory lemmas -/

section Mem

variable [XHost]

omit [XHost] in
theorem mr8 (a : BitVec 64) (k : Nat) (hk : 8 * (k + 1) ≤ 2 ^ 64) :
    memRegion a (8 * (k + 1)) = memRegion a 8 ∗ memRegion (a + BitVec.ofNat 64 8) (8 * k) := by
  rw [show 8 * (k + 1) = 8 + 8 * k by lia, memRegion_split a 8 (8 * k) (by lia)]

/-- The word two 32-bit halves make. -/
def w32 (lo hi : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (lo.toNat + 2 ^ 32 * hi.toNat)

omit [XHost] in
theorem w32_toNat (lo hi : BitVec 32) : (w32 lo hi).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  have h1 := lo.isLt
  have h2 := hi.isLt
  rw [w32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]

omit [XHost] in
theorem w32_lo (lo hi : BitVec 32) : (w32 lo hi).extractLsb' 0 32 = lo := by
  apply BitVec.eq_of_toNat_eq
  have h1 := lo.isLt
  have h2 := hi.isLt
  simp only [BitVec.extractLsb'_toNat, w32_toNat, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
theorem w32_hi (lo hi : BitVec 32) : (w32 lo hi).extractLsb' 32 32 = hi := by
  apply BitVec.eq_of_toNat_eq
  have h1 := lo.isLt
  have h2 := hi.isLt
  simp only [BitVec.extractLsb'_toNat, w32_toNat, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
/-- **Two 32-bit cells in a row are one word.** -/
theorem pts32_pair (a : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) = (a ↦₆₄ w32 lo hi) := by
  rw [pointsTo64_halves a (w32 lo hi), w32_lo, w32_hi]

omit [XHost] in
/-- **The stack area at a frame of five pushed words** (`ib_class_fe_r`: four registers and the slot of `L`). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 48 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 48#64).toNat - lo.toNat)))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 48) h]
  rw [show (48 : Nat) = 8 * (5 + 1) from rfl, mr8 _ 5 (by decide), mr8 _ 4 (by decide),
    mr8 _ 3 (by decide), mr8 _ 2 (by decide), mr8 _ 1 (by decide), show 8 * 1 = 8 from rfl]
  have e0 : r - BitVec.ofNat 64 (8 * (5 + 1)) = r - 48#64 := rfl
  have e1 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r.toNat - 8 * (5 + 1) - lo.toNat = (r - 48#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e1, e2, e3, e4, e5, e9]
  simp only [sepConj_assoc]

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

end Mem

/-! ## The room, the records read, the list written -/

section Room

variable [XHost]

omit [XHost] in
/-- A request that fits under the limit fits after rounding, because the room's ends are 8-aligned. -/
theorem round8_le {m d : Nat} (h : m ≤ d) (hd : d % 8 = 0) : round8 m ≤ d := by
  unfold round8; lia

omit [XHost] in
theorem roomOK_alloc {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by lia), Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; lia
  · have := h.le2; lia
  · have := h.al_top; lia

omit [XHost] in
/-- The words before `2 j` and the words from `2 j` on, at the `j`-th 16-byte entry, are the whole list. -/
theorem cv_join (b : BitVec 64) (cw : List (BitVec 64)) (j : Nat) (h : 2 * j ≤ cw.length) :
    ((b ↦₆₄ᵣ* cw.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* cw.drop (2 * j))) = (b ↦₆₄ᵣ* cw) := by
  rw [ConLecheX86.Prove.F11.wordsRO_split b cw (2 * j), List.length_take, Nat.min_eq_left h,
    show 8 * (2 * j) = 16 * j by lia]

omit [XHost] in
/-- One 16-byte entry moves from the rest to the done part. -/
theorem cv_step (b : BitVec 64) (cw : List (BitVec 64)) (j : Nat) (h : 2 * j + 2 ≤ cw.length) :
    ((b ↦₆₄ᵣ* cw.take (2 * j)) ∗ ((b + BitVec.ofNat 64 (16 * j)) ↦₆₄ᵣ* cw.drop (2 * j))) =
      ((b ↦₆₄ᵣ* cw.take (2 * (j + 1))) ∗
        ((b + BitVec.ofNat 64 (16 * j) + 16#64) ↦₆₄ᵣ* cw.drop (2 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (16 * j) + 16#64 = b + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [e, cv_join b cw j (by lia), cv_join b cw (j + 1) (by lia)]

omit [XHost] in
/-- **One handle more in the list written in the room.** -/
theorem iblist_step (a : BitVec 64) (vs : List (BitVec 32)) (j : Nat) (hj : j < vs.length) :
    ConLecheX86.Prove.F11.IbList a (vs.take (j + 1)) =
      ConLecheX86.Prove.F11.IbList a (vs.take j) ∗ ((a + BitVec.ofNat 64 (4 * j)) ↦₃₂ vs[j]) := by
  have ht : vs.take (j + 1) = vs.take j ++ [vs[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have hl : (vs.take j).length = j := by rw [List.length_take]; lia
  show X86WP.Heap.pointsToWords32 a (vs.take (j + 1)) = _
  rw [ht, WordList.words32_append, hl]
  congr 1
  simp only [X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, sepConj_emp]

/-- **The handles the text writes into the list**: the low half of each CVG entry's first word. -/
def vsOf (x : ClassFeR.Args) : List (BitVec 32) :=
  (List.range x.cvGs.length).map (fun m => lo32 x.cvw (2 * m))

omit [XHost] in
theorem vsOf_length (x : ClassFeR.Args) : (vsOf x).length = x.cvGs.length := by
  simp [vsOf]

omit [XHost] in
theorem vsOf_get (x : ClassFeR.Args) {m : Nat} (hm : m < x.cvGs.length) :
    (vsOf x)[m]'(by rw [vsOf_length]; exact hm) = lo32 x.cvw (2 * m) := by
  simp [vsOf]

end Room

/-! ## A name handle that decodes is a NAME node (what `ovl_push` asks of the pushed constant) -/

theorem node_of_liveNm {st : Store} {n : Handle} (h : ConLecheX86.Prove.F11.Leaf.LiveNm st n) :
    ∃ v, st.node? n = some (.n v) := by
  unfold ConLecheX86.Prove.F11.Leaf.LiveNm at h
  cases hv : st.viewN? n with
  | none =>
    rw [Store.decodeN.eq_def, hv] at h
    simp at h
  | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewN hv⟩

end ConLecheX86.Prove.F11.G4.P3.FeR

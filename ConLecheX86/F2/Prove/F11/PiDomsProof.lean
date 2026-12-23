import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.F9.Words32RO
import ConLecheX86.M1.LinkBase
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_cons words32RO_split)

namespace ConLecheX86.F2.Prove.F11.G4.PiDomsProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4T.ACallees (PdArgs PdArgs.regs pdRes pdOut)
open ConLecheX86.F2.Prove.F11.G4T.ACallees (piDomsC)

/-! ## The code -/

def b0 : Program := ⸨prog|
ib_target_pi_doms_with:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movq %rsi, %rbp
  movl %edx, %r12d
  movq 944(%r14), %rax
  movq %rax, 0(%rsp)
  leaq 0(,%rsi,4), %rdi
  callq ib_alloc
  movq %rax, 8(%rsp)
  movq %rax, %r13⸩

def b1 : Program := ⸨prog|
ib_target_pi_doms_with__loop:
  testq %rbp, %rbp
  je ib_target_pi_doms_with__some
  movzbl 0(%r15,%r12,4), %eax
  cmpl $7, %eax
  jne ib_target_pi_doms_with__none
  movl 4(%r15,%r12,4), %eax
  movl 8(%r15,%r12,4), %edi
  movl 0(%rbx), %esi
  movl %eax, 0(%r13)
  xorl %edx, %edx
  callq inst1_m
  movl %eax, %r12d
  addq $4, %rbx
  addq $4, %r13
  subq $1, %rbp
  jmp ib_target_pi_doms_with__loop⸩

def b2 : Program := ⸨prog|
ib_target_pi_doms_with__some:
  movl $1, %eax
  movq 8(%rsp), %rdx
  jmp ib_target_pi_doms_with__ret⸩

def b3 : Program := ⸨prog|
ib_target_pi_doms_with__none:
  movq 0(%rsp), %rax
  movq %rax, 944(%r14)
  xorl %eax, %eax
  xorl %edx, %edx⸩

def b4 : Program := ⸨prog|
ib_target_pi_doms_with__ret:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_target_pi_doms_with := by rfl

/-! ## The model: `targetPiDomsWith` one binder at a time -/

/-- An E_PI node at `e`: the domain is taken, the rest runs on `instantiate1Fast b x 0`'s answer. -/
theorem tpd_pi {σ : Type} [IndCtx σ] {x : Handle} {xs : List Handle} {e d b e' : Handle} {s s1 s2 : σ}
    {r : Option (List Handle)} (hv : (IndCtx.store s).viewE? e = some (.forallE d b))
    (hi : instantiate1FastF2 coreWalkFuel b x 0 s = .ok (e', s1))
    (hr : targetPiDomsWithF2 xs e' s1 = .ok (r, s2)) :
    targetPiDomsWithF2 (x :: xs) e s = .ok (r.map (d :: ·), s2) := by
  rw [targetPiDomsWithF2]
  simp only [bind, StateT.bind, ConLecheX86.Model.Ind.tagOf, ConLecheX86.Model.Ind.viewBind,
    ConLecheX86.Model.Ind.getStore, Pure.pure, StateT.pure, get, getThe, MonadStateOf.get,
    StateT.get, hv, Except.pure, Except.bind]
  simp only [beq_self_eq_true, ite_true, bind, StateT.bind, Pure.pure, StateT.pure, StateT.get, hv, Except.pure,
    Except.bind, hi, hr]
  cases r <;> rfl

/-- Another node at `e`: none, the state as it was. -/
theorem tpd_not_pi {σ : Type} [IndCtx σ] {x : Handle} {xs : List Handle} {e : Handle} {s : σ} {v : NodeE}
    (hv : (IndCtx.store s).viewE? e = some v) (hn : ∀ d b, v ≠ .forallE d b) :
    targetPiDomsWithF2 (x :: xs) e s = .ok (none, s) := by
  rw [targetPiDomsWithF2]
  cases v <;> simp only [bind, StateT.bind, ConLecheX86.Model.Ind.tagOf, ConLecheX86.Model.Ind.viewBind,
    ConLecheX86.Model.Ind.getStore, Pure.pure, StateT.pure, get, getThe,
    MonadStateOf.get, StateT.get, hv, Except.bind, Except.pure] <;> first | rfl | exact absurd rfl (hn _ _)

/-- The tag byte of an expression node is 7 exactly for an E_PI node. -/
theorem tag7_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 7 ↔ ∃ d b, v = .forallE d b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-- The prefix step: the answer from `x :: xs` is `d ::` the answer of the rest. -/
theorem map_snoc (r : Option (List Handle)) (ds : List Handle) (d : Handle) :
    (r.map (d :: ·)).map (ds ++ ·) = r.map ((ds ++ [d]) ++ ·) := by
  cases r <;> simp

/-- What the loop has done after the domains `ds`: every run of the model on the rest of the list from the current
term `ej` and state `σj` is a run of the whole model from the entry, its answer behind `ds`. -/
def Run {σ : Type} [IndCtx σ] (xs : List Handle) (e : Handle) (s : σ) (ds : List Handle) (ej : Handle) (sj : σ) :
    Prop :=
  ∀ r s', targetPiDomsWithF2 (xs.drop ds.length) ej sj = .ok (r, s') →
    targetPiDomsWithF2 xs e s = .ok (r.map (ds ++ ·), s')

theorem Run.zero {σ : Type} [IndCtx σ] (xs : List Handle) (e : Handle) (s : σ) : Run xs e s [] e s := by
  intro r s' h
  have e1 : r.map (([] : List Handle) ++ ·) = r := by cases r <;> simp
  rw [e1]; simpa using h

theorem Run.step {σ : Type} [IndCtx σ] {xs : List Handle} {e : Handle} {s : σ} {ds : List Handle} {ej d b e' : Handle}
    {sj s1 : σ} (hj : ds.length < xs.length) (hrun : Run xs e s ds ej sj)
    (hv : (IndCtx.store sj).viewE? ej = some (.forallE d b))
    (hi : instantiate1FastF2 coreWalkFuel b xs[ds.length] 0 sj = .ok (e', s1)) :
    Run xs e s (ds ++ [d]) e' s1 := by
  intro r s' h
  rw [List.length_append, List.length_singleton] at h
  have hd : xs.drop ds.length = xs[ds.length] :: xs.drop (ds.length + 1) := List.drop_eq_getElem_cons hj
  have h2 := hrun (r.map (d :: ·)) s' (by rw [hd]; exact tpd_pi hv hi h)
  rw [h2, map_snoc]

theorem Run.none {σ : Type} [IndCtx σ] {xs : List Handle} {e : Handle} {s : σ} {ds : List Handle} {ej : Handle}
    {sj : σ} {v : NodeE} (hj : ds.length < xs.length) (hrun : Run xs e s ds ej sj)
    (hv : (IndCtx.store sj).viewE? ej = some v) (hn : ∀ d b, v ≠ .forallE d b) :
    targetPiDomsWithF2 xs e s = .ok (Option.none, sj) := by
  have hd : xs.drop ds.length = xs[ds.length] :: xs.drop (ds.length + 1) := List.drop_eq_getElem_cons hj
  exact hrun Option.none sj (by rw [hd]; exact tpd_not_pi hv hn)

theorem Run.last {σ : Type} [IndCtx σ] {xs : List Handle} {e : Handle} {s : σ} {ds : List Handle} {ej : Handle}
    {sj : σ} (hn : ds.length = xs.length) (hrun : Run xs e s ds ej sj) :
    targetPiDomsWithF2 xs e s = .ok (some ds, sj) := by
  have := hrun (some []) sj (by rw [hn, List.drop_length]; rfl)
  simpa using this

/-! ## Reading an E_PI node -/

theorem pd_viewE_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) : (st.viewE? c).isSome := by
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

theorem pd_opt2_isSome_iff {α β γ : Type} (f : α → β → γ) (a : Option α) (b : Option β) :
    (opt2 f a b).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [opt2]

/-- The two children of a live E_PI node are live. -/
theorem pi_kids {st : Store} (hwf : st.WF) {h d b : Handle} (hv : st.viewE? h = some (.forallE d b)) :
    LiveE st d ∧ LiveE st b := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  have hfa : (st.decodeE d).isSome ∧ (st.decodeE b).isSome := (pd_opt2_isSome_iff _ _ _).1 hd
  exact ⟨pd_viewE_of_decodeE hfa.1, pd_viewE_of_decodeE hfa.2⟩

/-- Units 1 and 2 of a live E_PI node: the domain and the body. -/
theorem pi_word1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h d b : Handle}
    (hv : st.viewE? h = some (.forallE d b)) :
    img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 d ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 b ∧
      LiveE st d ∧ LiveE st b ∧ d < 2 ^ 32 ∧ b < 2 ^ 32 := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hf := (hok.arena.node h ent he).2
  rw [hn] at hf
  obtain ⟨e1, e2⟩ : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 d ∧
      img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 b := hf
  obtain ⟨ld, lb⟩ := pi_kids hok.wf hv
  exact ⟨e1, e2, ld, lb, ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 ld, ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 lb⟩

/-! ## W_IB lists, the room, the frame -/

theorem pts32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem words32_memRegion : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by
    rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | v :: vs, a, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 (4 * vs.length) (by simp only [List.length_cons] at h; omega)]
    exact SepProp.sepConj_mono (pts32_memRegion a v)
      (words32_memRegion vs (a + 4#64) (by simp only [List.length_cons] at h; omega))

/-- A W_IB list with one more cell at its end. -/
theorem iblist_snoc (top : BitVec 64) (ds : List Handle) (d : Handle) :
    IbList top ((ds ++ [d]).map (BitVec.ofNat 32)) =
      (IbList top (ds.map (BitVec.ofNat 32)) ∗ ((top + BitVec.ofNat 64 (4 * ds.length)) ↦₃₂ BitVec.ofNat 32 d)) := by
  rw [List.map_append, List.map_cons, List.map_nil, IbList, X86WP.Heap.WordList.words32_append, List.length_map,
    X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, SepProp.sepConj_emp]

theorem round8_ge (n : Nat) : n ≤ round8 n := by unfold round8; omega

theorem round8_mod (n : Nat) : round8 n % 8 = 0 := by unfold round8; omega

theorem round8_le {a m : Nat} (h : a ≤ m) (hm : m % 8 = 0) : round8 a ≤ m := by unfold round8; omega

/-- A W_IB list owns its bytes. -/
theorem iblist_region (top : BitVec 64) (ds : List Handle) (h : 4 * ds.length ≤ 2 ^ 64) :
    IbList top (ds.map (BitVec.ofNat 32)) ⊢ memRegion top (4 * ds.length) := by
  have := words32_memRegion (ds.map (BitVec.ofNat 32)) top (by rw [List.length_map]; omega)
  rwa [List.length_map] at this

theorem room_split {top lim : BitVec 64} {j n : Nat} (hj : j ≤ n) (hr : top.toNat + round8 (4 * n) ≤ lim.toNat) :
    memRegion top (lim.toNat - top.toNat) = (memRegion top (4 * j) ∗
      (memRegion (top + BitVec.ofNat 64 (4 * j)) (4 * n - 4 * j) ∗
        (memRegion (top + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ∗
          memRegion (top + BitVec.ofNat 64 (round8 (4 * n)))
            (lim.toNat - (top + BitVec.ofNat 64 (round8 (4 * n))).toNat)))) := by
  have hL := lim.isLt
  have h4 := round8_ge (4 * n)
  have e1 : (top + BitVec.ofNat 64 (round8 (4 * n))).toNat = top.toNat + round8 (4 * n) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : top + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (4 * n - 4 * j) = top + BitVec.ofNat 64 (4 * n) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  have e3 : top + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (round8 (4 * n) - 4 * n) =
      top + BitVec.ofNat 64 (round8 (4 * n)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  have e0 : top + BitVec.ofNat 64 (4 * j) = top + BitVec.ofNat 64 (4 * j) := rfl
  rw [e1, show lim.toNat - top.toNat = 4 * j + ((4 * n - 4 * j) + ((round8 (4 * n) - 4 * n) +
      (lim.toNat - (top.toNat + round8 (4 * n))))) by omega,
    memRegion_split top _ _ (by omega), memRegion_split _ (4 * n - 4 * j) _ (by omega), e2,
    memRegion_split _ (round8 (4 * n) - 4 * n) _ (by omega), e3]

theorem sub_lit {r : BitVec 64} {a b c : Nat} (h : a = b + c) (_ha : a < 2 ^ 64) :
    r - BitVec.ofNat 64 a + BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The stack area of the entry `[lo, r)` is the frame's seven words (the four saved registers, the pad, the two
words of the saved top) beside the area below the frame. -/
theorem frame56 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  have e56 : (r - 56#64).toNat = r.toNat - 56 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have s1 := memRegion_split (r - 56#64) 8 48 (by omega)
  have s2 := memRegion_split (r - 48#64) 8 40 (by omega)
  have s3 := memRegion_split (r - 40#64) 8 32 (by omega)
  have s4 := memRegion_split (r - 32#64) 8 24 (by omega)
  have s5 := memRegion_split (r - 24#64) 8 16 (by omega)
  have s6 := memRegion_split (r - 16#64) 8 8 (by omega)
  have a1 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := sub_lit (by decide) (by decide)
  have a2 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := sub_lit (by decide) (by decide)
  have a3 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := sub_lit (by decide) (by decide)
  have a4 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := sub_lit (by decide) (by decide)
  have a5 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := sub_lit (by decide) (by decide)
  have a6 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := sub_lit (by decide) (by decide)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4 s5 s6
  rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5; rw [a6] at s6
  rw [memRegion_split_below (n := 56) h, e56]
  show memRegion (r - 56#64) 56 ∗ _ = _
  rw [s1, s2, s3, s4, s5, s6]
  simp only [sepConj_assoc]

/-- The lent list's cells, with their facts, are its read-only view. -/
theorem hsRO_intro [XHost] {a : BitVec 64} {ws : List (BitVec 32)} {hs : List Handle} (h1 : ws.map BitVec.toNat = hs)
    (h2 : RdOK a (4 * ws.length)) : (a ↦₃₂ᵣ* ws) ⊢ HsRO a hs :=
  Entails.sepExists_right ws (pure_intro ⟨h1, h2⟩)

theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_pureL [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- The reduction state's cells besides the arena words. -/
def KRestP (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

/-- The arena units at the region's base register. -/
theorem kcells_at (V : ConLecheX86.F2.Prove.F7.KView) {S B B' : BitVec 64} (x : ConLecheX86.F2.Prove.F7.KImg V)
    (h : B' = B) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (X86WP.Heap.pointsToWords32 B' x.img.us) ∗ KRestP V S B x := by
  subst h; simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRestP, sepConj_assoc]

/-- The room's three words at the region's state-block register. -/
theorem room_at {S S' base top lim : BitVec 64} (h : S' = S) :
    IbRoom S base top lim = (((S' + 936#64) ↦₆₄ base) ∗ ((S' + 944#64) ↦₆₄ top) ∗ ((S' + 952#64) ↦₆₄ lim) ∗
      memRegion top (lim.toNat - top.toNat)) := by
  subst h; rfl

/-- `absorb_to2 h`: a give-up's memory `anyHeap ∗ F` with `F` the caller's frame behind some parts (`any_absorb`). -/
syntax "absorb_to2 " ident : tactic
macro_rules
  | `(tactic| absorb_to2 $h) => `(tactic|
      (have h0 := $h
       repeat (first | exact h0 | replace h0 := any_absorb h0)))

/-! ## The cut table -/

variable (T : TierI)

inductive Cut where
  | entry
  | loop (ds : List Handle) (ej : Handle) (σj : RState) (xj : KImg T.V) (φj : Nat) (src : List (BitVec 32))

variable [XHost]

/-- The model's facts at the loop head. -/
structure LoopOK (x : IArgs T PdArgs) (ds : List Handle) (ej : Handle) (σj : RState) (xj : KImg T.V) (φj : Nat) :
    Prop where
  run : @Run RState T.I x.a.xs x.a.e x.σ ds ej σj
  le : ds.length ≤ x.a.xs.length
  rep : KRep T.V x.fe xj σj
  geo : KGeom T.V x.x xj
  ext : x.σ.store.Ext σj.store
  φle : φj ≤ x.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σj.store x.x.img xj.img
  live : ∀ d ∈ ds, LiveE σj.store d
  cur : LiveE σj.store ej

/-- The registers at the loop head (`t` the entry's state). -/
def LoopRegs (x : IArgs T PdArgs) (t s : MachineData) (ds : List Handle) (ej : Handle) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.regs.rbx.toBitVec = x.a.xa + BitVec.ofNat 64 (4 * ds.length) ∧
    s.regs.rbp.toBitVec.toNat = x.a.xs.length - ds.length ∧ s.regs.r12.toBitVec.toNat = ej ∧
    s.regs.r13.toBitVec = x.rt + BitVec.ofNat 64 (4 * ds.length) ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def LoopMem (x : IArgs T PdArgs) (t : MachineData) (ra : Int64) (R : SepProp) (ds : List Handle) (xj : KImg T.V)
    (φj : Nat) (src : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
    ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗
      IbRoom x.S x.rb (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))) x.rl ∗
      (x.a.xa ↦₃₂ᵣ* src) ∗ IbList x.rt (ds.map (BitVec.ofNat 32)) ∗
      memRegion (x.rt + BitVec.ofNat 64 (4 * ds.length)) (4 * x.a.xs.length - 4 * ds.length) ∗
      memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.xs.length)) (round8 (4 * x.a.xs.length) - 4 * x.a.xs.length) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗
      ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ x.rt) ∗ ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ x.rt) ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 56#64).toNat - x.lo.toNat)) ∗ R)

/-- What the loop keeps of the entry's facts. -/
structure LoopFix (nd : Nat) (x : IArgs T PdArgs) (t : MachineData) (src : List (BitVec 32)) : Prop where
  S : t.regs.r14.toBitVec = x.S
  B : t.regs.r15.toBitVec = x.B
  live : ∀ h ∈ x.a.xs, LiveE x.σ.store h
  srcEq : src.map BitVec.toNat = x.a.xs
  rdsrc : RdOK x.a.xa (4 * src.length)
  n62 : 4 * x.a.xs.length < 2 ^ 62
  top : x.φ ≤ fuelTop
  slack : x.lo.toNat + cStackSlack ≤ x.lim.toNat
  need : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat
  room : IbRoomOK x.rb x.rt x.rl
  room' : x.rt.toNat + round8 (4 * x.a.xs.length) ≤ x.rl.toNat
  acc : KAcc T.V x.S x.B x.x
  racc : IbRoomAcc x.S x.rt x.rl
  area : StackArea x.lo t.regs.rsp.toBitVec
  al : t.regs.rsp.toBitVec.toNat % 16 = 8

def cuts (nd : Nat) (x : IArgs T PdArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_target_pi_doms_with"
    | .loop .. => "ib_target_pi_doms_with__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (piDomsC T nd).args x s ∧ (piDomsC T nd).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .loop ds ej σj xj φj src => fun s => LoopRegs T x t s ds ej ∧ LoopOK T x ds ej σj xj φj ∧ LoopFix T nd x t src
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((piDomsC T nd).pre x t.noMem ∗ R))
    | .loop ds _ _ xj φj src => fun _ => SepProp.Satisfies (LoopMem T x t ra R ds xj φj src)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop ds .. => fun _ => x.a.xs.length - ds.length

/-! ## The entry -/

omit [XHost] in
theorem callEntry_regs_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem callEntry_regs_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem pre_eq (nd : Nat) (x : IArgs T PdArgs) (t : MachineData) :
    (piDomsC T nd).pre x t = (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ HsRO x.a.xa x.a.xs ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) :=
  rfl

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {nd : Nat} (hnd : 64 ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T PdArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((piDomsC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, -⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hle, hlive, h62⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  rw [pre_eq]
  unfold HsRO
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm]
  refine wpS_sepExists fun ws => wpS_pureL fun ⟨hws1, hws2⟩ => ?_
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 64) (by omega)
  have h56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat := by omega
  have hra0 := hra
  rw [← hsp', frame56 (by omega), memRegion_split_below h8, room_at h14]
  rw [← h14] at hra
  have h944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := hra.2.1
  xnormt
  xrun hk
  have hsaved' := hsaved
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := hsaved'
  have hrdi : (s.regs.rsi.toBitVec * 4#64).toNat = 4 * x.a.xs.length := by
    rw [BitVec.toNat_mul, hsi]; simp only [BitVec.toNat_ofNat]; omega
  have hst : StackAt 0 (s.regs.rsp.toBitVec - BitVec.ofNat 64 64) :=
    (harea.below (n := 64) (by omega)).guard (slack := 0) (by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have e64 : s.regs.rsp.toBitVec - 56#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 64 := by
    rw [BitVec.sub_sub]; rfl
  xcallHe ha with (⟨x.rb, x.rt, x.rl⟩ : AllocArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, IbRoom, callEntry_regs_r14, memRegion_zero, emp_sepConj]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; rw [h56]; omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    show IbRoomAcc (callEntry _ 0).noMem.regs.r14.toBitVec x.rt x.rl
    rw [F7.callEntry_r14]; exact hra
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8)
    rw [e64]; exact hst
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h140
    · rw [F7.callEntry_r15]; exact h150
    · absorb_to2 hm'
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = x.rt := hres1.1
    simp only [ibAllocC, callEntry_regs_r14, callEntry_regs_rdi, memRegion_zero, emp_sepConj]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm]
    refine wpS_pureL fun ⟨hle4, _⟩ => ?_
    xnormt
    xrun hk
    have hle' : 4 * x.a.xs.length ≤ x.rl.toNat - x.rt.toNat := by rw [← hrdi]; exact hle4
    have hal8 : (x.rl.toNat - x.rt.toNat) % 8 = 0 := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2; omega
    have hroom' : x.rt.toNat + round8 (4 * x.a.xs.length) ≤ x.rl.toNat := by
      have := round8_le hle' hal8; have := hroom.le2; omega
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrl := x.rl.isLt
    have he32 : x.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hle
    xcut (.loop [] x.a.e x.σ x.x x.φ ws)
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_, h140, h150, rfl, hkept⟩,
        ⟨@Run.zero RState T.I _ _ _, Nat.zero_le _, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
          Nat.le_refl _, fun _ _ _ => rfl, fun _ hh => by simp at hh, hle⟩,
        ⟨by rw [← h140]; exact h14, by rw [← h150]; exact h15, hlive, hws1, hws2, h62, hφ, hlim,
          hsp' ▸ hneed', hroom, hroom', hka, hra0, hsp' ▸ harea, hsp' ▸ hal⟩⟩
      · show s.regs.rsp.toBitVec - 56#64 = t.regs.rsp.toBitVec - 56#64
        rw [hsp']
      · show s.regs.rdi.toBitVec = _
        rw [hdi, List.length_nil, Nat.mul_zero]; simp
      · show s.regs.rsi.toBitVec.toNat = _
        rw [hsi, List.length_nil, Nat.sub_zero]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = _
        exact zx32 hdx he32
      · show s1.regs.rax.toBitVec = _
        rw [hrax1, List.length_nil, Nat.mul_zero]; simp
    · rw [hrdi] at hm
      have hsplit : memRegion x.rt (round8 (4 * x.a.xs.length)) = memRegion x.rt (4 * x.a.xs.length) ∗
          memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.xs.length)) (round8 (4 * x.a.xs.length) - 4 * x.a.xs.length) := by
        rw [← memRegion_split _ _ _ (by omega)]; congr 1; omega
      rw [hsplit, hrax1] at hm
      simp only [LoopMem, List.map_nil, List.length_nil, Nat.mul_zero, Nat.sub_zero, IbList,
        X86WP.Heap.pointsToWords32_nil, emp_sepConj, memRegion_zero]
      rw [← hsp', ← h130, ← h120, ← hbp0, ← hbx0, memRegion_split_below h8, room_at h14]
      simp only [IbRoom] at hm
      xnormt
      xsep hm
    · rw [List.length_nil, Nat.sub_zero]; omega

/-! ## The loop -/

set_option maxHeartbeats 8000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) {nd dI : Nat} (hnd : 64 + dI ≤ nd)
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (x : IArgs T PdArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ds : List Handle) (ej : Handle)
    (σj : RState) (xj : KImg T.V) (φj : Nat) (src : List (BitVec 32)) :
    (cuts T nd x R ra t).Region ((piDomsC T nd).Outcome 0 x R ra t) (.loop ds ej σj xj φj src) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hok, hfix⟩ := hpre
  have hsrcl : src.length = x.a.xs.length := by rw [← hfix.srcEq, List.length_map]
  have hvle := hok.le
  have hneed := hfix.need
  have htl := t.regs.rsp.toBitVec.isLt
  have h56 : (t.regs.rsp.toBitVec - 56#64).toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by rw [hsp, h56]
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have ht56 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hacc := hfix.acc.of_geom hok.geo
  have hBw : WrOK s.regs.r15.toBitVec (4 * xj.img.us.length) := hB' ▸ hacc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (σj.store.viewE? ej).isSome = true from hok.cur)
  have hsp3 : ej + 3 ≤ xj.img.us.length := viewE_span hok.rep.1 hv
  have hr12 : s.regs.r12.toBitVec.toNat + 3 ≤ xj.img.us.length := by rw [h12]; exact hsp3
  have h944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := hS' ▸ hfix.racc.2.1
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 56) (by omega)
  have e56 : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := hsp.symm
  rw [e56] at hsr hsw
  have hwf := hok.rep.1.wf
  simp only [LoopMem]
  rw [kcells_at T.V xj hB', room_at hS', ht56]
  xnormt
  xrun hk
  case h.hf.h.h.hf.h.h =>
    rename_i hne h7
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : ds.length < x.a.xs.length := by omega
    have hj : ds.length < src.length := by omega
    have htag : (BitVec.setWidth 8 (xj.img.us.getD ej 0#32)).toNat = ConLecheX86.Prove.Store.tagOf (.e v) :=
      viewE_tag8 hok.rep.1 hv
    have h7' : (BitVec.setWidth 8 (xj.img.us.getD ej 0#32)).toNat = 7 := by
      rw [← h12]
      have := congrArg BitVec.toNat h7
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
      omega
    rw [h7'] at htag
    obtain ⟨d, b, rfl⟩ := (tag7_iff v).1 htag.symm
    obtain ⟨hw1lo, hw1hi, hld, hlb, hd32, hb32⟩ := pi_word1 hok.rep.1 hv
    have hsrcj : (src.getD ds.length 0#32).toNat = x.a.xs[ds.length] := by
      have e1 : x.a.xs[ds.length] = (src.map BitVec.toNat)[ds.length]'(by rw [List.length_map]; omega) := by
        simp only [hfix.srcEq]
      rw [e1, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hcell : x.a.xa + BitVec.ofNat 64 ds.length * 4#64 = s.regs.rbx.toBitVec := by
      rw [ConLecheX86.Prove.F9.ofNat_mul4, hbx]
    have hrd : RdOK s.regs.rbx.toBitVec 4 := by
      rw [hbx]; exact hfix.rdsrc.sub _ _ (by omega)
    have hroom' := hfix.room'
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrl := x.rl.isLt
    have hwr : WrOK s.regs.r13.toBitVec 4 := by
      rw [h13]; exact hfix.racc.2.2.2.sub _ _ (by omega)
    have hsplit : memRegion (x.rt + BitVec.ofNat 64 (4 * ds.length)) (4 * x.a.xs.length - 4 * ds.length) =
        memRegion (x.rt + BitVec.ofNat 64 (4 * ds.length)) 4 ∗
          memRegion (x.rt + BitVec.ofNat 64 (4 * ds.length) + BitVec.ofNat 64 4)
            (4 * x.a.xs.length - 4 * ds.length - 4) := by
      rw [← memRegion_split _ 4 _ (by omega)]; congr 1; omega
    rw [words32RO_split x.a.xa src ds.length hj, hcell, hsplit, ← h13]
    xrun hk
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := hfix.area.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
        rw [hsp, BitVec.sub_sub]; rfl] at this
    xcallK hi with (⟨x.S, x.B, x.fe, xj, σj, φj, false, x.lo, x.lim,
        ⟨b, x.a.xs[ds.length], 0⟩⟩ : KArgs T.V HHN) (frame := F1)
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      rw [kcells_at T.V xj hB']
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; exact hS'
    case h15 => show s.regs.r15.toBitVec = x.B; exact hB'
    case hregs =>
      refine ⟨?_, ?_, rfl, hlb, (hfix.live _ (List.getElem_mem hlt)).ext hok.ext⟩
      · show (BitVec.setWidth 64 (xj.img.us.getD (s.regs.r12.toBitVec.toNat + 2) 0#32)).toNat = b
        rw [h12, hw1hi, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb32,
          Nat.mod_eq_of_lt (Nat.lt_trans hb32 (by decide))]
      · show (BitVec.setWidth 64 (src.getD ds.length 0#32)).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hsrcj
    case hrep => exact hok.rep
    case hn => exact Nat.le_trans hok.φle hfix.top
    case htop => exact Nat.le_trans hok.φle hfix.top
    case hlo => exact hfix.slack
    case hneed => show x.lo.toNat + dI + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; have := hfix.al; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · absorb_to2 hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hrax, hlv1⟩ := hres1
      have hrax' : s1.regs.rax.toBitVec.toNat = v1 := hrax
      have hv32 : v1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv1
      have hgeo1' : KGeom T.V xj x1 := hgeo1
      have hext1' : σj.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hφ1' : φ1 ≤ φj := hφ1
      have hm1' : @instantiate1FastF2 RState T.I coreWalkFuel b x.a.xs[ds.length] 0 σj = .ok (v1, σ1) := hm1
      have hvI : (@IndCtx.store RState T.I σj).viewE? ej = some (.forallE d b) := by rw [T.store_eq]; exact hv
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcut (.loop (ds ++ [d]) v1 σ1 x1 φ1 src)
      · refine ⟨⟨hsp, ?_, ?_, ?_, ?_, h14, h15, rfl, hkept⟩,
          ⟨@Run.step RState T.I _ _ _ _ _ _ _ _ _ _ hlt hok.run hvI hm1', ?_, hrep1, hok.geo.trans hgeo1',
            hok.ext.trans hext1', Nat.le_trans hφ1' hok.φle, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hok.ext) hext1' hok.ext_pk hext1'_pk), ?_, hlv1⟩, hfix⟩
        · show s.regs.rbx.toBitVec + 4#64 = _
          rw [hbx, List.length_append, List.length_singleton, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show (s.regs.rbp.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub, List.length_append, List.length_singleton]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rbp.toBitVec.isLt
          omega
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1
          exact zx32 hrax' hv32
        · show s.regs.r13.toBitVec + 4#64 = _
          rw [h13, List.length_append, List.length_singleton, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · rw [List.length_append, List.length_singleton]; omega
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact ((hok.live h hh).ext hext1')
          · rw [List.mem_singleton.1 hh]; exact hld.ext hext1'
      · have hval : xj.img.us.getD (s.regs.r12.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 d := by
          rw [h12, hw1lo]
        rw [hval, h13, ← hcell, ← words32RO_split x.a.xa src ds.length hj] at hm
        have hA : x.rt + BitVec.ofNat 64 (4 * (ds.length + 1)) = x.rt + BitVec.ofNat 64 (4 * ds.length) + 4#64 := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hN : 4 * x.a.xs.length - 4 * (ds.length + 1) = 4 * x.a.xs.length - 4 * ds.length - 4 := by omega
        simp only [LoopMem, List.length_append, List.length_singleton]
        rw [iblist_snoc, hA, hN, memRegion_zero, emp_sepConj, room_at hS', ht56,
          show s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec from BitVec.add_sub_cancel _ _]
        xnormt
        xsep hm
      · simp only [List.length_append, List.length_singleton]; omega
  case ht.h.h.h.h.h.h.h.h =>
    rename_i hz
    have hn : ds.length = x.a.xs.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz]; rfl
      omega
    xend
    have hroom' := hfix.room'
    have hrl := x.rl.isLt
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrun : @targetPiDomsWithF2 RState T.I x.a.xs x.a.e x.σ = .ok (some ds, σj) :=
      @Run.last RState T.I _ _ _ _ _ _ hn hok.run
    have hrt' : (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))).toNat =
        x.rt.toNat + round8 (4 * x.a.xs.length) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : round8 (4 * x.a.xs.length) < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    have hal' : (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))).toNat % 8 = 0 := by
      rw [hrt']; have := hfix.room.al_top; have := round8_mod (4 * x.a.xs.length); omega
    have hd32 : ∀ d ∈ ds, d < 2 ^ 32 := fun d hd => ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.rep.1.wf2 (hok.live d hd)
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some ds) σj xj φj (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))) ?_
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hrun, ⟨rfl, hok.live⟩, hok.rep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hok.geo, hacc, hok.ext, hok.φle, hok.ext_pk, by rw [hrt']; omega,
        ⟨by have := hfix.room.le1; omega, by omega, hal', hfix.room.al_lim⟩⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht56, BitVec.add_assoc]; rfl
    · rw [← kcells_at T.V xj hB', ← room_at hS'] at hm
      have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (hsRO_intro hfix.srcEq hfix.rdsrc) (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))))))))) hm
      rw [hn, Nat.sub_self, memRegion_zero, emp_sepConj] at hm2
      have hpure : True ∧ (x.rt + BitVec.ofNat 64 (round8 (4 * x.a.xs.length))).toNat =
          x.rt.toNat + round8 (4 * x.a.xs.length) ∧ ∀ d ∈ ds, d < 2 ^ 32 := ⟨trivial, hrt', hd32⟩
      dsimp only
      simp only [pdOut, ConLecheX86.Prove.F11.G4T.MinorSlot.u32s]
      rw [pure_sepConj_of_true hpure, hn, ht56, frame56 (lo := x.lo) (r := s.regs.rsp.toBitVec + 56#64) (by rw [← ht56]; omega),
        show s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec from BitVec.add_sub_cancel _ _]
      xnormt
      xsep hm2
  case ht.h.h.h.h.h.h.h.h.h.h =>
    rename_i hne h7 _ _
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : ds.length < x.a.xs.length := by omega
    have htag : (BitVec.setWidth 8 (xj.img.us.getD ej 0#32)).toNat = ConLecheX86.Prove.Store.tagOf (.e v) :=
      viewE_tag8 hok.rep.1 hv
    have hnpi : ∀ d b, v ≠ .forallE d b := by
      intro d b hvd
      subst hvd
      have h7n : BitVec.setWidth 32 (BitVec.setWidth 8 (xj.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 7#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [h12]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at htag ⊢
        rw [htag]; rfl
      rw [h7n] at h7
      exact absurd h7 (by decide)
    have hvI : (@IndCtx.store RState T.I σj).viewE? ej = some v := by rw [T.store_eq]; exact hv
    xend
    have hroom' := hfix.room'
    have hrl := x.rl.isLt
    have hr8 := round8_ge (4 * x.a.xs.length)
    have hrun : @targetPiDomsWithF2 RState T.I x.a.xs x.a.e x.σ = .ok (none, σj) :=
      @Run.none RState T.I _ _ _ _ _ _ _ hlt hok.run hvI hnpi
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σj xj φj x.rt ?_
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hrun, ⟨rfl, rfl⟩, hok.rep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hok.geo, hacc, hok.ext, hok.φle, hok.ext_pk, Nat.le_refl _,
        hfix.room⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [ht56, BitVec.add_assoc]; rfl
    · rw [← kcells_at T.V xj hB'] at hm
      have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono (hsRO_intro hfix.srcEq hfix.rdsrc) (sepConj_mono (iblist_region _ _ (by omega)) (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))))))))) hm
      dsimp only
      simp only [pdOut]
      rw [pure_sepConj_of_true trivial, room_at hS', room_split hvle hroom', ht56,
        frame56 (lo := x.lo) (r := s.regs.rsp.toBitVec + 56#64) (by rw [← ht56]; omega),
        show s.regs.rsp.toBitVec + 56#64 - 56#64 = s.regs.rsp.toBitVec from BitVec.add_sub_cancel _ _]
      xnormt
      xsep hm2

/-! ## The result -/

/-- **`ib_target_pi_doms_with` meets `piDomsC T nd`** at every placement `k` of its blocks, whenever the code at
`ib_alloc` meets `ibAllocC` and the code at `inst1_m` meets `Leaf.inst1IK T dI`, with `64 + dI ≤ nd`. -/
theorem pd_meets_code {k : Nat} (hk : XInfixAt code k) {nd dI : Nat} (hnd : 64 + dI ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk (by omega) ha x R ra t
      | .loop ds ej σj xj φj src => r_loop T hk hnd hi x R ra t ds ej σj xj φj src)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem ib_target_pi_doms_with_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_target_pi_doms_with k)
    (T : TierI) (nd dI : Nat) (hnd : 64 + dI ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hi : (ConLecheX86.F2.Prove.F11.Leaf.inst1IK T dI).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with") :=
  pd_meets_code T (code_eq_text ▸ hk) hnd ha hi

end ConLecheX86.F2.Prove.F11.G4.PiDomsProof

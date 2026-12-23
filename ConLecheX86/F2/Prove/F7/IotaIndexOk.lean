import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.DefeqArms
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.Bits
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import Kraken.X64.Parser
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.IotaB.Idx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.IotaB

/-! ## The code (the pinned text, as Kraken's parser reads it) -/

def b0 : Program := ⸨prog|
iota_index_ok:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %r9, 0(%rsp)
  movq %rdx, %r12
  shrq $32, %r12
  movq %rcx, %rbx
  movq %r8, %r13
  movl %edx, %edx
  callq pi_residual
  testq %rax, %rax
  je iota_index_ok__false
  movq %rax, 8(%rsp)
  movl %eax, %edi
  callq spine_len
  movq %rax, %r8
  leaq 15(,%rax,4), %rcx
  andq $-16, %rcx
  movq %rsp, %rax
  subq 56(%r14), %rax
  jb cl_exhausted⸩

def b1 : Program := ⸨prog|
iota_index_ok__room:
  cmpq %rcx, %rax
  jb cl_exhausted
  movq 8(%rsp), %rdi
  movq 0(%rsp), %r9
  movq %rsp, %rbp
  subq %rcx, %rsp
  movq %r9, %r10
  movq %r8, %r9
  movq %rsp, %rsi
  movq %r8, %rdx
  movq %r10, 0(%rbp)
  movq %r9, 16(%rbp)
  callq spine_fill
  movq 16(%rbp), %rax
  cmpq %r12, %rax
  jbe iota_index_ok__empty
  subq %r12, %rax
  movq %rax, 16(%rbp)
  leaq (%rsp,%r12,4), %rdi
  movq %rbx, %rsi
  movq %rax, %rdx
  cmpq %r13, %rdx
  jbe iota_index_ok__min
  movq %r13, %rdx⸩

def b2 : Program := ⸨prog|
iota_index_ok__min:
  movq 0(%rbp), %rcx
  callq defeq_list
  movq %rbp, %rsp
  testl %eax, %eax
  je iota_index_ok__false
  cmpq %r13, 16(%rsp)
  jne iota_index_ok__false
  jmp iota_index_ok__true⸩

def b3 : Program := ⸨prog|
iota_index_ok__empty:
  movq %rbp, %rsp
  testq %r13, %r13
  jne iota_index_ok__false⸩

def b4 : Program := ⸨prog|
iota_index_ok__true:
  movl $1, %eax
  jmp iota_index_ok__out⸩

def b5 : Program := ⸨prog|
iota_index_ok__false:
  xorl %eax, %eax⸩

def b6 : Program := ⸨prog|
iota_index_ok__out:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.iota_index_ok := by rfl

/-! ## The model side -/

section Model

variable (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat)

/-- `defEqListH` on the common prefix, then the length test (the text's order: `defeq_list` on `min m nidx` pairs,
then `m = nidx`). -/
theorem defEqList_prefix : ∀ (as bs : List Handle),
    defEqListH fe e k d as bs = (do
      let r ← defEqListH fe e k d (as.take (min as.length bs.length)) (bs.take (min as.length bs.length))
      pure (r && as.length == bs.length))
  | [], [] => by simp [defEqListH]
  | [], b :: bs => by simp [defEqListH]
  | a :: as, [] => by simp [defEqListH]
  | a :: as, b :: bs => by
    have hm : min (as.length + 1) (bs.length + 1) = min as.length bs.length + 1 := by omega
    simp only [List.length_cons, hm, List.take_succ_cons, defEqListH, bind_assoc]
    rw [defEqList_prefix as bs]
    congr 1
    funext c
    cases c <;> simp

end Model

/-- `numArgsS` counts at most the handle (every `app` step goes to a smaller handle). -/
theorem numArgs_le (st : Store) : ∀ (h n k : Nat), Red.numArgsS st h n = some k → k ≤ n + h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro n k hk
    rw [Red.numArgsS] at hk
    rcases hv : st.viewE? h with _ | v
    · rw [hv] at hk; cases hk
    · rw [hv] at hk
      cases v with
      | app f a =>
        simp only at hk
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at hk
          have hf' : @LT.lt Nat instLTNat f h := hf
          have := ih f hf (n + 1) k hk
          omega
        · simp only [hf, ↓reduceIte] at hk
          cases hk
      | _ => simp only at hk; cases hk; omega

/-- `appArgsAccS` pushes as many arguments as `numArgsS` counts. -/
theorem args_len (st : Store) : ∀ (h n k : Nat) (acc args : List Handle), Red.numArgsS st h n = some k →
    Red.appArgsAccS st h acc = some args → args.length + n = k + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro n k acc args hk ha
    rw [Red.numArgsS] at hk
    rw [Red.appArgsAccS] at ha
    rcases hv : st.viewE? h with _ | v
    · rw [hv] at hk; cases hk
    · rw [hv] at hk ha
      cases v with
      | app f a =>
        simp only at hk ha
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at hk ha
          have := ih f hf (n + 1) k (a :: acc) args hk ha
          simp only [List.length_cons] at this
          omega
        · simp only [hf, ↓reduceIte] at hk
          cases hk
      | _ => simp only at hk ha; cases hk; cases ha; omega

/-- A child of a live node decodes. -/
theorem live_of_decodeE {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | some v => rfl
  | none => rw [Store.decodeE.eq_def, hv] at hd; simp at hd

/-- The arguments of a spine are live. -/
theorem args_live {st : Store} (hwf : st.WF) : ∀ (h : Nat) (acc args : List Handle),
    (∀ a ∈ acc, LiveE st a) → Red.appArgsAccS st h acc = some args → ∀ a ∈ args, LiveE st a := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc args hacc ha
    rw [Red.appArgsAccS] at ha
    rcases hv : st.viewE? h with _ | v
    · rw [hv] at ha; cases ha
    · rw [hv] at ha
      cases v with
      | app f a =>
        simp only at ha
        by_cases hf : f < h
        · simp only [hf, ↓reduceIte] at ha
          refine ih f hf (a :: acc) args ?_ ha
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · have h1 := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
            rw [ConLecheX86.Link.decodeE_of_view hwf hv] at h1
            simp only at h1
            apply live_of_decodeE
            cases h2 : st.decodeE f <;> cases h3 : st.decodeE x <;> simp_all [opt2]
          · exact hacc x hx
        · simp only [hf, ↓reduceIte] at ha
          cases ha
      | _ => simp only at ha; cases ha; exact hacc

/-! ## The two names of a u32 cell list, regions -/

theorem words32_eq : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
    X86WP.Heap.pointsToWords32 a vs = ConLecheX86.Prove.Store.pointsToWords32 a vs
  | _, [] => rfl
  | a, v :: vs => by
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, words32_eq (a + 4#64) vs]

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  rw [pointsTo32_eq_pointsToBytes]
  exact pointsToBytes_memRegion a (unpack32 v)

/-- A u32 cell list is a region of its size. -/
theorem words32_region : ∀ (a : BitVec 64) (vs : List (BitVec 32)), 4 * vs.length ≤ 2 ^ 64 →
    ConLecheX86.Prove.Store.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | a, [], _ => by rw [ConLecheX86.Prove.Store.pointsToWords32_nil]; simp [memRegion_zero]; exact entails_refl _
  | a, v :: vs, h => by
    simp only [List.length_cons] at h
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega, memRegion_split a 4 (4 * vs.length) (by omega)]
    exact sepConj_mono (pts32_region a v) (by
      have h' : 4 * vs.length ≤ 2 ^ 64 := by omega
      exact words32_region (a + 4#64) vs h')

theorem region4_pts32 (a : BitVec 64) : memRegion a 4 ⊢ ∃∗ v : BitVec 32, a ↦₃₂ v := by
  rw [memRegion_eq_bytes (by decide)]
  intro h hh
  obtain ⟨bs, hb⟩ := hh
  dsimp only at hb
  rw [pure_sepConj] at hb
  obtain ⟨hl, hb⟩ := hb
  match bs, hl with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
    show (a ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)).holds h
    rw [← pointsToBytes4_eq_pointsTo32]
    exact hb

/-- A region of `4k` bytes is a u32 cell list of `k` cells. -/
theorem region_words32 : ∀ (a : BitVec 64) (k : Nat), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ⊢ ∃∗ old : List (BitVec 32), ⌜old.length = k⌝ ∗ X86WP.Heap.pointsToWords32 a old
  | a, 0, _ => by
    intro h hh
    rw [memRegion_zero] at hh
    refine ⟨[], ?_⟩
    show (⌜([] : List (BitVec 32)).length = 0⌝ ∗ X86WP.Heap.pointsToWords32 a []).holds h
    rw [pure_sepConj]
    exact ⟨rfl, hh⟩
  | a, k + 1, hk => by
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega)]
    intro h hh
    obtain ⟨h1, h2, hd, hu, hh1, hh2⟩ := SepProp.holds_sepConj_iff.1 hh
    obtain ⟨v, hv⟩ := region4_pts32 a h1 hh1
    obtain ⟨old, ho⟩ := region_words32 (a + BitVec.ofNat 64 4) k (by omega) h2 hh2
    dsimp only at ho
    rw [pure_sepConj] at ho
    refine ⟨v :: old, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by rw [List.length_cons, ho.1], ?_⟩
    rw [X86WP.Heap.pointsToWords32_cons]
    exact SepProp.holds_sepConj_iff.2 ⟨h1, h2, hd, hu, hv, ho.2⟩

/-- The mask `-16` clears the low four bits. -/
theorem and_m16_toNat (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  omega

/-! ## Frame lemmas -/

/-- The stack area cut `n` bytes below `a`. -/
theorem region_cut {lo a : BitVec 64} {n : Nat} (h : lo.toNat + n ≤ a.toNat) :
    memRegion lo (a.toNat - lo.toNat) =
      memRegion (a - BitVec.ofNat 64 n) n ∗ memRegion lo ((a - BitVec.ofNat 64 n).toNat - lo.toNat) := by
  rw [memRegion_split_below (n := n) h]
  congr 2
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sub_toNat {r : BitVec 64} {c : Nat} (h : c ≤ r.toNat) (hc : c < 2 ^ 64) :
    (r - BitVec.ofNat 64 c).toNat = r.toNat - c := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc]
  omega

/-- One word cut from the top of the stack area. -/
theorem cut8 {lo a : BitVec 64} (h : lo.toNat + 8 ≤ a.toNat) :
    memRegion lo (a.toNat - lo.toNat) = memRegion (a - 8#64) 8 ∗ memRegion lo ((a - 8#64).toNat - lo.toNat) :=
  region_cut h

/-- **The frame of `iota_index_ok`** below the entry's `rsp` (`r`): the four pushes (`[r - 32, r)`, a grant top),
the three frame words at `r - 40`, `r - 48`, `r - 56`, and the rest of the stack area. -/
theorem frame56 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 32#64) 32 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat)))) := by
  have t32 := sub_toNat (r := r) (c := 32) (by omega) (by decide)
  have t40 := sub_toNat (r := r) (c := 40) (by omega) (by decide)
  have t48 := sub_toNat (r := r) (c := 48) (by omega) (by decide)
  rw [region_cut (n := 32) (a := r) (by omega)]
  rw [cut8 (a := r - 32#64) (by rw [t32]; omega), show r - 32#64 - 8#64 = r - 40#64 by bv_omega]
  rw [cut8 (a := r - 40#64) (by rw [t40]; omega), show r - 40#64 - 8#64 = r - 48#64 by bv_omega]
  rw [cut8 (a := r - 48#64) (by rw [t48]; omega), show r - 48#64 - 8#64 = r - 56#64 by bv_omega]

set_option maxHeartbeats 1000000 in
/-- The frame given back at the return: the seven frame words and the rest of the area are the stack area from
the entry's `rsp`. -/
theorem frame56_ret {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have t8 := sub_toNat (r := r) (c := 8) (by omega) (by decide)
  have t16 := sub_toNat (r := r) (c := 16) (by omega) (by decide)
  have t24 := sub_toNat (r := r) (c := 24) (by omega) (by decide)
  have t32 := sub_toNat (r := r) (c := 32) (by omega) (by decide)
  have t40 := sub_toNat (r := r) (c := 40) (by omega) (by decide)
  have t48 := sub_toNat (r := r) (c := 48) (by omega) (by decide)
  rw [cut8 (a := r) (by omega)]
  rw [cut8 (a := r - 8#64) (by rw [t8]; omega), show r - 8#64 - 8#64 = r - 16#64 by bv_omega]
  rw [cut8 (a := r - 16#64) (by rw [t16]; omega), show r - 16#64 - 8#64 = r - 24#64 by bv_omega]
  rw [cut8 (a := r - 24#64) (by rw [t24]; omega), show r - 24#64 - 8#64 = r - 32#64 by bv_omega]
  rw [cut8 (a := r - 32#64) (by rw [t32]; omega), show r - 32#64 - 8#64 = r - 40#64 by bv_omega]
  rw [cut8 (a := r - 40#64) (by rw [t40]; omega), show r - 40#64 - 8#64 = r - 48#64 by bv_omega]
  rw [cut8 (a := r - 48#64) (by rw [t48]; omega), show r - 48#64 - 8#64 = r - 56#64 by bv_omega]

/-- The store's and the view's cells besides the arena. -/
def KRest (V : KView) (S B : BitVec 64) (x : KImg V) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem KCells_eq (V : KView) (S B : BitVec 64) (x : KImg V) :
    KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRest V S B x := by
  simp only [KCells, StoreCells2, KRest, sepConj_assoc]

/-- A live expression node is not handle 0 and lies below `2^32`. -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hnode]; cases e <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rintro rfl
  exact absurd hs.1 (by decide)

theorem callEntry_r15' (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r15 = s.regs.r15 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- Opening an existential of the memory assertion (`wpS_exists` on `∃∗`). -/
theorem wpS_sepEx [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) :=
  wpS_conseq (M' := fun m => ∃ x, SepProp.Satisfies (P x) m)
    (fun _ ⟨hh, ⟨x, hx⟩, hm⟩ => ⟨x, hh, hx, hm⟩) (wpS_exists h)

/-- A pure fact in front of the memory assertion. -/
theorem wpS_pureL [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp} (h : φ → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m ⟨hh, hp, hm⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hm⟩

/-- A post of the form `∃∗ x, ⌜φ x⌝ ∗ B x` inside a call's memory, opened. -/
theorem open_post {α : Sort _} {A F : SepProp} {φ : α → Prop} {B : α → SepProp} :
    A ∗ ((∃∗ x, ⌜φ x⌝ ∗ B x) ∗ F) ⊢ ∃∗ x, ⌜φ x⌝ ∗ (A ∗ (B x ∗ F)) := by
  intro h ⟨h1, h2, hd, he, hA, ⟨h3, h4, hd', he', ⟨x, hx⟩, hF⟩⟩
  simp only [pure_sepConj] at hx
  refine ⟨x, ?_⟩
  simp only [pure_sepConj]
  exact ⟨hx.1, h1, h2, hd, he, hA, h3, h4, hd', he', hx.2, hF⟩

/-- **The buffer of `spine_fill`** cut from the stack area: the return slot of the callee below it, the `4 kk`
bytes of the buffer as some old u32 cells, the padding above it. -/
theorem fill_ent {lo top buf : BitVec 64} {kk : Nat} (hb : lo.toNat + 8 ≤ buf.toNat)
    (hbt : buf.toNat + 4 * kk ≤ top.toNat + 8) (htop : top.toNat + 8 < 2 ^ 64) (F : SepProp) :
    memRegion top 8 ∗ (memRegion lo (top.toNat - lo.toNat) ∗ F) ⊢
      ∃∗ old : List (BitVec 32), ⌜old.length = kk⌝ ∗ (memRegion (buf - 8#64) 8 ∗
        (X86WP.Heap.pointsToWords32 buf old ∗
          (memRegion (buf + BitVec.ofNat 64 (4 * kk)) (top.toNat + 8 - buf.toNat - 4 * kk) ∗
            (memRegion lo ((buf - 8#64).toNat - lo.toNat) ∗ F)))) := by
  have ht8 : (top + 8#64).toNat = top.toNat + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e1 : memRegion top 8 ∗ memRegion lo (top.toNat - lo.toNat) =
      memRegion lo ((top + 8#64).toNat - lo.toNat) := by
    rw [cut8 (a := top + 8#64) (by omega), BitVec.add_sub_cancel]
  have hbl : lo + BitVec.ofNat 64 (buf.toNat - lo.toNat) = buf := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := buf.isLt
    rw [Nat.mod_eq_of_lt (by omega : buf.toNat - lo.toNat < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have e2 : memRegion lo ((top + 8#64).toNat - lo.toNat) =
      memRegion lo (buf.toNat - lo.toNat) ∗ (memRegion buf (4 * kk) ∗
        memRegion (buf + BitVec.ofNat 64 (4 * kk)) (top.toNat + 8 - buf.toNat - 4 * kk)) := by
    rw [ht8, show top.toNat + 8 - lo.toNat = (buf.toNat - lo.toNat) + (4 * kk + (top.toNat + 8 - buf.toNat - 4 * kk))
      by omega, memRegion_split _ _ _ (by omega), hbl, memRegion_split _ _ _ (by omega)]
  rw [← sepConj_assoc, e1, e2, cut8 (a := buf) hb]
  intro h hh
  obtain ⟨h1, h2, hd, he, ⟨ha, hb2, hd2, he2, ⟨hc, hd3, hd4, he3, hC, hD⟩, ⟨hx, hy, hd5, he5, hX, hY⟩⟩, hF⟩ := hh
  obtain ⟨old, hold⟩ := region_words32 buf kk (by omega) hx hX
  simp only [pure_sepConj] at hold
  refine ⟨old, ?_⟩
  simp only [pure_sepConj]
  refine ⟨hold.1, ?_⟩
  have hh : (((memRegion (buf - 8#64) 8 ∗ memRegion lo ((buf - 8#64).toNat - lo.toNat)) ∗
      (X86WP.Heap.pointsToWords32 buf old ∗
        memRegion (buf + BitVec.ofNat 64 (4 * kk)) (top.toNat + 8 - buf.toNat - 4 * kk))) ∗ F).holds h :=
    ⟨h1, h2, hd, he, ⟨ha, hb2, hd2, he2, ⟨hc, hd3, hd4, he3, hC, hD⟩, ⟨hx, hy, hd5, he5, hold.2, hY⟩⟩, hF⟩
  exact X86WP.Heap.Entails.of_eq (by ac_rfl) h hh

theorem lo_add_sub {lo b : BitVec 64} (h : lo.toNat ≤ b.toNat) : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat - lo.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The buffer given back to the stack area** (the converse of `fill_ent`). -/
theorem fill_back {lo buf T : BitVec 64} {vs : List (BitVec 32)} {kk pl : Nat} (hv : vs.length = kk)
    (hb : lo.toNat + 8 ≤ buf.toNat) (hT : buf.toNat + 4 * kk + pl = T.toNat) :
    memRegion (buf - 8#64) 8 ∗ (X86WP.Heap.pointsToWords32 buf vs ∗
      (memRegion (buf + BitVec.ofNat 64 (4 * kk)) pl ∗ memRegion lo ((buf - 8#64).toNat - lo.toNat))) ⊢
    memRegion lo (T.toNat - lo.toNat) := by
  have hTl := T.isLt
  have e2 : memRegion lo (T.toNat - lo.toNat) = memRegion lo (buf.toNat - lo.toNat) ∗
      (memRegion buf (4 * kk) ∗ memRegion (buf + BitVec.ofNat 64 (4 * kk)) pl) := by
    rw [show T.toNat - lo.toNat = (buf.toNat - lo.toNat) + (4 * kk + pl) by omega, memRegion_split _ _ _ (by omega),
      lo_add_sub (by omega), memRegion_split _ _ _ (by omega)]
  rw [e2, cut8 (a := buf) hb, words32_eq]
  have hw : ConLecheX86.Prove.Store.pointsToWords32 buf vs ⊢ memRegion buf (4 * kk) := by
    rw [← hv]; exact words32_region buf vs (by omega)
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left hw)) ?_
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

theorem appArgs_ok {σ : RState} {r : Handle} {args : List Handle} (h : Red.appArgsAccS σ.store r [] = some args) :
    Red.appArgs r σ = .ok (args, σ) := by
  unfold Red.appArgs Red.readS
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, Pure.pure, Except.pure, h,
    StateT.pure]

/-- The model when the spine has at most `cnP` arguments: the index list must be empty. -/
theorem model_empty (K : EnvV → Nat → Bool → KnotH) (n : Nat) (a : IdxA) (fe : EnvV) (e : Bool) (σ σ1 : RState)
    (r : Handle) (args : List Handle) (hmr : a.mI ≠ a.rP)
    (h1 : Red.piResidualHF2 a.ty (hs a.ms) σ = .ok (some r, σ1)) (h2 : Red.appArgsAccS σ1.store r [] = some args)
    (h3 : args.length ≤ a.cnP) : indexM K n a fe e σ = .ok (a.is.length == 0, σ1) := by
  rw [indexM_eq K n a fe e hmr, RM.bind_ok h1]
  show (do let resArgs ← Red.appArgs r; defEqListH fe e (K fe n e) a.d (resArgs.drop a.cnP) (hs a.is)) σ1 = _
  rw [RM.bind_ok (appArgs_ok h2), List.drop_eq_nil_of_le h3]
  rcases hi : a.is with _ | ⟨x, xs⟩
  · rfl
  · rfl

theorem map_ofNat_toNat : ∀ (args : List Handle), (∀ x ∈ args, x < 2 ^ 32) →
    (args.map (BitVec.ofNat 32)).map BitVec.toNat = args
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, BitVec.toNat_ofNat, List.cons.injEq]
    exact ⟨Nat.mod_eq_of_lt (h x List.mem_cons_self), map_ofNat_toNat xs (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- The model when the spine has more than `cnP` arguments: `defeq_list` on the first `min m nidx` of each side,
then the lengths compared. -/
theorem model_call (K : EnvV → Nat → Bool → KnotH) (n : Nat) (a : IdxA) (fe : EnvV) (e : Bool)
    (σ σ1 σ2 : RState) (r : Handle) (args : List Handle) (v : Bool) (hmr : a.mI ≠ a.rP)
    (h1 : Red.piResidualHF2 a.ty (hs a.ms) σ = .ok (some r, σ1)) (h2 : Red.appArgsAccS σ1.store r [] = some args)
    (h32 : ∀ x ∈ args, x < 2 ^ 32)
    (hd : defEqListH fe e (K fe n e) a.d
      ((((args.map (BitVec.ofNat 32)).drop a.cnP).take (min (args.length - a.cnP) a.is.length)).map BitVec.toNat)
      ((a.is.take (min (args.length - a.cnP) a.is.length)).map BitVec.toNat) σ1 = .ok (v, σ2)) :
    indexM K n a fe e σ = .ok (v && (args.length - a.cnP == a.is.length), σ2) := by
  rw [indexM_eq K n a fe e hmr, RM.bind_ok h1]
  show (do let resArgs ← Red.appArgs r; defEqListH fe e (K fe n e) a.d (resArgs.drop a.cnP) (hs a.is)) σ1 = _
  rw [RM.bind_ok (appArgs_ok h2), defEqList_prefix fe e (K fe n e) a.d]
  rw [List.map_take, List.map_take, List.map_drop, map_ofNat_toNat args h32] at hd
  simp only [hs, List.length_drop, List.length_map]
  rw [RM.bind_ok hd]
  rfl

theorem sat_conv {m : Mem 64} {P A B R : SepProp} (hm : m ⊨ P) (h1 : P ⊢ A ∗ R) (h2 : A ⊢ B) : m ⊨ B ∗ R :=
  Satisfies.mono (SepProp.entails_trans h1 (sepConj_mono_left h2)) hm

/-- The spine's buffer cut for `defeq_list`: the first `c` cells, the `p` cells handed over, the rest. -/
theorem args_split (a : BitVec 64) (L : List (BitVec 32)) (c p : Nat) (hc : c ≤ L.length) (hp : p ≤ L.length - c) :
    X86WP.Heap.pointsToWords32 a L = ConLecheX86.Prove.Store.pointsToWords32 a (L.take c) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * c)) ((L.drop c).take p) ∗
        ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * p))
          ((L.drop c).drop p)) := by
  rw [words32_eq]
  conv => lhs; rw [← List.take_append_drop c L, ← List.take_append_drop p (L.drop c)]
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, ConLecheX86.Prove.Store.pointsToWords32_append,
    List.length_take, List.length_take, Nat.min_eq_left hc, List.length_drop, Nat.min_eq_left hp]

/-- The index buffer cut for `defeq_list`: the first `p` cells handed over, the rest. -/
theorem buf_split (a : BitVec 64) (vs : List (BitVec 32)) (p : Nat) (hp : p ≤ vs.length) :
    BufCells a vs = ConLecheX86.Prove.Store.pointsToWords32 a (vs.take p) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * p)) (vs.drop p) := by
  unfold BufCells
  conv => lhs; rw [← List.take_append_drop p vs]
  rw [ConLecheX86.Prove.Store.pointsToWords32_append, List.length_take, Nat.min_eq_left hp]

theorem area_sub [XHost] {lo r a : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat ≤ r.toNat) : StackArea lo a := by
  obtain ⟨_, hr, hw⟩ := h
  exact ⟨h1, by omega, WrOK.within hw (by simp only [BitVec.sub_self, BitVec.toNat_ofNat]; omega)⟩

/-! ## The region -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

inductive Cut | entry

def cuts (n : Nat) (y : KArgs V IdxA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "iota_index_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (iotaIndexOkK V K n).args y s ∧ (iotaIndexOkK V K n).acc y s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells V y.S y.B y.x ∗ (((y.S + 56#64) ↦₆₄ y.lim) ∗ ((y.S + 64#64) ↦₆₄ BitVec.ofNat 64 y.φ) ∗
          ((y.S + 1240#64) ↦₆₄ BitVec.ofNat 64 y.e.toNat)) ∗
          (BufCells y.a.mbuf y.a.ms ∗ BufCells y.a.ibuf y.a.is) ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- **The return** of `iota_index_ok`: the frame of seven words given back to the stack area. -/
theorem idx_ret {n : Nat} {y : KArgs V IdxA} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hsp : s.regs.rsp = t.regs.rsp) (h56 : y.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : indexM K n y.a y.fe y.e y.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V y.fe x' σ') (hgeo : KGeom V y.x x') (hext : y.σ.store.Ext σ'.store) (hφ : φ' ≤ y.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img)
    (hm : st.dmem ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
      (memRegion y.lo ((s.regs.rsp.toBitVec - 56#64).toNat - y.lo.toNat) ∗
      ((KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ (BufCells y.a.mbuf y.a.ms ∗ BufCells y.a.ibuf y.a.is)) ∗
        R)))))))))) :
    (iotaIndexOkK V K n).Outcome 0 y R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' (by rw [hrsp, hsp]) hdf hsaved hkept ⟨hM, hrax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [← hsp, frame56_ret h56]
  simp only [indexSig_xcells]
  xsep hm

/-- **The return** with the spine buffer still cut from the stack area. -/
theorem idx_ret_buf {n : Nat} {y : KArgs V IdxA} {R : SepProp} {ra : Int64} {t s st : MachineData}
    (v : Bool) (σ' : RState) (x' : KImg V) (φ' : Nat) {BUF : BitVec 64} {vs : List (BitVec 32)} {kk pl : Nat}
    (hv : vs.length = kk) (hb : y.lo.toNat + 8 ≤ BUF.toNat)
    (hT : BUF.toNat + 4 * kk + pl = (s.regs.rsp.toBitVec - 56#64).toNat)
    (hsp : s.regs.rsp = t.regs.rsp) (h56 : y.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : indexM K n y.a y.fe y.e y.σ = .ok (v, σ'))
    (hrax : st.regs.rax.toBitVec.toNat = v.toNat)
    (hrep : KRep V y.fe x' σ') (hgeo : KGeom V y.x x') (hext : y.σ.store.Ext σ'.store) (hφ : φ' ≤ y.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img)
    (hm : st.dmem ⊨ (memRegion (BUF - 8#64) 8 ∗ (X86WP.Heap.pointsToWords32 BUF vs ∗
      (memRegion (BUF + BitVec.ofNat 64 (4 * kk)) pl ∗ memRegion y.lo ((BUF - 8#64).toNat - y.lo.toNat)))) ∗
      (memRegion s.regs.rsp.toBitVec 8 ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
      (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
      ((KCells V y.S y.B x' ∗ KnotWords y.S y.lim φ' y.e ∗ (BufCells y.a.mbuf y.a.ms ∗ BufCells y.a.ibuf y.a.is)) ∗
        R)))))))))) :
    (iotaIndexOkK V K n).Outcome 0 y R ra t ⟨st, ra⟩ := by
  refine idx_ret V K v σ' x' φ' hsp h56 hrsp hdf hsaved hkept hM hrax hrep hgeo hext hφ hext_pk ?_
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (fill_back hv hb hT)) ?_
  xent

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {ndp : Nat} (hndp : ndp + 64 ≤ cStackSlack)
    (hpr : (piResidualK V ndp).Meets 0 (Kraken.Labels.label! "pi_residual"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (n : Nat) (hdl : (ConLecheX86.F2.Prove.F7.Arm.listC V K n).Meets 0 (Kraken.Labels.label! "defeq_list"))
    (y : KArgs V IdxA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n y R ra t).Region ((iotaIndexOkK V K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcn, hcx, h8, h9, hmr, hlty, hbm, hbi⟩, hrep,
    hφn, hφt, hlim, -⟩, ⟨hacc, ⟨hxm, hxi⟩, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  rw [← h14]
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h64 : y.lo.toNat + 64 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; omega
    rw [frame56 (r := s.regs.rsp.toBitVec) (by omega)]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
    have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hms32 : y.a.ms.length < 2 ^ 32 := hbm.2.2.1
    xrun hk
    wcallK2 hpr with (⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨y.a.ty, y.a.mbuf, y.a.ms, 0⟩⟩ : KArgs V EB)
      (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, piResidualSig_xcells]
      rw [← h14]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨hdi, hsi, ?_, hlty, hbm⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = y.a.ms.length
      simp only [BitVec.toNat_setWidth, hdx]
      omega
    case hrep => exact hrep
    case hn => exact hφt
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => show y.lo.toNat + ndp + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; unfold cStackSlack at hlim hndp; omega
    case hacc => exact hacc
    case hxacc => exact hxm
    case harea =>
      have := harea.below (n := 64) (by omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by bv_omega] at this
    case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, piResidualSig_xcells]
      have hm1' : Red.piResidualHF2 y.a.ty (hs y.a.ms) y.σ = .ok (v1, σ1) := hm1
      have hres1' : resOH v1 σ1 (afterCall _ s1).noMem := hres1
      have hG1 : KGeom V y.x x1 := hgeo1
      have hX1 : y.σ.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hΦ1 : φ1 ≤ y.φ := hφ1
      xrun hk
      rotate_left
      ·
        have hz : s1.regs.rax.toBitVec = 0#64 := by assumption
        cases v1 with
        | some r =>
          obtain ⟨hr1, hr2⟩ := hres1'
          obtain ⟨hr0, -⟩ := live_facts hrep1.1 hr2
          have hr1' : s1.regs.rax.toBitVec.toNat = r := hr1
          rw [hz] at hr1'
          exact absurd hr1'.symm (by simpa using hr0)
        | none =>
        xend
        refine idx_ret V K false σ1 x1 φ1 hsp (by omega) rfl (by first | rfl | exact hdf) hsaved hkept ?_ rfl
          hrep1 hG1 hX1 hΦ1 hX1_pk (Satisfies.mono (by simp only [KnotWords, LimitCell, FuelCell, TowerCell]; xent) hm)
        rw [indexM_eq K n y.a y.fe y.e hmr, RM.bind_ok hm1']
        rfl
      have hz : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
      cases v1 with
      | none =>
        have h0 : s1.regs.rax.toBitVec.toNat = 0 := hres1'
        have : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
        rw [this] at hz; simp at hz
      | some r =>
      obtain ⟨hr1, hr2⟩ := hres1'
      have hr1' : s1.regs.rax.toBitVec.toNat = r := hr1
      obtain ⟨hr0, -, -, -, hr32⟩ := live_facts hrep1.1 hr2
      have hacc1 : KAcc V y.S y.B x1 := hacc.of_geom hG1
      have hB1 : WrOK y.B (4 * x1.img.us.length) := hacc1.1.2.1
      refine wpS_callR' (x := (⟨σ1.store, x1.img, r⟩ : ConLecheX86.F2.Prove.F5.Spine.SpArgs)) (F := ?F2) (D := 8)
        (by xtgt) hsl (by omega) (by decide) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry_r15', Reg64s.get64]
        rw [h15, KCells_eq, region_cut (n := 8) (a := s.regs.rsp.toBitVec - 56#64) (by unfold cStackSlack at hlim; omega)]
        xent
      case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; omega
      case hdf => rfl
      case hargs => exact ⟨hrep1.1, hr2, zx32 hr1' hr32⟩
      case hend => intro _ _ _ h _; exact h.elim
      case hacc =>
        show RdOK s.regs.r15.toBitVec (4 * x1.img.us.length)
        rw [h15]; exact RdOK.of_wr hB1
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 56#64 - 8#64)
        rw [show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 64 by bv_omega]
        exact (harea.below (n := 64) (by omega)).guard (slack := 0)
          (by rw [sub_toNat (by omega) (by decide)]; omega)
      case hret =>
        intro s2 hres2
        obtain ⟨kk, hh, hnk, hfn, hrax2, hrdx2, hhl⟩ := hres2
        have hkk : s2.regs.rax.toBitVec.toNat = kk := hrax2
        have hkr : kk ≤ r := by have : kk ≤ 0 + r := numArgs_le _ _ _ _ hnk; omega
        simp only [ConLecheX86.F2.Prove.F5.Spine.spineLenC2, callEntry_r15']
        rw [← h14]
        xrun hk
        case ht =>
          xend
          exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf)
            hkept (end_any hm (by xent))
        case ht =>
          xend
          exact ConLecheX86.F2.Prove.F7.rmC.out_end V Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 (by first | rfl | exact hdf)
            hkept (end_any hm (by xent))
        have hR1 : (s.regs.rsp.toBitVec - 56#64).ult y.lim = false := by assumption
        have hR2 : BitVec.ult (s.regs.rsp.toBitVec - 56#64 - y.lim)
            (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) = false := by assumption
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hR1 hR2
        have h4k : (s2.regs.rax.toBitVec * 4#64 + 15#64).toNat = 4 * kk + 15 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hkk]; omega
        have hN : (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64).toNat =
            16 * ((4 * kk + 15) / 16) := by rw [and_m16_toNat, h4k]
        have hL : (s.regs.rsp.toBitVec - 56#64 - y.lim).toNat = s.regs.rsp.toBitVec.toNat - 56 - y.lim.toNat := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hR1 ⊢; omega
        rw [hL, hN] at hR2
        rw [hr56] at hR1
        have hbuf : (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat =
            s.regs.rsp.toBitVec.toNat - 56 - 16 * ((4 * kk + 15) / 16) := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hN]; omega
        have h64' : (s.regs.rsp.toBitVec - 64#64).toNat = s.regs.rsp.toBitVec.toNat - 64 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        unfold cStackSlack at hlim
        refine wpS_ent (P' := memRegion (s.regs.rsp.toBitVec - 64#64) 8 ∗
          (memRegion y.lo ((s.regs.rsp.toBitVec - 64#64).toNat - y.lo.toNat) ∗ ?G3)) (by xent) ?_
        refine wpS_ent (fill_ent (kk := kk) (buf := s.regs.rsp.toBitVec - 56#64 -
          (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) (by omega) (by omega) (by omega) _) ?_
        refine wpS_sepEx fun old => wpS_pureL fun hold => ?_
        refine wpS_callR' (x := ({ st := σ1.store, img := x1.img, e := r, buf := s.regs.rsp.toBitVec - 56#64 -
            (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64), k := kk, old := old } :
            ConLecheX86.F2.Prove.F5.Spine.FillArgs)) (F := ?F3) (D := 8)
          (by xtgt) hsf (by omega) (by decide) ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
        case hmem =>
          simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, callEntry_r15', Reg64s.get64]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat
            % 16 = 0
          omega
        case hdf => rfl
        case hargs =>
          refine ⟨hrep1.1, hr2, hr1', rfl, hkk, hnk, hold, ?_⟩
          show (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat
            + 4 * kk ≤ 2 ^ 64
          omega
        case hend => intro _ _ _ h _; exact h.elim
        case hacc =>
          refine ⟨?_, WrOK.within harea.2.2 ?_⟩
          · show RdOK s.regs.r15.toBitVec (4 * x1.img.us.length)
            rw [h15]; exact RdOK.of_wr hB1
          · show (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) -
              y.lo).toNat + 4 * kk ≤ s.regs.rsp.toBitVec.toNat + 8 - y.lo.toNat
            simp only [BitVec.toNat_sub (x := s.regs.rsp.toBitVec - 56#64 - _) (y := y.lo), hbuf]; omega
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 56#64 -
            (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) - 8#64)
          have hb8 : (s.regs.rsp.toBitVec - 56#64 -
              (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) - 8#64).toNat =
              s.regs.rsp.toBitVec.toNat - 64 - 16 * ((4 * kk + 15) / 16) := by
            simp only [BitVec.toNat_sub (x := s.regs.rsp.toBitVec - 56#64 - _) (y := 8#64), hbuf, BitVec.toNat_ofNat]
            omega
          exact (area_sub harea (by omega) (by omega)).guard (slack := 0) (by omega)
        case hret =>
          intro s3 _
          simp only [ConLecheX86.F2.Prove.F5.Spine.spineFillC2, callEntry_r15']
          refine wpS_ent open_post ?_
          refine wpS_sepEx fun args => wpS_pureL fun hargs => ?_
          have hlen : args.length = kk := by
            have := args_len _ _ _ _ _ _ hnk hargs; simpa using this
          have hlive : ∀ a ∈ args, LiveE σ1.store a :=
            args_live hrep1.1.wf _ _ _ (fun _ h => absurd h (List.not_mem_nil)) hargs
          have h32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => (live_facts hrep1.1 (hlive a ha)).2.2.2.2
          have hcn : (s.regs.rdx.toBitVec >>> 32).toNat = y.a.cnP := by
            simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
          have hbX : y.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat := by rw [hbuf]; omega
          have hTX : (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat + 4 * kk + ((s.regs.rsp.toBitVec - 64#64).toNat + 8 - (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat - 4 * kk) =
              (s.regs.rsp.toBitVec - 56#64).toNat := by rw [hbuf, h64', hr56]; omega
          xrun hk
          ·
            have hE : (s.regs.rdx.toBitVec >>> 32).ult s2.regs.rax.toBitVec = false := by assumption
            have hz : (s.regs.r8.toBitVec == 0#64) = false := by assumption
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hcn, hkk] at hE
            have hi0 : (y.a.is.length == 0) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]; intro h0
              have : s.regs.r8.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simp [h8, h0])
              simp [this] at hz
            xend
            rw [h14, h15] at hm
            refine idx_ret_buf V K false σ1 x1 φ1 (vs := args.map (BitVec.ofNat 32)) (kk := kk) (by simp [hlen]) hbX hTX
              hsp (by omega) rfl (by first | rfl | exact hdf) hsaved hkept ?_ rfl hrep1 hG1 hX1 hΦ1 hX1_pk
              (Satisfies.mono (by simp only [KnotWords, LimitCell, FuelCell, TowerCell, KCells_eq]; xent) hm)
            rw [model_empty K n y.a y.fe y.e y.σ σ1 r args hmr hm1' hargs (by omega), hi0]
          ·
            have hE : (s.regs.rdx.toBitVec >>> 32).ult s2.regs.rax.toBitVec = false := by assumption
            have hz : s.regs.r8.toBitVec = 0#64 := by assumption
            simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hcn, hkk] at hE
            have hi0 : (y.a.is.length == 0) = true := by
              have := congrArg BitVec.toNat hz; rw [h8] at this; simp [this]
            xend
            rw [h14, h15] at hm
            refine idx_ret_buf V K true σ1 x1 φ1 (vs := args.map (BitVec.ofNat 32)) (kk := kk) (by simp [hlen]) hbX hTX
              hsp (by omega) rfl (by first | rfl | exact hdf) hsaved hkept ?_ rfl hrep1 hG1 hX1 hΦ1 hX1_pk
              (Satisfies.mono (by simp only [KnotWords, LimitCell, FuelCell, TowerCell, KCells_eq]; xent) hm)
            rw [model_empty K n y.a y.fe y.e y.σ σ1 r args hmr hm1' hargs (by omega), hi0]
          all_goals
            have hE : (s.regs.rdx.toBitVec >>> 32).ult s2.regs.rax.toBitVec = true := by assumption
            simp only [BitVec.ult, decide_eq_true_eq, hcn, hkk] at hE
            have hLl : (List.map (BitVec.ofNat 32) args).length = kk := by simp [hlen]
            have hmT : (s2.regs.rax.toBitVec - s.regs.rdx.toBitVec >>> 32).toNat = kk - y.a.cnP := by
              simp only [BitVec.toNat_sub, hcn, hkk]; omega
            have hi32 : y.a.is.length < 2 ^ 32 := hbi.2.2.1
            have hPA : ((s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) + BitVec.ofNat 64 (4 * y.a.cnP)).toNat = (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat + 4 * y.a.cnP := by
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hbuf]; omega
            have hB8 : ((s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) - 8#64).toNat = (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat - 8 := by
              simp only [BitVec.toNat_sub (y := 8#64), hbuf, BitVec.toNat_ofNat]; omega
            rw [args_split (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) (List.map (BitVec.ofNat 32) args) y.a.cnP (min (args.length - y.a.cnP) y.a.is.length) (by omega) (by omega), buf_split y.a.ibuf y.a.is (min (args.length - y.a.cnP) y.a.is.length) (by omega)]
            wcallK2 hdl with (⟨y.S, y.B, y.fe, x1, σ1, φ1, y.e, y.lo, y.lim,
              ⟨(s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) + BitVec.ofNat 64 (4 * y.a.cnP), y.a.ibuf, ((List.map (BitVec.ofNat 32) args).drop y.a.cnP).take (min (args.length - y.a.cnP) y.a.is.length), y.a.is.take (min (args.length - y.a.cnP) y.a.is.length), y.a.d⟩⟩ :
              KArgs V Arm.LArgs) (frame := F4)
            case hmem =>
              simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
              rw [h14, h15, KCells_eq, cut8 (a := (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64))) hbX]
              xent
            case h14 => exact h14
            case h15 => exact h15
            case hregs =>
              refine ⟨?_, hcx, ?_, h9, ?_, ?_, ?_, ?_⟩
              · show (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) + (s.regs.rdx.toBitVec >>> 32) * 4#64 = (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) + BitVec.ofNat 64 (4 * y.a.cnP)
                congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_mul, hcn, BitVec.toNat_ofNat]; omega
              · simp only [List.length_take, List.length_drop, hLl]
                first
                  | (show (s2.regs.rax.toBitVec - s.regs.rdx.toBitVec >>> 32).toNat = _
                     have hB : s.regs.r8.toBitVec.ult (s2.regs.rax.toBitVec - s.regs.rdx.toBitVec >>> 32) = false :=
                       by assumption
                     simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, hmT, h8] at hB
                     rw [hmT]; omega)
                  | (show s.regs.r8.toBitVec.toNat = _
                     have hB : s.regs.r8.toBitVec.ult (s2.regs.rax.toBitVec - s.regs.rdx.toBitVec >>> 32) = true :=
                       by assumption
                     simp only [BitVec.ult, decide_eq_true_eq, hmT, h8] at hB
                     rw [h8]; omega)
              · simp only [List.length_take, List.length_drop, hLl]; omega
              · simp only [List.length_take, List.length_drop, hLl]; omega
              · intro c hc
                have hc' := List.mem_of_mem_drop (List.mem_of_mem_take hc)
                obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc'
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
                exact hlive a ha
              · intro c hc
                exact LiveE.ext hX1 (hbi.2.2.2 c (List.mem_of_mem_take hc))
            case hrep => exact hrep1
            case hn => show φ1 ≤ n; omega
            case htop => show φ1 ≤ fuelTop; omega
            case hlo => exact hlim
            case hneed => show y.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat; omega
            case hacc => exact hacc1
            case hxacc =>
              refine ⟨RdOK.of_wr (WrOK.within harea.2.2 ?_), RdOK.within hxi ?_⟩
              · simp only [BitVec.toNat_sub ((s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) + _) y.lo, hPA, List.length_take, List.length_drop, hLl]
                omega
              · simp only [BitVec.sub_self, BitVec.toNat_ofNat, List.length_take]; omega
            case harea =>
              exact area_sub harea (show y.lo.toNat ≤ ((s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) - 8#64).toNat by omega)
                (show ((s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) - 8#64).toNat ≤ s.regs.rsp.toBitVec.toNat by omega)
            case hal => show (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)).toNat % 16 = 0; omega
            case hdf => rfl
            case hend =>
              intro ra' a' s' hg' hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                (end_any hm' (by xent))))
            case hret =>
              intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
              simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
              have hres4' : s4.regs.rax.toBitVec.toNat = v4.toNat := hres4
              xrun hk
              all_goals
                xend
                rw [cut8 (a := (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64))) hbX] at hm
                have hm5 := sat_conv hm (by xent)
                  (X86WP.Heap.Entails.of_eq (args_split (s.regs.rsp.toBitVec - 56#64 - (s2.regs.rax.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64)) (List.map (BitVec.ofNat 32) args) y.a.cnP (min (args.length - y.a.cnP) y.a.is.length) (by omega) (by omega)).symm)
                have hm6 := sat_conv hm5 (by xent)
                  (X86WP.Heap.Entails.of_eq (buf_split y.a.ibuf y.a.is (min (args.length - y.a.cnP) y.a.is.length) (by omega)).symm)
                have hM := model_call K n y.a y.fe y.e y.σ σ1 σ4 r args v4 hmr hm1' hargs h32 hm4
                first
                  | (have hz : BitVec.setWidth 32 s4.regs.rax.toBitVec = 0#32 := by assumption
                     rw [resB_false hres4' hz, Bool.false_and] at hM
                     exact idx_ret_buf V K _ σ4 x4 φ4 (vs := (List.map (BitVec.ofNat 32) args)) (kk := kk) hLl hbX hTX hsp (by omega) rfl
                       (by first | rfl | exact hdf) hsaved hkept hM rfl hrep4 (hG1.trans hgeo4) (hX1.trans hext4)
                       (Nat.le_trans hφ4 hΦ1) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext4 hX1_pk hext4_pk)
                       (Satisfies.mono (by simp only [KnotWords, LimitCell, FuelCell, TowerCell]; xent) hm6))
                  | (have hb : (BitVec.setWidth 32 s4.regs.rax.toBitVec == 0#32) = false := by assumption
                     have hmr8 : (s2.regs.rax.toBitVec - s.regs.rdx.toBitVec >>> 32 == s.regs.r8.toBitVec) = false :=
                       by assumption
                     have hne : (args.length - y.a.cnP == y.a.is.length) = false := by
                       rw [beq_eq_false_iff_ne] at hmr8 ⊢
                       intro heq; apply hmr8; apply BitVec.eq_of_toNat_eq; rw [hmT, h8]; omega
                     rw [resB_true hres4' hb, hne, Bool.true_and] at hM
                     exact idx_ret_buf V K _ σ4 x4 φ4 (vs := (List.map (BitVec.ofNat 32) args)) (kk := kk) hLl hbX hTX hsp (by omega) rfl
                       (by first | rfl | exact hdf) hsaved hkept hM rfl hrep4 (hG1.trans hgeo4) (hX1.trans hext4)
                       (Nat.le_trans hφ4 hΦ1) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext4 hX1_pk hext4_pk)
                       (Satisfies.mono (by simp only [KnotWords, LimitCell, FuelCell, TowerCell]; xent) hm6))
                  | (have hb : (BitVec.setWidth 32 s4.regs.rax.toBitVec == 0#32) = false := by assumption
                     have hmr8 : s2.regs.rax.toBitVec - s.regs.rdx.toBitVec >>> 32 = s.regs.r8.toBitVec := by assumption
                     have heq : (args.length - y.a.cnP == y.a.is.length) = true := by
                       have := congrArg BitVec.toNat hmr8; rw [hmT, h8] at this
                       exact beq_iff_eq.2 (by omega)
                     rw [resB_true hres4' hb, heq, Bool.true_and] at hM
                     exact idx_ret_buf V K _ σ4 x4 φ4 (vs := (List.map (BitVec.ofNat 32) args)) (kk := kk) hLl hbX hTX hsp (by omega) rfl
                       (by first | rfl | exact hdf) hsaved hkept hM rfl hrep4 (hG1.trans hgeo4) (hX1.trans hext4)
                       (Nat.le_trans hφ4 hΦ1) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext4 hX1_pk hext4_pk)
                       (Satisfies.mono (by simp only [KnotWords, LimitCell, FuelCell, TowerCell]; xent) hm6))

theorem iota_index_ok_meets_code {k : Nat} (hk : XInfixAt code k) {ndp : Nat} (hndp : ndp + 64 ≤ cStackSlack)
    (hpr : (piResidualK V ndp).Meets 0 (Kraken.Labels.label! "pi_residual"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (n : Nat) (hdl : (ConLecheX86.F2.Prove.F7.Arm.listC V K n).Meets 0 (Kraken.Labels.label! "defeq_list")) :
    (iotaIndexOkK V K n).Meets 0 (Kraken.Labels.label! "iota_index_ok") := by
  intro y R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [iotaIndexOkK, rmC, KnotWords, LimitCell, FuelCell, TowerCell, indexSig_xcells, BitVec.ofNat_eq_ofNat,
    BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts V K n y R ra t).runs_label (fun | .entry => r_entry V K hk hndp hpr hsl hsf n hdl y R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem iota_index_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.iota_index_ok k) {ndp : Nat}
    (hndp : ndp + 64 ≤ cStackSlack)
    (hpr : (ConLecheX86.F2.Prove.F7.IotaB.piResidualK V ndp).Meets 0 (Kraken.Labels.label! "pi_residual"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (n : Nat) (hdl : (ConLecheX86.F2.Prove.F7.Arm.listC V K n).Meets 0 (Kraken.Labels.label! "defeq_list")) :
    (ConLecheX86.F2.Prove.F7.IotaB.iotaIndexOkK V K n).Meets 0 (Kraken.Labels.label! "iota_index_ok") :=
  iota_index_ok_meets_code V K (code_eq_text ▸ hk) hndp hpr hsl hsf n hdl

end ConLecheX86.F2.Prove.F7.IotaB.Idx

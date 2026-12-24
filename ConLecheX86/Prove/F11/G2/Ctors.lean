import ConLecheX86.Prove.F11.G2.Forms
import ConLecheX86.Prove.F11.G2.EnvForms
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.Prove.F11.G2.Ctors

open ConLecheX86.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf

variable [XHost]

def b0 : Program := ⸨prog|
ib_check_ctors:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $24, %rsp
  movq %rdi, %rbx
  movl 24(%rbx), %ecx
  testl $1, %ecx
  setne %cl
  movzbl %cl, %ecx
  movl %esi, %esi
  leaq (%rsi,%rcx,2), %rax
  movq %rax, 0(%rsp)
  movq 48(%rbx), %rbp
  movl 0(%rbx), %r13d⸩

def b1 : Program := ⸨prog|
ib_check_ctors__mem:
  testq %r13, %r13
  je ib_check_ctors__done
  movl 16(%rbp), %r12d
  imulq $24, %r12, %r12
  addq 56(%rbx), %r12
  movl 20(%rbp), %eax
  movq %rax, 8(%rsp)⸩

def b2 : Program := ⸨prog|
ib_check_ctors__ctor:
  cmpq $0, 8(%rsp)
  je ib_check_ctors__next
  movq %rbx, %rdi
  movq %rbp, %rsi
  movq %r12, %rdx
  movq 0(%rsp), %rcx
  callq ib_check_sum_ctor
  addq $24, %r12
  decq 8(%rsp)
  jmp ib_check_ctors__ctor⸩

def b3 : Program := ⸨prog|
ib_check_ctors__next:
  addq $40, %rbp
  decq %r13
  jmp ib_check_ctors__mem⸩

def b4 : Program := ⸨prog|
ib_check_ctors__done:
  addq $24, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4

/-! ## Small facts -/

omit [XHost] in
theorem take_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ ROCells R ∗ Q) : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take hin)) ?_
  xent

omit [XHost] in
theorem give_sat {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (hin : InRO R a rec) (hm : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) : m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hin))
  xent

omit [XHost] in
theorem take2_sat {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (hm : m ⊨ ROCells R ∗ Q) :
    m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q)) := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (ro_take h1)) ?_
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono_left (ro_take h2))) ?_
  xent

omit [XHost] in
theorem give2_sat {R : RO} {a1 a2 : BitVec 64} {r1 r2 : List (BitVec 64)} {Q : SepProp} {m : Mem 64}
    (h1 : InRO R a1 r1) (h2 : InRO R a2 r2) (hm : m ⊨ (a1 ↦₆₄ᵣ* r1) ∗ ((a2 ↦₆₄ᵣ* r2) ∗ (ROCells R ∗ Q))) :
    m ⊨ ROCells R ∗ Q := by
  refine Satisfies.mono ?_ hm
  refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give h1))
  refine SepProp.entails_trans ?_ (sepConj_mono_left (sepConj_mono_left (ro_give h2)))
  xent

omit [XHost] in
/-- The frame's pushed cells and the mode cell given back to the stack area as bytes. -/
theorem weak_frame {A M16 M8 Rest : SepProp} {a1 a2 a3 a4 a5 a6 v1 v2 v3 v4 v5 v6 : BitVec 64} :
    A ∗ (a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ (a3 ↦₆₄ v3) ∗ (a4 ↦₆₄ v4) ∗ (a5 ↦₆₄ v5) ∗ M16 ∗ M8 ∗ (a6 ↦₆₄ v6) ∗ Rest ⊢
      A ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ memRegion a5 8 ∗ M16 ∗ M8 ∗
        memRegion a6 8 ∗ Rest :=
  sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))

theorem ro_acc {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (hin : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := hin
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hacc.1.sub _ _ (by lia)
    · exact ih hacc.2 hc

omit [XHost] in
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗
      (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h, show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) = r - 56#64 := rfl
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-! ## The model, one constructor at a time -/

/-- The block the model checks: `p` with the caller's `isProp`. -/
abbrev pp (x : CtorsA) : BlockShape := { x.p with isProp := x.isProp }

/-- What the loops have done: every run of the rest from `σi` is a run of the whole model from `σ0`. -/
def Done (whole rest : RM Unit) (σ0 σi : RState) : Prop :=
  ∀ σ', rest σi = .ok ((), σ') → whole σ0 = .ok ((), σ')

omit [XHost] in
theorem Done.refl (w : RM Unit) (σ : RState) : Done w w σ σ := fun _ h => h

omit [XHost] in
theorem Done.bind {w a b : RM Unit} {σ0 σi σj : RState} (hd : Done w (a >>= fun _ => b) σ0 σi)
    (ha : a σi = .ok ((), σj)) : Done w b σ0 σj := by
  intro σ' h; apply hd; rw [RM.bind_ok ha]; exact h

omit [XHost] in
theorem Done.congr {w r r' : RM Unit} {σ0 σi : RState} (hd : Done w r σ0 σi) (e : r' = r) :
    Done w r' σ0 σi := e ▸ hd

omit [XHost] in
theorem getD_of_lt {α : Type} [Inhabited α] {l : List α} {i : Nat} (hi : i < l.length) :
    l.getD i default = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

omit [XHost] in
theorem and1_bool (x : BitVec 32) : (!(x &&& 1#32 == 0#32)) = x.getLsbD 0 := by
  have h1 : (x &&& 1#32).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  have h2 : x.getLsbD 0 = (x.toNat % 2 == 1) := by
    simp [BitVec.getLsbD, Nat.testBit]
  rw [h2]
  have h3 : (x &&& 1#32 == 0#32) = ((x &&& 1#32).toNat == 0) := by
    cases h : (x &&& 1#32 == 0#32) <;> cases h' : ((x &&& 1#32).toNat == 0) <;> simp_all [BitVec.toNat_eq]
  rw [h3, h1]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]

omit [XHost] in
theorem u32_toNat (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

omit [XHost] in
theorem LiveNm.ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : LiveNm st h) : LiveNm st' h := by
  unfold LiveNm at *
  cases hd : st.decodeN h with
  | none => rw [hd] at hl; cases hl
  | some n => rw [ConLecheX86.Link.decodeN_ext hx hd]; rfl

omit [XHost] in
theorem LiveL.ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : LiveL st h) : LiveL st' h := by
  unfold LiveL at *
  cases hv : st.viewL? h with
  | none => rw [hv] at hl; cases hl
  | some v => rw [Store.Ext.viewL? hx hv]; rfl

omit [XHost] in
theorem CVLiveN.ext {st st' : Store} (hx : st.Ext st') {cv : CValH} (h : CVLiveN st cv) : CVLiveN st' cv :=
  ⟨CVLive.ext hx h.1, LiveNm.ext hx h.2.1, fun n hn => LiveNm.ext hx (h.2.2 n hn)⟩

omit [XHost] in
theorem ShapeLive.ext {st st' : Store} (hx : st.Ext st') {p : BlockShape} (h : ShapeLive st p) :
    ShapeLive st' p :=
  ⟨fun ms hms => ⟨CVLiveN.ext hx (h.1 ms hms).1, LiveE.ext hx (h.1 ms hms).2.1,
      fun c hc => CVLiveN.ext hx ((h.1 ms hms).2.2 c hc)⟩,
    LiveL.ext hx h.2.1, fun n hn => LiveNm.ext hx (h.2.2 n hn)⟩

/-- Every constructor of the first `i` members has `3 nF < 2^32`. -/
def BndM (ms : List MemberShape) (i : Nat) : Prop := ∀ m ∈ ms.take i, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32

/-- The first `j` constructors of member `i` have `3 nF < 2^32`. -/
def BndC (ms : List MemberShape) (i j : Nat) : Prop :=
  ∀ c ∈ (ms.getD i default).ctors.take j, 3 * c.2 < 2 ^ 32

omit [XHost] in
theorem BndM.zero (ms : List MemberShape) : BndM ms 0 := by intro m hm; simp at hm

omit [XHost] in
theorem BndC.zero (ms : List MemberShape) (i : Nat) : BndC ms i 0 := by intro c hc; simp at hc

omit [XHost] in
theorem BndM.succ {ms : List MemberShape} {i j : Nat} (hi : i < ms.length) (hm : BndM ms i) (hc : BndC ms i j)
    (hj : (ms.getD i default).ctors.length ≤ j) : BndM ms (i + 1) := by
  intro m hm' c hc'
  rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hi] at hm'
  rcases hm' with h | h
  · exact hm m h c hc'
  · have e : m = ms.getD i default := by rw [getD_of_lt hi]; simpa using h
    subst e
    exact hc c (by rw [List.take_of_length_le hj]; exact hc')

omit [XHost] in
theorem BndC.succ {ms : List MemberShape} {i j : Nat} (hj : j < (ms.getD i default).ctors.length)
    (hc : BndC ms i j) {n : Nat} (hx : 3 * (n + ((ms.getD i default).ctors.getD j default).2) < 2 ^ 32) :
    BndC ms i (j + 1) := by
  intro c hc'
  rw [List.take_add_one, List.mem_append, List.getElem?_eq_getElem hj] at hc'
  rcases hc' with h | h
  · exact hc c h
  · have e : c = (ms.getD i default).ctors.getD j default := by rw [getD_of_lt hj]; simpa using h
    subst e
    lia

omit [XHost] in
theorem BndM.all {ms : List MemberShape} {i : Nat} (h : BndM ms i) (hi : ms.length ≤ i) :
    ∀ m ∈ ms, ∀ c ∈ m.ctors, 3 * c.2 < 2 ^ 32 := by
  rw [BndM, List.take_of_length_le hi] at h; exact h

/-! ## The cuts -/

variable (T : TierI)

/-- The mode word at `[rsp]`: `isProp + 2 large`. -/
def modeW (x : CtorsA) : BitVec 64 := BitVec.ofNat 64 (x.isProp.toNat + 2 * x.p.large.toNat)

omit [XHost] in
theorem modeW_eq (x : CtorsA) (rsi w : BitVec 64) (hsi : (BitVec.setWidth 32 rsi).toNat = x.isProp.toNat)
    (hl : (BitVec.setWidth 32 w).getLsbD 0 = x.p.large) :
    BitVec.setWidth 64 (BitVec.setWidth 32 rsi) +
      BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (!BitVec.setWidth 32 (w >>> 0) &&& 1#32 == 0#32).toNat)) *
        2#64 = modeW x := by
  rw [BitVec.ushiftRight_zero, and1_bool, hl]
  apply BitVec.eq_of_toNat_eq
  have hb := (BitVec.setWidth 32 rsi).isLt
  unfold modeW
  cases hp : x.isProp <;> cases hg : x.p.large <;> simp_all [BitVec.toNat_add]

end ConLecheX86.Prove.F11.G2.Ctors

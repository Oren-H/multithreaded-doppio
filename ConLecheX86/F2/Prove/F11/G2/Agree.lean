import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Prove.F11.G2.Agree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11.G2

def b0 : Program := ⸨prog|
ib_check_agree:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    subq $24, %rsp
    movl 12(%rdi), %r13d
    movl 0(%rdi), %r12d
    movq 48(%rdi), %rbx
    movl 4(%rbx), %eax
    movq %rax, 0(%rsp)
    movl (%rsi), %eax
    movq %rax, 8(%rsp)
    leaq 4(%rsi), %rbp
    addq $40, %rbx
    decq %r12
    je ib_check_agree__done⸩

def b1 : Program := ⸨prog|
ib_check_agree__loop:
    movq %r13, %rdi
    movq 0(%rsp), %rsi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je cl_exhausted
    movq %rdx, 16(%rsp)
    movq %r13, %rdi
    movl 4(%rbx), %esi
    xorl %edx, %edx
    callq ib_open_pis
    testq %rax, %rax
    je cl_reject
    movq %rdx, %rdi
    movq 16(%rsp), %rsi
    movq %r13, %rdx
    xorl %ecx, %ecx
    callq ib_check_struct_doms
    testl %eax, %eax
    je cl_reject
    movl (%rbp), %edi
    movq 8(%rsp), %rsi
    callq lvl_equiv
    cmpl $1, %eax
    je ib_check_agree__next
    testl %eax, %eax
    je cl_reject
    jmp cl_decline⸩

def b2 : Program := ⸨prog|
ib_check_agree__next:
    addq $40, %rbx
    addq $4, %rbp
    decq %r12
    jne ib_check_agree__loop⸩

def b3 : Program := ⸨prog|
ib_check_agree__done:
    addq $24, %rsp
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_agree := by rfl

/-! ## The model -/

section Model

variable {α β : Type}

theorem bind_ok_inv {m : RM α} {f : α → RM β} {σ σ' : RState} {v : β} (h : (m >>= f) σ = .ok (v, σ')) :
    ∃ w σ1, m σ = .ok (w, σ1) ∧ f w σ1 = .ok (v, σ') := by
  have e : (m >>= f) σ = (do let p ← m σ; f p.1 p.2 : Except Stop (β × RState)) := rfl
  rw [e] at h
  cases hm : m σ with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem unwrapOr_ok {o : Option α} {e : CheckError} {σ σ1 : RState} {a : α}
    (h : @unwrapOr RState α o e σ = .ok (a, σ1)) : o = some a ∧ σ1 = σ := by
  cases o with
  | none => cases h
  | some x =>
    have h' : (pure x : RM α) σ = .ok (a, σ1) := h
    cases h'; exact ⟨rfl, rfl⟩

theorem unwrapOr_some (a : α) (e : CheckError) (σ : RState) :
    @unwrapOr RState α (some a) e σ = .ok (a, σ) := rfl

/-- **The domain walk of `ib_check_struct_doms` answering `true` is `checkBlockDomsAt`'s run** (the same reads and
compares; a `false` is the block's REJECT, a give-up). -/
theorem doms_ok (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (off : Nat) (fvs doms : List Handle) :
    ∀ (n : Nat) {σ σ' : RState}, @structDomsB RState I mode fe off fvs doms n σ = .ok (true, σ') →
      @checkBlockDomsAt RState I mode fe off fvs doms n σ = .ok ((), σ')
  | 0, σ, σ', h => by
    have h' : (pure true : RM Bool) σ = .ok (true, σ') := h
    cases h'; rfl
  | j + 1, σ, σ', h => by
    unfold structDomsB at h
    obtain ⟨a, σ1, h1, h⟩ := bind_ok_inv h
    obtain ⟨b, σ2, h2, h⟩ := bind_ok_inv h
    obtain ⟨aT, σ3, h3, h⟩ := bind_ok_inv h
    obtain ⟨c, σ4, h4, h⟩ := bind_ok_inv h
    obtain ⟨ha, rfl⟩ := unwrapOr_ok h1
    obtain ⟨hb, rfl⟩ := unwrapOr_ok h2
    unfold checkBlockDomsAt
    rw [ha, hb, RM.bind_ok (unwrapOr_some a _ _), RM.bind_ok (unwrapOr_some b _ _), RM.bind_ok h3,
      RM.bind_ok h4]
    cases c with
    | false =>
      have h' : (pure false : RM Bool) σ4 = .ok (true, σ') := h
      cases h'
    | true =>
      exact doms_ok I mode fe off fvs doms j h

/-- **One member of the agreement**: the two openings, the domains' walk answering `true`, the sorts equivalent. -/
theorem agree_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (cv0 : CValH)
    (s0 : Handle) (cv : CValH) (s : Handle) (rest : List (CValH × Handle))
    {σ0 σ1 σ2 σ3 σ4 : RState} {fvs0 fvs : List Handle} {r0 r : Handle}
    (h1 : @openPisAtFvarsFF2 RState I nP cv0.type 0 σ0 = .ok (some (fvs0, r0), σ1))
    (h2 : @openPisAtFvarsFF2 RState I nP cv.type 0 σ1 = .ok (some (fvs, r), σ2))
    (hl : fvs.length = fvs0.length)
    (h3 : @structDomsM RState I mode fe 0 fvs fvs0 nP σ2 = .ok (true, σ3))
    (h4 : @lvlEq? RState I s s0 σ3 = .ok (some true, σ4)) :
    @checkBlockAgreeF2 RState I mode fe nP cv0 s0 ((cv, s) :: rest) σ0 =
      @checkBlockAgreeF2 RState I mode fe nP cv0 s0 rest σ4 := by
  unfold structDomsM at h3
  obtain ⟨doms, σ2', hd, h3⟩ := bind_ok_inv h3
  have h3' := doms_ok I mode fe 0 fvs doms nP h3
  rw [checkBlockAgreeF2.eq_2]
  rw [RM.bind_ok h1, RM.bind_ok (unwrapOr_some _ _ _), RM.bind_ok h2, RM.bind_ok (unwrapOr_some _ _ _)]
  simp only [hl, beq_self_eq_true, ↓reduceIte]
  rw [RM.bind_ok hd, RM.bind_ok h3', RM.bind_ok h4,
    RM.bind_ok (show @liftFueled RState Bool "level comparison" (some true) σ4 = .ok (true, σ4) from rfl)]
  rfl

end Model

/-! ## The loop's model invariant -/

/-- The members after member 0 with the sorts `ib_check_tele` answered (the model's `rest`). -/
def restOf (x : AgreeA) : List (CValH × Handle) := ((x.p.members.drop 1).map (·.cvT)).zip (x.ss.drop 1)

/-- What the loop has done after `i` members: every continuation of the model from `σi` on the rest is a run of the
whole model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (cv0 : CValH) (s0 : Handle)
    (rest : List (CValH × Handle)) (σ0 : RState) (i : Nat) (σi : RState) : Prop :=
  ∀ σ', @checkBlockAgreeF2 RState I mode fe nP cv0 s0 (rest.drop i) σi = .ok ((), σ') →
    @checkBlockAgreeF2 RState I mode fe nP cv0 s0 rest σ0 = .ok ((), σ')

theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (cv0 : CValH)
    (s0 : Handle) (rest : List (CValH × Handle)) (σ0 : RState) : Done I mode fe nP cv0 s0 rest σ0 0 σ0 :=
  fun _ h => h

theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat} {cv0 : CValH}
    {s0 : Handle} {rest : List (CValH × Handle)} {σ0 σi σj : RState} {i : Nat} (hi : i < rest.length)
    (hd : Done I mode fe nP cv0 s0 rest σ0 i σi)
    (hs : @checkBlockAgreeF2 RState I mode fe nP cv0 s0 (rest[i] :: rest.drop (i + 1)) σi =
      @checkBlockAgreeF2 RState I mode fe nP cv0 s0 (rest.drop (i + 1)) σj) :
    Done I mode fe nP cv0 s0 rest σ0 (i + 1) σj := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, hs]; exact h

theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat} {cv0 : CValH}
    {s0 : Handle} {rest : List (CValH × Handle)} {σ0 σn : RState}
    (hd : Done I mode fe nP cv0 s0 rest σ0 rest.length σn) :
    @checkBlockAgreeF2 RState I mode fe nP cv0 s0 rest σ0 = .ok ((), σn) := by
  apply hd; rw [List.drop_length]; rfl

theorem restOf_length (x : AgreeA) (h : x.ss.length = x.p.members.length) :
    (restOf x).length = x.p.members.length - 1 := by
  simp [restOf, List.length_zip, h]

theorem restOf_get (x : AgreeA) (i : Nat) (hi : i < (restOf x).length) :
    (restOf x)[i] = ((x.p.members.getD (i + 1) default).cvT, x.ss.getD (i + 1) 0) := by
  have h1 : i < ((x.p.members.drop 1).map (·.cvT)).length := by
    have := hi; simp only [restOf, List.length_zip] at this; omega
  have h2 : i < (x.ss.drop 1).length := by
    have := hi; simp only [restOf, List.length_zip] at this; omega
  simp only [restOf, List.getElem_zip, List.getElem_map, List.getElem_drop]
  have h1' : 1 + i < x.p.members.length := by simp at h1; omega
  have h2' : 1 + i < x.ss.length := by simp at h2; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [Nat.add_comm i 1]

/-! ## Memory facts -/

/-- **The stack area at the frame of four pushed words and 24 bytes of locals** (`[r - 56, r)`). -/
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
  have e2 : r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 := by bv_omega
  have e3 : r - 48#64 + BitVec.ofNat 64 8 = r - 40#64 := by bv_omega
  have e4 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by bv_omega
  have e5 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by bv_omega
  have e6 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by bv_omega
  have e7 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by bv_omega
  have e8 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  simp only [sepConj_assoc]

/-- The stack area at the frame of seven words, from the frame's bottom `r` (the entry's `rsp` is `r + 56`). -/
theorem stack7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗
      (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗ (memRegion (r + 32#64) 8 ∗
        (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗ memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e1 : r + 56#64 - 56#64 = r := by bv_omega
  have e2 : r + 56#64 - 48#64 = r + 8#64 := by bv_omega
  have e3 : r + 56#64 - 40#64 = r + 16#64 := by bv_omega
  have e4 : r + 56#64 - 32#64 = r + 24#64 := by bv_omega
  have e5 : r + 56#64 - 24#64 = r + 32#64 := by bv_omega
  have e6 : r + 56#64 - 16#64 = r + 40#64 := by bv_omega
  have e7 : r + 56#64 - 8#64 = r + 48#64 := by bv_omega
  rw [e1, e2, e3, e4, e5, e6, e7]

/-- The access fact of a record of the chunks. -/
theorem ro_rdok [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub _ _ (by omega)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

/-- A W_IB list is a span of `4 n` bytes. -/
theorem ibList_mem (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil => rw [List.length_nil, Nat.mul_zero, memRegion_zero]; exact SepProp.entails_refl _
  | cons v vs ih =>
    have hm : 4 * (v :: vs).length = 4 + 4 * vs.length := by simp; omega
    rw [hm, memRegion_split L 4 (4 * vs.length) (by rw [← hm]; exact h)]
    show (L ↦₃₂ v) ∗ IbList (L + 4#64) vs ⊢ _
    refine sepConj_mono ?_ (ih (L + 4#64) (by simp at h; omega))
    have := pointsToBytes_memRegion L (unpack32 v)
    rw [← pointsTo32_eq_pointsToBytes] at this; exact this

/-- A record made in the room, given back as bytes. -/
theorem roomWith_mem {rt rt' r : BitVec 64} {vs : List (BitVec 32)} (h : 4 * vs.length ≤ 2 ^ 64) :
    RoomWith rt rt' r (4 * vs.length) (IbList r vs) ⊢ memRegion rt (rt'.toNat - rt.toNat) := by
  intro hh hp
  unfold RoomWith at hp
  rw [SepProp.pure_sepConj] at hp
  obtain ⟨⟨h1, h2⟩, hp⟩ := hp
  have hr' := rt'.isLt
  have e : (r + BitVec.ofNat 64 (4 * vs.length)).toNat = r.toNat + 4 * vs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp' := (sepConj_mono_right (sepConj_mono_left (ibList_mem r vs h))) hh hp
  have k1 : memRegion r (4 * vs.length) =
      memRegion r ((r + BitVec.ofNat 64 (4 * vs.length)).toNat - r.toNat) := by
    rw [e]; congr 1; omega
  have k2 : memRegion (r + BitVec.ofNat 64 (4 * vs.length)) (rt'.toNat - (r.toNat + 4 * vs.length)) =
      memRegion (r + BitVec.ofNat 64 (4 * vs.length)) (rt'.toNat - (r + BitVec.ofNat 64 (4 * vs.length)).toNat) := by
    rw [e]
  rw [k1, k2, ← sepConj_assoc, junk_join h1 (by omega), junk_join (by omega) (by omega)] at hp'
  exact hp'

/-! ## The cuts -/

variable [XHost] (T : TierI)

/-- The ghost of the loop head (and of the end) after `i` members: the model state, the image, the fuel word, the
room's top, the SHAPE header, the two locals (member 0's type, `s₀`). -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  hdr : List (BitVec 64)
  w0 : BitVec 64
  w1 : BitVec 64

inductive Cut (T : TierI) | entry | loop (g : G T) | done (g : G T)

/-- The member 0's former and `s₀` of the model. -/
abbrev cv0 (x : AgreeA) : CValH := (x.p.members.getD 0 default).cvT
abbrev s0 (x : AgreeA) : Handle := x.ss.getD 0 0

/-- The facts of the loop head and of the end (registers and ghost) after `g.i` members. -/
def Inv (nd : Nat) (a : IArgs T AgreeA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = ConLecheX86.Prove.F11.G2.shMembers g.hdr + BitVec.ofNat 64 (40 * (g.i + 1)) ∧
    s.regs.rbp.toBitVec = a.a.Sl + BitVec.ofNat 64 (4 * (g.i + 1)) ∧
    s.regs.r13.toBitVec.toNat = a.a.p.nP ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (agreeC T nd).args a s0 ∧ (agreeC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    g.w0.toNat = (cv0 a.a).type ∧ g.w1.toNat = s0 a.a ∧
    Done T.I a.a.mode a.fe a.a.p.nP (cv0 a.a) (s0 a.a) (restOf a.a) a.σ g.i g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- The memory of the loop head and of the end. -/
def Mem (a : IArgs T AgreeA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.w1) ∗ (s.regs.rsp.toBitVec ↦₆₄ g.w0) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    ROCells a.a.R ∗ IbList a.a.Sl (u32s a.a.ss) ∗ memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

def cuts (nd : Nat) (a : IArgs T AgreeA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_check_agree" | .loop _ => "ib_check_agree__loop" | .done _ => "ib_check_agree__done"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (agreeC T nd).args a s ∧ (agreeC T nd).acc a s
    | .loop g => fun s => Inv T nd a t s g ∧ s.regs.r12.toBitVec.toNat = a.a.p.members.length - 1 - g.i ∧
        g.i + 1 < a.a.p.members.length
    | .done g => fun s => Inv T nd a t s g ∧ g.i + 1 = a.a.p.members.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((agreeC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (Mem T a R ra t s g)
    | .done g => fun s => SepProp.Satisfies (Mem T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.p.members.length - g.i
    | .done _ => fun _ => 0

theorem r_done {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T AgreeA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((agreeC T nd).Outcome 0 a R ra t) (.done g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hIn, hH, hw0, hw1,
    hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hiN⟩ := hpre
  obtain ⟨-, -, ⟨-, -, hssl, -, -⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  delta Mem
  xrun hk
  xend
  have hiR : g.i = (restOf a.a).length := by rw [restOf_length _ hssl]; omega
  have hd' := hiR ▸ hdone
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨Done.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
  · show _ = t.regs.rsp.toBitVec + 8#64
    rw [htsp]; bv_omega
  rw [htsp, stack7 (by rw [← htsp]; omega)]
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _))))))))) hm
  simp only [agreeSig]
  xsep hm'

/-- The entry's memory with copies of the SHAPE header and member 0's MS entry, the first cell of `Sl` apart, and
the frame's seven words. -/
theorem entry_mem {R : RO} {pa ma Sl : BitVec 64} {hdr e0 : List (BitVec 64)} {s0w : BitVec 32}
    {vs : List (BitVec 32)} {A B C F : SepProp}
    (hIn : InRO R pa hdr) (hIn0 : InRO R ma e0) (hv : vs.getD 0 0#32 = s0w) (h0 : 0 < vs.length) :
    A ∗ B ∗ C ∗ (ROCells R ∗ IbList Sl vs) ∗ F ⊢
      A ∗ B ∗ C ∗ ((ROCells R ∗ (pa ↦₆₄ᵣ* hdr) ∗ (ma ↦₆₄ᵣ* e0)) ∗
        ((Sl ↦₃₂ s0w) ∗ IbList (Sl + 4#64) (vs.drop 1))) ∗ F := by
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono ?_ ?_))))
  · refine SepProp.entails_trans (ro_take hIn) ?_
    refine SepProp.entails_trans (sepConj_mono_left (ro_take hIn0)) ?_
    xent
  · show X86WP.Heap.pointsToWords32 Sl vs ⊢ _
    rw [WordList.words32_cell Sl vs 0 h0, hv]
    simp only [Nat.mul_zero, List.take_zero, Nat.zero_add]
    have e : Sl + BitVec.ofNat 64 0 = Sl := by bv_omega
    rw [e]
    show _ ⊢ _ ∗ X86WP.Heap.pointsToWords32 _ _
    simp only [X86WP.Heap.pointsToWords32_nil, emp_sepConj]
    exact SepProp.entails_refl _

/-- The inverse of `entry_mem`'s split: the copies given back, the first cell of `Sl` joined again. -/
theorem entry_back {R : RO} {pa ma Sl : BitVec 64} {hdr e0 : List (BitVec 64)} {s0w : BitVec 32}
    {vs : List (BitVec 32)}
    (hIn : InRO R pa hdr) (hIn0 : InRO R ma e0) (hv : vs.getD 0 0#32 = s0w) (h0 : 0 < vs.length) :
    (ROCells R ∗ (pa ↦₆₄ᵣ* hdr) ∗ (ma ↦₆₄ᵣ* e0)) ∗ ((Sl ↦₃₂ s0w) ∗ IbList (Sl + 4#64) (vs.drop 1)) ⊢
      ROCells R ∗ IbList Sl vs := by
  refine sepConj_mono ?_ ?_
  · refine SepProp.entails_trans ?_ (ro_give hIn)
    refine SepProp.entails_trans ?_ (sepConj_mono_left (ro_give hIn0))
    xent
  · show _ ⊢ X86WP.Heap.pointsToWords32 Sl vs
    rw [WordList.words32_cell Sl vs 0 h0, hv]
    simp only [Nat.mul_zero, List.take_zero, Nat.zero_add]
    have e : Sl + BitVec.ofNat 64 0 = Sl := by bv_omega
    rw [e]
    simp only [X86WP.Heap.pointsToWords32_nil, emp_sepConj]
    exact SepProp.entails_refl _

theorem addr7 (r : BitVec 64) : r - 56#64 + 56#64 = r ∧ r - 56#64 + 48#64 = r - 8#64 ∧
    r - 56#64 + 40#64 = r - 16#64 ∧ r - 56#64 + 32#64 = r - 24#64 ∧ r - 56#64 + 24#64 = r - 32#64 ∧
    r - 56#64 + 16#64 = r - 40#64 ∧ r - 56#64 + 8#64 = r - 48#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem dec_facts {K : BitVec 64} {n : Nat} (hK : K.toNat = n) (hn : 0 < n) : (K - 1#64).toNat = n - 1 := by
  bv_omega

theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T AgreeA) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts T nd a R ra t).Region ((agreeC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, ⟨hdr, hIn, hH⟩, hlive⟩, hsi, hssl, hss0, hss⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRO, hSlr⟩, harea⟩ := id hacc
  obtain ⟨hlen9, hK, hNP, hRS, hLg, hLps, hms⟩ := id hH
  have hk1 : 0 < a.a.p.members.length := by omega
  obtain ⟨e0, hIn0, he0, hname0, htype0, -, -, -, -, -⟩ := hms 0 hk1
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hrh := ro_rdok hRO hIn
  have hre := ro_rdok hRO hIn0
  have hsl4 : RdOK a.a.Sl 4 := by
    have := hSlr.sub 0 4 (by simp [u32s] at *; omega)
    simpa using this
  have hv0 : (u32s a.a.ss).getD 0 0#32 = BitVec.ofNat 32 (s0 a.a) := by
    cases hss : a.a.ss with
    | nil => rw [hss] at hss0; simp at hss0
    | cons x xs => simp [s0, hss, u32s]
  have hl0 : 0 < (u32s a.a.ss).length := by simp [u32s]; omega
  have e40 : ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0) = hdr.getD 6 0#64 := by
    show hdr.getD 6 0#64 + BitVec.ofNat 64 (40 * 0) = _; simp
  rw [e40] at hIn0 hre
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := id hsaved
  have hr13 : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32))).toNat = a.a.p.nP := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hNP
  have hw0 : (BitVec.setWidth 64 (BitVec.setWidth 32 (e0.getD 0 0#64 >>> 32))).toNat = (cv0 a.a).type := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    show (hi32 e0 0).toNat = _
    rw [htype0]; simp [cv0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1]
  have hs0e : s0 a.a = a.a.ss[0] := by simp [s0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hss0]
  have hs0lt : s0 a.a < 2 ^ 32 := by rw [hs0e]; exact (hss _ (List.getElem_mem hss0)).2
  have hw1 : (BitVec.setWidth 64 (BitVec.ofNat 32 (s0 a.a))).toNat = s0 a.a := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs0lt,
      Nat.mod_eq_of_lt (Nat.lt_trans hs0lt (by decide))]
  have hkv : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.members.length := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hK
  have hdec := dec_facts hkv hk1
  have hkb := (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).isLt
  have hinv : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 →
      s'.regs.rbx.toBitVec = hdr.getD 6 0#64 + 40#64 → s'.regs.rbp.toBitVec = s.regs.rsi.toBitVec + 4#64 →
      s'.regs.r13.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)) →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false → Kept t s' →
      Inv T nd a t s' ⟨0, a.σ, a.x, a.φ, a.rt, hdr, BitVec.setWidth 64 (BitVec.setWidth 32 (e0.getD 0 0#64 >>> 32)),
        BitVec.setWidth 64 (BitVec.ofNat 32 (s0 a.a))⟩ := by
    intro s' e1 e2 e3 e4 e5 e6 e7 e8
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e7, e8, ?_, ?_, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hIn, hH, hw0,
      hw1, Done.zero _ _ _ _ _ _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
      Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩
    · rw [e1, ← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · rw [e2]; rfl
    · rw [e3, hsi]; rfl
    · rw [e4]; exact hr13
    · rw [e5, h14']
    · rw [e6, h15']
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  simp only [agreeC, ibC, agreeSig, MachineData.noMem]
  refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right (sepConj_mono_left
    (entry_mem hIn hIn0 hv0 hl0))) hm) ?_
  have hlen8 : 8 < hdr.length := by omega
  have he05 : 4 < e0.length := by omega
  rw [← hsp, frame7 h56, ← hdi, ← hsi]
  rw [← hdi] at hrh
  rw [← hsi] at hsl4
  xrun hk
  · rename_i hz
    have hk1' : a.a.p.members.length = 1 := by
      have := congrArg BitVec.toNat hz; rw [hdec] at this; simp at this; omega
    xcut (.done ⟨0, a.σ, a.x, a.φ, a.rt, hdr, BitVec.setWidth 64 (BitVec.setWidth 32 (e0.getD 0 0#64 >>> 32)),
      BitVec.setWidth 64 (BitVec.ofNat 32 (s0 a.a))⟩)
    · exact ⟨hinv _ rfl rfl rfl rfl rfl rfl hdf hkept, by omega⟩
    · rw [hbx, hbp, h12, h13, hdi, hsi] at hm
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (entry_back hIn hIn0 hv0 hl0))))))))))))) hm
      delta Mem
      simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := addr7 s.regs.rsp.toBitVec
      rw [a1, a2, a3, a4, a5, a6, a7]
      xsep hm'
  · rename_i hz
    have hne : a.a.p.members.length ≠ 1 := by
      intro h1; rw [h1] at hdec
      have : BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) - 1#64 = 0#64 :=
        BitVec.eq_of_toNat_eq (by rw [hdec]; rfl)
      rw [this] at hz; simp at hz
    xcut (.loop ⟨0, a.σ, a.x, a.φ, a.rt, hdr, BitVec.setWidth 64 (BitVec.setWidth 32 (e0.getD 0 0#64 >>> 32)),
      BitVec.setWidth 64 (BitVec.ofNat 32 (s0 a.a))⟩)
    · exact ⟨hinv _ rfl rfl rfl rfl rfl rfl hdf hkept, hdec.trans (by omega), by omega⟩
    · rw [hbx, hbp, h12, h13, hdi, hsi] at hm
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (entry_back hIn hIn0 hv0 hl0))))))))))))) hm
      delta Mem
      simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := addr7 s.regs.rsp.toBitVec
      rw [a1, a2, a3, a4, a5, a6, a7]
      xsep hm'
    · show a.a.p.members.length - 0 < 2 ^ 64
      omega

/-! ## The loop body -/

/-- The loop's memory with a copy of member `j`'s MS entry and the `j`th cell of `Sl` apart. -/
theorem loop_take {R : RO} {rb Sl rp : BitVec 64} {e1 : List (BitVec 64)} {vs : List (BitVec 32)} {j : Nat}
    {X : SepProp} (hIn : InRO R rb e1) (hj : j < vs.length) (hp : Sl + BitVec.ofNat 64 (4 * j) = rp) :
    ROCells R ∗ (IbList Sl vs ∗ X) ⊢
      (ROCells R ∗ (rb ↦₆₄ᵣ* e1)) ∗ (((rp ↦₃₂ vs.getD j 0#32) ∗
        (IbList Sl (vs.take j) ∗ IbList (rp + 4#64) (vs.drop (j + 1)))) ∗ X) := by
  refine sepConj_mono (ro_take hIn) (sepConj_mono_left ?_)
  show X86WP.Heap.pointsToWords32 Sl vs ⊢ _
  rw [WordList.words32_cell Sl vs j hj, hp]
  exact SepProp.entails_refl _

theorem loop_back {R : RO} {rb Sl rp : BitVec 64} {e1 : List (BitVec 64)} {vs : List (BitVec 32)} {j : Nat}
    (hIn : InRO R rb e1) (hj : j < vs.length) (hp : Sl + BitVec.ofNat 64 (4 * j) = rp) :
    (ROCells R ∗ (rb ↦₆₄ᵣ* e1)) ∗ ((rp ↦₃₂ vs.getD j 0#32) ∗
        (IbList Sl (vs.take j) ∗ IbList (rp + 4#64) (vs.drop (j + 1)))) ⊢
      ROCells R ∗ IbList Sl vs := by
  refine sepConj_mono (ro_give hIn) ?_
  show _ ⊢ X86WP.Heap.pointsToWords32 Sl vs
  rw [WordList.words32_cell Sl vs j hj, hp]
  exact SepProp.entails_refl _

theorem sat_pure2 {φ ψ : Prop} {X : SepProp} {m : DataMem} (hm : m ⊨ ⌜φ⌝ ∗ (⌜ψ⌝ ∗ X)) : φ ∧ ψ := by
  obtain ⟨h, hh, -⟩ := hm; rw [pure_sepConj, pure_sepConj] at hh; exact ⟨hh.1, hh.2.1⟩

theorem wpS_pure2 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ ψ : Prop} {Y : SepProp} (h : φ → ψ → wpS p Q E s (SepProp.Satisfies Y)) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ (⌜ψ⌝ ∗ Y))) := fun m hm => by
  have ⟨h1, h2⟩ := sat_pure2 hm
  rw [pure_sepConj_of_true h1, pure_sepConj_of_true h2] at hm
  exact h h1 h2 m hm

theorem out_pull (A B C D E : SepProp) (φ ψ : Prop) :
    A ∗ (B ∗ (C ∗ ((emp ∗ (⌜φ⌝ ∗ (⌜ψ⌝ ∗ D))) ∗ E))) = ⌜φ⌝ ∗ (⌜ψ⌝ ∗ (A ∗ (B ∗ (C ∗ (D ∗ E))))) := by
  rw [emp_sepConj, sepConj_assoc, sepConj_assoc]
  rw [sepConj_pure_left_comm C φ, sepConj_pure_left_comm B φ, sepConj_pure_left_comm A φ]
  rw [sepConj_pure_left_comm C ψ, sepConj_pure_left_comm B ψ, sepConj_pure_left_comm A ψ]

/-- A record made in the room (its bound facts apart), given back as bytes. -/
theorem room_join {rt rt' r : BitVec 64} {vs : List (BitVec 32)} {n : Nat} (hn : 4 * vs.length = n)
    (h : n ≤ 2 ^ 64) (hb : rt.toNat ≤ r.toNat ∧ r.toNat + n ≤ rt'.toNat) :
    memRegion rt (r.toNat - rt.toNat) ∗ (IbList r vs ∗ memRegion (r + BitVec.ofNat 64 n) (rt'.toNat - (r.toNat + n)))
      ⊢ memRegion rt (rt'.toNat - rt.toNat) := by
  subst hn
  have := roomWith_mem (rt := rt) (rt' := rt') (r := r) h
  unfold RoomWith at this
  rw [pure_sepConj_of_true hb] at this
  exact this

theorem sat_swap {m : DataMem} {X A B F : SepProp} (hm : m ⊨ X) (h1 : X ⊢ A ∗ F) (h2 : A ⊢ B) : m ⊨ B ∗ F :=
  Satisfies.mono (SepProp.entails_trans h1 (sepConj_mono_left h2)) hm

theorem decL_ext {st st' : Store} (hx : st.Ext st') {u : Handle} (h : (st.decodeL u).isSome) :
    (st'.decodeL u).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [ConLecheX86.Link.decodeL_ext hx hv]; rfl

theorem ent_last (A R : SepProp) : A ∗ R ⊢ anyHeap ∗ R := sepConj_mono_left (SepProp.entails_anyHeap _)

theorem ent_skip {A X R : SepProp} (h : X ⊢ anyHeap ∗ R) : A ∗ X ⊢ anyHeap ∗ R := by
  refine SepProp.entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (SepProp.entails_anyHeap _)

/-- Everything but the caller's frame `R` given up as any heap. -/
local macro "agreeDrop" : tactic => `(tactic| repeat (first | exact ent_last _ _ | apply ent_skip))

theorem sub_toNat_le {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : (b - a).toNat = b.toNat - a.toNat := by
  rw [BitVec.toNat_sub]; have := a.isLt; have := b.isLt; omega

theorem live_of_view {st : Store} {f : Handle} {i : Nat} {ty : Handle} (hv : st.viewE? f = some (.fvar i ty)) :
    LiveE st f := by
  show (st.viewE? f).isSome; rw [hv]; rfl

theorem room_rd [XHost] {rt rl F : BitVec 64} {n : Nat} (hw : WrOK rt (rl.toNat - rt.toNat))
    (h1 : rt.toNat ≤ F.toNat) (h2 : F.toNat + n ≤ rl.toNat) : RdOK F n :=
  RdOK.within_wr hw (by rw [sub_toNat_le h1]; omega)

theorem junk_ent {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  rw [junk_join h1 h2]; exact SepProp.entails_refl _

theorem ob3K_one {v : Option Bool} (h : ob3K v = 1) : v = some true := by
  rcases v with _ | _ | _ <;> simp [ob3K] at h ⊢

theorem r_loop {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (hle : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (a : IArgs T AgreeA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((agreeC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0', hs0, hargs, hacc⟩, hal, hIn, hH, hw0, hw1,
    hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hr12, hiN⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, -, hssl, hss0, hss⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRO, hSlr⟩, harea⟩ := id hacc
  obtain ⟨hlen9, hK, hNP, hRS, hLg, hLps, hms⟩ := id hH
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hj : g.i + 1 < a.a.p.members.length := hiN
  obtain ⟨e1, hIn1, he1, -, htype1, -, -, -, -, -⟩ := hms (g.i + 1) hj
  rw [← hrbx] at hIn1
  have hre1 := ro_rdok hRO hIn1
  have hju : g.i + 1 < (u32s a.a.ss).length := by simp [u32s]; omega
  have hrbp' : a.a.Sl + BitVec.ofNat 64 (4 * (g.i + 1)) = s.regs.rbp.toBitVec := hrbp.symm
  have hcell : RdOK s.regs.rbp.toBitVec 4 := by
    have := hSlr.sub (4 * (g.i + 1)) 4 (by omega)
    rwa [hrbp'] at this
  have he15 : 4 < e1.length := by omega
  delta Mem
  refine wpS_conseq (fun m hm => Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (loop_take hIn1 hju hrbp')))))))))))) hm) ?_
  have hlv : ∀ j (hj : j < a.a.p.members.length), LiveE a.σ.store (a.a.p.members.getD j default).cvT.type := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact (hlive.1 _ (List.getElem_mem hj)).1.1.2
  xrun hk
  xcallI hop with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.p.nP, (cv0 a.a).type, 0⟩⟩ : IArgs T OpA) (frame := F1)
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs => exact ⟨hr13, hw0, rfl, (hlv 0 (by omega)).ext hext⟩
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrt hroom.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 11 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    rcases v with _ | ⟨fvs0, r0⟩
    · delta IAt
      dsimp only
      xrun hk
      · xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept ?_
        exact Satisfies.mono (by agreeDrop) hm
      · rename_i hz _
        exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres1
        rw [h0] at hz; simp at hz
    · delta IAt RoomWith
      dsimp only
      refine wpS_conseq (M' := SepProp.Satisfies (⌜?φ⌝ ∗ (⌜?ψ⌝ ∗ ?Y))) (fun m hm => ?h1)
        (wpS_pure2 (fun hlen0 hb0 => ?h2))
      case h1 =>
        rw [out_pull] at hm
        exact hm
      case h2 =>
        have hb0' : g.rt.toNat ≤ s1.regs.rdx.toBitVec.toNat ∧
            s1.regs.rdx.toBitVec.toNat + 4 * fvs0.length ≤ rt1.toNat := hb0
        have hres1' : s1.regs.rax.toBitVec.toNat = r0 ∧ LiveE σ1.store r0 ∧
            ∀ f ∈ fvs0, ∃ i ty, σ1.store.viewE? f = some (.fvar i ty) ∧ LiveE σ1.store ty := hres1
        clear hb0 hres1
        xrun hk
        · xend
          refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept ?_
          exact Satisfies.mono (by agreeDrop) hm
        xcallI hop with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
            ⟨a.a.p.nP, (a.a.p.members.getD (g.i + 1) default).cvT.type, 0⟩⟩ : IArgs T OpA) (frame := F2)
        case hmem =>
          delta IAt
          dsimp only
          xent
        case h14 => rw [h14]; exact hS
        case h15 => rw [h15]; exact hB
        case hregs =>
          refine ⟨hr13, ?_, rfl, (hlv (g.i + 1) hj).ext (ConLecheX86.Model.Store.Ext.trans hext hext1)⟩
          show (BitVec.setWidth 64 (BitVec.setWidth 32 (e1.getD 0 0#64 >>> 32))).toNat = _
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          show (hi32 e1 0).toNat = _
          rw [htype1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        case hrep => exact hrep1
        case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
        case hroom => exact hroom1
        case hacc => exact hka1
        case hracc => exact hra.mono (Nat.le_trans hrt hrt1) hroom1.le2
        case hxacc => trivial
        case harea => exact harea'
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · exact Satisfies.mono (by agreeDrop) hm'
        case hret =>
          intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
          have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
          have hrt2' : rt1.toNat ≤ rt2.toNat := hrt2
          have hrl2 : rt2.toNat ≤ a.rl.toNat := hroom2.le2
          have hφ1' : φ1 ≤ g.φ := hφ1
          have hφ2' : φ2 ≤ φ1 := hφ2
          rcases v2 with _ | ⟨fvs, r1⟩
          · delta IAt
            dsimp only
            xrun hk
            · xend
              refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept ?_
              exact Satisfies.mono (by agreeDrop) hm
            · rename_i hz _
              exfalso
              have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres2
              rw [h0] at hz; simp at hz
          · delta IAt RoomWith
            dsimp only
            refine wpS_conseq (M' := SepProp.Satisfies (⌜?φ2⌝ ∗ (⌜?ψ2⌝ ∗ ?Y2))) (fun m hm => ?k1)
              (wpS_pure2 (fun hlen1 hb1 => ?k2))
            case k1 =>
              rw [out_pull] at hm
              exact hm
            case k2 =>
              have hb1' : rt1.toNat ≤ s2.regs.rdx.toBitVec.toNat ∧
                  s2.regs.rdx.toBitVec.toNat + 4 * fvs.length ≤ rt2.toNat := hb1
              have hres2' : s2.regs.rax.toBitVec.toNat = r1 ∧ LiveE σ2.store r1 ∧
                  ∀ f ∈ fvs, ∃ i ty, σ2.store.viewE? f = some (.fvar i ty) ∧ LiveE σ2.store ty := hres2
              clear hb1 hres2
              xrun hk
              · xend
                refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept ?_
                exact Satisfies.mono (by agreeDrop) hm
              have hnP : a.a.p.nP < 2 ^ 32 := by have := (hi32 g.hdr 1).isLt; omega
              refine ConLecheX86.F2.Prove.F11.Leaf.wpS_callKX T.V (F := ?F3) (by xtgt) hsd
                (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
                  ⟨a.a.mode, s2.regs.rdx.toBitVec, s1.regs.rdx.toBitVec, fvs, fvs0, a.a.p.nP, 0⟩⟩ : KArgs T.V DomsA)
                ?hmem ?h14 ?h15 ?hregs ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
              case hmem =>
                simp only [ConLecheX86.F2.Prove.F7.KAt, u32s]
                xent
              case h14 => rw [h14]; exact hS
              case h15 => rw [h15]; exact hB
              case hregs =>
                refine ⟨rfl, rfl, hr13, rfl, show a.a.p.nP ≤ fvs.length by omega, show a.a.p.nP ≤ fvs0.length by omega,
                  fun h hh => ?_, fun h hh => ?_, show 0 + a.a.p.nP < 2 ^ 62 by omega⟩
                · obtain ⟨i, ty, hv, -⟩ := hres2'.2.2 h hh
                  exact live_of_view hv
                · obtain ⟨i, ty, hv, -⟩ := hres1'.2.2 h hh
                  exact (live_of_view hv).ext hext2
              case hxa => rfl
              case hrep => exact hrep2
              case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
              case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
              case hlo => exact hlim
              case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
              case hacc => exact hka2
              case hxacc =>
                show RdOK s2.regs.rdx.toBitVec (4 * fvs.length) ∧ RdOK s1.regs.rdx.toBitVec (4 * fvs0.length)
                exact ⟨room_rd hra.2.2.2 (by omega) (by omega), room_rd hra.2.2.2 (by omega) (by omega)⟩
              case harea => exact harea'
              case hal => exact hal0
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg' hm'
                refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
                · rw [F7.callEntry_r14]; exact h14
                · rw [F7.callEntry_r15]; exact h15
                · exact Satisfies.mono (by agreeDrop) hm'
              case hret =>
                intro s3 v3 σ3 x3 φ3 hM3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
                simp only [ConLecheX86.F2.Prove.F7.KAt]
                xrun hk
                · xend
                  refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept ?_
                  exact Satisfies.mono (by agreeDrop) hm
                rename_i _ hz3
                have hv3 := resB_true hres3 hz3
                subst hv3
                have hφ3' : φ3 ≤ φ2 := hφ3
                have hX3 : a.σ.store.Ext σ3.store := ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) hext3
                have hX3_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext hext1) hext2 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk) hext2_pk) hext3_pk)
                have hss1 : g.i + 1 < a.a.ss.length := by omega
                have hsi1 : a.a.ss.getD (g.i + 1) 0 = a.a.ss[g.i + 1] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hss1]; rfl
                have hs0' : s0 a.a = a.a.ss[0] := by
                  show a.a.ss.getD 0 0 = _
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hss0]; rfl
                have hgd : (List.map (BitVec.ofNat 32) a.a.ss).getD (g.i + 1) 0#32 =
                    BitVec.ofNat 32 a.a.ss[g.i + 1] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hss1]; rfl
                have hslt := (hss _ (List.getElem_mem hss1)).2
                xcallK hle with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim,
                    ⟨a.a.ss.getD (g.i + 1) 0, s0 a.a⟩⟩ : KArgs T.V LuArgs) (frame := F4)
                case hmem =>
                  simp only [ConLecheX86.F2.Prove.F7.KAt]
                  xent
                case h14 => rw [h14]; exact hS
                case h15 => rw [h15]; exact hB
                case hregs =>
                  refine ⟨?_, hw1, ?_, ?_⟩
                  · show (BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) a.a.ss).getD (g.i + 1) 0#32)).toNat = _
                    rw [hgd, hsi1, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslt,
                      Nat.mod_eq_of_lt (Nat.lt_trans hslt (by decide))]
                  · show (σ3.store.decodeL (a.a.ss.getD (g.i + 1) 0)).isSome
                    rw [hsi1]; exact decL_ext hX3 (hss _ (List.getElem_mem hss1)).1
                  · show (σ3.store.decodeL (s0 a.a)).isSome
                    rw [hs0']; exact decL_ext hX3 (hss _ (List.getElem_mem hss0)).1
                case hrep => exact hrep3
                case hn => exact Nat.le_trans hφ3' (Nat.le_trans hφ2' (Nat.le_trans hφ1' (Nat.le_trans hφ hφt)))
                case htop => exact Nat.le_trans hφ3' (Nat.le_trans hφ2' (Nat.le_trans hφ1' (Nat.le_trans hφ hφt)))
                case hlo => exact hlim
                case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
                case hacc => exact hka2.of_geom hgeo3
                case hxacc => trivial
                case harea => exact harea'
                case hal => exact hal0
                case hdf => first | rfl | exact hdf
                case hend =>
                  intro ra' a' s' hg' hm'
                  refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
                  · rw [F7.callEntry_r14]; exact h14
                  · rw [F7.callEntry_r15]; exact h15
                  · exact Satisfies.mono (by agreeDrop) hm'
                case hret =>
                  intro s4 v4 σ4 x4 φ4 hM4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
                  simp only [ConLecheX86.F2.Prove.F7.KAt]
                  have hφ4' : φ4 ≤ φ3 := hφ4
                  have hres4' : (BitVec.setWidth 32 s4.regs.rax.toBitVec).toNat = ob3K v4 := hres4
                  have hGt : IGeom T a.x x4 := ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) hgeo2)
                    (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (hgeo3.trans hgeo4))
                  have hKt : KAcc T.V a.S a.B x4 := hka2.of_geom (hgeo3.trans hgeo4)
                  have hXt : a.σ.store.Ext σ4.store := ConLecheX86.Model.Store.Ext.trans hX3 hext4
                  have hXt_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hext4 hX3_pk hext4_pk)
                  have hΦt : φ4 ≤ a.φ := Nat.le_trans hφ4' (Nat.le_trans hφ3' (Nat.le_trans hφ2'
                    (Nat.le_trans hφ1' hφ)))
                  have hiR : g.i < (restOf a.a).length := by rw [restOf_length _ hssl]; omega
                  have hn0 : 4 * fvs0.length ≤ 2 ^ 64 := by omega
                  have hn1 : 4 * fvs.length ≤ 2 ^ 64 := by omega
                  have hr12p : 0 < a.a.p.members.length - 1 - g.i := by omega
                  have hdec' := dec_facts hr12 hr12p
                  xrun hk
                  · xend
                    refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept ?_
                    exact Satisfies.mono (by agreeDrop) hm
                  · xend
                    refine ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 rfl hkept ?_
                    exact Satisfies.mono (by agreeDrop) hm
                  · rename_i hz4 hz5
                    have hv4 : v4 = some true := ob3K_one (by rw [← hres4', hz4]; rfl)
                    subst hv4
                    have hdone' : Done T.I a.a.mode a.fe a.a.p.nP (cv0 a.a) (s0 a.a) (restOf a.a) a.σ (g.i + 1) σ4 := by
                      refine Done.step hiR hdone ?_
                      rw [restOf_get a.a g.i hiR]
                      exact agree_cons T.I a.a.mode a.fe a.a.p.nP (cv0 a.a) (s0 a.a) _ _ _ hM1 hM2 (by omega) hM3 hM4
                    xcut (.loop ⟨g.i + 1, σ4, x4, φ4, rt2, g.hdr, g.w0, g.w1⟩)
                    · refine ⟨⟨htsp, ?_, ?_, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                        ⟨s0', hs0, hargs, hacc⟩, hal, hIn, hH, hw0, hw1, hdone', hrep4, hGt, hKt, hXt, hΦt, hXt_pk,
                        Nat.le_trans hrt (Nat.le_trans hrt1' hrt2'), hroom2⟩, ?_, ?_⟩
                      rotate_left 2
                      · show (s.regs.r12.toBitVec - 1#64).toNat = _
                        rw [hdec']; omega
                      · rcases Nat.lt_or_ge (g.i + 1 + 1) a.a.p.members.length with h | h
                        · exact h
                        · exfalso
                          have h0 : s.regs.r12.toBitVec - 1#64 = 0#64 :=
                            BitVec.eq_of_toNat_eq (by rw [hdec']; show _ = 0; omega)
                          rw [h0] at hz5; simp at hz5
                      · show s.regs.rbx.toBitVec + 40#64 = _
                        rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      · show s.regs.rbp.toBitVec + 4#64 = _
                        rw [hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    · have hm1 := sat_swap hm (by xent)
                        (pointsTo64_memRegion (s.regs.rsp.toBitVec + 16#64) s1.regs.rdx.toBitVec)
                      have hm2 := sat_swap hm1 (by xent)
                        (loop_back (vs := List.map (BitVec.ofNat 32) a.a.ss) hIn1 hju hrbp')
                      have hm3 := sat_swap hm2 (by xent) (room_join (vs := u32s fvs0) (n := 4 * fvs0.length)
                        (by simp) hn0 hb0')
                      have hm4 := sat_swap hm3 (by xent) (room_join (vs := u32s fvs) (n := 4 * fvs.length)
                        (by simp) hn1 hb1')
                      have hm5 := sat_swap hm4 (by xent) (junk_ent hrt hrt1')
                      have hm6 := sat_swap hm5 (by xent) (junk_ent (Nat.le_trans hrt hrt1') hrt2')
                      delta Mem
                      dsimp only
                      try simp only [u32s]
                      xsep hm6
                    · show a.a.p.members.length - (g.i + 1) < a.a.p.members.length - g.i; omega
                  · rename_i hz4 hz5
                    have hv4 : v4 = some true := ob3K_one (by rw [← hres4', hz4]; rfl)
                    subst hv4
                    have hdone' : Done T.I a.a.mode a.fe a.a.p.nP (cv0 a.a) (s0 a.a) (restOf a.a) a.σ (g.i + 1) σ4 := by
                      refine Done.step hiR hdone ?_
                      rw [restOf_get a.a g.i hiR]
                      exact agree_cons T.I a.a.mode a.fe a.a.p.nP (cv0 a.a) (s0 a.a) _ _ _ hM1 hM2 (by omega) hM3 hM4
                    xcut (.done ⟨g.i + 1, σ4, x4, φ4, rt2, g.hdr, g.w0, g.w1⟩)
                    · refine ⟨⟨htsp, ?_, ?_, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                        ⟨s0', hs0, hargs, hacc⟩, hal, hIn, hH, hw0, hw1, hdone', hrep4, hGt, hKt, hXt, hΦt, hXt_pk,
                        Nat.le_trans hrt (Nat.le_trans hrt1' hrt2'), hroom2⟩, ?_⟩
                      rotate_left 2
                      · have h0 := congrArg BitVec.toNat hz5
                        rw [hdec'] at h0
                        have : (0#64).toNat = 0 := rfl
                        omega
                      · show s.regs.rbx.toBitVec + 40#64 = _
                        rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      · show s.regs.rbp.toBitVec + 4#64 = _
                        rw [hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                    · have hm1 := sat_swap hm (by xent)
                        (pointsTo64_memRegion (s.regs.rsp.toBitVec + 16#64) s1.regs.rdx.toBitVec)
                      have hm2 := sat_swap hm1 (by xent)
                        (loop_back (vs := List.map (BitVec.ofNat 32) a.a.ss) hIn1 hju hrbp')
                      have hm3 := sat_swap hm2 (by xent) (room_join (vs := u32s fvs0) (n := 4 * fvs0.length)
                        (by simp) hn0 hb0')
                      have hm4 := sat_swap hm3 (by xent) (room_join (vs := u32s fvs) (n := 4 * fvs.length)
                        (by simp) hn1 hb1')
                      have hm5 := sat_swap hm4 (by xent) (junk_ent hrt hrt1')
                      have hm6 := sat_swap hm5 (by xent) (junk_ent (Nat.le_trans hrt hrt1') hrt2')
                      delta Mem
                      dsimp only
                      try simp only [u32s]
                      xsep hm6
                    · show 0 < a.a.p.members.length - g.i; omega

/-- **`ib_check_agree` meets its contract** at every placement `k` of the file's code, whenever the code at
`ib_open_pis`, `ib_check_struct_doms` and `lvl_equiv` meets `openPisIC T nd`, `structDomsG T nd`, `lvlEquivK T nd`. -/
theorem ag_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (hle : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (agreeC T nd).Meets 0 (Kraken.Labels.label! "ib_check_agree") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd x R ra t | .loop g => r_loop T hk nd hop hsd hle x R ra t g
         | .done g => r_done T hk nd x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_check_agree` meets its contract (THE RESULT).** The code of the pinned text of `ib_check_agree`, placed anywhere in any host program, meets `agreeC T nd` whenever the code at `ib_open_pis`,
`ib_check_struct_doms` and `lvl_equiv` meets `openPisIC T nd`, `structDomsG T nd` and `lvlEquivK T nd`: the call
returns with M4b's `checkBlockAgree` run from the model state (members 1 .. k-1 against member 0), or ends at a
give-up. -/
theorem ib_check_agree_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_agree k) (nd : Nat)
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hsd : (structDomsG T nd).Meets 0 (Kraken.Labels.label! "ib_check_struct_doms"))
    (hle : (lvlEquivK T nd).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (agreeC T nd).Meets 0 (Kraken.Labels.label! "ib_check_agree") :=
  ag_meets_code T (code_eq_text ▸ hk) nd hop hsd hle

end ConLecheX86.F2.Prove.F11.G2.Agree

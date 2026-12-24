import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F11.LeafCall
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4Callees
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
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.MipEntry
import ConLecheX86.F2.Prove.F7.MipFast

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IdxSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

def b0 : Program := ⸨prog|
ib_check_idx_sorts:
  pushq %rbx
  pushq %rbp
  pushq %r12
  pushq %r13
  subq $8, %rsp
  movq %rdi, %rbx
  movq 48(%rbx), %rbp
  movl 0(%rbx), %r12d
  movl 12(%rbx), %r13d⸩

def b1 : Program := ⸨prog|
ib_check_idx_sorts__mem:
  testq %r12, %r12
  je ib_check_idx_sorts__done
  movl 12(%rbp), %edi
  addq %r13, %rdi
  movl 4(%rbp), %esi
  xorl %edx, %edx
  callq ib_open_pis
  testq %rax, %rax
  je cl_exhausted
  leaq (%rdx,%r13,4), %rdi
  movl 12(%rbp), %esi
  movq %r13, %rdx
  movl 20(%rbx), %ecx
  movl $1, %r8d
  xorl %r9d, %r9d
  callq ib_field_sorts
  addq $40, %rbp
  decq %r12
  jmp ib_check_idx_sorts__mem⸩

def b2 : Program := ⸨prog|
ib_check_idx_sorts__done:
  addq $8, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-! ## Small facts -/

theorem LiveL.ext' {st st' : Store} {h : Handle} (hx : st.Ext st') (hl : LiveL st h) : LiveL st' h := by
  unfold LiveL at hl ⊢
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewL? hv]
  rfl

variable [XHost] in
/-- A record of the chunks is readable. -/
theorem ROAcc.rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hA : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    obtain ⟨h1, h2⟩ := hA
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact h1.sub _ _ (by lia)
    · exact ih h2 ⟨c', hc', o, rfl, hl, hr⟩

theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- A 32-bit cell is an owned region of 4 bytes. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

/-- A W_IB list is an owned region of `4 n` bytes. -/
theorem ibList_memRegion (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    IbList L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil => simp only [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact fun _ h => h
  | cons v vs ih =>
    simp only [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons] at h ⊢
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia, memRegion_split _ 4 _ (by lia)]
    exact sepConj_mono (pointsTo32_memRegion _ _) (ih (L + 4#64) (by lia))

/-- Two adjacent owned regions are one. -/
theorem memRegion_join (a : BitVec 64) (i j : Nat) (b : BitVec 64) (hb : b = a + BitVec.ofNat 64 i)
    (h : i + j ≤ 2 ^ 64) : memRegion a i ∗ memRegion b j = memRegion a (i + j) := by
  rw [memRegion_split a i j h, hb]

/-- **A record made in the room folded into the junk**: the junk `[art, rt)`, then the bytes `[rt, rt1)` with the list
`vs` at `r` inside them, are the junk `[art, rt1)`. -/
theorem room_fold {art rt rt1 r : BitVec 64} (vs : List (BitVec 32)) (h1 : art.toNat ≤ rt.toNat)
    (h2 : rt.toNat ≤ r.toNat) (h3 : r.toNat + 4 * vs.length ≤ rt1.toNat) :
    memRegion art (rt.toNat - art.toNat) ∗ (memRegion rt (r.toNat - rt.toNat) ∗ IbList r vs ∗
      memRegion (r + BitVec.ofNat 64 (4 * vs.length)) (rt1.toNat - (r.toNat + 4 * vs.length))) ⊢
      memRegion art (rt1.toNat - art.toNat) := by
  have hl := rt1.isLt
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (ibList_memRegion r vs (by lia))))) ?_
  have j1 := memRegion_join r (4 * vs.length) (rt1.toNat - (r.toNat + 4 * vs.length)) (r + BitVec.ofNat 64 (4 * vs.length))
    rfl (by lia)
  have j2 := memRegion_join rt (r.toNat - rt.toNat) (4 * vs.length + (rt1.toNat - (r.toNat + 4 * vs.length))) r
    (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
  have j3 := memRegion_join art (rt.toNat - art.toNat)
    (r.toNat - rt.toNat + (4 * vs.length + (rt1.toNat - (r.toNat + 4 * vs.length)))) rt
    (by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia)
  rw [j1, j2, j3, show rt.toNat - art.toNat + (r.toNat - rt.toNat + (4 * vs.length + (rt1.toNat -
    (r.toNat + 4 * vs.length)))) = rt1.toNat - art.toNat by lia]
  exact fun _ h => h

/-- A copy of a record of the chunks, in the memory. -/
theorem sat_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {m : Mem 64} (he : P ⊢ ROCells R ∗ Q) (hm : m ⊨ P) : m ⊨ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q) :=
  Satisfies.mono (SepProp.entails_trans he (SepProp.entails_trans (sepConj_mono_left (ro_take h)) (by xent))) hm

/-- A copy of a record given back to the chunks. -/
theorem sat_give {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {m : Mem 64} (he : P ⊢ (a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)) (hm : m ⊨ P) : m ⊨ ROCells R ∗ Q :=
  Satisfies.mono (SepProp.entails_trans he (SepProp.entails_trans (by xent) (sepConj_mono_left (ro_give h)))) hm

/-! ## The model, one member at a time -/

theorem cbis_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (ms : MemberShape)
    (rest : List MemberShape) :
    @checkBlockIdxSortsF2 RState I mode fe p (ms :: rest) = (do
      let tq ← unwrapOr (← @openPisAtFvarsFF2 RState I (p.nP + ms.nIdx) ms.cvT.type 0)
        (.internal "direct rec: type former telescope")
      @checkStructFieldSortsIF2 RState I mode fe true false p.resSort p.nP (tq.1.drop p.nP) [] ms.nIdx
      @checkBlockIdxSortsF2 RState I mode fe p rest) := rfl

/-- What the loop has done after `i` members: every run of the model on the rest from `σi` is a run of the whole
model from the entry state. -/
def Done (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (σ0 : RState) (i : Nat)
    (σi : RState) : Prop :=
  ∀ σ', @checkBlockIdxSortsF2 RState I mode fe p (p.members.drop i) σi = .ok ((), σ') →
    @checkBlockIdxSortsF2 RState I mode fe p p.members σ0 = .ok ((), σ')

theorem Done.zero (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (σ0 : RState) :
    Done I mode fe p σ0 0 σ0 := by
  intro σ' h; simpa using h

theorem Done.step {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape}
    {σ0 σi σ1 σ2 : RState} {i : Nat} (hi : i < p.members.length) (hd : Done I mode fe p σ0 i σi)
    {fvs : List Handle} {r : Handle}
    (h1 : @openPisAtFvarsFF2 RState I (p.nP + (p.members[i]).nIdx) (p.members[i]).cvT.type 0 σi =
      .ok (some (fvs, r), σ1))
    (h2 : @checkStructFieldSortsIF2 RState I mode fe true false p.resSort p.nP (fvs.drop p.nP) []
      (p.members[i]).nIdx σ1 = .ok ((), σ2)) :
    Done I mode fe p σ0 (i + 1) σ2 := by
  intro σ' h
  apply hd
  rw [List.drop_eq_getElem_cons hi, cbis_cons, RM.bind_ok h1]
  have hu : (@unwrapOr RState _ (some (fvs, r)) (CheckError.internal "direct rec: type former telescope")) σ1 =
      Except.ok ((fvs, r), σ1) := rfl
  rw [RM.bind_ok hu, RM.bind_ok h2]
  exact h

theorem Done.last {I : IndCtx RState} {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {σ0 σn : RState}
    (hd : Done I mode fe p σ0 p.members.length σn) :
    @checkBlockIdxSortsF2 RState I mode fe p p.members σ0 = .ok ((), σn) :=
  hd σn (by rw [List.drop_length]; rfl)

/-! ## The cuts -/

variable [XHost] in
/-- A copy of a record of the chunks taken into the memory assertion of a WP goal. -/
theorem wpS_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) {P Q : SepProp}
    {p : Program} {Qp : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (he : P ⊢ ROCells R ∗ Q) (hw : wpS p Qp E s (SepProp.Satisfies ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ Q)))) :
    wpS p Qp E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => sat_take h he hm) hw

variable [XHost] in
/-- A pure fact in front of the memory of a `wpS` goal. -/
theorem wpS_pure_front {φ : Prop} {P : SepProp} {p : Program} {Qp : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (hw : φ → wpS p Qp E s (SepProp.Satisfies P)) :
    wpS p Qp E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  obtain ⟨h, hP, hk⟩ := hm
  rw [pure_sepConj] at hP
  exact hw hP.1 m ⟨h, hP.2, hk⟩

/-- The list `fvs` opened in the room, as its first `n` handles and the rest. -/
theorem ibList_split (L : BitVec 64) (fvs : List Handle) (n : Nat) (hn : n ≤ fvs.length) :
    IbList L (fvs.map (BitVec.ofNat 32)) =
      IbList L ((fvs.map (BitVec.ofNat 32)).take n) ∗ IbList (L + BitVec.ofNat 64 (4 * n))
        ((fvs.drop n).map (BitVec.ofNat 32)) := by
  have e := X86WP.Heap.WordList.words32_append L ((fvs.map (BitVec.ofNat 32)).take n)
    ((fvs.map (BitVec.ofNat 32)).drop n)
  rw [List.take_append_drop, List.length_take, List.length_map, Nat.min_eq_left hn] at e
  rw [← List.map_drop] at e
  exact e

/-- `room_fold` with the list in two pieces. -/
theorem room_fold2 {art rt rt1 r q : BitVec 64} (xs ys : List (BitVec 32)) (n : Nat)
    (hq : q = r + BitVec.ofNat 64 (4 * xs.length)) (hn : n = xs.length + ys.length)
    (h1 : art.toNat ≤ rt.toNat) (h2 : rt.toNat ≤ r.toNat) (h3 : r.toNat + 4 * n ≤ rt1.toNat) :
    memRegion art (rt.toNat - art.toNat) ∗ (memRegion rt (r.toNat - rt.toNat) ∗ (IbList r xs ∗ (IbList q ys ∗
      memRegion (r + BitVec.ofNat 64 (4 * n)) (rt1.toNat - (r.toNat + 4 * n))))) ⊢
      memRegion art (rt1.toNat - art.toNat) := by
  subst hq hn
  have e := X86WP.Heap.WordList.words32_append r xs ys
  have hl : 4 * (xs.length + ys.length) = 4 * (xs ++ ys).length := by rw [List.length_append]
  rw [← sepConj_assoc (IbList r xs), show IbList r xs ∗ IbList (r + BitVec.ofNat 64 (4 * xs.length)) ys =
    IbList r (xs ++ ys) from e.symm, hl]
  exact room_fold (xs ++ ys) h1 h2 (by rw [← hl]; exact h3)

section Proof

variable [XHost] (T : TierI)

/-- The ghost of the loop head after `i` members: the model state, the image, the fuel word, the room's top, the
SHAPE header's words. -/
structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  hdr : List (BitVec 64)

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The facts of the loop head (registers and ghost) after `g.i` members. -/
def LoopRegs (nd : Nat) (a : IArgs T ShA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧
    s.regs.rbx.toBitVec = a.a.pa ∧ s.regs.rbp.toBitVec = MsAddr g.hdr g.i ∧
    s.regs.r12.toBitVec.toNat = a.a.p.members.length - g.i ∧ g.i ≤ a.a.p.members.length ∧
    s.regs.r13.toBitVec.toNat = a.a.p.nP ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (idxC T nd).args a s0 ∧ (idxC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    InRO a.a.R a.a.pa g.hdr ∧ ShapeHdr a.a.R a.a.b a.a.p g.hdr ∧
    Done T.I a.a.mode a.fe a.a.p a.σ g.i g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
local syntax "xdropI " term : tactic
macro_rules
  | `(tactic| xdropI $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-- `xcallKX hc with y (frame := f)`: `xcallK` for a callee in the form `Leaf.xa (rmC ..) p`; the extra goal `?hxa` is the entry condition. -/
local syntax "xcallKXi2 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXi2 $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end Proof

end ConLecheX86.F2.Prove.F11.G2.IdxSorts

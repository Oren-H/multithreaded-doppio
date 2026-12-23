import ConLecheX86.F2.Prove.F11.Leaf.CtorResidModel
import ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Loop.Tactic
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KView KImg KCells KRep KGeom KAcc KArgs KAt rmC whnfC wpS_callK Geom viewE_span
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Leaf.CtorResid.H
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.F11.Leaf.CtorResid (take_eq_iff getAppFn_back getAppArgs_back args_step)

set_option maxHeartbeats 4000000

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A live expression node is not handle 0 and lies below `2^32` (its three words inside the arena). -/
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

theorem zx32w (v : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = (BitVec.setWidth 32 v).toNat := by
  simp only [BitVec.toNat_setWidth]; omega

theorem lo32_eq {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (hx : x < 2 ^ 32)
    (hy : y < 2 ^ 32) : BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, ha, hb] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, ha, hb]
    omega

/-- The index of a live bvar node fits its field (`Node.fits`). -/
theorem bvar_lt {st : Store} (hwf : st.WF) {h i : Nat} (hv : st.viewE? h = some (.bvar i)) : i < 2 ^ 16 := by
  obtain ⟨ent, he, hn⟩ := ConLecheX86.Prove.F11.entry_of_viewE hv
  have := hwf.fits h ent he
  rw [hn] at this
  simpa [Node.fits] using this

/-- The tag byte 1 is a bvar node's. -/
theorem tag_bvar {e : NodeE} (h : tagOf (.e e) = 1) : ∃ i, e = .bvar i := by
  cases e <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

theorem ult_t {u v : BitVec 64} (h : u.ult v = true) : u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

theorem ult_f {u v : BitVec 64} (h : u.ult v = false) : ¬u.toNat < v.toNat := by
  simpa [BitVec.ult] using h

/-- A bvar node's tag byte (byte 0 of unit `a`). -/
theorem chk_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {a i : Nat}
    (hv : st.viewE? a = some (.bvar i)) : BitVec.setWidth 8 (us.getD a 0#32) = 1#8 := by
  have ht := ConLecheX86.F2.Prove.F11.viewE_tag har hv
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Nat.reducePow]
  exact ht

/-- A bvar node's index field (units `a + 2`, `a + 3`). -/
theorem chk_word {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {a i : Nat}
    (hv : st.viewE? a = some (.bvar i)) : u64At us (a + 2) = BitVec.ofNat 64 i :=
  ConLecheX86.F2.Prove.F11.viewE_fields har hv

theorem chk_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) (hwf : st.WF) {a : Nat}
    (hl : (st.viewE? a).isSome) {r : BitVec 64} {i : Nat} (hr : r.toNat = i)
    (ht : BitVec.setWidth 8 (us.getD a 0#32) = 1#8) (hw : u64At us (a + 2) = r) :
    st.viewE? a = some (.bvar i) := by
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.1 hl
  have htag := ConLecheX86.F2.Prove.F11.viewE_tag har hva
  have h1 : (us.getD a 0#32).toNat % 256 = 1 := by
    have := congrArg BitVec.toNat ht
    simpa [BitVec.toNat_setWidth] using this
  obtain ⟨j, rfl⟩ := tag_bvar (htag.symm.trans h1)
  have hj := bvar_lt hwf hva
  have hf := chk_word har hva
  rw [hw] at hf
  have := congrArg BitVec.toNat hf
  rw [hr, BitVec.toNat_ofNat] at this
  rw [hva, show j = i by omega]

theorem ix4a0 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

theorem ix4a1 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 + 4#64 = a + BitVec.ofNat 64 (4 * (n + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

theorem ix4a2 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 + 8#64 = a + BitVec.ofNat 64 (4 * (n + 2)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

/-- A unit below `2^32`, zero-extended twice, is itself. -/
theorem zx_ofNat32 {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 32 n))).toNat = n := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A load of at most 4 bytes at byte 0 of unit `j` of the arena (the unit's low bits). -/
theorem rdU_low {Q F : SepProp} {a : BitVec 64} {us : List (BitVec 32)}
    (h : Q ⊢ (X86WP.Heap.pointsToWords32 a us) ∗ F) (j : Nat) (w : Width) (hw : w.bytes ≤ 4) (hj : j < us.length)
    {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (4 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr w ((us.getD j 0#32).setWidth w.bits) := by
  subst haddr
  exact MemRd.of_words32_unit_lowU h hw hj

/-- A 64-bit load at unit `j` of the arena (units `j`, `j + 1`): `u64At us j`. -/
theorem rdU_pair {Q F : SepProp} {a : BitVec 64} {us : List (BitVec 32)}
    (h : Q ⊢ (X86WP.Heap.pointsToWords32 a us) ∗ F) (j : Nat) (hj : j + 1 < us.length)
    {addr : BitVec 64} (haddr : addr = a + BitVec.ofNat 64 (4 * j)) :
    X86WP.MemRd (SepProp.Satisfies Q) addr .W64 (u64At us j) := by
  subst haddr
  exact MemRd.of_words32_pairU h hj

/-- **The stack area at the frame of four pushed words and 24 bytes** (`[b, b + 56)`, `b + 56` the entry's `rsp`). -/
theorem frame7 {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 56 < 2 ^ 64) :
    memRegion lo ((b + 56#64).toNat - lo.toNat) = memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗
      (memRegion (b + 16#64) 8 ∗ (memRegion (b + 24#64) 8 ∗ (memRegion (b + 32#64) 8 ∗
        (memRegion (b + 40#64) 8 ∗ (memRegion (b + 48#64) 8 ∗ memRegion lo (b.toNat - lo.toNat))))))) := by
  have e56 : (b + 56#64).toNat = b.toNat + 56 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 56) (by rw [e56]; omega)]
  have e0 : b + 56#64 - BitVec.ofNat 64 56 = b := by bv_omega
  rw [e0, e56, show b.toNat + 56 - 56 - lo.toNat = b.toNat - lo.toNat by omega,
    show (56 : Nat) = 8 + 48 from rfl, memRegion_split _ 8 48 (by decide),
    show (48 : Nat) = 8 + 40 from rfl, memRegion_split _ 8 40 (by decide),
    show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : b + BitVec.ofNat 64 8 = b + 8#64 := rfl
  have e2 : b + 8#64 + BitVec.ofNat 64 8 = b + 16#64 := by bv_omega
  have e3 : b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 := by bv_omega
  have e4 : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by bv_omega
  have e5 : b + 32#64 + BitVec.ofNat 64 8 = b + 40#64 := by bv_omega
  have e6 : b + 40#64 + BitVec.ofNat 64 8 = b + 48#64 := by bv_omega
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- **The memory at the return**: the return cell, the saved words, the pad and the two slots given back to the
stack area. -/
theorem ret_mem7 {m : DataMem} {b lo ra v1 v2 v3 v4 w8 w0 : BitVec 64} {A B C R : SepProp}
    (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 56 < 2 ^ 64)
    (hm : m ⊨ (((b + 56#64) ↦₆₄ ra) ∗ ((b + 48#64) ↦₆₄ v1) ∗ ((b + 40#64) ↦₆₄ v2) ∗ ((b + 32#64) ↦₆₄ v3) ∗
      ((b + 24#64) ↦₆₄ v4) ∗ memRegion (b + 16#64) 8 ∗ ((b + 8#64) ↦₆₄ w8) ∗ (b ↦₆₄ w0)) ∗
      ((A ∗ B ∗ C ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R)) :
    m ⊨ memRegion (b + 56#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 56#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame7 hlo hb]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))))) ?_
  xent

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

section Gen

variable {σ : Type} [IndCtx σ]

/-- `spine_len`'s model as two runs. -/
theorem spine_split {s s' : σ} {e : Handle} {v : Nat × Handle}
    (h : (do
      let h ← (getAppFn coreWalkFuel e : AM σ Handle)
      let as ← (getAppArgs coreWalkFuel e : AM σ (List Handle))
      pure (as.length, h) : AM σ (Nat × Handle)) s = .ok (v, s')) :
    ∃ hh s₁ as, (getAppFn coreWalkFuel e : AM σ Handle) s = .ok (hh, s₁) ∧
      (getAppArgs coreWalkFuel e : AM σ (List Handle)) s₁ = .ok (as, s') ∧ v = (as.length, hh) := by
  obtain ⟨hh, s₁, h1, h2⟩ := ConLecheX86.Prove.F11.Leaf.CtorResid.bind_ok h
  obtain ⟨as, s₂, h3, h4⟩ := ConLecheX86.Prove.F11.Leaf.CtorResid.bind_ok h2
  obtain ⟨rfl, rfl⟩ := ConLecheX86.Prove.F11.Leaf.CtorResid.pure_ok h4
  exact ⟨hh, s₁, as, h1, h3, rfl⟩

end Gen

end ConLecheX86.F2.Prove.F11.Leaf.CtorResid.H

open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Leaf.CtorResid
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Leaf
open ConLecheX86.Prove.F11.Leaf.CtorResid (take_eq_iff getAppFn_back getAppArgs_back args_step)

open ConLecheX86.F2.Prove.F11.Leaf.CtorResid.H
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

variable [XHost] (T : TierI)

/-- The model of the contract. -/
noncomputable abbrev mR (x : ResA) : RM Bool := @structCtorResidOkMkF2 RState T.I x.T x.lps x.nP x.o x.nIdx x.cbody

omit [XHost] in
theorem internR_run {s s' : RState} {v : Node} {h : Handle} (hr : @internF2 RState T.I v s = .ok (h, s')) :
    s.store.intern2 v = some (h, s'.store) := by
  rw [ConLecheX86.F2.Prove.F11.tier_intern] at hr
  unfold Red.runW at hr
  cases hi : s.store.intern2 v with
  | none =>
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, Except.bind, Pure.pure, Except.pure] at hr
    cases hr
  | some p =>
    obtain ⟨a, st'⟩ := p
    simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hi, set, StateT.set,
      MonadStateOf.set, Pure.pure, StateT.pure, Except.pure, Except.bind] at hr
    cases hr
    rfl

omit [XHost] in
theorem intern_view {v : NodeE} {s s' : RState} {h : Handle} (hwf : s.store.WF)
    (hi : (@internEF2 RState T.I v) s = .ok (h, s')) : s'.store.viewE? h = some v := by
  have hr : s.store.intern2 (.e v) = some (h, s'.store) := internR_run T (by unfold internEF2 at hi; exact hi)
  rcases ConLecheX86.Link.intern2_cases hr with ⟨hidx, he⟩ | ⟨-, -, -, rfl, he⟩
  · rw [he]; exact ConLecheX86.Link.viewE_of_node ((hwf.index _ _).mp hidx)
  · rw [he]; exact ConLecheX86.Link.viewE_of_node (ConLecheX86.Link.addNode2_node_place _ _)

/-- The frame below the entry's return cell, relative to `b = t.rsp - 56`: the return cell, the four saved
registers, the unused slot 16, the slot 8 (`T`, then the loop index), the slot 0 (`nIdx`). -/
def FrameS (ra : Int64) (t : MachineData) (b w8 w0 : BitVec 64) : SepProp :=
  ((b + 56#64) ↦₆₄ ra.toBitVec) ∗ ((b + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (b + 16#64) 8 ∗ ((b + 8#64) ↦₆₄ w8) ∗ (b ↦₆₄ w0)

/-- What every cut after the entry knows besides its own facts. -/
def Base (nd : Nat) (x : KArgs T.V ResA) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.regs.rbp.toBitVec.toNat = x.a.nP ∧ s.regs.r12.toBitVec.toNat = x.a.o ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ fuelTop ∧
  x.a.nP < 2 ^ 32 ∧ x.a.o < 2 ^ 32 ∧ x.a.nIdx < 2 ^ 32 ∧ KAcc T.V x.S x.B x.x

def PsPre (nd : Nat) (x : KArgs T.V ResA) (t : MachineData) (us hd : Nat) (σ1 σ2 σj : RState) (xj : KImg T.V)
    (φj m : Nat) (pre : List Handle) (s : MachineData) : Prop :=
  Base T nd x t s ∧ s.regs.rbx.toBitVec.toNat = hd ∧ hd < 2 ^ 32 ∧ s.regs.r13.toBitVec.toNat = x.a.cbody ∧
  @paramLevelsMkF2 RState T.I x.a.lps x.σ = .ok (us, σ1) ∧
  @internEF2 RState T.I (.const x.a.T us) σ1 = .ok (hd, σ2) ∧
  @structPsAtF2 RState T.I x.a.o x.a.nP σ2 = @psRest RState T.I x.a.o x.a.nP (x.a.nP - m) m pre σj ∧
  m ≤ x.a.nP ∧ pre.length = m ∧
  (∀ j (hj : j < pre.length), σj.store.viewE? pre[j] = some (.bvar (x.a.o + x.a.nP - 1 - j))) ∧
  σ2.store.WF ∧ LiveE σ2.store x.a.cbody ∧ σ2.store.Ext σj.store ∧
  KRep T.V x.fe xj σj ∧ KGeom T.V x.x xj ∧ x.σ.store.Ext σj.store ∧ φj ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σj.store x.x.img xj.img

def ArgsPre (nd : Nat) (x : KArgs T.V ResA) (t : MachineData) (σf : RState) (xf : KImg T.V) (φf : Nat)
    (as pre : List Handle) (tt cur fu : Nat) (s : MachineData) : Prop :=
  Base T nd x t s ∧ s.regs.rax.toBitVec.toNat = tt ∧ s.regs.rdx.toBitVec.toNat = cur ∧
  mR T x.a x.σ = .ok (as.take pre.length == pre, σf) ∧
  pre.length = x.a.nP ∧ x.a.nP ≤ as.length ∧
  (∀ j (hj : j < pre.length), σf.store.viewE? pre[j] = some (.bvar (x.a.o + x.a.nP - 1 - j))) ∧
  @getAppArgs RState T.I fu cur σf = .ok (as.take tt, σf) ∧ LiveE σf.store cur ∧ tt ≤ as.length ∧
  (∀ j (hj : j < as.length), tt ≤ j → j < x.a.nP →
    σf.store.viewE? as[j] = some (.bvar (x.a.o + x.a.nP - 1 - j))) ∧
  KRep T.V x.fe xf σf ∧ KGeom T.V x.x xf ∧ x.σ.store.Ext σf.store ∧ φf ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σf.store x.x.img xf.img

def OutPre (nd : Nat) (x : KArgs T.V ResA) (t : MachineData) (v : Bool) (σf : RState) (xf : KImg T.V)
    (φf : Nat) (s : MachineData) : Prop :=
  Base T nd x t s ∧ s.regs.rax.toBitVec.toNat = v.toNat ∧ mR T x.a x.σ = .ok (v, σf) ∧
  KRep T.V x.fe xf σf ∧ KGeom T.V x.x xf ∧ x.σ.store.Ext σf.store ∧ φf ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σf.store x.x.img xf.img

omit [XHost] in
theorem ans_false {st : Store} (hwf : st.WF) {as pre : List Handle} {nP o : Nat} (hlen : pre.length = nP)
    (hk : nP ≤ as.length)
    (hps : ∀ j (hj : j < pre.length), st.viewE? pre[j] = some (.bvar (o + nP - 1 - j)))
    {j : Nat} (hj : j < as.length) (hjn : j < nP) (hne : st.viewE? as[j] ≠ some (.bvar (o + nP - 1 - j))) :
    (as.take pre.length == pre) = false := by
  cases h : (as.take pre.length == pre)
  · rfl
  · exact absurd ((take_eq_iff hwf hlen hk (fun j hj => hps j (by omega))).1 h j hjn) hne

omit [XHost] in
theorem ans_true {st : Store} (hwf : st.WF) {as pre : List Handle} {nP o : Nat} (hlen : pre.length = nP)
    (hk : nP ≤ as.length)
    (hps : ∀ j (hj : j < pre.length), st.viewE? pre[j] = some (.bvar (o + nP - 1 - j)))
    (hall : ∀ j (hj : j < as.length), j < nP → st.viewE? as[j] = some (.bvar (o + nP - 1 - j))) :
    (as.take pre.length == pre) = true :=
  (take_eq_iff hwf hlen hk (fun j hj => hps j (by omega))).2 (fun j hj => hall j (by omega) hj)

inductive Cut (T : TierI) where
  | entry
  | ps (us hd : Nat) (σ1 σ2 σj : RState) (xj : KImg T.V) (φj m : Nat) (pre : List Handle)
  | args (σf : RState) (xf : KImg T.V) (φf : Nat) (as pre : List Handle) (tt cur fu : Nat)
  | out (v : Bool) (σf : RState) (xf : KImg T.V) (φf : Nat)

def cuts (nd : Nat) (x : KArgs T.V ResA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_struct_ctor_resid"
    | .ps .. => "ib_struct_ctor_resid__ps"
    | .args .. => "ib_struct_ctor_resid__args"
    | .out .. => "ib_struct_ctor_resid__out"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorResidG T nd).args x s ∧ (ctorResidG T nd).acc x s
    | .ps us hd σ1 σ2 σj xj φj m pre => PsPre T nd x t us hd σ1 σ2 σj xj φj m pre
    | .args σf xf φf as pre tt cur fu => ArgsPre T nd x t σf xf φf as pre tt cur fu
    | .out v σf xf φf => OutPre T nd x t v σf xf φf
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ctorResidG T nd).pre x t.noMem ∗ R))
    | .ps _ _ _ _ _ xj φj m _ => fun s => SepProp.Satisfies (FrameS ra t s.regs.rsp.toBitVec
        (BitVec.ofNat 64 (x.a.o + x.a.nP - m)) (BitVec.ofNat 64 x.a.nIdx) ∗
        ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj x.e ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .args _ xf φf _ _ _ _ _ => fun s => SepProp.Satisfies (FrameS ra t s.regs.rsp.toBitVec
        (BitVec.ofNat 64 x.a.o) (BitVec.ofNat 64 x.a.nIdx) ∗
        ((KCells T.V x.S x.B xf ∗ KnotWords x.S x.lim φf x.e ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .out _ _ xf φf => fun s => SepProp.Satisfies (FrameS ra t s.regs.rsp.toBitVec
        (BitVec.ofNat 64 x.a.o) (BitVec.ofNat 64 x.a.nIdx) ∗
        ((KCells T.V x.S x.B xf ∗ KnotWords x.S x.lim φf x.e ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .ps _ _ _ _ _ _ _ m _ => fun _ => 2 ^ 36 + (x.a.nP - m)
    | .args _ _ _ _ _ tt _ _ => fun _ => tt + 1
    | .out .. => fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode.code k) (c nd : Nat) (hnd : 64 + c ≤ nd)
    (hpl : (paramLevelsG T c).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hcn : (mkConstK T c).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (x : KArgs T.V ResA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((ctorResidG T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, h9, hlps, hlpsl, hT, hcb, hnP, ho, hnI⟩,
    hrep, hφn, hφt, hlim, hneed⟩, ⟨hacc, hxacc, harea⟩⟩ := hpre
  simp only at hneed
  have hlo : x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 56) 56 ∗
    ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗ ROCells x.a.R ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - 56 - x.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [ctorResidG, rmC]
    rw [hsp, memRegion_split_below (n := 56) (by rw [← hsp]; exact hlo)]
    xent
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) hlo
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hrt : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  xrun hk
  xcallK2 hpl with (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ⟨x.a.R, x.a.L, x.a.lps⟩⟩ : KArgs T.V PLvA)
    (frame := F1)
  case hmem =>
    simp only [KAt]
    rw [hr56]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hsi, hlps, hlpsl⟩
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; rw [hr56]; omega
  case hacc => exact hacc
  case hxacc => exact hxacc
  case harea =>
    have := harea.below (n := 64) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by bv_omega] at this
  case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; rw [hr56]; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [KAt]
    xrun hk
    obtain ⟨hr1, hl1⟩ := hres1
    have hus : v1 < 2 ^ 32 := by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hl1
      obtain ⟨hs, hv, -, -⟩ := ConLecheX86.Link.decodeLs_inv hu
      exact (handle_bounds hrep1.1.wf (ConLecheX86.Link.node?_of_viewLs hv)).2
    xcallK2 hcn with (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ⟨x.a.T, v1⟩⟩ : KArgs T.V NuArgs) (frame := F2)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨(zx32w _).trans hdi, zx32 hr1 hus, hT.ext hext1, hl1⟩
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 hφt
    case htop => exact Nat.le_trans hφ1 hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + c + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; rw [hr56]; omega
    case hacc => exact hacc.of_geom hgeo1
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 64) (by omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by bv_omega] at this
    case hal => show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0; rw [hr56]; omega
    case hdf => first | exact hdf | rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
        (end_any hm' (by xent))))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt]
      xrun hk
      obtain ⟨hr2, hl2⟩ := hres2
      have hv2 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep2.1.wf2 hl2
      have e8 : s.regs.rcx.toBitVec + s.regs.rdx.toBitVec = BitVec.ofNat 64 (x.a.o + x.a.nP - 0) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hcx, hdx]
        omega
      have e0 : s.regs.r8.toBitVec = BitVec.ofNat 64 x.a.nIdx := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, h8]
        omega
      xcut (.ps v1 v2 σ1 σ2 σ2 x2 φ2 0 [])
      · refine ⟨⟨by rw [hrt], rfl, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdx, hcx,
          by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15, by rw [hrt]; exact hal,
          by rw [hrt]; exact hneed, by rw [hrt]; exact harea, hlim, hφt, hnP, ho, hnI, hacc⟩,
          zx32 hr2 hv2, hv2, (zx32w _).trans h9, hm1, hm2, ?_, Nat.zero_le _, rfl,
          fun j hj => absurd hj (Nat.not_lt_zero _), hrep2.1.wf, hcb.ext (hext1.trans hext2),
          Store.Ext.refl _, hrep2, hgeo1.trans hgeo2, hext1.trans hext2, Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)⟩
        rw [Nat.sub_zero]
        exact @psRest_init RState T.I _ _ _
      · simp only [FrameS]
        xnormt
        rw [e8, e0] at hm
        rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
        xsep hm
      · show 2 ^ 36 + (x.a.nP - 0) < 2 ^ 64
        omega

theorem r_ps {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode.code k) (c nd : Nat) (hnd : 64 + c ≤ nd)
    (hbv : (mkBVarK T c).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hsl : (spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len"))
    (x : KArgs T.V ResA) (R : SepProp) (ra : Int64) (t : MachineData)
    (us hd : Nat) (σ1 σ2 σj : RState) (xj : KImg T.V) (φj mi : Nat) (pre : List Handle) :
    (cuts T nd x R ra t).Region ((ctorResidG T nd).Outcome 0 x R ra t) (.ps us hd σ1 σ2 σj xj φj mi pre) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim, hφt, hnP, ho, hnI, hacc⟩,
    hbx, hhd32, h13, hm1, hm2, hps, hmn, hlen, hpre, hwf2, hcb2, hext2j, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  simp only [FrameS]
  have ht56 : x.lo.toNat + 64 + c ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [← hsp] at hsr hsw
  have e12 : s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.o :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, h12]; omega)
  xrun hk
  ·
    rename_i hne
    have hmi : mi < x.a.nP := by
      refine Nat.lt_of_not_le fun hc => ?_
      have e : x.a.o + x.a.nP - mi = x.a.o := by omega
      rw [e12, e] at hne
      simp at hne
    have ei : (BitVec.ofNat 64 (x.a.o + x.a.nP - mi) - 1#64).toNat = x.a.o + x.a.nP - 1 - mi := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    xcallK2 hbv with (⟨x.S, x.B, x.fe, xj, σj, φj, x.e, x.lo, x.lim, ⟨x.a.o + x.a.nP - 1 - mi⟩⟩ : KArgs T.V N1)
      (frame := F1)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => rw [h14]; exact hS14
    case h15 => rw [h15]; exact hB15
    case hregs => exact ei
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom hgeo
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega]
        at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | exact hdf | rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 b σ' x' φ' hmb hresb hrep' hgeo' hext' hφ' hext'_pk
      simp only [KAt]
      xrun hk
      have e8 : BitVec.ofNat 64 (x.a.o + x.a.nP - mi) - 1#64 = BitVec.ofNat 64 (x.a.o + x.a.nP - (mi + 1)) := by
        apply BitVec.eq_of_toNat_eq; rw [ei]; simp only [BitVec.toNat_ofNat]; omega
      xcut (.ps us hd σ1 σ2 σ' x' φ' (mi + 1) (pre ++ [b]))
      · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
          hφt, hnP, ho, hnI, hacc⟩, hbx, hhd32, h13, hm1, hm2, ?_, by omega, by simp [hlen], ?_, hwf2, hcb2,
          hext2j.trans hext', hrep', hgeo.trans hgeo', hext.trans hext', Nat.le_trans hφ' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk)⟩
        · rw [hps, show x.a.nP - mi = (x.a.nP - (mi + 1)) + 1 by omega]
          exact @psRest_step RState T.I _ _ _ _ _ _ _ _ hmb
        · intro j hj
          rw [List.length_append, List.length_singleton] at hj
          by_cases hjm : j < pre.length
          · rw [List.getElem_append_left hjm]
            exact hext'.viewE? (hpre j hjm)
          · have hj' : j = pre.length := by omega
            subst hj'
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_singleton]
            rw [hlen]
            exact intern_view T hrep.1.wf hmb
      · simp only [FrameS]
        xnormt
        rw [e8] at hm
        xsep hm
      · show 2 ^ 36 + (x.a.nP - (mi + 1)) < 2 ^ 36 + (x.a.nP - mi)
        omega
  ·
    rename_i heq
    rw [e12] at heq
    have hmi : mi = x.a.nP := by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    subst hmi
    have hcbj : LiveE σj.store x.a.cbody := hcb2.ext hext2j
    have hcb32 : x.a.cbody < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hcbj
    xcallK2 hsl with (⟨x.S, x.B, x.fe, xj, σj, φj, x.e, x.lo, x.lim, ⟨x.a.cbody⟩⟩ : KArgs T.V E1) (frame := F2)
    case hmem =>
      simp only [KAt]
      xent
    case h14 => rw [h14]; exact hS14
    case h15 => rw [h15]; exact hB15
    case hregs => exact ⟨zx32 h13 hcb32, hcbj⟩
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hacc.of_geom hgeo
    case hxacc => trivial
    case harea =>
      have := harea.below (n := 64) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega]
        at this
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | exact hdf | rfl
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of T.V hg' h14 h15 hkept (end_any hm' (by xent))))
    case hret =>
      intro s1 v σ' x' φ' hmv hresv hrep' hgeo' hext' hφ' hext'_pk
      simp only [KAt]
      obtain ⟨hh, s₁, as, hf1, ha1, rfl⟩ := @spine_split RState T.I _ _ _ _ hmv
      obtain ⟨rfl, hf2⟩ := @getAppFn_back RState T.I coreWalkFuel σ2 σj s₁ x.a.cbody hh
        (by rw [T.store_eq]; exact hwf2) (by rw [T.store_eq]; exact hcb2)
        (by rw [T.store_eq, T.store_eq]; exact hext2j) hf1
      obtain ⟨rfl, ha2⟩ := @getAppArgs_back RState T.I coreWalkFuel σ2 s₁ σ' x.a.cbody as
        (by rw [T.store_eq]; exact hwf2) (by rw [T.store_eq]; exact hcb2)
        (by rw [T.store_eq, T.store_eq]; exact hext2j) ha1
      have hps0 : @structPsAtF2 RState T.I x.a.o x.a.nP σ2 = .ok (pre, σ') := by
        rw [hps, Nat.sub_self]; exact @psRest_zero RState T.I _ _ _ _ _
      have hres := @resid_run RState T.I x.a.T x.a.lps x.a.nP x.a.o x.a.nIdx x.a.cbody x.σ σ1 σ2 σ' us hd hh as pre
        hm1 hm2 hf2 ha2 hps0
      obtain ⟨hrax, hrdx, hlh⟩ := hresv
      have hrax' : s1.regs.rax.toBitVec.toNat = as.length := hrax
      have hrdx' : s1.regs.rdx.toBitVec.toNat = hh := hrdx
      have hh32 : hh < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep'.1.wf2 hlh
      have hlenb : (s.regs.rbp.toBitVec + BitVec.ofNat 64 x.a.nIdx).toNat = x.a.nP + x.a.nIdx := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hbp]; omega
      have e8 : BitVec.ofNat 64 (x.a.o + x.a.nP - x.a.nP) = BitVec.ofNat 64 x.a.o := by
        rw [Nat.add_sub_cancel]
      xrun hk
      ·
        rename_i hc1 hc2
        have hhd : hh = hd := (lo32_eq hrdx' hbx hh32 hhd32).1 hc1
        have hl' : as.length = x.a.nP + x.a.nIdx := by rw [← hrax', hc2, hlenb]
        subst hhd
        xcut (.args σ' x' φ' as pre as.length x.a.cbody coreWalkFuel)
        · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
            hφt, hnP, ho, hnI, hacc⟩, hrax', zx32 h13 hcb32, ?_, hlen, by omega, hpre, ?_, hcbj, Nat.le_refl _,
            fun j hj h1 _ => absurd hj (by omega), hrep', hgeo.trans hgeo', hext, Nat.le_trans hφ' hφ,
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk)⟩
          · show @structCtorResidOkMkF2 RState T.I x.a.T x.a.lps x.a.nP x.a.o x.a.nIdx x.a.cbody x.σ = _
            rw [hres, hl']
            simp
          · rw [List.take_length]; exact ha1
        · simp only [FrameS]
          xnormt
          rw [e8] at hm
          xsep hm
        · show as.length + 1 < 2 ^ 36 + (x.a.nP - x.a.nP)
          omega
      ·
        rename_i hc1 _
        have hhd : hh ≠ hd := by
          intro e; rw [beq_eq_false_iff_ne] at hc1; exact hc1 ((lo32_eq hrdx' hbx hh32 hhd32).2 e)
        xcut (.out false σ' x' φ')
        · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
            hφt, hnP, ho, hnI, hacc⟩, rfl, ?_, hrep', hgeo.trans hgeo', hext, Nat.le_trans hφ' hφ,
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk)⟩
          show @structCtorResidOkMkF2 RState T.I x.a.T x.a.lps x.a.nP x.a.o x.a.nIdx x.a.cbody x.σ = _
          rw [hres]
          simp [hhd]
        · simp only [FrameS]
          xnormt
          rw [e8] at hm
          xsep hm
        · show 0 < 2 ^ 36 + (x.a.nP - x.a.nP)
          omega
      ·
        rename_i _ hc2 _
        have hl' : as.length ≠ x.a.nP + x.a.nIdx := by
          intro e; rw [beq_eq_false_iff_ne] at hc2
          exact hc2 (BitVec.eq_of_toNat_eq (by rw [hrax', hlenb, e]))
        xcut (.out false σ' x' φ')
        · refine ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
            hφt, hnP, ho, hnI, hacc⟩, rfl, ?_, hrep', hgeo.trans hgeo', hext, Nat.le_trans hφ' hφ,
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk)⟩
          show @structCtorResidOkMkF2 RState T.I x.a.T x.a.lps x.a.nP x.a.o x.a.nIdx x.a.cbody x.σ = _
          rw [hres]
          simp [hl']
        · simp only [FrameS]
          xnormt
          rw [e8] at hm
          xsep hm
        · show 0 < 2 ^ 36 + (x.a.nP - x.a.nP)
          omega

theorem r_args {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode.code k) (nd : Nat)
    (x : KArgs T.V ResA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σf : RState) (xf : KImg T.V) (φf : Nat) (as pre : List Handle) (tt cur fu : Nat) :
    (cuts T nd x R ra t).Region ((ctorResidG T nd).Outcome 0 x R ra t) (.args σf xf φf as pre tt cur fu) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim, hφt, hnP, ho, hnI, hacc⟩,
    hax, hdx, hmR, hlen, hnas, hpre, hg, hcur, htk, hchk, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  simp only [FrameS]
  have hok := hrep.1
  have hwf := hok.wf
  have har := hok.arena
  have hr15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB15
  rcases Nat.eq_zero_or_pos tt with rfl | htp
  · xrun hk
    · rename_i _ hz
      have e : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simp [hax])
      rw [e] at hz
      exact absurd hz (by simp)
    · have hans := ans_true hwf hlen hnas hpre (fun j hj hjn => hchk j hj (Nat.zero_le _) hjn)
      xcut (.out true σf xf φf)
      · refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
          hφt, hnP, ho, hnI, hacc⟩, rfl, ?_, hrep, hgeo, hext, hφ, hext_pk⟩
        rw [hmR, hans]
      · simp only [FrameS]
        xnormt
        xsep hm
  · obtain ⟨f, a, fu', rfl, hv, hat, hga⟩ := @args_step RState T.I fu σf cur as tt
      (by rw [T.store_eq]; exact hwf) (by rw [T.store_eq]; exact hcur) hg htp htk
    rw [T.store_eq] at hv
    obtain ⟨hfl, hal', hf3, ha3⟩ := echild2 hwf hv (Or.inl rfl)
    obtain ⟨hw1, hw2⟩ : xf.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f ∧
        xf.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 a := ConLecheX86.F2.Prove.F11.viewE_fields har hv
    obtain ⟨-, hc3, -, -, hc32⟩ := live_facts hok hcur
    obtain ⟨-, ha3', -, -, ha32⟩ := live_facts hok hal'
    have hf32 : f < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right f 3) hf3) hc32
    have hf3' : (f : Nat) + 3 ≤ cur := hf3
    have ha3n : (a : Nat) + 3 ≤ cur := ha3
    try simp only [Handle] at hf3' ha3n
    have hB : RdOK s.regs.r15.toBitVec (4 * xf.img.us.length) := by
      rw [hr15]; exact RdOK.of_wr (hacc.of_geom hgeo).1.2.1
    have hrcx : (BitVec.setWidth 64 (BitVec.setWidth 32 (xf.img.us.getD (cur + 2) 0#32))).toNat = a := by
      rw [hw2]; exact zx_ofNat32 ha32
    have hdx1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (xf.img.us.getD (cur + 1) 0#32))).toNat = f := by
      rw [hw1]; exact zx_ofNat32 hf32
    have ad1 : s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (cur + 2)) := ix4a2 _ _ _ hdx
    have ad2 : s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (cur + 1)) := ix4a1 _ _ _ hdx
    have ad3 : s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (xf.img.us.getD (cur + 2) 0#32)) *
        4#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * a) := ix4a0 _ _ _ hrcx
    have ad4 : s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (xf.img.us.getD (cur + 2) 0#32)) *
        4#64 + 8#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (a + 2)) := ix4a2 _ _ _ hrcx
    have a1 : RdOK (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64) 4 := by
      rw [ad1]; exact hB.sub _ _ (by omega)
    have a2 : RdOK (s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64) 4 := by
      rw [ad2]; exact hB.sub _ _ (by omega)
    have a3 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (xf.img.us.getD (cur + 2) 0#32)) * 4#64) 1 := by
      rw [ad3]; exact hB.sub _ _ (by omega)
    have a4 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (xf.img.us.getD (cur + 2) 0#32)) * 4#64 + 8#64) 8 := by
      rw [ad4]; exact hB.sub _ _ (by omega)
    have hQ : FrameS ra t s.regs.rsp.toBitVec (BitVec.ofNat 64 x.a.o) (BitVec.ofNat 64 x.a.nIdx) ∗
        ((KCells T.V x.S x.B xf ∗ KnotWords x.S x.lim φf x.e ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) ⊢
          (X86WP.Heap.pointsToWords32 x.B xf.img.us) ∗ ?F := by
      simp only [FrameS, KCells, StoreCells2]
      xent
    have r1 := rdU_low hQ (cur + 2) .W32 (by decide) (by omega)
      (addr := s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 4#64 + 8#64)
      (by rw [ad1, hr15])
    have r2 := rdU_low hQ (cur + 1) .W32 (by decide) (by omega)
      (addr := s.regs.r15.toBitVec + s.regs.rdx.toBitVec * 4#64 + 4#64)
      (by rw [ad2, hr15])
    have r3 := rdU_low hQ a .W8 (by decide) (by omega)
      (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (xf.img.us.getD (cur + 2) 0#32)) * 4#64) (by rw [ad3, hr15])
    have r4 := rdU_pair hQ (a + 2) (by omega)
      (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32
        (xf.img.us.getD (cur + 2) 0#32)) * 4#64 + 8#64)
      (by rw [ad4, hr15])
    simp only [FrameS] at r1 r2 r3 r4
    have hax1 : (s.regs.rax.toBitVec - 1#64).toNat = tt - 1 := by
      have := s.regs.rax.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hax]; omega
    have hgt : tt - 1 + 1 = tt := by omega
    xrun hk
    ·
      rename_i _ hge
      have hge' := ult_f hge
      rw [hax1, hbp] at hge'
      xcut (.args σf xf φf as pre (tt - 1) f fu')
      case pre =>
        refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
          hφt, hnP, ho, hnI, hacc⟩, hax1, hdx1, hmR, hlen, hnas, hpre, hga, hfl, by omega, ?_, hrep, hgeo, hext, hφ, hext_pk⟩
        intro j hj h1 h2
        exact absurd h2 (by omega)
      case mem =>
        simp only [FrameS]
        xnormt
        xsep hm
      all_goals (show tt - 1 + 1 < tt + 1; omega)
    ·
      rename_i _ hlt ht hw
      have hlt' := ult_t hlt
      rw [hax1, hbp] at hlt'
      have hsi : (s.regs.r12.toBitVec + s.regs.rbp.toBitVec - 1#64 - (s.regs.rax.toBitVec - 1#64)).toNat =
          x.a.o + x.a.nP - 1 - (tt - 1) := by
        have := s.regs.rax.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h12, hbp, hax]; omega
      have hva := chk_ok har hwf hal' hsi ht hw
      xcut (.args σf xf φf as pre (tt - 1) f fu')
      case pre =>
        refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
          hφt, hnP, ho, hnI, hacc⟩, hax1, hdx1, hmR, hlen, hnas, hpre, hga, hfl, by omega, ?_, hrep, hgeo, hext, hφ, hext_pk⟩
        intro j hj h1 h2
        rcases Nat.lt_or_ge j tt with hj' | hj'
        · obtain rfl : j = tt - 1 := by omega
          rw [hat]; exact hva
        · exact hchk j hj hj' h2
      case mem =>
        simp only [FrameS]
        xnormt
        xsep hm
      all_goals (show tt - 1 + 1 < tt + 1; omega)
    ·
      rename_i hz
      have := congrArg BitVec.toNat hz
      rw [hax] at this
      simp at this
      omega
    ·
      rename_i _ hlt hc _
      have hlt' := ult_t hlt
      rw [hax1, hbp] at hlt'
      have hans := ans_false hwf hlen hnas hpre (j := tt - 1) (by omega) hlt' (by
        intro e
        rw [hat] at e
        rw [chk_tag har e] at hc
        simp at hc)
      xcut (.out false σf xf φf)
      case pre =>
        refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
          hφt, hnP, ho, hnI, hacc⟩, rfl, ?_, hrep, hgeo, hext, hφ, hext_pk⟩
        rw [hmR, hans]
      case mem =>
        simp only [FrameS]
        xnormt
        xsep hm
      all_goals (show 0 < tt + 1; omega)
    ·
      rename_i _ hlt _ hc _
      have hlt' := ult_t hlt
      rw [hax1, hbp] at hlt'
      have hsi : (s.regs.r12.toBitVec + s.regs.rbp.toBitVec - 1#64 - (s.regs.rax.toBitVec - 1#64)).toNat =
          x.a.o + x.a.nP - 1 - (tt - 1) := by
        have := s.regs.rax.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h12, hbp, hax]; omega
      have hans := ans_false hwf hlen hnas hpre (j := tt - 1) (by omega) hlt' (by
        intro e
        rw [hat] at e
        rw [chk_word har e] at hc
        have e2 : BitVec.ofNat 64 (x.a.o + x.a.nP - 1 - (tt - 1)) =
            s.regs.r12.toBitVec + s.regs.rbp.toBitVec - 1#64 - (s.regs.rax.toBitVec - 1#64) := by
          apply BitVec.eq_of_toNat_eq; rw [hsi, BitVec.toNat_ofNat]; omega
        rw [e2] at hc
        simp at hc)
      xcut (.out false σf xf φf)
      case pre =>
        refine ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim,
          hφt, hnP, ho, hnI, hacc⟩, rfl, ?_, hrep, hgeo, hext, hφ, hext_pk⟩
        rw [hmR, hans]
      case mem =>
        simp only [FrameS]
        xnormt
        xsep hm
      all_goals (show 0 < tt + 1; omega)

theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode.code k) (nd : Nat) (hnd : 56 ≤ nd)
    (x : KArgs T.V ResA) (R : SepProp) (ra : Int64) (t : MachineData)
    (v : Bool) (σf : RState) (xf : KImg T.V) (φf : Nat) :
    (cuts T nd x R ra t).Region ((ctorResidG T nd).Outcome 0 x R ra t) (.out v σf xf φf) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbp, h12, hS14, hB15, hal, hneed, harea, hlim, hφt, hnP, ho, hnI, hacc⟩,
    hax, hmR, hrep, hgeo, hext, hφ, hext_pk⟩ := hpre
  simp only [FrameS]
  have ht56 : 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have htop := harea.2.1
  have hb : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; bv_omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [← hsp] at hsr hsw
  xrun hk
  xend
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret T.V v σf xf φf ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ⟨hmR, hax, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
    rw [hb]; bv_omega
  · rw [hb]
    exact ret_mem7 (by omega) (by omega) hm

/-- **`ib_struct_ctor_resid` meets `ctorResidG T nd`** on every host that holds the code blocks, at every placement
`k`, when its four callees meet theirs. -/
theorem ctorResid_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode.code k) (c nd : Nat) (hnd : 64 + c ≤ nd)
    (hpl : (paramLevelsG T c).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hmc : (mkConstK T c).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hmb : (mkBVarK T c).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hsl : (spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len")) :
    (ctorResidG T nd).Meets 0 (Kraken.Labels.label! "ib_struct_ctor_resid") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun
      | .entry => r_entry T hk c nd hnd hpl hmc x R ra t
      | .ps us hd σ1 σ2 σj xj φj mi pre => r_ps T hk c nd hnd hmb hsl x R ra t us hd σ1 σ2 σj xj φj mi pre
      | .args σf xf φf as pre tt cur fu => r_args T hk nd x R ra t σf xf φf as pre tt cur fu
      | .out v σf xf φf => r_out T hk nd (by omega) x R ra t v σf xf φf)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_struct_ctor_resid`, the pinned text**, placed anywhere in any host program: the
statement of `ConLecheX86.Prove.F11.Leaf.Stated.ib_struct_ctor_resid_meets`. -/
theorem ib_struct_ctor_resid_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_struct_ctor_resid k)
    (c nd : Nat) (hnd : 64 + c ≤ nd)
    (hpl : (paramLevelsG T c).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hmc : (mkConstK T c).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (hmb : (mkBVarK T c).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hsl : (spineLenK T c).Meets 0 (Kraken.Labels.label! "spine_len")) :
    (ctorResidG T nd).Meets 0 (Kraken.Labels.label! "ib_struct_ctor_resid") :=
  ctorResid_meets_code T (ConLecheX86.F2.Prove.F11.Leaf.CtorResidCode.code_eq_text ▸ hk) c nd hnd hpl hmc hmb hsl

end ConLecheX86.F2.Prove.F11.Leaf.CtorResid

import ConLecheX86.F2.Prove.F7.WcProjAux
import ConLecheX86.Hand.Prove.F7.WcT2
import ConLecheX86.F2.Prove.Kept.ModelLink

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche
open ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.WhnfCore
open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)
open ConLecheX86.F2.Prove.F7.WhnfCore (startL)
open X86WP.Heap SepProp

namespace ConLecheX86.Hand.Prove.F7.WcNsHit

/-- **The knot's whnfCore of a projection on a plain memo hit** (full mode): the memo's answer, the state kept. -/
theorem core_proj_hit {L : WcL} {K : EnvV → Nat → Bool → KnotH}
    (hKC : ∀ fe f e c d i, (K fe (f + 1) e).whnfCore c d i =
      startL L fe e (K fe f e) d c i)
    {fe : EnvV} {e : Bool} {f d : Nat} {h r : Handle} {σ : RState} {sn i pe : Nat}
    (hv : σ.store.viewE? h = some (.proj sn i pe)) (hp : probeU fe e .whnfCore h σ = .ok (some r, σ)) :
    (K fe (f + 1) e).whnfCore false d h σ = .ok (r, σ) := by
  rw [hKC, ConLecheX86.F2.Prove.F7.WhnfCore.start_eq hv, ConLecheX86.Prove.F7.WhnfCore.fuel_succ, ConLecheX86.F2.Prove.F7.WhnfCore.ProjAux.proj_hit hv rfl hp,
    ConLecheX86.F2.Prove.F7.WhnfCore.finH_nil]
  rfl

/-- A projection node is big (not 12 bytes) in the store. -/
theorem smallAt_proj {st : Store} {h : Handle} {sn i pe : Nat} (hv : st.viewE? h = some (.proj sn i pe)) :
    st.smallAt h = false := by
  unfold Store.smallAt
  rw [ConLecheX86.Link.node?_of_viewE hv]
  rfl

/-- A projection node of a knot view with the plain whnfCore read `WcT2` has its unit `h + 5` inside the arena
(it is not 12 bytes). -/
theorem proj_h5 [X86WP.XHost] {W : ConLecheX86.F2.Prove.F7.KView}
    (hT : ConLecheX86.Hand.Prove.F7.WcT2.WcT2 W (fun fe e => probeU fe e .whnfCore))
    {S B : BitVec 64} {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg W} {σ : RState}
    (hrep : ConLecheX86.F2.Prove.F7.KRep W fe x σ) (hacc : ConLecheX86.F2.Prove.F7.KAcc W S B x)
    {h : Handle} {sn i pe : Nat} (hv : σ.store.viewE? h = some (.proj sn i pe)) : h + 5 < x.img.us.length := by
  have hlive : ConLecheX86.Prove.F7.LiveE σ.store h := by
    show (σ.store.viewE? h).isSome = true
    rw [hv]; rfl
  obtain ⟨a, -, -, -, -, haus, -, h5, -⟩ := hT S B 0#64 0 fe x σ h emp hrep hlive (ConLecheX86.F2.Prove.F7.isFv_of_view hv (fun _ _ => nofun)) hacc
  have hE : ConLecheX86.Prove.Kept.IsE σ.store h := ⟨_, ConLecheX86.Link.node?_of_viewE hv⟩
  have hs : ConLecheX86.F2.Prove.Kept.smallU x.img.us h = false := by
    rw [ConLecheX86.F2.Prove.Kept.smallU_eq hrep.1 hE, smallAt_proj hv]
  rw [haus] at h5
  exact h5 hs

/-- **`whnf_core__ns_call`'s in-place hit, model side**: at a knot view with the plain whnfCore read `WcT2`, a
projection `h` whose unit `h + 5` is nonzero has, in full mode with the plain tower, the knot's whnfCore answer that
unit, the state kept; the unit is a live expression node. -/
theorem ns_hit [X86WP.XHost] {W : ConLecheX86.F2.Prove.F7.KView} {L : WcL} {K : EnvV → Nat → Bool → KnotH}
    (hKC : ∀ fe f e c d i, (K fe (f + 1) e).whnfCore c d i =
      startL L fe e (K fe f e) d c i)
    (hT : ConLecheX86.Hand.Prove.F7.WcT2.WcT2 W (fun fe e => probeU fe e .whnfCore))
    {S B : BitVec 64} {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg W} {σ : RState}
    (hrep : ConLecheX86.F2.Prove.F7.KRep W fe x σ) (hacc : ConLecheX86.F2.Prove.F7.KAcc W S B x)
    {f d : Nat} {h : Handle} {sn i pe : Nat} (hv : σ.store.viewE? h = some (.proj sn i pe))
    (h0 : (x.img.us.getD (h + 5) 0#32).toNat ≠ 0) :
    (K fe (f + 1) false).whnfCore false d h σ = .ok ((x.img.us.getD (h + 5) 0#32).toNat, σ) ∧
      ConLecheX86.Prove.F7.LiveE σ.store (x.img.us.getD (h + 5) 0#32).toNat := by
  have hlive : ConLecheX86.Prove.F7.LiveE σ.store h := by
    show (σ.store.viewE? h).isSome = true
    rw [hv]; rfl
  obtain ⟨a, -, -, hah, -, haus, -, -, -, -, -, -, -, hhit, -⟩ :=
    hT S B 0#64 0 fe x σ h emp hrep hlive (ConLecheX86.F2.Prove.F7.isFv_of_view hv (fun _ _ => nofun)) hacc
  have hE : ConLecheX86.Prove.Kept.IsE σ.store h := ⟨_, ConLecheX86.Link.node?_of_viewE hv⟩
  have hs : ConLecheX86.F2.Prove.Kept.smallU x.img.us h = false := by
    rw [ConLecheX86.F2.Prove.Kept.smallU_eq hrep.1 hE, smallAt_proj hv]
  have hpl : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = (x.img.us.getD (h + 5) 0#32).toNat := by
    unfold ConLecheX86.F2.Prove.Kept.WcoreGet.plain
    rw [hah, haus, hs]
    rfl
  obtain ⟨hp, hl⟩ := hhit (by rw [hpl]; exact h0)
  rw [hpl] at hp hl
  exact ⟨core_proj_hit hKC hv hp, hl⟩

/-! ## Small facts of the in-place path's tests -/

/-- Tag 11 is a projection. -/
theorem proj_of_tag11 {v : NodeE} (h : tagOf (.e v) = 11) : ∃ s i e, v = .proj s i e := by
  cases v
  case proj => exact ⟨_, _, _, rfl⟩
  all_goals exact absurd h (Nat.ne_of_beq_eq_false rfl)

/-- `cmpb $0, S_EAGER` equal: the plain tower. -/
theorem eager_false {e : Bool} (h : BitVec.setWidth 8 (BitVec.ofNat 64 e.toNat) = 0#8) : e = false := by
  cases e <;> simp_all

/-- `subq $2, S_FUEL` without a borrow: at least 2. -/
theorem fuel_two {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 2#64 = false) (h2 : φ < 2 ^ 64) : 2 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

/-- `subq $2, S_FUEL` without a borrow: the word `φ - 2`. -/
theorem fuel_sub2 {φ : Nat} (h1 : 2 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 2#64 = BitVec.ofNat 64 (φ - 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end ConLecheX86.Hand.Prove.F7.WcNsHit

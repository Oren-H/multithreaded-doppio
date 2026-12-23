import ConLecheX86.F2.Prove.F11.Iota.PartsAtEntryLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc ListAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Iota.PA243
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.PA (zx_lo32' zx_hi32')
open ConLecheX86.F2.Prove.F11.Iota.PA (LChunk LPart)

/-! ## 0. A counted list of the environment image, inside the knot's cells -/

/-- **A counted list of the image, inside the knot's cells**: the list `ks` at `A` (`Leaf.EnvListAt`) lies at
word `p` of one word list `ws` at `b` below its `lim`; the facts the stepper's
reads at `A` ask, and the knot's cells as that word list and anything. -/
theorem elist243 [XHost] (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V) {x : KImg T.V} {S B : BitVec 64}
    {fe : EnvV} {st : Store} {im : StoreImg2} (hok : T.V.envOK fe st im x.env) (hacc : T.V.envAcc S B x.env)
    {A : BitVec 64} {ks : List Handle} (h : ConLecheX86.Prove.F11.Leaf.EnvListAt (L.img x.env) A ks) :
    ∃ (b : BitVec 64) (ws : List (BitVec 64)) (lim p : Nat),
      A.toNat = b.toNat + 8 * p ∧ ConLecheX86.Prove.Env.ListAt ws lim p ks ∧ lim ≤ ws.length ∧
      b.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK b (8 * ws.length) ∧
      (KCells T.V S B x ⊢ (b ↦₆₄* ws) ∗ anyHeap) := by
  have hrep := L.ok _ _ _ _ hok
  have ha := L.acc _ _ _ hacc
  have hK : KCells T.V S B x ⊢ EnvCells S (L.img x.env) ∗ ?G := by
    unfold ConLecheX86.F2.Prove.F7.KCells; rw [L.cells]; xent
  obtain ⟨p, ⟨hA, hL⟩ | ⟨hA, hL⟩⟩ := h
  · have h1 := hL.1
    unfold ConLecheX86.Prove.Env.listWords at h1
    have h2 := hrep.et_le
    have h3 := hrep.eb_geom
    refine ⟨(L.img x.env).eb, (L.img x.env).ews, (L.img x.env).et, p, ?_, hL, h2, h3.2,
      RdOK.of_wr ha.1, ?_⟩
    · rw [hA, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · have hE : EnvCells S (L.img x.env) ⊢ ((L.img x.env).eb ↦₆₄* (L.img x.env).ews) ∗ ?Fa := by
        unfold EnvCells; xent
      refine entails_trans hK (entails_trans (sepConj_mono_left hE) ?_)
      rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)
  · have h1 := hL.1
    unfold ConLecheX86.Prove.Env.listWords at h1
    have h2 := hrep.rt_le
    have h3 := hrep.rb_geom
    refine ⟨(L.img x.env).rb, (L.img x.env).rws, (L.img x.env).rt, p, ?_, hL, h2, Nat.le_of_lt h3.2,
      RdOK.of_wr ha.2.2.2, ?_⟩
    · rw [hA, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · have hE : EnvCells S (L.img x.env) ⊢ ((L.img x.env).rb ↦₆₄* (L.img x.env).rws) ∗ ?Fb := by
        unfold EnvCells; xent
      refine entails_trans hK (entails_trans (sepConj_mono_left hE) ?_)
      rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

/-! ## 1. A list chunk is owned bytes -/

theorem round8_ge243 (n : Nat) : n ≤ round8 n := by unfold round8; omega

theorem words32_region243 (A : BitVec 64) (hs : List (BitVec 32)) (hb : 4 * hs.length ≤ 2 ^ 64) :
    IbList A hs ⊢ memRegion A (4 * hs.length) := by
  induction hs generalizing A with
  | nil => rw [IbList, X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [IbList, X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; omega)]
    refine sepConj_mono ?_ (by have := ih (A + 4#64) (by simp only [List.length_cons] at hb; omega); exact this)
    have := pointsToBytes_memRegion A [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]
    rw [← pointsTo32_eq] at this
    exact this

/-! ## 2. A full `LPart` is an `LChunk` -/

/-! ## 3. The u32 reads of a counted list -/

/-- **The element read**: the 32-bit load at byte offset `4 * (i + 1)` from the base of a counted u32 list at
word `p` yields the handle `ks[i]`. The left side is the word the stepper produces for
`movl 4(%rax,%rbp,4), %edi` (a zero-extending `movl`). -/
theorem u32_read243 {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks)
    {i : Nat} (hi : i < ks.length) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((8 * p + 4 * (i + 1)) / 8) 0#64 >>>
      (8 * ((8 * p + 4 * (i + 1)) % 8))))).toNat = ks[i] := by
  have hk := h.2.2 i hi
  rcases Nat.mod_two_eq_zero_or_one (i + 1) with h2 | h2 <;>
      simp only [ConLecheX86.Prove.Env.u32At, h2, Nat.mul_zero, Nat.mul_one] at hk
  · rw [show (8 * p + 4 * (i + 1)) / 8 = p + (i + 1) / 2 by omega,
      show 8 * ((8 * p + 4 * (i + 1)) % 8) = 0 by omega, BitVec.ushiftRight_zero, zx_lo32']
    exact hk
  · rw [show (8 * p + 4 * (i + 1)) / 8 = p + (i + 1) / 2 by omega,
      show 8 * ((8 * p + 4 * (i + 1)) % 8) = 32 by omega, zx_hi32']
    exact hk

/-- **The count read**: the 32-bit load at the base of a counted u32 list at word `p` yields the length. The
left side is what the stepper produces for the loop's count load, before the `cmpq`. -/
theorem u32_count243 {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD ((8 * p) / 8) 0#64 >>>
      (8 * ((8 * p) % 8))))).toNat = ks.length := by
  have hk := h.2.1
  simp only [ConLecheX86.Prove.Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at hk
  rw [show 8 * p / 8 = p by omega, show 8 * (8 * p % 8) = 0 by omega, BitVec.ushiftRight_zero, zx_lo32']
  exact hk

end ConLecheX86.F2.Prove.F11.Iota.PA243

import ConLecheX86.F2.Prove.F11.G4T.FSpec
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.Common

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.FSpec

namespace ConLecheX86.F2.Prove.F11.G4T.CtorAt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.CtorAt

section Model

variable (T : TierI)

theorem viewLs_ok {h : Handle} {σ : RState} {vs : List Handle} (hv : σ.store.viewLs? h = some vs) :
    @viewLs RState T.I h σ = .ok (vs, σ) := by
  have e : T.I.store σ = σ.store := T.store_eq σ
  unfold viewLs getStore
  show (match (T.I.store σ).viewLs? h with | some v => pure v | none => failDanglingLs) σ = _
  rw [e, hv]; rfl

end Model

theorem ls_facts {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat}
    {vs : List Handle} (hv : st.viewLs? h = some vs) :
    h + 4 ≤ us.length ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 vs.length ∧ vs.length < 2 ^ 32 := by
  unfold Store.viewLs? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    have hnode : ent.node = .ls vs := by
      revert hv; cases ent.node <;> simp
    obtain ⟨_, h2⟩ := hwf.span h ent hn
    have hf := (har.node h ent hn).2
    rw [hnode] at hf
    have hfit := hwf.fits h ent hn
    rw [hnode] at hfit h2
    simp only [Node.fits, decide_eq_true_eq] at hfit
    have h2' : h + 2 * (2 + (vs.length + 1) / 2) ≤ st.top := by
      simpa only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] using h2
    have := hwf.top_le
    have hlen := har.len
    have h1 := congrArg BitVec.toNat hf.1
    rw [ConLecheX86.Prove.Store.toNat_u64AtU, BitVec.toNat_ofNat] at h1
    have h0 := (us.getD (h + 2) 0).isLt
    refine ⟨by omega, ?_, hfit⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, show (0#32 : BitVec 32) = 0 from rfl]
    have : vs.length % 2 ^ 64 = vs.length := Nat.mod_eq_of_lt (by omega)
    omega

section Records

variable [XHost]

/-- The knot's cells with the arena in front (second form: the state words of `StoreCells2`, T_APP's cells
`HotCellsApp2`). -/
def KRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗
  V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    V.keptCells S B x.kept

theorem kcells_eq (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (X86WP.Heap.pointsToWords32 B x.img.us) ∗ KRest V S B x := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KRest, sepConj_assoc]

end Records

/-! ## Register values -/

/-- The address of a level list's first handle cell, second form (`leaq 16(%r15,%rax,4), %rsi`,
`ib_class_former_ty.s:76`): unit `n + 4`. -/
theorem addr_ls4 (B I : BitVec 64) (n : Nat) (hI : I.toNat = n) :
    B + I * 4#64 + 16#64 = B + BitVec.ofNat 64 (4 * n + 16) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hI]
  have := I.isLt; omega

end ConLecheX86.F2.Prove.F11.G4T.CtorAt

import ConLecheX86.F2.Prove.F7.DefeqArms
import X86WP.Heap.Store
import Kraken.X64.Parser
import ConLecheX86.M1.LinkHC
import ConLecheX86Text.F2
import ConLecheX86.Prove.Lvl.EquivC
import ConLecheX86.F2.Prove.F7.DefeqIface
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.QuickDefeq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.QuickDefeq
open_if_ns ConLecheX86.Prove

open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-! ## The model's answers, case by case (run equations) -/

section Model

open ConLecheX86.Link

private theorem tagE (v : NodeE) : tagOf (.e v) = (match v with
    | .bvar _ => 1 | .fvar .. => 2 | .sort _ => 3 | .const .. => 4 | .app .. => 5 | .lam .. => 6
    | .forallE .. => 7 | .letE .. => 8 | .natLit _ => 9 | .strLit _ => 10 | .proj .. => 11) := by
  cases v <;> rfl

private theorem viewE_unf (h : H) : viewE h = (do
    match (← get).store.viewE? h with
    | some v => pure v
    | none => throw .exhausted : RM NodeE) := rfl

private theorem lf_some {α : Type} (a : α) : liftFueledH (some a) = pure a := rfl
private theorem lf_none {α : Type} : (liftFueledH (none : Option α)) = throw .decline := rfl

theorem qd_same (k : KnotH) (d a : Nat) (σ : RState) : quickDefEqHF2 k d a a σ = .ok (some true, σ) := by
  delta quickDefEqHF2; simp; rfl

theorem qd_sort {k : KnotH} {d a b u v : Nat} {σ σ' : RState} {o : Bool} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some (.sort u)) (hb : σ.store.viewE? b = some (.sort v))
    (hq : isEquivLHF2 u v σ = .ok (some o, σ')) : quickDefEqHF2 k d a b σ = .ok (some o, σ') := by
  delta quickDefEqHF2
  rm_simp [hne, viewE_unf, ha, hb, hq, lf_some, lf_none]

/-- The text answers `none` (2) without a call: equal tags outside {sort, binders, literals} or the app tag;
different tags not both literals. -/
def NoneTags (ta tb : Nat) : Prop :=
  (ta = tb ∧ (ta = 5 ∨ (ta ≠ 7 ∧ ta ≠ 6 ∧ ta ≠ 3 ∧ ta ≠ 9 ∧ ta ≠ 10))) ∨
    (ta ≠ tb ∧ ¬ ((ta = 9 ∨ ta = 10) ∧ (tb = 9 ∨ tb = 10)))

theorem qd_none {k : KnotH} {d a b : Nat} {va vb : NodeE} {σ : RState} (hne : a ≠ b)
    (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb)
    (hn : NoneTags (tagOf (.e va)) (tagOf (.e vb))) : quickDefEqHF2 k d a b σ = .ok (none, σ) := by
  delta quickDefEqHF2
  cases va <;> cases vb <;> simp [NoneTags, tagE] at hn <;> rm_simp [hne, viewE_unf, ha, hb]

/-- The text answers `some false` (0) without a call: both literals (equal kinds: different handles). -/
theorem qd_false {k : KnotH} {d a b : Nat} {va vb : NodeE} {σ : RState} (hne : a ≠ b) (hwf : σ.store.WF)
    (ha : σ.store.viewE? a = some va) (hb : σ.store.viewE? b = some vb)
    (hta : tagOf (.e va) = 9 ∨ tagOf (.e va) = 10) (htb : tagOf (.e vb) = 9 ∨ tagOf (.e vb) = 10) :
    quickDefEqHF2 k d a b σ = .ok (some false, σ) := by
  delta quickDefEqHF2
  cases va <;> cases vb <;> simp [tagE] at hta htb
  · rename_i n₁ n₂
    have : n₁ ≠ n₂ := by rintro rfl; exact hne (ConLecheX86.Link.viewE_inj hwf ha hb)
    rm_simp [hne, viewE_unf, ha, hb, this]
  · rm_simp [hne, viewE_unf, ha, hb]
  · rm_simp [hne, viewE_unf, ha, hb]
  · rename_i n₁ n₂
    have : n₁ ≠ n₂ := by rintro rfl; exact hne (ConLecheX86.Link.viewE_inj hwf ha hb)
    rm_simp [hne, viewE_unf, ha, hb, this]

theorem bindersM_pi {k : KnotH} {d a b t₁ b₁ t₂ b₂ : Nat} {σ : RState}
    (ha : σ.store.viewE? a = some (.forallE t₁ b₁)) (hb : σ.store.viewE? b = some (.forallE t₂ b₂)) :
    ConLecheX86.F2.Prove.F7.Arm.bindersM k d a b σ = defeqBindersHF2 k false bindersFuel d #[] t₁ b₁ t₂ b₂ σ := by
  unfold ConLecheX86.F2.Prove.F7.Arm.bindersM; rm_simp [viewE_unf, ha, hb]

theorem bindersM_lam {k : KnotH} {d a b t₁ b₁ t₂ b₂ : Nat} {σ : RState}
    (ha : σ.store.viewE? a = some (.lam t₁ b₁)) (hb : σ.store.viewE? b = some (.lam t₂ b₂)) :
    ConLecheX86.F2.Prove.F7.Arm.bindersM k d a b σ = defeqBindersHF2 k true bindersFuel d #[] t₁ b₁ t₂ b₂ σ := by
  unfold ConLecheX86.F2.Prove.F7.Arm.bindersM; rm_simp [viewE_unf, ha, hb]

/-- Two binder nodes of one kind: the answer of `defeq_binders`. -/
theorem qd_bind {k : KnotH} {d a b : Nat} {σ σ' : RState} {v : Bool} (hne : a ≠ b)
    (hsb : SameBinder σ.store a b) (h : ConLecheX86.F2.Prove.F7.Arm.bindersM k d a b σ = .ok (v, σ')) :
    quickDefEqHF2 k d a b σ = .ok (some v, σ') := by
  delta quickDefEqHF2
  rcases hsb with ⟨t₁, b₁, t₂, b₂, ha, hb⟩ | ⟨t₁, b₁, t₂, b₂, ha, hb⟩
  · rw [bindersM_pi ha hb] at h
    rm_simp [hne, viewE_unf, ha, hb, h]
  · rw [bindersM_lam ha hb] at h
    rm_simp [hne, viewE_unf, ha, hb, h]

theorem sameBinder_of_tags {st : Store} {a b : Nat} {va vb : NodeE} (ha : st.viewE? a = some va)
    (hb : st.viewE? b = some vb) (h : tagOf (.e va) = tagOf (.e vb)) (hk : tagOf (.e va) = 7 ∨ tagOf (.e va) = 6) :
    SameBinder st a b := by
  cases va <;> cases vb <;> simp [tagE] at h hk
  · exact Or.inr ⟨_, _, _, _, ha, hb⟩
  · exact Or.inl ⟨_, _, _, _, ha, hb⟩

/-- A sort node's level: a smaller handle that decodes. -/
theorem sort_child {st : Store} (hwf : st.WF) {h u : Nat} (hv : st.viewE? h = some (.sort u)) :
    u < h ∧ (st.decodeL u).isSome := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [Store.decodeE.eq_def] at hd
  rw [hv] at hd
  simp only [Option.isSome_map] at hd
  obtain ⟨h1, h2⟩ := ConLecheX86.Link.below_of_isSome hd
  rw [h2] at hd
  exact ⟨h1, hd⟩

/-- The tag byte of a node, zero-extended to 32 bits. -/
theorem tag32 {st : Store} {ws : List (BitVec 32)} (har : ArenaOK2 st ws) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD h 0#32)) = BitVec.ofNat 32 (tagOf (.e v)) :=
  ConLecheX86.Prove.Store.tagXu (ConLecheX86.F2.Prove.F7.Arm.tag_of_viewE har hv)
    (by have := ConLecheX86.Prove.F7.QuickDefeq.tagOf_lt (.e v); omega)

theorem tagOf_lt (v : Node) : tagOf v < 32 := by
  rcases v with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | (_ | _ | _) | _ <;>
    exact Nat.le_of_ble_eq_true rfl

theorem tag_eq_iff (v : Node) (c : Nat) (hc : c < 32) :
    BitVec.ofNat 32 (tagOf v) = BitVec.ofNat 32 c ↔ tagOf v = c := by
  have := tagOf_lt v
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · intro h; rw [h]

theorem tag_eq_tag (v w : Node) :
    BitVec.ofNat 32 (tagOf v) = BitVec.ofNat 32 (tagOf w) ↔ tagOf v = tagOf w := by
  have := tagOf_lt v; have := tagOf_lt w
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  · intro h; rw [h]

end Model

/-! ## The contracts -/

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The region proof -/

inductive Cut | entry

def cuts (n : Nat) (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "quick_defeq"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        (quickC V K n).args x s ∧ (quickC V K n).acc x s ∧ Kraken.X64.Stack.EntryAligned s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
          (((StoreCells2 x.B x.S x.x.img ∗ V.T.cells x.S x.x.tv ∗ V.envCells x.S x.B x.x.env ∗
              ConLecheX86.Prove.Store.pointsToWords32 (x.S + 8192#64) x.x.hs ∗ V.keptCells x.S x.B x.x.kept) ∗
            KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

end ConLecheX86.F2.Prove.F7.QuickDefeq

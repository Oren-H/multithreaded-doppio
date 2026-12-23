import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Compose.Bridge.LeafReadersB
import ConLecheX86.F2.Prove.F11.NestOccC
import X86WP.Heap.LendContract
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk ConLecheX86.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Compose.Bridge.LeafReadersB (lends_ibList)

namespace ConLecheX86.F2.Compose.Supply.Part250
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

variable [XHost]

/-! ## The knot's words and a post with one conjunct dropped -/

omit [XHost] in
/-- The knot's three words (the stack limit, the fuel, the tower) hold no read-only cell. -/
theorem knotWords_noRO (S lim : BitVec 64) (φ : Nat) (e : Bool) :
    SepProp.NoRO (KnotWords S lim φ e) := by
  simp only [KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell]
  exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _)
    (SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo64 _ _) (SepProp.NoRO.pointsTo64 _ _))

omit [XHost] in
/-- **The third conjunct of a post dropped** (the lent cells; the analogue of `MentAnyK.post_drop2`, which drops
the second): what the caller keeps is the rest, the lent cells go into `anyHeap`. -/
theorem post_drop3 {φ : Prop} {A B C D : SepProp} :
    ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D) ⊢ (⌜φ⌝ ∗ (A ∗ B ∗ D)) ∗ anyHeap := by
  refine pure_elim (fun hφ => ?_)
  rw [show (A ∗ B ∗ C ∗ D) = ((A ∗ B ∗ D) ∗ C) by ac_rfl]
  exact sepConj_mono (pure_intro hφ) (entails_anyHeap _)

/-! ## The lend of a knot contract's argument cells -/

/-- **What the caller passes besides the lent cells**: the access fact of the lent cells, as a PURE conjunct (a
`Lends` cannot make one, and the read-only form of the cells asks for it), and the knot's own memory -- the
reduction state's image, the knot's three words, the stack area. -/
def lentQ {V : ConLecheX86.F2.Prove.F7.KView} {α β : Type} (sig : KSig α β) (a : KArgs V α) (t : MachineData) : SepProp :=
  ⌜sig.xacc a.a⌝ ∗ (KCells V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ a.e ∗
    memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **What the caller keeps of a knot contract's post**: the post of `rmC` without the argument cells (which are
lent, hence read-only in it, and come back owned by the lending rule). -/
def keptPost {V : ConLecheX86.F2.Prove.F7.KView} {α β : Type} (sig : KSig α β) (m : α → EnvV → Bool → RM β)
    (a : KArgs V α) (t s : MachineData) : SepProp :=
  ∃∗ v : β, ∃∗ σ' : RState, ∃∗ x' : KImg V, ∃∗ φ' : Nat,
    ⌜m a.a a.fe a.e a.σ = .ok (v, σ') ∧ sig.res v σ' s ∧ KRep V a.fe x' σ' ∧ KGeom V a.x x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img⌝ ∗
    (KCells V a.S a.B x' ∗ KnotWords a.S a.lim φ' a.e ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat))

/-- **The knot contract with its argument cells lent**: wherever `rmC V sig m n` is met, the call that takes `Own`
and the pure access fact and gives `Own` back is met too (`X86WP.Heap.meets_lend`), provided `Own` lends as `Lent`
and `Lent` gives the signature's cells under the signature's own access fact. -/
theorem lend_meets {V : ConLecheX86.F2.Prove.F7.KView} {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat}
    (hno : ∀ S B (x : KImg V), SepProp.NoRO (KCells V S B x))
    (Own Lent : α → SepProp)
    (hlend : ∀ a, Lends (Own a) (Lent a))
    (hcells : ∀ a, sig.xacc a → (Lent a ⊢ sig.xcells a))
    {d : Nat} {entry : Int64} (h : (rmC V sig m n).Meets d entry) :
    (lendC (rmC V sig m n) (fun a _ => Own a.a) (lentQ sig) (keptPost sig m)).Meets d entry := by
  refine meets_lend h (fun a _ => Own a.a) (fun a _ => Lent a.a) (lentQ sig) (keptPost sig m)
    (fun a _ => hlend a.a) (fun a t => ?_) (fun a t s => ?_) (fun a t s => ?_)
  ·
    simp only [ConLecheX86.F2.Prove.F7.rmC, lentQ, sepConj_pure_left_comm]
    refine Entails.pure_left fun hx => ?_
    exact entails_trans (sepConj_mono_left (hcells a.a hx)) (Entails.of_eq (by ac_rfl))
  ·
    simp only [ConLecheX86.F2.Prove.F7.rmC, keptPost]
    exact Lend.post_sepExists fun _ => Lend.post_sepExists fun _ => Lend.post_sepExists fun _ =>
      Lend.post_sepExists fun _ => post_drop3
  ·
    simp only [keptPost]
    exact SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepExists fun _ =>
      SepProp.NoRO.sepExists fun _ => SepProp.NoRO.sepConj (SepProp.NoRO.pure _)
        (SepProp.NoRO.sepConj (hno _ _ _)
          (SepProp.NoRO.sepConj (knotWords_noRO _ _ _ _) (SepProp.NoRO.memRegion _ _)))

/-- **A knot contract whose argument cells are OWNED, from the one whose cells are lent read-only**: the caller's
cells `Own` lend as `Lent`, the callee's form `sig.xcells` follows from `Lent` under the signature's access fact,
and the caller has `Own` back at the return. Nothing else of the contract changes: the ghost is the caller's own,
the frame is `emp`, and the registers, access facts, model, result and ends are the signature's. -/
theorem rmC_own_of_rmC {V : ConLecheX86.F2.Prove.F7.KView} {α β : Type} {sig : KSig α β} {m : α → EnvV → Bool → RM β} {n : Nat}
    (hno : ∀ S B (x : KImg V), SepProp.NoRO (KCells V S B x))
    (Own Lent : α → SepProp)
    (hlend : ∀ a, Lends (Own a) (Lent a))
    (hcells : ∀ a, sig.xacc a → (Lent a ⊢ sig.xcells a))
    {d : Nat} {entry : Int64} (h : (rmC V sig m n).Meets d entry) :
    (rmC V { sig with xcells := Own } m n).Meets d entry := by
  refine Contract.Meets.refine (lend_meets hno Own Lent hlend hcells h) ?_
  intro y t _m _R hargs hacc _hmem
  have hx : sig.xacc y.a := hacc.2.1
  refine ⟨y, SepProp.emp, ?_, hargs, hacc, fun s => ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    simp only [ConLecheX86.F2.Prove.F7.rmC, lendC, lentQ, sepConj_emp]
    exact entails_trans (pure_intro hx) (Entails.of_eq (by ac_rfl))
  ·
    simp only [ConLecheX86.F2.Prove.F7.rmC, lendC, keptPost, sepConj_emp, sepConj_sepExists]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => ?_
    simp only [sepConj_pure_left_comm]
    refine Entails.pure_left fun hP => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' ?_)))
    refine entails_trans ?_ (pure_intro hP)
    exact Entails.of_eq (by ac_rfl)

/-! ## The edge: `ib_nest_occ`'s knot form with the names list owned -/

/-- An owned W_IB list is the read-only `HsRO` form of its handles, given the list's read access (the pure fact
`HsRO` carries beside the cells; here the contract's own `NestOccRArgs.acc`). -/
theorem hsRO_of_words32RO (a : BitVec 64) (vs : List (BitVec 32)) (hacc : RdOK a (4 * vs.length)) :
    pointsToWords32RO a vs ⊢ HsRO a (IbList.hs vs) := by
  rw [HsRO]
  exact Entails.sepExists_right vs (pure_intro ⟨rfl, hacc⟩)

end ConLecheX86.F2.Compose.Supply.Part250

/-! Axiom guards. -/

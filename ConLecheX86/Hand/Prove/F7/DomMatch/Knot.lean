import ConLecheX86.Hand.Prove.F7.DomMatch.GoMeets
import ConLecheX86.Hand.Prove.F7.DomMatch.GoSig

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DomMatch

open ConLecheX86.F2.Prove.F7 (KView KArgs KCells KRep KGeom rmC DMA resHit domMatchGoK)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goModel)

variable [XHost]

/-- The ghost of `goC` at a knot call. -/
def gOf {V : KView} (a : KArgs V DMA) : GoA := ⟨a.σ.store, a.x.img, a.lim, a.lo, a.a.top, a.a.cs⟩

/-- The knot's cells without `dom_match_go`'s four. -/
def restD (V : KView) (a : KArgs V DMA) : SepProp :=
  (((a.S + 72#64) ↦₆₄ BitVec.ofNat 64 a.x.img.top) ∗ ((a.S + 80#64) ↦₆₄ BitVec.ofNat 64 a.x.img.limit) ∗ ((a.S + 88#64) ↦₆₄ BitVec.ofNat 64 (a.x.img.limit - 3)) ∗
    HotCellsApp2 a.S a.x.img.tapp ∗
    HotCellsLam2 a.S a.x.img.tlam ∗
    HotCellsPi2 a.S a.x.img.tpi) ∗
  (V.T.cells a.S a.x.tv ∗ V.envCells a.S a.B a.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (a.S + 8192#64) a.x.hs ∗
    V.keptCells a.S a.B a.x.kept) ∗
  (ConLecheX86.Prove.F7.FuelCell a.S a.φ ∗ ConLecheX86.Prove.F7.TowerCell a.S a.e)

/-- The knot's memory is `goC`'s plus the rest (at an entry with `r14 = S`, `r15 = B`). -/
theorem pre_split (V : KView) (nd : Nat) (a : KArgs V DMA) (t : MachineData) (R : SepProp)
    (h14 : t.regs.r14.toBitVec = a.S) (h15 : t.regs.r15.toBitVec = a.B) :
    ((domMatchGoK V nd).pre a t ∗ R) = (goC.pre (gOf a) t ∗ (restD V a ∗ R)) := by
  simp only [domMatchGoK, rmC, goC, GoCells, gOf, restD, KCells, StoreCells2, ConLecheX86.Prove.F7.KnotWords,
    ConLecheX86.Prove.F7.LimitCell, DMA.xcells, h14, h15]
  simp only [sepConj_assoc]
  ac_nf

/-- The model's run is a read. -/
theorem run_read (e : Handle) (vs : Array Handle) (t : Handle) (σ : RState) :
    domMatchCallH e vs t σ = .ok (domMatchCall σ.store e vs t, σ) := rfl

/-- The knot's cells at the call stand for its post, given the post's facts. -/
theorem pre_post (V : KView) (nd : Nat) (a : KArgs V DMA) (t s : MachineData)
    (hres : resHit (domMatchCall a.σ.store a.a.e a.a.args a.a.t) a.σ s) (hrep : KRep V a.fe a.x a.σ) :
    (domMatchGoK V nd).pre a t ⊢ (domMatchGoK V nd).post a t s := by
  intro h hp
  have hgeom : KGeom V a.x a.x := ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩
  exact ⟨domMatchCall a.σ.store a.a.e a.a.args a.a.t, a.σ, a.x, a.φ,
    (pure_intro (P := (domMatchGoK V nd).pre a t)
      ⟨run_read _ _ _ _, hres, hrep, hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩) h hp⟩

omit [XHost] in
/-- A Boolean answer in `rax` is the one-sided answer when `true` implies the model's `true`. -/
theorem hit_of_bool {b c : Bool} {r : BitVec 64} (h : r.toNat = b.toNat) (hb : b = true → c = true) :
    r.toNat ≤ 1 ∧ (r.toNat = 1 → c = true) := by
  cases b
  · simp only [Bool.toNat_false] at h; rw [h]; exact ⟨Nat.zero_le _, fun h1 => absurd h1 (by decide)⟩
  · simp only [Bool.toNat_true] at h; rw [h]; exact ⟨Nat.le_refl _, fun _ => hb rfl⟩

end ConLecheX86.Hand.Prove.F7.DomMatch

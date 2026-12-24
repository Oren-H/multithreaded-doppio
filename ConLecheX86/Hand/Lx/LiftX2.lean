import ConLecheX86.F2.Prove.F5c.LiftIlp
import ConLecheX86.Hand.Lx.Contracts
import ConLecheX86.Hand.Lx.KIlpX
import ConLecheX86.Hand.Kept.FrLx

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Prove.F5c
open ConLecheX86.Prove.Walk (aWords StampsLe)
open ConLecheX86.Hand.Lx (LXArgs ilpXC LxPairs LxName LxOK NaOK LxCells LxAcc oOvlN oLxBase lxWordsN)
open ConLecheX86.Hand.Kept

namespace ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2

/-- **The caller's cells lend `S + 536` and both lists' read-only cells.** -/
theorem lends_ownX (S : BitVec 64) (e : EnvImg) (x : ILA) :
    Lends (EnvCells S e ∗ ILA.xcells x) (((S + 536#64) ↦₆₄ᵣ BitVec.ofNat 64 e.n) ∗ lentOf e x) := by
  have h := Lends.sepConj (Lends.pointsTo64 (S + 536#64) (BitVec.ofNat 64 e.n))
    (Lends.sepConj (Lends.keep (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)))
      (Lends.sepConj (Lends.sepConj (lends_copies e.eb e.ews (cE e x.ks + cE e x.vs))
        (lends_copies e.rb e.rws (cR e x.ks + cR e x.vs)))
        (Lends.sepConj (lends_bk x.ks) (lends_bk x.vs))))
  rw [emp_sepConj, copies_add, copies_add] at h
  refine Lends.of_entails (Entails.of_eq ?_) (Lends.mono h (Entails.of_eq ?_))
  · show (EnvCells S e ∗ (x.ks.cells ∗ x.vs.cells)) = _
    unfold EnvCells
    ac_rfl
  · rw [lentOf, lk_split e x.ks, lk_split e x.vs]
    ac_rfl

/-- LX's area does not wrap, from the tenant's access facts. -/
theorem lxb_fit {S : BitVec 64} (h : S.toNat + FrLx.WIN_BASE + 8 * FrLx.WIN_WORDS ≤ 2 ^ 64) :
    (FrLx.lxBase S).toNat + 8 * lxWordsN ≤ 2 ^ 64 := by
  simp only [FrLx.lxBase, ConLecheX86.Prove.F0.Layout.at', FrLx.WIN_BASE, FrLx.WIN_WORDS, lxWordsN] at h ⊢
  bv_omega

/-- A pure fact of the frame, from a satisfied memory. -/
theorem pure_of_sat {A B R : SepProp} {φ : Prop} {m : Mem 64} (hm : m ⊨ (A ∗ (B ∗ ⌜φ⌝)) ∗ R) : φ := by
  have he : ((A ∗ (B ∗ ⌜φ⌝)) ∗ R) = (⌜φ⌝ ∗ (A ∗ B ∗ R)) := by ac_rfl
  obtain ⟨h, hh, -⟩ := hm
  rw [he, pure_sepConj] at hh
  exact hh.1

/-- A pure atom is another one that holds. -/
theorem pure_swap {φ ψ : Prop} (hψ : ψ) : (⌜φ⌝ : SepProp) ⊢ ⌜ψ⌝ := fun _ hh => ⟨hh.1, hψ⟩

section Main

variable [XHost] {L2 : Lim2} (L : View.WholeLaws L2)

/-- The kept image after a call at the state block `S`: the walk memo's generation and words replaced, LX's
image the words left at LX's base. -/
def keptX (S : BitVec 64) (kp : View.KeptW) (gen' : BitVec 32) (ws' lxws' : List (BitVec 64)) : View.KeptW :=
  { kp with gen := gen', walk := ws', mem := { kp.mem with fr := { kp.mem.fr with lx := ⟨lxws', FrLx.lxBase S⟩ } } }

/-! ## The model side -/

/-! ## The contracts of the steps -/

/-! ## The three steps -/

end Main

end ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2

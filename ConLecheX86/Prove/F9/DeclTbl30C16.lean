import ConLecheX86.Prove.F9.DeclTbl30
import ConLecheX86.Cap16.DrvFoldF

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.Prove.F9.Decl.Tbl30C16

open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Decl.Tbl30
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs)

variable [XHost] (I : Iface) (L : FlushI I)

/-- **The capped fold contract with the table in the frame**, as `ArmX.foldXC` wraps `foldC`. -/
abbrev foldXFC := ConLecheX86.Prove.F9.ArmX.withTbl (Cap16Fold.foldFC I L)

/-- **A flush interface at `I`, read at `tblI I`.** Only `VB` changes: `tblI I`'s view is `I`'s and the table,
and `v_bnd` splits the view, so the part without the eleven boundary words grows by the table. -/
def tblL : FlushI (tblI I) where
  Fl := L.Fl
  LiveF := L.LiveF
  liveF_live := L.liveF_live
  liveF_step := L.liveF_step
  liveF_flush := L.liveF_flush
  own_flush := L.own_flush
  bnd := L.bnd
  VB S B s g := L.VB S B s g ∗ NatOpTblCells
  v_bnd := by
    intro S B s g
    have h : I.V S B s g
        = ConLecheX86.Prove.F9.Flush.BndCells S (L.bnd S B s g) ∗ L.VB S B s g := L.v_bnd S B s g
    show I.V S B s g ∗ NatOpTblCells
      = ConLecheX86.Prove.F9.Flush.BndCells S (L.bnd S B s g) ∗ (L.VB S B s g ∗ NatOpTblCells)
    rw [h, sepConj_assoc]
  Tiled := L.Tiled
  TiledB := L.TiledB
  tiled_step := L.tiled_step
  tiled_flush := L.tiled_flush
  small_step := L.small_step

def lOut (x : LArgs (tblI I)) : LArgs I := ⟨x.S, x.B, x.d, x.s, x.g, x.lo⟩

theorem post_add {A : Type} (φ : A → Prop) (C C' : A → SepProp) (Q T : SepProp)
    (hC : ∀ a, C' a = C a ∗ T) :
    (∃∗ a, ⌜φ a⌝ ∗ (C a ∗ Q)) ∗ T ⊢ ∃∗ a, ⌜φ a⌝ ∗ (C' a ∗ Q) := by
  rw [sepExists_sepConj]
  refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
  rw [hC]; exact Entails.of_eq (by ac_rfl)

/-- **The capped fold predicate rides back from `tblI I` to `I`.** `FoldF` is an inductive family INDEXED BY the
interface, so `FoldF (tblI I) Fl …` and `FoldF I Fl …` are two propositions, not one: the plain fold's post names
`Model.fold I.P`, which only reads the `P` field and needs no such step. Every field the constructors read
(`P`, `Grows`) is `I`'s own at `tblI I`, so the induction carries each constructor over unchanged. -/
theorem foldF_of_tbl {Fl : I.P.St → I.G → I.P.St → I.G → Prop} {σ0 σ : I.P.St} {g0 g : I.G}
    {rs : List I.P.Rec} (h : Cap16Fold.FoldF (tblI I) Fl σ0 g0 rs σ g) :
    Cap16Fold.FoldF I Fl σ0 g0 rs σ g := by
  refine Cap16Fold.FoldF.rec
    (motive := fun rs s g (_ : Cap16Fold.FoldF (tblI I) Fl σ0 g0 rs s g) =>
      Cap16Fold.FoldF I Fl σ0 g0 rs s g)
    .nil ?_ ?_ h
  · exact fun r _ h2 h3 ih => Cap16Fold.FoldF.step (I := I) r ih h2 h3
  · exact fun _ hf ih => Cap16Fold.FoldF.flush (I := I) ih hf

theorem post_in_imp {A : Type} (φ φ' : A → Prop) (C C' : A → SepProp) (Q T : SepProp)
    (hφ : ∀ a, φ' a → φ a) (hC : ∀ a, C' a = C a ∗ T) :
    (∃∗ a, ⌜φ' a⌝ ∗ (C' a ∗ Q)) ∗ emp ⊢ (∃∗ a, ⌜φ a⌝ ∗ (C a ∗ Q)) ∗ T := by
  rw [sepConj_emp, sepExists_sepConj]
  refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
  refine pure_elim fun hp => entails_trans (pure_intro (hφ a hp)) ?_
  rw [hC]; exact Entails.of_eq (by ac_rfl)

theorem foldXFC_of_tbl {d : Nat} {e : Int64} (h : (Cap16Fold.foldFC (tblI I) (tblL I L)).Meets d e) :
    (foldXFC I L).Meets d e :=
  meets_map (c1 := Cap16Fold.foldFC (tblI I) (tblL I L)) (dIn I) (fun _ _ => emp)
    (fun y t => pre_in _ _ (StackCells y.lo t) NatOpTblCells (by
      show Cells (tblI I) y.S y.B y.d y.σ0 y.g0 ∗ OrderCells y.S y.ob y.os =
        (Cells I y.S y.B y.d y.σ0 y.g0 ∗ OrderCells y.S y.ob y.os) ∗ NatOpTblCells
      rw [cells_tbl]; ac_rfl))
    (fun _ _ h => h)
    (fun _ _ ⟨⟨⟨ha, hd⟩, hob, hs⟩, htb⟩ => ⟨⟨⟨ha, htb⟩, hd⟩, hob, hs⟩)
    (fun y t _ => post_in_imp
      (fun p : I.P.St × I.G => Cap16Fold.FoldF I L.Fl y.σ0 y.g0 y.rs p.1 p.2)
      (fun p : I.P.St × I.G => Cap16Fold.FoldF (tblI I) L.Fl y.σ0 y.g0 y.rs p.1 p.2)
      (fun p => Cells I y.S y.B y.d p.1 p.2 ∗ OrderCells y.S y.ob y.os)
      (fun p => Cells (tblI I) y.S y.B y.d p.1 p.2 ∗ OrderCells y.S y.ob y.os) (StackCells y.lo t)
      NatOpTblCells (fun _ hp => foldF_of_tbl I hp) (fun p => by rw [cells_tbl]; ac_rfl))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

end ConLecheX86.Prove.F9.Decl.Tbl30C16

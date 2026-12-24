import ConLecheX86.F2.Compose.FrPost.GhostAt
import ConLecheX86.F2.Compose.FrPost.CellsHalfJ5
import ConLecheX86.F2.Compose.FrPost.FrameJ5
import ConLecheX86.F2.Compose.FrPost.GhostAtText

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (ElOK mapOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St DG)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.FrPostM (OFM g0OfM)
open ConLecheX86.F2.Compose.FrPost.CellsHalfJ5 (lZ liZ)
open ConLecheX86.F2.Compose.FrPost.GhostAt (OutJ iniAt qAt)

namespace ConLecheX86.F2.Compose.FrPost.CellsTwinAt

variable [XHost]

/-! ## Twin 1: the one interface-specific step -/

theorem cells_viewsAt (a : CallArgs) (S B : BitVec 64)
    (d : ConLecheX86.Prove.F1.Decl.DeclImg) (σ : (MMi a).I.P.St) (g : (MMi a).I.G) :
    ConLecheX86.Prove.F9.Decl.Cells (MMi a).I S B d σ g =
      (ConLecheX86.Prove.F1.Decl.DeclCells S d ∗
        ConLecheX86.F2.Prove.F9.IfaceWholeM.VW
          (OFM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw) (mapAtOf a).M S B σ g) := rfl

/-! ## Twins 2 and 3: the tie as an equation and as a step of the entailment -/

theorem half_right_eqAt (a : CallArgs) (B : BitVec 64)
    (d : ConLecheX86.Prove.F1.Decl.DeclImg) (σ : St ((mapAtOf a).M.lim2 a.b.size)) (G : (MMi a).I.G)
    (ob : BitVec 64) (os : List (BitVec 32))
    (q : FrontGhost (MMi a).I) (X : SepProp)
    (hd : q.d = d) (hσ0 : q.σ0 = σ) (hg0 : q.g0 = G) (hob : q.ob = ob) (hos : q.os = os) :
    (((ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) d ∗
            ConLecheX86.F2.Prove.F9.IfaceWholeM.VW
              (OFM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw) (mapAtOf a).M (Wof a) B σ G) ∗
          ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) ob os) ∗ X) ∗ anyHeap
      = (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) B q.d q.σ0 q.g0 ∗
              ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) ∗ X) ∗ anyHeap) := by
  rw [cells_viewsAt, hd, hσ0, hg0, hob, hos]

theorem half_right_of_eqsAt (a : CallArgs) (B : BitVec 64)
    (d : ConLecheX86.Prove.F1.Decl.DeclImg) (σ : St ((mapAtOf a).M.lim2 a.b.size)) (G : (MMi a).I.G)
    (ob : BitVec 64) (os : List (BitVec 32))
    (q : FrontGhost (MMi a).I) (X P : SepProp)
    (hd : q.d = d) (hσ0 : q.σ0 = σ) (hg0 : q.g0 = G) (hob : q.ob = ob) (hos : q.os = os)
    (hhalf : P ⊢ (((ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) d ∗
              ConLecheX86.F2.Prove.F9.IfaceWholeM.VW
                (OFM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw) (mapAtOf a).M (Wof a) B σ G) ∗
            ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) ob os) ∗ X) ∗ anyHeap) :
    P ⊢ (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) B q.d q.σ0 q.g0 ∗
            ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) ∗ X) ∗ anyHeap) :=
  entails_trans hhalf
    (Entails.of_eq (half_right_eqAt a B d σ G ob os q X hd hσ0 hg0 hob hos))

/-! ## Twin 4: the tie at `qAt`, where the five equations are `rfl` -/

/-- `qAt`'s `σ0` field. -/
theorem qAt_σ0 (a : CallArgs) (g : OutJ a) :
    (qAt a g).σ0 = ConLecheX86.F2.Compose.FrPost.FrontTopJ5At.σTopJ5At
      (L2 := (mapAtOf a).M.lim2 a.b.size) (iniAt a) a g := rfl

/-- `qAt`'s `g0` field, at the twin's map and the block's own store `g.p3.st`. -/
theorem qAt_g0 (a : CallArgs) (g : OutJ a) :
    (qAt a g).g0 = g0OfM (L2 := (mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw (Wof a) a.b.size
      g.p3.st g.img g.vi.1 g.vi.2 g.hs g.wi a.pins
      (lZ (mapAtOf a).M a) (liZ (mapAtOf a).M a)
      (ConLecheX86.Hand.KeptTblEntry.tblEntry (mapAtOf a).M (ConLecheX86.Prove.F9.ClCheck.Wof a) a.b.size)
      (ConLecheX86.F2.Compose.FrPost.FrameJ5.capGJ (mapAtOf a).M (Wof a) a.b.size (Lof a)) := rfl

/-- **The one component whose two sides are written differently**: the half produces `(lineFc c).d g.wi` at its
own `c`, the ghost writes the coercion `(g.wi : LImg).d`. -/
theorem qAt_d_lineFc (a : CallArgs) (g : OutJ a) :
    (qAt a g).d = (ConLecheX86.F2.Prove.F1.PgView.lineFc (mapOf a).cStrbuf).d g.wi := rfl

/-- `qAt`'s `ob` field. -/
theorem qAt_ob (a : CallArgs) (g : OutJ a) :
    (qAt a g).ob = (ConLecheX86.F2.Compose.FrPost.FrMainBlockJ5.xgJ5 a).o.ob := rfl

/-- `qAt`'s `os` field. -/
theorem qAt_os (a : CallArgs) (g : OutJ a) :
    (qAt a g).os = g.ord.map (BitVec.ofNat 32) := rfl

theorem half_right_of_eqs_atM (a : CallArgs) (B : BitVec 64)
    (M : LMap) (L : Nat) (hMeq : (mapAtOf a).M = M) (hLeq : (mapAtOf a).Lw = L)
    (d : ConLecheX86.Prove.F1.Decl.DeclImg) (σ : (M : LMap) → St (M.lim2 a.b.size))
    (G : (M : LMap) → (L : Nat) → DG (OFM (L2 := M.lim2 a.b.size) M L))
    (ob : BitVec 64) (os : List (BitVec 32))
    (q : FrontGhost (MMi a).I) (X P : SepProp)
    (hd : q.d = d) (hσ0 : q.σ0 = σ (mapAtOf a).M)
    (hg0 : q.g0 = G (mapAtOf a).M (mapAtOf a).Lw) (hob : q.ob = ob) (hos : q.os = os)
    (hhalf : P ⊢ (((ConLecheX86.Prove.F1.Decl.DeclCells (Wof a) d ∗
              ConLecheX86.F2.Prove.F9.IfaceWholeM.VW (OFM (L2 := M.lim2 a.b.size) M L) M (Wof a) B
                (σ M) (G M L)) ∗
            ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) ob os) ∗ X) ∗ anyHeap) :
    P ⊢ (((ConLecheX86.Prove.F9.Decl.Cells (MMi a).I (Wof a) B q.d q.σ0 q.g0 ∗
            ConLecheX86.Prove.F9.Decl.OrderCells (Wof a) q.ob q.os) ∗ X) ∗ anyHeap) := by
  subst hMeq
  subst hLeq
  exact half_right_of_eqsAt a B d (σ (mapAtOf a).M) (G (mapAtOf a).M (mapAtOf a).Lw) ob os q X P
    hd hσ0 hg0 hob hos hhalf

end ConLecheX86.F2.Compose.FrPost.CellsTwinAt

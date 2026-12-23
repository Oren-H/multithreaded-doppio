import ConLecheX86.Prove.F9.DeclTbl30C16
import ConLecheX86.F2.Cap16.DrvFoldFR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclAcc)

namespace ConLecheX86.F2.Prove.F9.Tbl30C16R

open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Decl.Tbl30
open ConLecheX86.Prove.F9.Decl.Tbl30C16 (foldXFC tblL lOut post_add foldXFC_of_tbl)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit MemoCells)

variable [XHost] (I : Iface) (L : FlushI I)

/-- `cap_flush`'s contract `flushCR` at `I` gives it at `tblI I`, the table riding in the frame. -/
theorem flushCR_tbl {d : Nat} {e : Int64} (h : (flushCR I L).Meets d e) :
    (flushCR (tblI I) (tblL I L)).Meets d e :=
  meets_map (c1 := flushCR I L) (lOut I) (fun _ _ => NatOpTblCells)
    (fun y t => pre_frame _ _ (StackCells y.lo t) NatOpTblCells (cells_tbl I y.S y.B y.d y.s y.g))
    (fun _ _ h => h)
    (fun _ _ ⟨⟨⟨ha, _⟩, hd⟩, hs⟩ => ⟨⟨ha, hd⟩, hs⟩)
    (fun y t _ => post_add _ _ _ (StackCells y.lo t) NatOpTblCells
      (fun p => cells_tbl I y.S y.B y.d p.1 p.2))
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) h

/-- The split of the six words at `I` gives it at `tblI I`: the rest of the view grows by the table. -/
def memo_tbl (K : MemoSplit L) : MemoSplit (tblL I L) where
  memo := K.memo
  rest S B s g := K.rest S B s g ∗ NatOpTblCells
  vb_memo S B s g := by
    show L.VB S B s g ∗ NatOpTblCells = MemoCells S (K.memo S B s g) ∗ (K.rest S B s g ∗ NatOpTblCells)
    rw [show L.VB S B s g = (MemoCells S (K.memo S B s g) ∗ K.rest S B s g) from K.vb_memo S B s g, sepConj_assoc]

/-- **`drv_fold` meets `foldXFC I L`** on every host that holds the code `DrvFoldR.codeR`, given `decl_step` at
its X contract, `cap_flush` at `flushCR` and the split `K` of the view. -/
theorem drvFoldXFR_meets_code (K : MemoSplit L) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Cap16.DrvFoldR.codeR k)
    (hs : (ConLecheX86.Prove.F9.ArmX.stepXC I).Meets 0 (Kraken.Labels.label! "decl_step"))
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    (foldXFC I L).Meets 0 (Kraken.Labels.label! "drv_fold") :=
  foldXFC_of_tbl I L (ConLecheX86.F2.Cap16.DrvFoldR.drvFoldFR_meets_code (tblI I) (tblL I L) (memo_tbl I L K) hk
    (stepC_tbl I hs) (flushCR_tbl I L hf))

end ConLecheX86.F2.Prove.F9.Tbl30C16R

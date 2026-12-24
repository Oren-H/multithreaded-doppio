import ConLecheX86.Prove.F9.DeclTbl30C16
import ConLecheX86.F2.Cap16.DrvFoldFR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd)

namespace ConLecheX86.F2.Prove.F9.Tbl30C16R

open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.Decl.Tbl30
open ConLecheX86.Prove.F9.Decl.Tbl30C16 (foldXFC tblL lOut post_add foldXFC_of_tbl)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.F9.Flush (FlushI LArgs)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR MemoSplit MemoCells StartCells StartStep RiseCells RiseStep)
open ConLecheX86.F2.Cap16.DrvFoldR (CurLaws)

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

/-- The cursor's laws at `I` give them at `tblI I`: the table is no part of them. -/
theorem curLaws_tbl {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) : CurLaws (tblI I) (tblL I L) Cu :=
  ⟨C.ok, C.start, C.step, C.flush⟩

def start_tbl (N : StartStep L) : StartStep (tblL I L) where
  pl := N.pl
  cr := N.cr
  gt := N.gt
  rest S B σ g := N.rest S B σ g ∗ NatOpTblCells
  split S B σ g := by
    show I.V S B σ g ∗ NatOpTblCells = StartCells S (N.pl σ g) (N.cr σ g) (N.gt σ g) ∗ (N.rest S B σ g ∗ NatOpTblCells)
    rw [show I.V S B σ g = (StartCells S (N.pl σ g) (N.cr σ g) (N.gt σ g) ∗ N.rest S B σ g) from N.split S B σ g, sepConj_assoc]
  st := N.st
  lay := N.lay
  fill S B σ g h := by
    show StartCells S 4294967295#32 0#64 0#64 ∗ (N.rest S B σ g ∗ NatOpTblCells) ⊢ I.V S B (N.st σ g) (N.lay σ g) ∗ NatOpTblCells
    rw [← sepConj_assoc]
    exact sepConj_mono_left (N.fill S B σ g h)
  fl := N.fl
  lo := N.lo
  small := N.small

/-- The step behind a record at `I` gives it at `tblI I`. -/
def rise_tbl (E : RiseStep L) : RiseStep (tblL I L) where
  room := E.room
  num := E.num
  rest S B σ g := E.rest S B σ g ∗ NatOpTblCells
  split S B σ g := by
    show I.V S B σ g ∗ NatOpTblCells = RiseCells S (E.room σ g) (E.num σ g) ∗ (E.rest S B σ g ∗ NatOpTblCells)
    rw [show I.V S B σ g = (RiseCells S (E.room σ g) (E.num σ g) ∗ E.rest S B σ g) from E.split S B σ g, sepConj_assoc]
  st := E.st
  lay := E.lay
  fill S B σ g h hn := by
    show RiseCells S (BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) (E.num σ g + 1#32) ∗ (E.rest S B σ g ∗ NatOpTblCells) ⊢ I.V S B (E.st σ g) (E.lay σ g) ∗ NatOpTblCells
    rw [← sepConj_assoc]
    exact sepConj_mono_left (E.fill S B σ g h hn)
  fl := E.fl
  tiled := E.tiled
  lo := E.lo
  small := E.small

theorem drvFoldXFR_meets_code (K : MemoSplit L) {Cu : I.P.St → I.G → Prop} (C : CurLaws I L Cu) (N : StartStep L) (E : RiseStep L) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Cap16.DrvFoldR.codeR k)
    (hs : (ConLecheX86.Prove.F9.ArmX.stepXC I).Meets 0 (Kraken.Labels.label! "decl_step"))
    (hf : (flushCR I L).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    (foldXFC I L).Meets 0 (Kraken.Labels.label! "drv_fold") :=
  foldXFC_of_tbl I L (ConLecheX86.F2.Cap16.DrvFoldR.drvFoldFR_meets_code (tblI I) (tblL I L) (memo_tbl I L K) (curLaws_tbl I L C) (start_tbl I L N) (rise_tbl I L E) hk
    (stepC_tbl I hs) (flushCR_tbl I L hf))

end ConLecheX86.F2.Prove.F9.Tbl30C16R

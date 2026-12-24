import ConLecheX86.F2.Prove.Walk.LrC
import ConLecheX86.F2.Prove.Walk.WasNDefs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.Lr.Was

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open_if_ns ConLecheX86.F2.Prove.Walk

open ConLecheX86.Prove.F5c (LvOK)

open ConLecheX86.F2.Prove.Walk.GoN (MemN)

open ConLecheX86.F2.Prove.Walk.Wn (NumOK NInvQ OldOK keyN oWn wnWords)

open ConLecheX86.Hand.Kept.WkTab (WkAcc)

/-- The walk's cells at a stage. -/
def lrCells {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (B S : BitVec 64) (c : LSt V Λ) : SepProp :=
  StoreCells2 B S c.img ∗ V.cells S c.vi ∗ GoN.Was.WalkCellsM S x.toGoMArgs x.gen c.ws ∗ Λ.cells B S c.li

theorem lrCells_law {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (m B S : BitVec 64) (c : LSt V Λ) :
    lrCells (x.marked m) B S c = GoN.Was.MarkLaw m x.lim c.ws ∗ lrCellsW x B S c := by
  show StoreCells2 B S c.img ∗ V.cells S c.vi ∗ (GoN.StateCells S x.lim x.top x.k ∗ GoN.OldPart S x.wbase c.ws ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ GoN.Was.MarkLaw m x.lim c.ws) ∗ Λ.cells B S c.li = _
  unfold lrCellsW
  ac_rfl

/-- What both routines leave: the answer `f` gives from the entry's store, which stands, and a stage. -/
def LPost {V : Tables2} {Λ : LvSide} (x : LrArgs V Λ) (f : Store → Option (Handle × Store)) (t s : MachineData) : SepProp :=
  ∃∗ c : LSt V Λ,
    ⌜f x.st = some (s.regs.rax.toBitVec.toNat, c.st) ∧ Fix f c.st s.regs.rax.toBitVec.toNat ∧
      (c.st.decodeE s.regs.rax.toBitVec.toNat).isSome ∧ LOK x t.regs.r15.toBitVec t.regs.r14.toBitVec c⌝ ∗
    lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec c

variable [XHost]

noncomputable def lcC (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Contract (LrArgs V Λ) where
  pre x t := lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x)
  args x t := LPre x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    x.st.hasLP t.regs.rdi.toBitVec.toNat = true ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 720 ∧ 48 + dm ≤ x.lim.toNat ∧
    t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat
  post x t s := LPost x (lpGo Λ.ks Λ.us t.regs.rdi.toBitVec.toNat) t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUp a ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := LAcc x t

noncomputable def lrGoC (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Contract (LrArgs V Λ) where
  pre x t := lrCells x t.regs.r15.toBitVec t.regs.r14.toBitVec (LSt.init x)
  args x t := LPre x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    x.st.hasLP t.regs.rdi.toBitVec.toNat = true ∧ t.regs.rbp.toBitVec.toNat < satLbr ∧
    lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
    t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat x.gen.toNat ∧ 48 + dm ≤ x.lim.toNat ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat + 48 ∧ t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat
  post x t s := LPost x (go Λ.ks Λ.us x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat) t s
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUp a ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := LAcc x t

section

omit [XHost]

end

theorem lrW_pre {V : Tables2} {Λ : LvSide} {dm dd : Nat} {x : LrArgs V Λ} {t : MachineData} :
    (lrWC V Λ dm dd).pre x t = (lrGoC V Λ dm dd).pre (x.marked x.ws.nst.wk.mark) t := by
  show lrCellsW x _ _ _ = lrCells (x.marked _) _ _ _
  rw [lrCells_law]
  show _ = ⌜x.ws.nst.wk.mark = x.ws.nst.wk.mark⌝ ∗ lrCellsW x _ _ (LSt.init x)
  rw [pure_sepConj_of_true rfl]

theorem lrW_post {V : Tables2} {Λ : LvSide} {dm dd : Nat} {x : LrArgs V Λ} {t s : MachineData} :
    (lrGoC V Λ dm dd).post (x.marked x.ws.nst.wk.mark) t s ⊢ (lrWC V Λ dm dd).post x t s := by
  refine SepProp.sepExists_elim fun c => SepProp.pure_elim fun h => ?_
  rw [lrCells_law]
  exact SepProp.pure_elim fun hl => Entails.sepExists_right c (SepProp.pure_intro ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.of_marked⟩, hl⟩)

/-- The walk at every smaller reservation (the induction hypothesis). -/
def LrBelow (V : Tables2) (Λ : LvSide) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (lrGoC V Λ dm dd').Meets dd' (Kraken.Labels.label! "inst_lr_was")

end ConLecheX86.F2.Prove.Walk.Lr.Was

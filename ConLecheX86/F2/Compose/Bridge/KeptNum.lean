import ConLecheX86.F2.Compose.Bridge.RangeTabK
import ConLecheX86.F2.Prove.Walk.TwoSt

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View (KeptW)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)
open ConLecheX86.F2.Compose.Bridge.RangeTabK (keptOthersW walkW kept_open)
open ConLecheX86.F2.Compose.Bridge.KeptTblB (memRest)

namespace ConLecheX86.F2.Compose.Bridge.KeptNum

abbrev numOf (k : KeptW) : NumSt := k.mem.num.1

theorem numOK (k : KeptW) : NumOK (numOf k) := k.mem.num.2

def setNum (k : KeptW) (c : NumSt) (h : NumOK c) : KeptW := { k with mem := { k.mem with num := ⟨c, h⟩ } }

def others (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  keptOthersW M S k ∗ memRest S k.mem ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0 S k.mem ∗ walkW S k

theorem cells_numOf (M : LMap) (S B : BitVec 64) (k : KeptW) : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (others M S k ∗ NumCells S (numOf k)) := by
  rw [kept_open]; unfold others; simp only [sepConj_assoc]

theorem cells_setNum (M : LMap) (S B : BitVec 64) (k : KeptW) (c : NumSt) (h : NumOK c) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (setNum k c h) = (others M S k ∗ NumCells S c) := cells_numOf M S B (setNum k c h)

theorem keptOK_setNum {M : LMap} {L2 : Lim2} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (c : NumSt) (h : NumOK c) : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (setNum k c h) σ :=
  ⟨⟨hk.1.krel, hk.1.t89, hk.1.t11, hk.1.side, hk.1.leqvVals, hk.1.inst, hk.1.walkLen, hk.1.stamps, hk.1.lrel, hk.1.lbound, hk.1.hbound, hk.1.lbvLen, hk.1.lbvFit, hk.1.lbvOK, hk.1.geom⟩,
    { hk.2 with mem := hk.2.mem }⟩

theorem same_setNum (k : KeptW) (c : NumSt) (h : NumOK c) : ConLecheX86.F2.Prove.Kept.MemoTable.MemSame k.mem (setNum k c h).mem :=
  ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl k.mem

theorem geom_setNum (k : KeptW) (c : NumSt) (h : NumOK c) : ConLecheX86.F2.Prove.View.keptGeomW k (setNum k c h) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same_setNum k c h⟩

open ConLecheX86.F2.Prove.Walk (TwoSt TwoOK TwoCells TwoAcc OldCells)

abbrev twoOf (k : KeptW) : TwoSt := ⟨numOf k, k.gen, k.wb, k.walk⟩

def setTwo (k : KeptW) (c : TwoSt) (h : TwoOK c) : KeptW := { setNum k c.n h.num with gen := c.gen, walk := c.ws }

def othersTwo (M : LMap) (S : BitVec 64) (k : KeptW) : SepProp :=
  keptOthersW M S k ∗ memRest S k.mem ∗ (memRegion (S + 3928#64) 4 ∗ (memRegion (S + 3992#64) 8 ∗ (memRegion (S + 4008#64) 8 ∗ (memRegion (S + 4016#64) 4 ∗ memRegion (S + 4024#64) 8)))) ∗
    memRegion (S + 4020#64) 4 ∗ ConLecheX86.F2.Prove.Kept.MemoTable.tblCellsD S k.mem ∗ ((S + 448#64) ↦₆₄ k.irTop) ∗ ((S + 456#64) ↦₆₄ k.irK) ∗ ((S + 3840#64) ↦₆₄ k.irK48)

theorem sepTwo (o mr d r e m0 g w a t k k48 n : SepProp) : ((o ∗ mr ∗ (((d ∗ r) ∗ e) ∗ m0) ∗ (w ∗ g ∗ a) ∗ t ∗ k ∗ k48) ∗ n) = ((o ∗ mr ∗ r ∗ e ∗ m0 ∗ t ∗ k ∗ k48) ∗ (n ∗ (g ∗ w ∗ a) ∗ d)) := by ac_rfl

theorem cells_twoOf (M : LMap) (S B : BitVec 64) (k : KeptW) : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B k = (othersTwo M S k ∗ TwoCells S (twoOf k)) := by
  rw [cells_numOf]
  unfold others othersTwo walkW ConLecheX86.F2.Prove.View.walkCellsW TwoCells OldCells ConLecheX86.F2.Prove.Kept.MemoTable.tblCells0 ConLecheX86.Hand.Kept.WkTab.doorCells
  rw [ConLecheX86.Hand.Kept.WkTab.doorReg_eq]
  exact sepTwo _ _ _ _ _ _ _ _ _ _ _ _ _

theorem cells_setTwo (M : LMap) (S B : BitVec 64) (k : KeptW) (c : TwoSt) (h : TwoOK c) (hb : c.wb = k.wb) :
    ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (setTwo k c h) = (othersTwo M S k ∗ TwoCells S c) := by
  have e := cells_twoOf M S B (setTwo k c h)
  rw [show twoOf (setTwo k c h) = c by obtain ⟨n, g, w, ws⟩ := c; simp only at hb; subst hb; rfl] at e
  exact e

theorem keptOK_setTwo {M : LMap} {L2 : Lim2} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState}
    (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) (c : TwoSt) (h : TwoOK c) : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (setTwo k c h) σ :=
  ⟨⟨hk.1.krel, hk.1.t89, hk.1.t11, hk.1.side, hk.1.leqvVals, hk.1.inst, h.len, h.stamps, hk.1.lrel, hk.1.lbound, hk.1.hbound, hk.1.lbvLen, hk.1.lbvFit, hk.1.lbvOK, hk.1.geom⟩,
    { hk.2 with mem := hk.2.mem }⟩

theorem geom_setTwo (k : KeptW) (c : TwoSt) (h : TwoOK c) (hl : k.walk.length = ConLecheX86.Prove.Walk.aWords) : ConLecheX86.F2.Prove.View.keptGeomW k (setTwo k c h) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.len.trans hl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same_setNum k c.n h.num⟩

theorem door_pre (A B C D E N Lm Fu To O M : SepProp) :
    ((A ∗ B ∗ C ∗ D ∗ E ∗ N) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) = (((A ∗ B ∗ (Lm ∗ N) ∗ O) ∗ M) ∗ C ∗ D ∗ E ∗ Fu ∗ To) := by ac_rfl

theorem door_post (A B C D E N Lm Fu To O M : SepProp) :
    (A ∗ B ∗ (Lm ∗ N) ∗ O ∗ M ∗ C ∗ D ∗ E ∗ Fu ∗ To) = ((A ∗ B ∗ C ∗ D ∗ E ∗ N) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) := by ac_rfl

theorem lent_pre (A B C D E N Lm Fu To O M : SepProp) :
    ((A ∗ B ∗ C ∗ D ∗ E ∗ N) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) = (((O ∗ A ∗ B ∗ Lm ∗ N) ∗ M) ∗ C ∗ D ∗ E ∗ Fu ∗ To) := by ac_rfl

theorem lent_post (A B C D E N Lm Fu To O M : SepProp) :
    (O ∗ A ∗ B ∗ (Lm ∗ N) ∗ M ∗ C ∗ D ∗ E ∗ Fu ∗ To) = ((A ∗ B ∗ C ∗ D ∗ E ∗ N) ∗ (Lm ∗ Fu ∗ To) ∗ O ∗ M) := by ac_rfl

theorem lentI_pre (A B C D E N Lm Fu To Rm O M : SepProp) :
    ((A ∗ B ∗ C ∗ D ∗ E ∗ N) ∗ (Lm ∗ Fu ∗ To) ∗ Rm ∗ O ∗ M) = (((O ∗ A ∗ B ∗ Lm ∗ N) ∗ M) ∗ C ∗ D ∗ E ∗ Fu ∗ To ∗ Rm) := by ac_rfl

theorem lentI_post (A B C D E N Lm Fu To Rm O M : SepProp) :
    (O ∗ A ∗ B ∗ (Lm ∗ N) ∗ M ∗ C ∗ D ∗ E ∗ Fu ∗ To ∗ Rm) = ((A ∗ B ∗ C ∗ D ∗ E ∗ N) ∗ (Lm ∗ Fu ∗ To) ∗ Rm ∗ O ∗ M) := by ac_rfl

variable [XHost]

theorem acc_setNum {M : LMap} {S B : BitVec 64} {k : KeptW} (hk : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (c : NumSt) (h : NumOK c) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (setNum k c h) := hk

theorem twoOK {M : LMap} {L2 : Lim2} {S B : BitVec 64} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState} (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ)
    (ha : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : TwoOK (twoOf k) :=
  ⟨numOK k, hk.1.walkLen, by have h := ha.2.2.2.2.2.2.1; rw [hk.1.walkLen] at h; exact h, hk.1.stamps⟩

theorem numAcc_of {M : LMap} {S B : BitVec 64} {k : KeptW} (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) : NumAcc S :=
  (ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem h).num

theorem twoAcc_of {M : LMap} {L2 : Lim2} {S B : BitVec 64} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {k : KeptW} {σ : RState} (hk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ)
    (h : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (hS : WrOK S 4096) : TwoAcc S (twoOf k) :=
  ⟨numAcc_of h, hS.sub 532 4 (by decide), RdOK.of_wr (hS.sub 928 8 (by decide)), by have h1 := h.2.2.2.2.2.1; rw [hk.1.walkLen] at h1; exact h1⟩

theorem acc_setTwo {M : LMap} {S B : BitVec 64} {k : KeptW} (hk : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (c : TwoSt) (h : TwoOK c) (hl : k.walk.length = ConLecheX86.Prove.Walk.aWords) :
    ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B (setTwo k c h) := ConLecheX86.F2.Prove.View.WholeM.keptGeom_accM M (geom_setTwo k c h hl) hk

end ConLecheX86.F2.Compose.Bridge.KeptNum

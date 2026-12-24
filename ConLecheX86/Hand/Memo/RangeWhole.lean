import ConLecheX86.Hand.Memo.RangeMeets
import ConLecheX86.Hand.Memo.Inst1Cuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.RangeMF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumK NumOK NumAcc NumIn NumCells RArgs goNC clearC rangeWC rangeSC rangeShC ShutAt)

variable [XHost]

/-- The call's ghost values at another view. -/
def conv {V1 V2 : Tables2} (f : V1.Img → V2.Img) (x : Args V1) : Args V2 :=
  ⟨x.st, x.img, f x.vi, x.As, x.vs, x.E, x.ws, x.wbase, x.gen, x.lim, x.top0, x.k0, x.c0⟩

/-- How the images of the two views go into each other. -/
structure Pair (V1 V2 : Tables2) where
  f : V1.Img → V2.Img
  num : V1.Img → NumK
  g : V2.Img → NumK → V1.Img
  ok1 : ∀ {st img vi}, V1.ok st img vi → V2.ok st img (f vi)
  acc1 : ∀ {S vi}, V1.acc S vi → V2.acc S (f vi) ∧ NumAcc S
  cells1 : ∀ S vi, V1.cells S vi = V2.cells S (f vi) ∗ NumCells S (num vi).1
  ok2 : ∀ {st img vi} (c), V2.ok st img vi → V1.ok st img (g vi c)
  acc2 : ∀ {S vi} (c), V2.acc S vi → V1.acc S (g vi c)
  cells2 : ∀ S vi c, V1.cells S (g vi c) = V2.cells S vi ∗ NumCells S c.1

theorem rangeC_pair {V1 V2 : Tables2} (P : Pair V1 V2) {dm dd : Nat} {entry : Int64} (h : (rangeSC V2 dm dd []).Meets dd entry) : (rangeShC V1 dm dd).Meets dd entry := by
  refine h.refine fun x t m R ha hacc _ => ?_
  obtain ⟨b, hb⟩ := Inst1MF3.bounded_ex x.E
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, hsh⟩ := ha
  obtain ⟨c1, c2, c3, c4⟩ := hacc
  obtain ⟨c2', hnacc⟩ := P.acc1 c2
  have hin : NumIn [] (⟨conv P.f x, (P.num x.vi).1, b, b⟩ : RArgs V2) t.regs.rsi.toBitVec t.regs.rcx.toBitVec.toNat :=
    ⟨⟨hb _ (Nat.le_add_left _ _), Nat.le_refl _, Or.inl rfl⟩, (P.num x.vi).2.ready, Or.inl rfl⟩
  refine ⟨⟨conv P.f x, (P.num x.vi).1, b, b⟩, SepProp.emp, ?_, ⟨⟨⟨a1, P.ok1 a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩, hin, hnacc.2, a12, a13⟩, hsh⟩, ⟨⟨c1, c2', c3, c4⟩, hnacc.1⟩,
    fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · refine Entails.of_eq ?_
    show StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V1.cells t.regs.r14.toBitVec x.vi ∗ Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0 =
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V2.cells t.regs.r14.toBitVec (P.f x.vi) ∗ Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x x.top0 x.k0 x.gen x.ws x.c0) ∗
        SepProp.emp ∗ NumCells t.regs.r14.toBitVec (P.num x.vi).1) ∗ SepProp.emp
    rw [P.cells1, sepConj_emp, emp_sepConj]
    ac_rfl
  · rw [sepConj_emp]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun tp =>
      Entails.sepExists_elim fun kk => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c' => Entails.sepExists_elim fun nst' =>
        Entails.pure_left fun hq => ?_
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hq
    have hok : NumOK nst' := by
      rcases b8 with rfl | rfl | h8
      · exact (P.num x.vi).2
      · exact ⟨(P.num x.vi).2.num, Nat.le_refl _, (P.num x.vi).2.len, (P.num x.vi).2.fresh⟩
      · exact h8.2.2.1
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right (P.g vi' ⟨nst', hok⟩)
      (Entails.sepExists_right tp (Entails.sepExists_right kk (Entails.sepExists_right gen'
        (Entails.sepExists_right ws' (Entails.sepExists_right c' (entails_trans ?_ (SepProp.pure_intro ⟨b1, b2, P.ok2 _ b3, P.acc2 _ b4, b5, b6, b7⟩)))))))))
    refine Entails.of_eq ?_
    show (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V2.cells t.regs.r14.toBitVec vi' ∗ Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c') ∗
        SepProp.emp ∗ NumCells t.regs.r14.toBitVec nst' =
      StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V1.cells t.regs.r14.toBitVec (P.g vi' ⟨nst', hok⟩) ∗ Cells t.regs.r14.toBitVec t.regs.rsi.toBitVec x tp kk gen' ws' c'
    rw [P.cells2, emp_sepConj]
    ac_rfl

/-- The whole view and the one without the counter's cells. -/
def pairT (V : Tables2) (G : TblImg) : Pair (imT V G) (imT0 V G) where
  f vi := @id (V.Img × TblImg) vi
  num vi := (@id (V.Img × TblImg) vi).2.num
  g vi c := @id (V.Img × TblImg) ((@id (V.Img × TblImg) vi).1, { (@id (V.Img × TblImg) vi).2 with num := c })
  ok1 := fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
  acc1 := fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h2.num⟩
  cells1 := fun S vi => by
    show V.cells S (@id (V.Img × TblImg) vi).1 ∗ tblCells S (@id (V.Img × TblImg) vi).2 = (V.cells S (@id (V.Img × TblImg) vi).1 ∗ tblCells0 S (@id (V.Img × TblImg) vi).2) ∗ _
    rw [tblCells_split, sepConj_assoc]
  ok2 := fun c ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
  acc2 := fun c ⟨h1, h2⟩ => ⟨h1, h2⟩
  cells2 := fun S vi c => by
    show V.cells S (@id (V.Img × TblImg) vi).1 ∗ tblCells S { (@id (V.Img × TblImg) vi).2 with num := c } =
      (V.cells S (@id (V.Img × TblImg) vi).1 ∗ tblCells0 S (@id (V.Img × TblImg) vi).2) ∗ _
    rw [tblCells_split, tblCells0_num, sepConj_assoc]

/-- The base's contract with the shut values. -/
theorem rangeMF3_meets_code : rangeMF3_meets_code_stmt := fun hk hl _ _ _ hcl hgn hgp hold hgm dd => rangeC_pair (pairT _ _) (rangeMF3_meets_num hk hl hcl hgn hgp hold hgm dd [])

end ConLecheX86.F2.Prove.Kept.RangeMF3

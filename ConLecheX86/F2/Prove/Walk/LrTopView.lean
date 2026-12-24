import ConLecheX86.F2.Prove.Walk.LrTopKeep
import ConLecheX86.F2.Prove.Walk.LrDecl
import ConLecheX86.Hand.Kept.ImView
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Kept.MemoTable
open ConLecheX86.Hand.Kept.LrTab (Means)

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LrTopKey (slotWords)

variable [XHost]

/-- **The view `V` with the kept memo tables**, the entries of `inst_lr` with their meaning. -/
def imL (V : Tables2) (g : TblImg) (fe : EnvV) : Tables2 where
  Img := V.Img × TblImg
  cells S x := V.cells S x.1 ∗ tblCells S x.2
  ok st img x := V.ok st img x.1 ∧ TblOK st x.2 ∧ TblSame g x.2 ∧ LrInv (Means fe st) x.2.ws2
  acc S x := V.acc S x.1 ∧ TblAcc S x.2
  noro S x := NoRO.sepConj (V.noro S x.1) (tblCells_noro S x.2)

variable {V : Tables2} {g : TblImg} {fe : EnvV}

/-- A growth of a well-formed store that keeps the name words keeps the predicate, when it keeps `V`'s. -/
theorem imL_ok_ext {st st' : Store} {img img' : StoreImg2} {x : V.Img × TblImg} (h : (imL V g fe).ok st img x) (hwf : st.WF) (hx : Ext st st')
    (hd : st'.decl = st.decl) (hv : V.ok st' img' x.1) : (imL V g fe).ok st' img' x :=
  ⟨hv, h.2.1.ext hwf hx, h.2.2.1, h.2.2.2.mono fun _ _ hM => hM.ext hwf hx hd⟩

theorem imL_keep (hk : TablesKeep2 V) : TablesKeep2 (imL V g fe) where
  app := fun hmk hok hok' hgr hv =>
    imL_ok_ext hv hok.wf (intern2_ext hok.wf hmk) (Lr.mkApp2_decl hmk) (hk.app hmk hok hok' hgr hv.1)
  lam := fun hmk hok hok' hgr hv =>
    imL_ok_ext hv hok.wf (intern2_ext hok.wf hmk) (Lr.mkLam2_decl hmk) (hk.lam hmk hok hok' hgr hv.1)
  pi := fun hmk hok hok' hgr hv =>
    imL_ok_ext hv hok.wf (intern2_ext hok.wf hmk) (Lr.mkForallE2_decl hmk) (hk.pi hmk hok hok' hgr hv.1)

/-- **The kept answers in this view.** -/
def imL_side (V : Tables2) (g : TblImg) (fe : EnvV) (hg : TblGeom g) : KeepSide (imL V g fe) fe where
  mask := g.mask2
  base := g.base2
  len := g.ws2.length
  ws i := i.2.ws2
  other S i := V.cells S i.1 ∗ (tbl1Cells S i.2 ∗ (tbl3Cells S i.2 ∗ (tagCells S i.2 ∗ (ConLecheX86.Hand.Kept.WkTab.doorCells S ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S i.2.num.1))))
  put i ws' := (i.1, { i.2 with ws2 := ws' })
  mask64 := hg.2.2.2.1
  room := hg.2.2.2.2.1
  wrap := by
    obtain ⟨-, -, -, -, -, hb2, hl2, h, -, -⟩ := hg
    lia
  length h := h.2.2.1.2.2.2.2.2.2
  cells := by
    intro st img i S h
    obtain ⟨-, -, -, hm, hb, -, -⟩ := h.2.2.1
    show V.cells S i.1 ∗ tblCells S i.2 = _
    unfold tblCells tbl2Cells tabCells
    rw [hm, hb]
    ac_rfl
  cells_put := by
    intro st img i S ws' h
    obtain ⟨-, -, -, hm, hb, -, -⟩ := h.2.2.1
    show V.cells S i.1 ∗ tblCells S { i.2 with ws2 := ws' } = _
    unfold tblCells tbl2Cells tabCells
    show V.cells S i.1 ∗ (tbl1Cells S i.2 ∗ ((((S + 3600#64) ↦₆₄ i.2.mask2) ∗ (((S + 3608#64) ↦₆₄ i.2.base2) ∗ (i.2.base2 ↦₆₄* ws'))) ∗
      (tbl3Cells S i.2 ∗ (tagCells S i.2 ∗ (ConLecheX86.Hand.Kept.WkTab.doorCells S ∗ ConLecheX86.F2.Prove.Walk.Wn.NumCells S i.2.num.1))))) = _
    rw [hm, hb]
    ac_rfl
  acc := by
    intro st img i S h ha
    obtain ⟨-, -, -, -, hb, -, hl⟩ := h.2.2.1
    have := ha.2.2.1
    rwa [hb, hl] at this
  acc_put := by
    intro st img i S ws' h ha hl
    exact ⟨ha.1, TblAcc.same (a := i.2) (b := { i.2 with ws2 := ws' }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl.trans h.2.2.1.2.2.2.2.2.2.symm⟩ ha.2⟩
  read h hk hb := h.2.2.2.read hk hb
  write := by
    intro st img i ws' q key r h hl hk hb hr hM hout
    have hl' : ws'.length = i.2.ws2.length := hl.trans h.2.2.1.2.2.2.2.2.2.symm
    exact ⟨h.1, h.2.1.lrWrite hl' hb hout i.2.slot, h.2.2.1.trans (TblSame.put i.2 i.2.slot rfl hl'), h.2.2.2.write hk hr hM hout⟩

def imND (V : Tables2) (g : TblImg) (fe : EnvV) : Tables2 where
  Img := V.Img × TblImg
  cells S x := V.cells S x.1 ∗ tblCellsD S x.2
  ok st img x := V.ok st img x.1 ∧ TblOK st x.2 ∧ TblSame g x.2 ∧ LrInv (Means fe st) x.2.ws2
  acc S x := V.acc S x.1 ∧ TblAcc S x.2
  noro S x := NoRO.sepConj (V.noro S x.1) (tblCellsD_noro S x.2)

def imN (V : Tables2) (g : TblImg) (fe : EnvV) : Tables2 := ConLecheX86.Hand.Kept.WkTab.doorR (imND V g fe)

theorem imND_keep (hk : TablesKeep2 V) : TablesKeep2 (imND V g fe) where
  app := fun hmk hok hok' hgr hv =>
    ⟨hk.app hmk hok hok' hgr hv.1, hv.2.1.ext hok.wf (intern2_ext hok.wf hmk), hv.2.2.1,
      hv.2.2.2.mono fun _ _ hM => hM.ext hok.wf (intern2_ext hok.wf hmk) (Lr.mkApp2_decl hmk)⟩
  lam := fun hmk hok hok' hgr hv =>
    ⟨hk.lam hmk hok hok' hgr hv.1, hv.2.1.ext hok.wf (intern2_ext hok.wf hmk), hv.2.2.1,
      hv.2.2.2.mono fun _ _ hM => hM.ext hok.wf (intern2_ext hok.wf hmk) (Lr.mkLam2_decl hmk)⟩
  pi := fun hmk hok hok' hgr hv =>
    ⟨hk.pi hmk hok hok' hgr hv.1, hv.2.1.ext hok.wf (intern2_ext hok.wf hmk), hv.2.2.1,
      hv.2.2.2.mono fun _ _ hM => hM.ext hok.wf (intern2_ext hok.wf hmk) (Lr.mkForallE2_decl hmk)⟩

/-- **The numbered walk's cells in this view.** -/
def imL_num (V : Tables2) (g : TblImg) (fe : EnvV) : NumSide (imL V g fe) (imN V g fe) where
  num i := i.2.num.1
  down i := i
  up i c h := (i.1, { i.2 with num := ⟨c, h⟩ })
  numOK i := i.2.num.2
  cells S i := by
    show V.cells S i.1 ∗ tblCells S i.2 = (ConLecheX86.Hand.Kept.WkTab.doorCells S ∗ (V.cells S i.1 ∗ tblCellsD S i.2)) ∗ _
    rw [tblCells_split, tblCells0]
    ac_rfl
  cells_up S i c h := by
    show V.cells S i.1 ∗ tblCells S { i.2 with num := ⟨c, h⟩ } = (ConLecheX86.Hand.Kept.WkTab.doorCells S ∗ (V.cells S i.1 ∗ tblCellsD S i.2)) ∗ _
    rw [tblCells_split, tblCells0_num, tblCells0]
    ac_rfl
  ok h := h
  ok_up _ _ h := h
  acc h := ⟨h, h.2.num⟩
  acc_up _ _ h _ := h

/-- The contract of `inst_rev_range_c` at every place at once. -/
def rangeAll (V : Tables2) (dm dd : Nat) : Contract (Σ g' : TblImg, Range.Args (imT V g')) where
  pre x t := (Wn.rangeShC (imT V x.1) dm dd).pre x.2 t
  args x t := (Wn.rangeShC (imT V x.1) dm dd).args x.2 t
  post x t s := (Wn.rangeShC (imT V x.1) dm dd).post x.2 t s
  ends x t a s := (Wn.rangeShC (imT V x.1) dm dd).ends x.2 t a s
  acc x t := (Wn.rangeShC (imT V x.1) dm dd).acc x.2 t

/-- **`inst_rev_range_c` in this view.** -/
theorem imL_range {dm dd : Nat} {e : Int64} (h : ∀ g' : TblImg, (Wn.rangeShC (imT V g') dm dd).Meets dd e) : (Wn.rangeShC (imL V g fe) dm dd).Meets dd e := by
  have hall : (rangeAll V dm dd).Meets dd e := fun x => h x.1 x.2
  refine hall.refine fun y t m R hargs hacc _ => ?_
  obtain ⟨⟨hok, hvok, hargs', hrdx, htop, hrdi, hE, hrest⟩, hsh⟩ := hargs
  refine ⟨⟨y.vi.2, y.st, y.img, y.vi, y.As, y.vs, y.E, y.ws, y.wbase, y.gen, y.lim, y.top0, y.k0, y.c0⟩, emp, ?_,
    ⟨⟨hok, ⟨hvok.1, hvok.2.1, TblKeep.refl _⟩, hargs', hrdx, htop, hrdi, hE, hrest⟩, hsh⟩, hacc, fun s => ?_, fun _ hr => hr, fun _ _ he => he⟩
  · rw [sepConj_emp]; exact entails_refl _
  · rw [sepConj_emp]
    refine SepProp.sepExists_elim fun st' => SepProp.sepExists_elim fun img' => SepProp.sepExists_elim fun vi' => SepProp.sepExists_elim fun tp =>
      SepProp.sepExists_elim fun kk => SepProp.sepExists_elim fun gen' => SepProp.sepExists_elim fun ws' => SepProp.sepExists_elim fun c' =>
        SepProp.pure_elim fun ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_
    have hx : Ext y.st st' := ConLecheX86.F2.Prove.Walk.InstMemo.range_ext hok.wf hE hargs' q1
    have hd : st'.decl = y.st.decl := Lr.revRange_decl q1
    have hv' : (imL V g fe).ok st' img' vi' :=
      ⟨q3.1, q3.2.1, hvok.2.2.1.trans q3.2.2.1, (hvok.2.2.2.mono fun _ _ hM => hM.ext hok.wf hx hd).keep q3.2.2.2⟩
    exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right tp
      (Entails.sepExists_right kk (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right c'
        (SepProp.pure_intro ⟨q1, q2, hv', q4, q5, q6, q7⟩))))))))

end ConLecheX86.F2.Prove.Walk.LrTop

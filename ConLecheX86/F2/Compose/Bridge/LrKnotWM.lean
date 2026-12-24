import ConLecheX86.F2.Compose.Bridge.RangeKnotWM
import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.F2.Prove.Walk.LrTopCL
import ConLecheX86.F2.Prove.F5c.LiftGap
import ConLecheX86.Hand.Lx.LiftX2M
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Store (StoreImg2)
open_if_ns ConLecheX86.F2.Compose.Bridge ConLecheX86.F2.Compose.Bridge.RangeKnotW
open ConLecheX86.F2.Prove.F7.InstLr
open ConLecheX86.F2.Prove.Walk.Lr (topC TopArgs TopMem TopPre topF_says)
open ConLecheX86.F2.Prove.Walk.LrTop (imL topCL)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Hand.Kept
open ConLecheX86.Hand.Lx (LxOK LxCells LxAcc)
open ConLecheX86.F2.Prove.Kept.MemoTable (TblImg imT tblCells tblRest)
open_if_ns ConLecheX86.F2.Prove.Kept.MemoTable

namespace ConLecheX86.F2.Compose.Bridge.LrKnot

/-! ## The kept field with LX apart -/

/-- The field's rest without LX. -/
def frRest (S : BitVec 64) (m : TblImg) : SepProp :=
  ((S + 640#64) ↦₆₄ m.zmask) ∗ (FrLpu.cells S m.fr.lpu ∗ (FrWsc.cells S m.fr.wsc ∗ (FrLlq.cells S m.fr.llq ∗ (FrPwm.cells S m.fr.pwm ∗ FrXs.cells S m.fr.xs ∗ FrCtx.cells S m.fr.ctx ∗ FrAsk.cells S m.fr.ask ∗ FrHome.cells S m.fr.home ∗ FrLater.cells S m.fr.later ∗ ((S + 3888#64) ↦₃₂ m.fr.len)))))

theorem memRest_lx {S : BitVec 64} {m : TblImg} (h : FrLx.Tie S m.fr.lx) :
    KeptTblB.memRest S m = (LxCells S (FrLx.lxBase S) m.fr.lx.lxws ∗ frRest S m) := by
  unfold KeptTblB.memRest tblRest frCells frRest FrLx.cells
  rw [pure_sepConj_of_true h]
  ac_rfl

/-- `X` is a part of `P`. -/
def Has (X P : SepProp) : Prop := P ⊢ X ∗ anyHeap

theorem Has.here (X : SepProp) : Has X X := entails_trans (Entails.of_eq (sepConj_emp X).symm) (sepConj_mono_right (entails_anyHeap _))

theorem Has.inL {X P Q : SepProp} (h : Has X P) : Has X (P ∗ Q) := by
  refine entails_trans (sepConj_mono_left h) ?_
  rw [sepConj_assoc]; exact sepConj_mono_right (entails_anyHeap _)

theorem Has.inR {X P Q : SepProp} (h : Has X Q) : Has X (P ∗ Q) := by
  rw [sepConj_comm]; exact h.inL

theorem Has.tie {S : BitVec 64} {f : FrLx.Img} {P : SepProp} {m : Mem 64} (h : Has (FrLx.cells S f) P) (hm : m ⊨ P) : FrLx.Tie S f := by
  obtain ⟨hh, hp, -⟩ := hm
  have h1 := h hh hp
  rw [FrLx.cells_def, sepConj_assoc, pure_sepConj] at h1
  exact h1.1

/-- The kept field after the call: the two tables of `b`, LX's words `lx`. -/
def memLx (S : BitVec 64) (a b : TblImg) (lx : List (BitVec 64)) : TblImg :=
  { KeptTblB.memAfter a b with fr := { a.fr with lx := ⟨lx, FrLx.lxBase S⟩ } }

theorem cells_lx (S : BitVec 64) (a b : TblImg) (lx : List (BitVec 64)) : tblCells S (memLx S a b lx) = tblCells S b := rfl

theorem frRest_lx {S : BitVec 64} {g a b : TblImg} {lx : List (BitVec 64)} (hs : ConLecheX86.F2.Prove.Kept.MemoTable.TblSame g b) (hg : a = g) :
    frRest S (memLx S a b lx) = frRest S a := by
  subst hg
  unfold frRest memLx KeptTblB.memAfter ConLecheX86.F2.Prove.Kept.MemoTable.instFrom
  simp only
  rw [show b.zmask = a.zmask from hs.2.2.1]

theorem link_rec {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    {n : Handle} {w : NodeN} {c : CInfoH} (hn : st.node? n = some (.n w)) (hf : fe.base.findH st n = some c) :
    ConLecheX86.F2.Prove.Env.nw img.us n ≠ 0 ∧ ConLecheX86.Prove.Env.CRecOK e.ews e.et (ConLecheX86.F2.Prove.Env.nw img.us n) c := by
  unfold EnvT.findH at hf
  obtain ⟨h0, h1⟩ := hr.word n w hn
  split at hf
  · rename_i k hk
    refine ⟨fun h => ?_, hr.crec k c _ hf (h1 k hk)⟩
    have := h0.mpr h
    rw [hk] at this; cases this
  · cases hf

/-- The record behind a name's link is the table's constant of that name. -/
theorem link_named {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    {n : Handle} {w : NodeN} {c : CInfoH} (hn : st.node? n = some (.n w)) (hf : fe.base.findH st n = some c) : named fe n c := by
  unfold EnvT.findH at hf
  split at hf
  · rename_i k hk
    have hnc : c.cv.name = n := hr.name n w k c hn hk hf
    have hkl : k < fe.base.consts.size := (Array.getElem?_eq_some_iff.mp hf).1
    unfold named
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hnc], k, by simpa using hkl, ?_, fun j hj => ?_⟩
    · have := (Array.getElem?_eq_some_iff.mp hf).2
      simpa using this
    · have hjl : j < fe.base.consts.size := Nat.lt_trans hj hkl
      have hd := hr.own_decl j _ (Array.getElem?_eq_getElem hjl)
      simp only [Array.getElem_toList, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne]
      intro he
      rw [he, hk] at hd
      lia
  · cases hf

open ConLecheX86.F2.Prove.Env in
/-- A constant found by its name's link is the one the view finds: no overlay name has a link. -/
theorem link_findV {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} (hr : EnvRep st fe img e)
    {n : Handle} {w : NodeN} {c : CInfoH} (hn : st.node? n = some (.n w)) (hf : fe.base.findH st n = some c) : fe.findV st n = some c := by
  have hw := (link_rec hr hn hf).1
  have hovl : fe.ovl.find? (fun c => c.cv.name == n) = none := by
    apply ConLecheX86.Prove.Env.find?_none_of_rev
    intro j c' hc'
    have hjn := ovl_idx_lt hr hc'
    have hname := ovl_name hr hc'
    have hfr := (hr.fresh j hjn).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  unfold EnvV.findV
  rw [hovl]
  exact hf

/-- The level names of the constant that a name's link gives. -/
theorem nmOf_find {E : EnvT} {st : Store} {n : Handle} {w : NodeN} {c : CInfoH} (hn : st.node? n = some (.n w)) (hf : E.findH st n = some c) :
    FrLx.nmOf E st n = some c.cv.lps := by
  unfold FrLx.nmOf
  rw [ite_eq_left (by rw [hn]; rfl), hf]; rfl

variable [XHost]

/-! ## The form with the reservation, the store and the tables fixed -/

noncomputable def fixLr (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (dd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : TblImg) (fe0 : EnvV) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) LrA) :=
  { instLrK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) with
    args := fun a t => (instLrK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 ∧ a.fe = fe0 }

/-- The tables' view of the call. -/
noncomputable abbrev VT (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) : ConLecheX86.Prove.Store.Tables2 :=
  ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0

set_option maxHeartbeats 4000000 in
theorem fixLr_of (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm dd : Nat} {entry : Int64} (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : TblImg) (fe0 : EnvV) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack)
    (h : (ConLecheX86.Compose.Bridge.withArea (topCL (VT st0 vi0) g0 fe0 dm dd) dd).Meets 0 entry) :
    (fixLr M L dd st0 vi0 g0 fe0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc hsat
  obtain ⟨⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, htop, hle, hbuf⟩, hrep, -, -, hslack, hneed⟩, ⟨n, us, usL, c, hv, hvl, hfd, hlen, hopen⟩⟩, hdd, hst0, hvi0, hg0, hfe0⟩ := hargs
  subst hfe0
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, hxacc, harea⟩ := hacc
  have hk : KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hkept.1
  have hxi : (KeptW.wb y.x.kept).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 := hkept.2.wfit
  have hde : (y.σ.store.decodeE y.a.t).isSome := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hle
    exact ConLecheX86.Link.decodeE_isSome_of_view hso.wf hv
  have hda : ∀ v ∈ y.a.cs, (y.σ.store.decodeE v.toNat).isSome := by
    intro v hv
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hbuf v hv).1
    exact ConLecheX86.Link.decodeE_isSome_of_view hso.wf hw
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hde
  have hAD := argsDecW (st := y.σ.store) y.a.cs E hda
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  have hmA : ConLecheX86.F2.Prove.Kept.MemoTable.MemAcc y.S y.x.kept.mem := hka'.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hxA : FrLx.Acc y.S y.x.kept.mem.fr.lx := hmA.2.2.1
  have hfx : FrLx.OK y.fe y.σ y.x.kept.mem.fr.lx := hkept.2.mem.2.2.1
  have henvR : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := henv.rep
  obtain ⟨-, -, -, ⟨w, hw⟩, -, -, hdl, -⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hso hv
  obtain ⟨usL', hvl', -, hus32, -, -, -, hulv⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.ls_facts hso hdl
  obtain rfl : usL' = usL := Option.some.inj (hvl'.symm.trans hvl)
  obtain ⟨hnw, hrec⟩ := link_rec henvR hw hfd
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRestW_irTM M y.S y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept = ((((y.S + 448#64) ↦₆₄ KeptW.irTop y.x.kept) ∗
      ((y.S + 456#64) ↦₆₄ KeptW.irK y.x.kept) ∗ ((y.S + 3840#64) ↦₆₄ KeptW.irK48 y.x.kept) ∗ tblCells y.S y.x.kept.mem) ∗
        (KeptTblB.memRest y.S y.x.kept.mem ∗ R)) :=
    hR (KeptW.gen y.x.kept) (KeptW.walk y.x.kept) (KeptW.irTop y.x.kept) (KeptW.irK y.x.kept) (KeptW.irK48 y.x.kept) y.x.kept.mem
  have hKC : KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B y.x =
      (ConLecheX86.Prove.Store.StoreCells2 y.B y.S y.x.img ∗ (wT.cells y.S y.x.tv ∗ (ConLecheX86.Prove.Env.EnvCells y.S y.x.env ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ (ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept ∗
          F2.Prove.View.walkCellsW y.S y.x.kept))))) := by
    exact congrArg (fun z => ConLecheX86.Prove.Store.StoreCells2 y.B y.S y.x.img ∗ (wT.cells y.S y.x.tv ∗ (ConLecheX86.Prove.Env.EnvCells y.S y.x.env ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ z)))) (ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M y.S y.B y.x.kept)
  have htie : FrLx.Tie y.S y.x.kept.mem.fr.lx := by
    refine Has.tie ?_ hsat
    refine Has.inL (?_ : Has _ (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B y.x ∗ _))
    rw [hKC, hR0]
    exact Has.inL (Has.inR (Has.inR (Has.inR (Has.inR (Has.inL (Has.inR (Has.inL (Has.inR (Has.inR (Has.inL (Has.here _)))))))))))
  have hlxOK : LxOK y.σ.store (FrLx.lxBase y.S) y.x.kept.mem.fr.lx.lxws := FrLx.OK.lx hfx htie hso.wf2
  have hsz : (y.a.cs.map BitVec.toNat).toArray.size = y.a.cs.length := by simp
  have hts0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblSame g0 y.x.kept.mem := by rw [← hg0]; exact ConLecheX86.F2.Prove.Kept.MemoTable.TblSame.refl _
  have hkI := (hkept.2.mem.1).2
  have hrsp : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + dd := hdd
  have hneed' : y.lo.toNat + 232 ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  let X : TopArgs (imL (VT st0 vi0) g0 y.fe) := ⟨⟨y.σ.store, y.x.img, (y.x.tv, y.x.kept.mem), (y.a.cs.map BitVec.toNat).toArray.map fun h => (y.σ.store.decodeE h).getD E,
      y.a.cs, E, KeptW.walk y.x.kept, KeptW.wb y.x.kept, KeptW.gen y.x.kept, y.lim, KeptW.irTop y.x.kept, KeptW.irK y.x.kept, KeptW.irK48 y.x.kept⟩,
      y.a.L, n, us, y.x.env, ConLecheX86.F2.Prove.Env.nw y.x.img.us n, c, usL', FrLx.lxBase y.S, y.x.kept.mem.fr.lx.lxws, FrLx.nmOf y.fe.base y.σ.store⟩
  have hph : X.ph = decide (y.fe.ovl.length ≠ 0) := by
    show decide (y.x.env.n ≠ 0) = _
    rw [henvR.ovl_len]
  refine ⟨(X, y.lo),
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ (frRest y.S y.x.kept.mem ∗ (R ∗ (ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗
      ConLecheX86.Prove.F7.TowerCell y.S y.e))), ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    show KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ y.a.xcells ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (TopMem X t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec X.img X.vi X.top0 X.k0 X.gen X.ws X.c0 X.lxws ∗
        memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15, show t.regs.rsi.toBitVec = y.a.top from hsi, hKC, hR0, memRest_lx htie]
    simp only [TopMem, ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, LrA.xcells, walkCellsW,
      VT, imL, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, X]
    xentU
  ·
    refine ⟨⟨⟨{ ok := hso, vok := ⟨⟨⟨⟨hwt, ?_⟩, ConLecheX86.F2.Prove.F7.EnvOKW.decls henv⟩, ?_⟩, ⟨KeptTblB.ok_of hkept.2.mem, ⟨hts0, hkI⟩⟩⟩,
                  args := hAD, closed := ?_, view := hv, link := rfl, o0 := hnw, us0 := ?_, rec_ := hrec, et := henvR.et_le, eb := henvR.eb_geom, en := ?_,
                  lvls := hvl, lv := ?_, len := hlen, wlen := hk.walkLen, wbase := hxi, stamps := hk.stamps, lx := hlxOK,
                  lxb := ConLecheX86.F2.Prove.F5c.Lift.Ilp.LX2.lxb_fit hxA.2, na := FrLx.OK.na hfx htie,
                  name := fun _ => nmOf_find hw hfd }, hcx, hdx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => hfd, ?_⟩, ?_⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · intro j w hj
      have hj' : ((y.a.cs.map BitVec.toNat).toArray)[j]? = some w := hj
      rw [List.getElem?_toArray, List.getElem?_map] at hj'
      cases hc : y.a.cs[j]? with
      | none => rw [hc] at hj'; cases hj'
      | some v =>
        rw [hc] at hj'
        obtain rfl := Option.some.inj hj'
        exact (hbuf v (List.mem_of_getElem? hc)).2
    · have := (ConLecheX86.Prove.Store.handle_bounds hso.wf (ConLecheX86.Link.node?_of_viewLs hvl)).1
      show us ≠ 0
      intro h1; rw [h1] at this; exact absurd this (by decide)
    · show y.x.env.n < 2 ^ 64
      have h2 : y.x.env.n ≤ 1048576 := henvR.n_le
      lia
    · show ConLecheX86.Prove.F5c.LvOK c.cv.lps usL' y.σ.store = true
      unfold ConLecheX86.Prove.F5c.LvOK
      rw [List.all_eq_true]
      exact fun v hv => hulv v (List.mem_of_mem_take hv)
    · rw [hsi]; exact htop
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso hde).2.2
    · rw [hdi]; exact hE
    · rw [hdi]; exact hopen
    · show 232 ≤ dd
      lia
    · lia
    · show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + y.lim.toNat
      lia
    · show c.cv.lps.length < 2 ^ 32
      rw [← hlen]; exact hus32
    · show y.lo.toNat + dd ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  ·
    refine ⟨⟨?_, ⟨hta, by rw [h14]; exact KeptTblB.keptAccWM_mem hka'⟩, ?_, ?_, ?_, hea⟩, harea⟩
    · show ConLecheX86.Prove.Store.StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
    · show RdOK (t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * y.a.cs.length)) (4 * y.a.cs.length)
      rw [hsi]; exact hxacc
    · show LxAcc t.noMem.regs.r14.toBitVec (FrLx.lxBase y.S)
      rw [h14]; exact hxA.1
  ·
    intro s
    simp only [ConLecheX86.Compose.Bridge.withArea, topCL, topC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun tp' => Entails.sepExists_elim fun kk' => Entails.sepExists_elim fun gen' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c' => Entails.sepExists_elim fun lxws' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, htok', hts', hinv⟩, _, hgr, _, hlen', hsl', hlx', hna'⟩ => ?_
    have hnew' : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : wTGeom y.x.tv vi'.1 := by rw [← hvi0] at hgeo; exact hgeo
    have hrun' : ConLecheX86.F2.Prove.Walk.Lr.topF (decide (y.fe.ovl.length ≠ 0)) c.cv.lps usL' y.a.args y.a.t y.σ.store =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hph, ← hdi]; exact hrun
    obtain ⟨Ks, hKs⟩ := ConLecheX86.Prove.F5c.Lift.Facts.namesDec_of_mem fun _ hp => henv.decs.lps (link_findV henvR hw hfd) hp
    obtain ⟨Us, hUs⟩ := ConLecheX86.Prove.F5c.Lift.Facts.levels_decode hso.wf hv (ConLecheX86.Link.decodeE_isSome_of_view hso.wf hv) hvl
    obtain ⟨-, hgrows, hdec'⟩ := topF_says hso.wf hAD hKs hUs hE hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hkk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } :=
      ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    have hk1 : KeptOKW L2 y.fe img' y.x.kept { y.σ with store := st' } := hkk.1
    have hlive : ConLecheX86.Prove.F7.LiveE st' s.regs.rax.toBitVec.toNat := by
      obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hdec'
      unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
    have hms : ConLecheX86.F2.Prove.Kept.MemoTable.MemSame y.x.kept.mem (KeptTblB.memAfter y.x.kept.mem vi'.2) :=
      ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.instFrom (by rw [hg0]; exact hts')
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env, KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (memLx y.S y.x.kept.mem vi'.2 lxws'), y.x.hs⟩ :
        KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨lrH_ok hv hvl hfd (link_named henvR hw hfd) hrun', ⟨rfl, hlive⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1.krel, hk1.t89, hk1.t11, hk1.side, hk1.leqvVals, hk1.inst, hlen', hsl', hk1.lrel, hk1.lbound, hk1.hbound,
          hk1.lbvLen, hk1.lbvFit, hk1.lbvOK, hk1.geom⟩,
          { hkk.2 with mem := ⟨⟨htok', hinv⟩, hkk.2.mem.2.1, FrLx.OK.of_lx hlx' hso'.wf2
            (hna'.mono (FrLx.nmOf_ext hext.nodes fun n _ => congrArg (fun d => d.getD n 0) hgrows.decl)), hkk.2.mem.2.2.2⟩ }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, ⟨hms.1, hms.2.1, trivial, hms.2.2.2⟩⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    have hKC' : KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B
        ⟨img', vi'.1, y.x.env, KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (memLx y.S y.x.kept.mem vi'.2 lxws'), y.x.hs⟩ =
      (ConLecheX86.Prove.Store.StoreCells2 y.B y.S img' ∗ (wT.cells y.S vi'.1 ∗ (ConLecheX86.Prove.Env.EnvCells y.S y.x.env ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
          (ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S (KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (memLx y.S y.x.kept.mem vi'.2 lxws')) ∗
          F2.Prove.View.walkCellsW y.S (KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (memLx y.S y.x.kept.mem vi'.2 lxws'))))))) :=
      congrArg (fun z => ConLecheX86.Prove.Store.StoreCells2 y.B y.S img' ∗ (wT.cells y.S vi'.1 ∗ (ConLecheX86.Prove.Env.EnvCells y.S y.x.env ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ z)))) (ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M y.S y.B _)
    show _ ⊢ KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B
        ⟨img', vi'.1, y.x.env, KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (memLx y.S y.x.kept.mem vi'.2 lxws'), y.x.hs⟩ ∗
      ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ y.a.xcells ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)
    rw [hKC', hR gen' ws' tp' kk' c' (memLx y.S y.x.kept.mem vi'.2 lxws'), memRest_lx (m := memLx y.S y.x.kept.mem vi'.2 lxws') (FrLx.Tie.base _ _), frRest_lx hts' hg0]
    rw [show t.noMem.regs.r14.toBitVec = y.S from h14, show t.noMem.regs.r15.toBitVec = y.B from h15, show t.noMem.regs.rsi.toBitVec = y.a.top from hsi]
    simp only [TopMem, ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, LrA.xcells, walkCellsW,
      KeptTblB.keptRangeT, cells_lx, VT, imL, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, X]
    simp only [memLx]
    xentU
  ·
    intro a s ha
    exact ha

/-- **`inst_lr` in the knot form**: from its contract at every entry store, tables image, place of the kept answers, environment and reservation; the makers'
reservation `dm` with the frame lies in the slack below the limit word. -/
theorem instLrK_of_topCM (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ st0 vi0 g fe dd, (topCL (VT st0 vi0) g fe dm dd).Meets dd entry) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (instLrK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + 232 ≤ t.regs.rsp.toBitVec.toNat := hargs.1.2.2.2.2.2.2.2
  exact fixLr_of M L a.σ.store a.x.tv a.x.kept.mem a.fe hdm
    (ConLecheX86.Compose.Bridge.meets_area (h a.σ.store a.x.tv a.x.kept.mem a.fe (t.regs.rsp.toBitVec.toNat - a.lo.toNat)))
    a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by lia, rfl, rfl, rfl, rfl⟩
    hacc hstk

end ConLecheX86.F2.Compose.Bridge.LrKnot

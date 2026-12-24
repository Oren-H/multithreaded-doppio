import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Compose.Bridge.KeptPut
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Roots.R5T12
import ConLecheX86.Prove.Kept.LocRelSteps
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Link.ProjLazy
import ConLecheX86.Hand.Prove.Kept.XSeenLink
import ConLecheX86.Hand.Prove.F7.ProjLazySeenC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Hand.Model.ProjLazy (seenAns seenPut xSeenH xSeenH_run)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

/-! ## The mark changes only `xrec` -/

/-- The mark's state is the old one with its `xrec` replaced. -/
theorem seenPut_eq (s : RState) (h : Handle) : seenPut s h = { s with xrec := (seenPut s h).xrec } := by
  unfold seenPut
  split
  · exact ConLecheX86.Link.RState.xPut_eq s h _
  · rfl

theorem seenPut_store (s : RState) (h : Handle) : (seenPut s h).store = s.store := by
  rw [seenPut_eq]

theorem seenPut_t1 (s : RState) (h : Handle) : (seenPut s h).t1 = s.t1 := by
  rw [seenPut_eq]

theorem seenPut_t2 (s : RState) (h : Handle) : (seenPut s h).t2 = s.t2 := by
  rw [seenPut_eq]

theorem seenPut_loc (s : RState) (h : Handle) : (seenPut s h).loc = s.loc := by
  rw [seenPut_eq]

theorem seenPut_lgen (s : RState) (h : Handle) : (seenPut s h).lgen = s.lgen := by
  rw [seenPut_eq]

theorem seenPut_localLog (s : RState) (h : Handle) : (seenPut s h).localLog = s.localLog := by
  rw [seenPut_eq]

/-- The mark keeps both memo sets (`memos_xPut_seen`). -/
theorem seenPut_memos (s : RState) (h : Handle) (e : Bool) : (seenPut s h).memos e = s.memos e := by
  unfold seenPut
  split
  · exact ConLecheX86.Hand.Link.ProjLazy.memos_xPut_seen s h e
  · rfl

/-- The mark keeps the PAIR's relation. -/
theorem PairRel.seenPut {s : RState} {p : PairImg} {q : ConLecheX86.F2.Prove.Kept.PairHome.HImg} (hr : PairRel s p q) (h : Handle) : PairRel (seenPut s h) p q := by
  rw [seenPut_eq]
  exact hr.congr rfl rfl rfl

theorem getW_mark {s : RState} {m : Nat} {pe p q : Handle} (h : (s.xPut pe fun x => { x with seen := m }).getW p = some q) : s.getW p = some q :=
  (congrFun (ConLecheX86.Link.RState.getW_xPut s pe (f := fun x => { x with seen := m }) fun _ => rfl) p).symm.trans h

/-- The mark keeps no new head form. -/
theorem seenPut_getW {s : RState} {h : Handle} {p q : Handle} (hw : (seenPut s h).getW p = some q) : s.getW p = some q := by
  unfold seenPut at hw
  split at hw
  · exact getW_mark hw
  · exact hw

/-- The mark keeps every stored answer live. -/
theorem memoLive_seenPut {s : RState} (hl : MemoLive s) (h : Handle) : MemoLive (seenPut s h) := by
  refine ⟨fun e sl k v hg => ?_, hl.2.mono (fun _ _ h => seenPut_getW h) (by rw [seenPut_store]; exact Store.Ext.refl _)⟩
  rw [seenPut_memos] at hg
  rw [seenPut_store]
  exact hl.1 e sl k v hg

/-- `kr_x_seen`'s answer is a `u32`. -/
theorem ans_lt (x : ConLecheX86.Hand.Prove.Kept.XSeen.Args) : ConLecheX86.Hand.Prove.Kept.XSeen.ans x < 2 ^ 32 := by
  unfold ConLecheX86.Hand.Prove.Kept.XSeen.ans
  split
  · decide
  · split
    · unfold ConLecheX86.Prove.Kept.XImg.recAt X86WP.Heap.fld
      exact Nat.mod_lt _ (by decide)
    · split
      · decide
      · decide

variable {V : ConLecheX86.F2.Prove.F7.KView} [XHost] {L2 : ConLecheX86.Model.Lim2}

/-! ## The knot's memory at `kr_x_seen` -/

/-- The ghost of a `kr_x_seen` call at the knot image `x`: the arena's units, the X-map, the key. -/
abbrev seenArgs (K : KeptKRel L2 V) (x : ConLecheX86.F2.Prove.F7.KImg V) (h : Nat) :
    ConLecheX86.Hand.Prove.Kept.XSeen.Args :=
  ⟨x.img.us, K.xi x.kept, h⟩

/-- The rest of the knot's memory at `kr_x_seen`: the store's cells other than the arena, `T`, the environment, the
H area, the kept tables other than the X-map, the knot's words and `M`. -/
def seenFrame (K : KeptKRel L2 V) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64) (φ : Nat)
    (e : Bool) (M : SepProp) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
      ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗ HotCellsApp2 S x.img.tapp ∗
      HotCellsLam2 S x.img.tlam ∗ HotCellsPi2 S x.img.tpi) ∗
    V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ LGCells S (K.li x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗
    K.rest S B x.kept ∗ KnotWords S lim φ e ∗ M

/-- The knot's memory at `kr_x_seen`, reordered: the call's cells in front. -/
theorem pre_seen (K : KeptKRel L2 V) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64)
    (φ : Nat) (e : Bool) (M : SepProp) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M) =
      ((X86WP.Heap.pointsToWords32 B x.img.us ∗ XCells S (K.xi x.kept)) ∗ seenFrame K S B x lim φ e M) := by
  unfold ConLecheX86.F2.Prove.F7.KCells StoreCells2 seenFrame
  rw [K.cells, emp_sepConj]
  ac_rfl

/-- The stack area beside the rest. -/
theorem seenFrame_area (K : KeptKRel L2 V) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64)
    (φ : Nat) (e : Bool) (M : SepProp) : seenFrame K S B x lim φ e M = (M ∗ seenFrame K S B x lim φ e emp) := by
  unfold seenFrame
  rw [sepConj_emp]
  ac_rfl

/-! ## `kr_x_seen` meets its knot form -/

/-- **`kr_x_seen` meets its knot form** `seenC`: from `XSeen.xsC` (reservation 72) at every kept-table view `K`
and every need `ns` of at least 72, which it takes from the top of the stack area. The answer is the model's `seenAns`; the state after is `seenPut`, whose kept image is the view's
`back` with the X-map `XSeen.after` and every other table as it was. -/
theorem seenK_of_meets (K : KeptKRel L2 V) {ns : Nat} (hns : 72 ≤ ns)
    (h : ConLecheX86.Hand.Prove.Kept.XSeen.xsC.Meets 72 (Kraken.Labels.label! "kr_x_seen")) :
    (ConLecheX86.Hand.Prove.F7.ProjLazy.seenC V ns).Meets 0 (Kraken.Labels.label! "kr_x_seen") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, -, -, -, hneed⟩ := hargs
  obtain ⟨hsi, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hne, -, hcap, hlt, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, hB, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, hrb, -, -, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hn : ConLecheX86.F2.Prove.Kept.nres y.x.img.us y.a = !y.σ.store.resBit y.a :=
    ConLecheX86.F2.Prove.Kept.nres_eq_res hsi
      (ConLecheX86.Link.decodeE_isSome_of_view hsi.wf2.toWF (Option.get_mem hlive))
  have hneed' : y.lo.toNat + ns ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  refine ⟨(seenArgs K y.x y.a, y.lo),
    seenFrame K y.S y.B y.x y.lim y.φ y.e emp, ?_,
    ⟨⟨hdi, hlt, hcap, hkr.x.ok⟩, show y.lo.toNat + 72 ≤ _ by omega⟩,
    ⟨⟨by rw [h15]; exact hB, by rw [h14]; exact hS, hm, hrb⟩, hstk⟩, ?_, fun _ _ => trivial,
    fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      ((X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec (seenArgs K y.x y.a).us ∗
        XCells t.noMem.regs.r14.toBitVec (seenArgs K y.x y.a).t) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, h15, pre_seen K y.S y.B y.x y.lim y.φ y.e, seenFrame_area, sepConj_assoc _ (memRegion _ _)]
    exact SepProp.entails_refl _
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Hand.Prove.Kept.XSeen.ans (seenArgs K y.x y.a)⌝ ∗
      (X86WP.Heap.pointsToWords32 t.noMem.regs.r15.toBitVec (seenArgs K y.x y.a).us ∗
        XCells t.noMem.regs.r14.toBitVec (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K y.x y.a)))) ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ seenFrame K y.S y.B y.x y.lim y.φ y.e emp ⊢ _
    rw [sepConj_assoc _ (memRegion _ _), ← seenFrame_area]
    rw [h14, h15, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    have hst := seenPut_store y.σ y.a
    have hans := ConLecheX86.Hand.Prove.Kept.XSeen.ans_eq_seenAns hkr.x hh32 hn
    have hkr' : KRel L2 (seenPut y.σ y.a) y.x.img.us (K.t1m y.x.kept) (K.t2m y.x.kept)
        (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K y.x y.a)) (K.pi y.x.kept) (K.hi y.x.kept) :=
      ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.congr hkr.t12 (seenPut_t1 _ _) (seenPut_t2 _ _) hst (by rw [seenPut_eq]),
        ConLecheX86.Hand.Prove.Kept.XSeen.rel_seenPut hkr.x hh32 hne hn, PairRel.seenPut hkr.pair y.a⟩
    have hstep : PutStep y.σ (seenPut y.σ y.a) y.x.img y.x.img := by
      refine ⟨?_, ?_⟩
      · rw [hst]; exact storePut_refl _ _
      · rw [seenPut_eq y.σ y.a]
    have hlrel' : LocRel (seenPut y.σ y.a) (K.li y.x.kept) :=
      LocRel.of_eq (K.lrel hkept) (seenPut_loc _ _) (seenPut_lgen _ _) (seenPut_localLog _ _)
    have hllive' : LocLive (seenPut y.σ y.a) :=
      LocLive.of_loc (K.llive hkept) (seenPut_loc _ _) (by rw [hst]; exact ext_refl _)
    have hrb' : ConLecheX86.Prove.View.RBase (seenPut y.σ y.a).store y.fe := by
      rw [hst]; exact K.rbase hkept
    have hg : (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K y.x y.a)).mbase = (K.xi y.x.kept).mbase ∧
        (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K y.x y.a)).slots.length =
          (K.xi y.x.kept).slots.length ∧
        (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K y.x y.a)).rbase = (K.xi y.x.kept).rbase ∧
        (ConLecheX86.Hand.Prove.Kept.XSeen.after (seenArgs K y.x y.a)).recs.length =
          (K.xi y.x.kept).recs.length := by
      unfold ConLecheX86.Hand.Prove.Kept.XSeen.after
      split
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ConLecheX86.Compose.Bridge.Kept.putK_geom _ _ _ _
    obtain ⟨g1, g2, g3, g4⟩ := hg
    obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
      K.back hkept hsi hstep hkr' hlrel' (memoLive_seenPut (K.live hkept) y.a) hllive' hrb'
        g1 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 rfl rfl rfl rfl rfl rfl
    refine Entails.sepExists_right (seenAns y.σ y.a) (Entails.sepExists_right (seenPut y.σ y.a)
      (Entails.sepExists_right ⟨y.x.img, y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨xSeenH_run y.a y.σ, ⟨hr.trans hans, by rw [← hans]; exact ans_lt _⟩,
      ⟨by rw [hst]; exact hsi, by rw [hst]; exact htok, by rw [hst]; exact henv, by rw [hst]; exact hhok, hk'ok⟩,
      ⟨(kgeom_refl y.x).1, V.tGeom_refl _, rfl, rfl, hgeom⟩,
      by rw [hst]; exact ext_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ ?_
    rw [pre_seen K y.S y.B ⟨y.x.img, y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e]
    unfold seenFrame
    dsimp only
    rw [hxi, hpi, hhi, hli, ht1, ht2, hrest]
    exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.Bridge.Kept

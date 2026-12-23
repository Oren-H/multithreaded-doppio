import ConLecheX86.F2.Compose.Bridge.RangeKnotWM
import ConLecheX86.F2.Prove.Head.RangeK
import ConLecheX86.Hand.Memo.RangeTab

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View
open ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.Bridge.RangeKnotW (argsDecW)
open ConLecheX86.F2.Prove.Head (WMem TabTrue hsOf sizeMark ClosedCs TabAfter rangeNK rangeShK ShA KImg.setGen)
open ConLecheX86.F2.Prove.Walk (Shut)
open ConLecheX86.F2.Prove.Walk.Range (rangeTC TabOut TabFor TabIn nextGen markOf arrOf lowCells lowCells_join)
open ConLecheX86.Prove.Walk (StampsLe)

namespace ConLecheX86.F2.Compose.Bridge.RangeTabK

/-- **The walk's generation and table in the whole view's kept image.** -/
def wmW [XHost] (M : LMap) {L2 : Lim2} (L : WholeLaws L2) : WMem (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) where
  gen := KeptW.gen
  walk := KeptW.walk
  setGen k g := { k with gen := g }
  rest S _ k := ConLecheX86.F2.Prove.View.WholeM.keptRestW M S k ∗ ((S + 928#64) ↦₆₄ KeptW.wb k) ∗ (KeptW.wb k ↦₆₄* KeptW.walk k)
  cells S B k := by
    refine (ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split M S B k).trans ?_
    unfold walkCellsW
    rw [sepConj_comm ((S + 532#64) ↦₃₂ KeptW.gen k)]
    simp only [sepConj_assoc]
  rest_set _ _ _ _ := rfl
  gen_set _ _ := rfl
  set_gen _ := rfl

variable [XHost]

/-- The walk table at the entry: the generation's cell `gr` against the image's generation. -/
def InOK {M : LMap} {L2 : Lim2} {L : WholeLaws L2} (a : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA) (gr : BitVec 32) : Prop :=
  (a.a.lows = [] ∧ gr = (wmW M L).gen a.x.kept) ∨
    (240 ≤ (sizeMark a.x.img.us a.a.e).toNat ∧ gr = (wmW M L).gen a.x.kept - 1#32 ∧ (wmW M L).gen a.x.kept ≠ 0#32 ∧ (∀ v ∈ a.a.all, (a.σ.store.decodeE v.toNat).isSome) ∧
      a.a.all.length < 2 ^ 16 ∧ 4 * a.a.all.length ≤ a.a.top.toNat ∧
      TabTrue (hsOf a.a.all) a.a.all.length a.σ.store ((wmW M L).gen a.x.kept) ((wmW M L).walk a.x.kept))

/-- Both forms in one, at one reservation, entry store, tables image and array in front. -/
def tabK (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (lows : List (BitVec 32)) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg)
    (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA × BitVec 32) where
  pre p t := KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.S p.1.B (KImg.setGen (wmW M L) p.1.x p.2) ∗ ConLecheX86.Prove.F7.KnotWords p.1.S p.1.lim p.1.φ p.1.e ∗ p.1.a.xcells ∗
    memRegion p.1.lo (t.regs.rsp.toBitVec.toNat - p.1.lo.toNat)
  args p t := (t.regs.r14.toBitVec = p.1.S ∧ t.regs.r15.toBitVec = p.1.B ∧ ConLecheX86.Prove.F7.RangeA.regs p.1.σ p.1.a.toRangeA t ∧
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.fe p.1.x p.1.σ ∧ p.1.φ ≤ ConLecheX86.Prove.F7.fuelTop ∧
      p.1.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ p.1.lim.toNat ∧ p.1.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat) ∧
    Shut p.1.σ.store p.1.a.args ∧ InOK p.1 p.2 ∧
    t.regs.rsp.toBitVec.toNat = p.1.lo.toNat + dd ∧ p.1.a.lows = lows ∧ p.1.σ.store = st0 ∧ p.1.x.tv = vi0 ∧ p.1.x.kept.mem = g0
  post p t s := ∃∗ v : Handle, ∃∗ σ' : RState, ∃∗ x' : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L), ∃∗ g : BitVec 32, ∃∗ φ' : Nat,
    ⌜(Red.instRevRangeF2 p.1.a.e p.1.a.args 0 p.1.a.cs.length p.1.a.d p.1.σ = .ok (v, σ') ∧ ConLecheX86.Prove.F7.resH v σ' s ∧
        KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.fe x' σ' ∧ KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.x x' ∧
        p.1.σ.store.Ext σ'.store ∧ φ' ≤ p.1.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept p.1.σ.store σ'.store p.1.x.img x'.img) ∧
      ((g = p.2 ∧ (wmW M L).walk x'.kept = (wmW M L).walk p.1.x.kept ∧ (wmW M L).gen x'.kept = (wmW M L).gen p.1.x.kept) ∨
        (240 ≤ (sizeMark p.1.x.img.us p.1.a.e).toNat ∧ g = nextGen p.2 ∧ (wmW M L).gen x'.kept = g ∧
          TabTrue (hsOf p.1.a.all) p.1.a.all.length σ'.store g ((wmW M L).walk x'.kept)))⌝ ∗
    (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.S p.1.B (KImg.setGen (wmW M L) x' g) ∗ ConLecheX86.Prove.F7.KnotWords p.1.S p.1.lim φ' p.1.e ∗ p.1.a.xcells ∗
      memRegion p.1.lo (t.regs.rsp.toBitVec.toNat - p.1.lo.toNat))
  ends _ t a s := ConLecheX86.Prove.Exit.GiveUpAt t a s
  acc p t := KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) p.1.S p.1.B p.1.x ∧ p.1.a.xacc ∧ StackArea p.1.lo t.regs.rsp.toBitVec

omit [XHost] in
theorem sub_one_add (g : BitVec 32) : g - 1#32 + 1#32 = g := BitVec.sub_add_cancel g 1#32

omit [XHost] in
theorem sub_one_lt {g : BitVec 32} (h : g ≠ 0#32) : (g - 1#32).toNat + 1 < 2 ^ 32 := by
  have h0 : g.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
  have := g.isLt
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 8000000 in
/-- **From the native contract.** -/
theorem tabK_of (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm nd dd : Nat} {entry : Int64} (lows : List (BitVec 32)) (st0 : Store)
    (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) (hnd : 32 ≤ nd)
    (h : (ConLecheX86.Compose.Bridge.withArea
      (rangeTC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) dm dd lows) dd).Meets 0 entry) :
    (tabK M L nd dd lows st0 vi0 g0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  rintro ⟨y, gr⟩ t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, htop, hde, hda⟩, hrep, -, hslack, hneed⟩, hshut, hin, hdd, hlows, hst0, hvi0, hg0⟩ := hargs
  dsimp only at h14 h15 hdi hsi hdx hcx htop hde hda hrep hslack hneed hshut hin hdd hlows hst0 hvi0 hg0
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, hea, hra, hka⟩, hxacc, harea⟩ := hacc
  dsimp only at hsa hta hea hra hka hxacc harea
  have hk : KeptOKW L2 y.fe y.x.img y.x.kept y.σ := hkept.1
  have hxi : (KeptW.wb y.x.kept).toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64 := hkept.2.wfit
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hde
  have hAD := argsDecW (st := y.σ.store) y.a.cs E hda
  have hall : y.a.all = lows ++ y.a.cs := by rw [ShA.all, hlows]
  have hka' : ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept := hka
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRestW_irTM M y.S y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S { y.x.kept with gen := gr } = ((((y.S + 448#64) ↦₆₄ KeptW.irTop y.x.kept) ∗
      ((y.S + 456#64) ↦₆₄ KeptW.irK y.x.kept) ∗ ((y.S + 3840#64) ↦₆₄ KeptW.irK48 y.x.kept) ∗
        ConLecheX86.F2.Prove.Kept.MemoTable.tblCells y.S y.x.kept.mem) ∗
        (ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R)) :=
    hR gr (KeptW.walk y.x.kept) (KeptW.irTop y.x.kept) (KeptW.irK y.x.kept)
      (KeptW.irK48 y.x.kept) y.x.kept.mem
  refine ⟨(⟨y.σ.store, y.x.img, (y.x.tv, y.x.kept.mem), (y.a.cs.map BitVec.toNat).toArray.map fun h => (y.σ.store.decodeE h).getD E,
      y.a.cs, E, KeptW.walk y.x.kept, KeptW.wb y.x.kept, gr, y.lim, KeptW.irTop y.x.kept,
      KeptW.irK y.x.kept, KeptW.irK48 y.x.kept⟩, y.lo),
    wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Compose.Bridge.KeptTblB.memRest y.S y.x.kept.mem ∗ R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e,
    ?_, ?_, ?_, ?_, fun _ _ => trivial, ?_⟩
  ·
    simp only [tabK, KImg.setGen, wmW, ConLecheX86.Compose.Bridge.withArea, rangeTC, ConLecheX86.F2.Prove.Walk.Range.rangeT, ConLecheX86.F2.Prove.Walk.Range.rangeC,
      ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT,
      KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ShA.xcells, hall, lowCells_join,
      ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
      show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split, hR0]
    simp only [walkCellsW]
    xentU
  ·
    have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    have hdd' : t.noMem.regs.rsp.toBitVec.toNat = y.lo.toNat + dd := hdd
    have htab : TabIn (V := ConLecheX86.F2.Prove.Kept.MemoTable.imT
        (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) st0) g0) lows
        ⟨y.σ.store, y.x.img, (y.x.tv, y.x.kept.mem), (y.a.cs.map BitVec.toNat).toArray.map fun h => (y.σ.store.decodeE h).getD E,
          y.a.cs, E, KeptW.walk y.x.kept, KeptW.wb y.x.kept, gr, y.lim, KeptW.irTop y.x.kept, KeptW.irK y.x.kept, KeptW.irK48 y.x.kept⟩
        t.noMem.regs.rsi.toBitVec t.noMem.regs.rdi.toBitVec.toNat := by
      rcases hin with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
      · exact .inl ⟨hlows ▸ h1, by subst h2; exact hk.stamps⟩
      · rw [hall] at h4 h5 h6 h7
        have hx : y.a.xacc := hxacc
        unfold ShA.xacc at hx
        rw [hall] at hx
        have e1 : gr + 1#32 = KeptW.gen y.x.kept := by rw [h2]; exact sub_one_add _
        refine .inr ⟨?_, ?_, ⟨?_, ?_⟩, h5, ⟨_, argsDecW (st := y.σ.store) (lows ++ y.a.cs) E h4⟩, ?_, ?_⟩
        · show 240 ≤ (markOf y.x.img.us t.noMem.regs.rdi.toBitVec.toNat).toNat
          rw [hdi]; exact h1
        · show gr.toNat + 1 < 2 ^ 32
          rw [h2]; exact sub_one_lt h3
        · show ConLecheX86.F2.Prove.Walk.MemoInv _ _ _ _ (gr + 1#32) _
          rw [e1]; exact h7
        · show StampsLe (gr + 1#32) _
          rw [e1]; exact hk.stamps
        · rw [hsi]; exact h6
        · rw [hsi]; exact hx
    refine ⟨⟨hso, ⟨⟨⟨⟨hwt, ?_⟩, ConLecheX86.F2.Prove.F7.EnvOKW.decls henv⟩, ?_⟩, ConLecheX86.F2.Compose.Bridge.KeptTblB.ok_of hkept.2.mem, ConLecheX86.F2.Compose.Bridge.KeptTblB.TblSame.at_kept hg0⟩, hAD, hdx, ?_, ?_, ?_, hk.walkLen,
      hxi, htab, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show ConLecheX86.F2.Compose.Bridge.FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · rw [hsi]; exact htop
    · rw [hdi]; exact (ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hso hde).2.2
    · rw [hdi]; exact hE
    · show 48 + dm ≤ y.lim.toNat
      omega
    · omega
    · omega
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + y.lim.toNat
      omega
    · show y.lo.toNat + dd ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ⟨hta, by
      show ConLecheX86.F2.Prove.Kept.MemoTable.TblAcc t.noMem.regs.r14.toBitVec _
      rw [h14]; exact ConLecheX86.F2.Compose.Bridge.KeptTblB.keptAccWM_mem hka'⟩, ?_, ?_⟩, harea⟩
    · show ConLecheX86.Prove.Store.StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
    · show RdOK (t.noMem.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * y.a.cs.length)) (4 * y.a.cs.length)
      rw [hsi]
      have hx : y.a.xacc := hxacc
      unfold ShA.xacc at hx
      rw [hall] at hx
      have h2 := hx.sub (4 * lows.length) (4 * y.a.cs.length) (by simp only [List.length_append]; omega)
      have e2 : y.a.top - BitVec.ofNat 64 (4 * (lows ++ y.a.cs).length) + BitVec.ofNat 64 (4 * lows.length) = y.a.top - BitVec.ofNat 64 (4 * y.a.cs.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [List.length_append, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rwa [e2] at h2
  ·
    intro s
    simp only [ConLecheX86.Compose.Bridge.withArea, rangeTC, ConLecheX86.F2.Prove.Walk.Range.rangeT, ConLecheX86.F2.Prove.Walk.Range.rangeC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' =>
      Entails.sepExists_elim fun tp' => Entails.sepExists_elim fun kk' => Entails.sepExists_elim fun gen' =>
      Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun c' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, htok', hts'⟩, _, hgr, hlen', hout⟩ => ?_
    have hnew' : ConLecheX86.F2.Compose.Bridge.FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : wTGeom y.x.tv vi'.1 := by rw [← hvi0] at hgeo; exact hgeo
    have hrun' : instRevRangeWF2 memoNever y.σ.store y.a.e (y.a.cs.map BitVec.toNat).toArray 0 y.a.cs.length y.a.d =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hcx]; exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := instRevRangeW_specF2 hso.wf hE hAD hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows)
    have hkk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    have hk1 : KeptOKW L2 y.fe img' y.x.kept { y.σ with store := st' } := hkk.1
    have hlive : ConLecheX86.Prove.F7.LiveE st' s.regs.rax.toBitVec.toNat := by
      obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hdec'
      unfold ConLecheX86.Prove.F7.LiveE; rw [hv]; rfl
    obtain ⟨G, hG, hGq⟩ : ∃ G : BitVec 32, StampsLe G ws' ∧ ((gen' = gr ∧ ws' = KeptW.walk y.x.kept ∧ G = KeptW.gen y.x.kept) ∨
        (240 ≤ (sizeMark y.x.img.us y.a.e).toNat ∧ gen' = nextGen gr ∧ G = gen' ∧ TabTrue (hsOf y.a.all) y.a.all.length st' gen' ws')) := by
      rcases hout.2 hshut with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · exact ⟨_, by have h2 : ws' = KeptW.walk y.x.kept := h2; rw [h2]; exact hk.stamps, .inl ⟨h1, h2, rfl⟩⟩
      · refine ⟨gen', h4, .inr ⟨?_, h2, rfl, ?_⟩⟩
        · rw [← hdi]; exact h1
        · rw [hall]; exact h3
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi'.1, y.x.env, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept G ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2), y.x.hs⟩ :
        KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (Entails.sepExists_right gen' (Entails.sepExists_right y.φ ?_))))
    refine entails_trans ?_ (pure_intro ⟨⟨?_, ⟨rfl, hlive⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1.krel, hk1.t89, hk1.t11, hk1.side, hk1.leqvVals, hk1.inst, hlen', hG, hk1.lrel, hk1.lbound,
          hk1.lbvLen, hk1.lbvFit, hk1.lbvOK, hk1.geom⟩, { hkk.2 with mem := ConLecheX86.F2.Compose.Bridge.KeptTblB.more_after hkk.2.mem htok' hts' hg0 }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, ConLecheX86.F2.Compose.Bridge.KeptTblB.same_after hts' hg0⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩, ?_⟩)
    · simp only [KImg.setGen, wmW, KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ShA.xcells, hall, lowCells_join,
        ConLecheX86.F2.Prove.Walk.Range.Cells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, wT,
        ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT, ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.Kept.MemoTable.imT]
      rw [show ({ ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept G ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2) with gen := gen' } : KeptW) =
        ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT y.x.kept gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2) from rfl]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15,
        show t.regs.rsi.toBitVec = y.a.top from hsi, ConLecheX86.F2.Prove.View.WholeM.keptCellsW_split, hR gen' ws' tp' kk' c' (ConLecheX86.F2.Compose.Bridge.KeptTblB.memAfter y.x.kept.mem vi'.2),
        ConLecheX86.F2.Compose.Bridge.KeptTblB.cells_after, ConLecheX86.F2.Compose.Bridge.KeptTblB.rest_after hts' hg0]
      simp only [walkCellsW, ConLecheX86.F2.Compose.Bridge.KeptTblB.keptRangeT]
      xentU
    · show Red.instRevRangeF2 y.a.e y.a.args 0 y.a.cs.length y.a.d y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' })
      exact ConLecheX86.Link.Red.runW_ok.mpr ⟨st', hrun', rfl⟩
    · rcases hGq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · exact .inl ⟨h1, h2, h3⟩
      · exact .inr ⟨h1, h2, h3, h4⟩
  ·
    rintro a s ⟨ha, h1, h2, h3, h4⟩
    exact ⟨by rw [ha]; exact ConLecheX86.Prove.Exit.GiveUp.exhausted, h1, h2, h3, h4⟩

omit [XHost] in
/-- Closed values are cut at depth 0. -/
theorem shut_of_closed {st : Store} {cs : List (BitVec 32)} (h : ClosedCs st cs) : Shut st (cs.map BitVec.toNat).toArray := by
  intro j w hw
  simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have h0 := (h v (List.mem_of_getElem? hv)).2
  simp [lbrCut, h0, satLbr]

/-- `rangeNK` with the reservation, the entry store and the tables image fixed. -/
def fixN (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg) (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) :
    Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F7.RangeA) :=
  { rangeNK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd with
    args := fun a t => (rangeNK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

set_option maxHeartbeats 4000000 in
/-- **`inst_rev_range_m` on closed values, with what became of the walk table.** -/
theorem rangeNK_of_tab (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ st0 i0 g dd lows, (rangeTC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd lows).Meets dd entry)
    (nd : Nat) (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (rangeNK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.1.2.2.2.2.2.2.2
  have hT := tabK_of M L (nd := nd) [] a.σ.store a.x.tv a.x.kept.mem hdm hnd
    (ConLecheX86.Compose.Bridge.meets_area (h a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat) []))
  have hF : (fixN M L nd (t.regs.rsp.toBitVec.toNat - a.lo.toNat) a.σ.store a.x.tv a.x.kept.mem).Meets 0 entry := by
    refine hT.refine ?_
    intro y t' _m _R hargs' hacc' _hm
    obtain ⟨⟨⟨h1, h2, h3, h4, -, h5, h6, h7⟩, hcl, h16, hd0⟩, hx⟩ := hargs'
    refine ⟨(⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.e, y.lo, y.lim, ⟨y.a, []⟩⟩, (wmW M L).gen y.x.kept), SepProp.emp, ?_, ?_, hacc', fun s => ?_, fun _ _ => trivial, fun _ _ h => h⟩
    · rw [sepConj_emp]; exact entails_refl _
    · exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, shut_of_closed hcl, .inl ⟨rfl, rfl⟩, hx.1, rfl, hx.2.1, hx.2.2.1, hx.2.2.2⟩
    · rw [sepConj_emp]
      refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun g =>
        Entails.sepExists_elim fun φ' => Entails.pure_left fun ⟨hq, ht⟩ => ?_
      have hg : g = (wmW M L).gen x'.kept := by
        rcases ht with ⟨h1, -, h3⟩ | ⟨-, -, h3, -⟩
        · exact h1.trans h3.symm
        · exact h3.symm
      have hx' : KImg.setGen (wmW M L) x' g = x' := by rw [hg]; rfl
      refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ' (entails_trans ?_ (pure_intro ⟨hq, ?_, ?_⟩)))))
      · rw [hx']; exact entails_refl _
      · rcases ht with ⟨h1, h2, h3⟩ | ⟨-, h2, h3, h4⟩
        · exact .inl ⟨h3, h2⟩
        · have hn := ConLecheX86.F2.Prove.Walk.Range.nextGen_ne ((wmW M L).gen y.x.kept)
          have h2' : g = nextGen ((wmW M L).gen y.x.kept) := h2
          refine .inr ⟨?_, ?_, ?_⟩
          · rw [h3, h2']; exact hn.1
          · rw [h3, h2']; exact hn.2
          · rw [h3]; exact h4
      · intro hs
        rcases ht with ⟨h1, h2, h3⟩ | ⟨h1, -⟩
        · exact ⟨h3, h2⟩
        · exact absurd h1 (Nat.not_le.mpr hs)
  exact hF a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by omega, rfl, rfl, rfl⟩ hacc hstk

/-- `rangeShK` with the reservation, the array in front, the entry store and the tables image fixed. -/
def fixS (M : LMap) {L2 : Lim2} (L : WholeLaws L2) (nd dd : Nat) (lows : List (BitVec 32)) (st0 : Store) (vi0 : ConLecheX86.Prove.Store.StoreTImg)
    (g0 : ConLecheX86.F2.Prove.Kept.MemoTable.TblImg) : Contract (KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ShA) :=
  { rangeShK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd with
    args := fun a t => (rangeShK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).args a t ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + dd ∧ a.a.lows = lows ∧ a.σ.store = st0 ∧ a.x.tv = vi0 ∧ a.x.kept.mem = g0 }

set_option maxHeartbeats 4000000 in
/-- **`inst_rev_range_m` with the generation set back by one.** -/
theorem rangeShK_of_tab (M : LMap) {L2 : Lim2} (L : WholeLaws L2) {dm : Nat} {entry : Int64}
    (h : ∀ st0 i0 g dd lows, (rangeTC (ConLecheX86.F2.Prove.Kept.MemoTable.imT
      (ConLecheX86.F2.Compose.Bridge.freshT (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg i0)) st0) g) dm dd lows).Meets dd entry)
    (nd : Nat) (hnd : 32 ≤ nd) (hdm : 48 + dm ≤ ConLecheX86.Prove.F7.cStackSlack) :
    (rangeShK (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) (wmW M L) nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.1
  have hT := tabK_of M L (nd := nd) a.a.lows a.σ.store a.x.tv a.x.kept.mem hdm hnd
    (ConLecheX86.Compose.Bridge.meets_area (h a.σ.store a.x.tv a.x.kept.mem (t.regs.rsp.toBitVec.toNat - a.lo.toNat) a.a.lows))
  have hF : (fixS M L nd (t.regs.rsp.toBitVec.toNat - a.lo.toNat) a.a.lows a.σ.store a.x.tv a.x.kept.mem).Meets 0 entry := by
    refine hT.refine ?_
    intro y t' _m _R hargs' hacc' _hm
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, hd0, hg0, h240, hcl, h16, htop, htab⟩, hx⟩ := hargs'
    refine ⟨(y, (wmW M L).gen y.x.kept - 1#32), SepProp.emp, ?_, ?_, hacc', fun s => ?_, fun _ _ => trivial, fun _ _ h => h⟩
    · rw [sepConj_emp]; exact entails_refl _
    · exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, shut_of_closed (fun v hv => hcl v (List.mem_append_right _ hv)),
        .inr ⟨h240, rfl, hg0, fun v hv => (hcl v hv).1, h16, htop, htab⟩, hx⟩
    · rw [sepConj_emp]
      refine Entails.sepExists_elim fun v => Entails.sepExists_elim fun σ' => Entails.sepExists_elim fun x' => Entails.sepExists_elim fun g =>
        Entails.sepExists_elim fun φ' => Entails.pure_left fun ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, ht⟩ => ?_
      refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right g (Entails.sepExists_right φ' (pure_intro ?_)))))
      refine ⟨q1, q2, q3, q4, q5, q6, q7, ?_⟩
      obtain ⟨E, -⟩ := Option.isSome_iff_exists.mp h3.2.2.2.2.2.1
      rcases ht with ⟨-, u2, u3⟩ | ⟨-, u2, u3, u4⟩
      · refine ⟨u3, ?_⟩
        rw [u3, u2]
        exact ConLecheX86.F2.Prove.Walk.GoM.memoInv_ext (by simp [hsOf]) htab h4.1.wf2 (argsDecW (st := y.σ.store) y.a.all E fun v hv => (hcl v hv).1) q3.1.wf2 q5
      · have e : g = (wmW M L).gen y.x.kept := by
          rw [u2, ConLecheX86.F2.Prove.Walk.Range.nextGen_of_lt (sub_one_lt hg0)]; exact sub_one_add _
        refine ⟨u3.trans e, ?_⟩
        rw [u3]; exact u4
  exact hF a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat) by omega, rfl, rfl, rfl, rfl⟩ hacc hstk

end ConLecheX86.F2.Compose.Bridge.RangeTabK

import ConLecheX86.Hand.LvlAbove
import ConLecheX86.Hand.Compose.LlqKnot
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86.Compose.Bridge.RfvK
import ConLecheX86.Prove.View.Laws.KeptStep
import ConLecheX86.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.View.Laws.KeptStepL
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.EnvLStep
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Lvl.LvlC (ocode)
open ConLecheX86.Prove.Lvl.EquivN (TCells LeqvRel)
open ConLecheX86.Prove.Lvl.Equiv (HH sigEqL)
open ConLecheX86.F2.Prove.Lvl.LvlC (LsRel LGrow LKeep)
open ConLecheX86.F2.Prove.Lvl.EquivN (TArgs LPostT lvTC equivNC equivListNC)
open ConLecheX86.F2.Prove.Lvl.Equiv (equivListK)
open ConLecheX86.F2.Prove.F7 (KImg KArgs KCells rmC lvlEquivC)
open ConLecheX86.F2.Prove.View (WholeLaws wT KeptW)
open ConLecheX86.F2.Compose.Bridge (wTg)
open ConLecheX86.Hand.Prove.Lvl.LlqT (llqT LlqI LsAt)
open ConLecheX86.Hand.Prove.Lvl.LeqLlq (llqBase)
open ConLecheX86.Hand.Compose.LlqKnot (withLlq irTailNoLlq irTailW_split llq_entry llq_acc llqOK_of_post
  memSame_withLlq)

namespace ConLecheX86.F2.Compose.Bridge.LvlM

local notation "LMapF2" => ConLecheX86.F2.Prove.F0.LayoutMap.LMap
local notation "wKV" => ConLecheX86.F2.Prove.View.WholeM.wholeKView

variable [XHost]

/-- **The frame of a level call at the knot's view**: the cells of `KCells` and `KnotWords` that the native
level contract does not name -- the environment, the H area, T3-T5, T7, T10, the walk memo, the side tables T1M /
T2M, `irTailNoLlq` (the `irK48` word `S + 3840` and the kept memo field without the LLQ table), the fuel word and
the tower word. -/
def lvlFrame (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (S B : BitVec 64) (x : KImg (wKV M L)) (φ : Nat)
    (e : Bool) : SepProp :=
  ConLecheX86.F2.Prove.View.wEnvCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    XCells S x.kept.x ∗ PairCells S x.kept.p ∗ ConLecheX86.Prove.Kept.LGCells S x.kept.l ∗ LitCell S x.kept.lr ∗
    DCells S ConLecheX86.Prove.View.oRuleB ConLecheX86.Prove.View.oRuleM ConLecheX86.Prove.View.oRuleS
      x.kept.rule ∗
    ((S + 928#64) ↦₆₄ x.kept.wb) ∗ ((S + 532#64) ↦₃₂ x.kept.gen) ∗ (x.kept.wb ↦₆₄* x.kept.walk) ∗
    ((S + 448#64) ↦₆₄ x.kept.irTop) ∗ ((S + 456#64) ↦₆₄ x.kept.irK) ∗
    ((S + 464#64) ↦₃₂ x.kept.irOne) ∗
    ((S + 472#64) ↦₆₄ x.kept.ilTop) ∗ ((S + 480#64) ↦₆₄ x.kept.ilK) ∗
    ConLecheX86.Prove.Nat.Node.LimbCells S (ConLecheX86.Prove.View.WholeM.limbW M.toLMap S) x.kept.lsp ∗
    ConLecheX86.Prove.Nat.Node.BoolCells S x.kept.bt x.kept.bf ∗ x.kept.lbvI.cells S ∗
    T1MCells S x.kept.t1m ∗ T2MCells S x.kept.t2m ∗ irTailNoLlq S x.kept ∗
    ConLecheX86.Prove.F7.FuelCell S φ ∗ ConLecheX86.Prove.F7.TowerCell S e

set_option maxRecDepth 8000 in
/-- **The knot's memory at a level call IS the native's memory and the frame**: the native's other tables
are `llqT wT` at the knot's other tables and the LLQ tenant's words. -/
theorem lvl_mem_eq (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (S B lo : BitVec 64) (r : Nat) (x : KImg (wKV M L))
    (φ : Nat) (e : Bool) (lim : BitVec 64) :
    (KCells (wKV M L) S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ e ∗ emp ∗ memRegion lo (r - lo.toNat)) =
      ((ConLecheX86.F2.Prove.Lvl.LvlC.LCells (llqT wT) B S x.img (x.tv, x.kept.mem.fr.llq.ws) lim ∗
          TCells S x.kept.leqv ∗ memRegion lo (r - lo.toNat)) ∗
        lvlFrame M L S B x φ e) := by
  simp only [KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.F2.Prove.Lvl.LvlC.LCells, TCells, lvlFrame,
    emp_sepConj, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
    ConLecheX86.F2.Prove.View.KeptW.lbvI, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.View.oLeqvB, ConLecheX86.Prove.View.oLeqvM, ConLecheX86.Prove.View.oLeqvS,
    irTailW_split, llqT]
  ac_rfl

/-- **`LKeep` at `wTg i0`**: the `wTGeom i0 i` conjunct does not mention the store's
image, so an lsimp write leaves it untouched and the `storeT2.ok` half is `hk`'s. -/
theorem lkeep_wTg (hk : LKeep storeT2) (i0 : StoreTImg) : LKeep (wTg i0) :=
  fun hwf hl h => ⟨hk hwf hl h.1, h.2⟩

theorem lsRel_of_keptOKW (M : LMapF2) {L2 : Lim2} (fe : EnvV) (img : StoreImg2) (kp : KeptW) (σ : RState)
    (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img kp σ) : LsRel σ img.us where
  cell := fun hh hL => h.1.t11.simp hh (ConLecheX86.Prove.View.isLevelN_of_isL hL)
  dom := fun hh v hv =>
    ConLecheX86.Prove.View.isL_of_isLevelN (h.1.t11.dom hh (by rw [hv]; rfl))
  back := h.2.lsBack

/-- **The native's LLQ facts at the entry, out of the map's kept state** (`llq_entry` at the map's `KeptMore.mem`). -/
theorem llq_entryM (M : LMapF2) {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState}
    (hok : StoreImgOK2 σ.store img) (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ) :
    k.mem.fr.llq.ws.length = 2 ^ 21 ∧ LlqI σ.store img k.mem.fr.llq.ws ∧ LsAt σ.store img :=
  llq_entry hok (lsRel_of_keptOKW M fe img k σ h) h.2.mem.2.2.2.2.1

/-- **The LLQ table's bytes are writable**, out of the map's kept access facts (the LLQ tenant's, the last of
`MemAcc`) and the table's length. -/
theorem llq_accM (M : LMapF2) {S B : BitVec 64} {k : KeptW}
    (ha : ConLecheX86.F2.Prove.View.WholeM.keptAccW M S B k) (hlen : k.mem.fr.llq.ws.length = 2 ^ 21) :
    WrOK (llqBase S) 16777216 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := ha
  exact llq_acc hm.2.2.2.2.1 hlen

/-- **The map's kept state with a new LLQ image**: the LLQ tenant's clause is the only part of `keptOKW` that reads
the tenant's image. -/
theorem keptOKW_withLlqM (M : LMapF2) {L2 : Lim2} {fe : EnvV} {img : StoreImg2} {k : KeptW} {σ : RState}
    {f : ConLecheX86.Hand.Kept.FrLlq.Img} (h : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ)
    (hf : ConLecheX86.Hand.Kept.FrLlq.OK fe σ f) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (withLlq k f) σ :=
  ⟨{ h.1 with }, { h.2 with mem := ⟨h.2.mem.1, h.2.mem.2.1, h.2.mem.2.2.1, h.2.mem.2.2.2.1, hf, h.2.mem.2.2.2.2.2⟩ }⟩

/-- **The fact the bridge needs that the view does not give by itself**: the kept tables' EQUAL STATE
survives a level call. `lvlViewLinkM` below supplies it. -/
structure LvlViewLink (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) : Prop where
  keptStep : ∀ (fe : EnvV) (img img' : StoreImg2) (kp kp' : KeptW) (σ σ' : RState),
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img kp σ → StoreImgOK2 σ.store img →
      StoreImgOK2 σ'.store img' → LsRel σ' img'.us →
      LGrow σ'.store img img' → σ.store.Ext σ'.store →
      σ' = { σ with store := σ'.store, lsimp := σ'.lsimp, leqvC := σ'.leqvC } →
      ConLecheX86.F2.Prove.F7.LFresh σ.store σ'.store img' → σ'.store.decl = σ.store.decl →
      σ'.store.natRes = σ.store.natRes → σ'.store.strRes = σ.store.strRes →
      ConLecheX86.Prove.View.StoreStepR σ.store σ'.store →
      kp' = { kp with leqv := kp'.leqv } → DOK kp'.leqv → LeqvRel σ' kp'.leqv →
      kp'.leqv.base = kp.leqv.base → kp'.leqv.lg = kp.leqv.lg →
      (∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) →
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img' kp' σ'

/-- The native ghost at a knot entry: the model state and the store's image are the knot image's own, the
other tables' image is `KImg.tv` with the LLQ tenant's words, and T12 is the kept tables' `leqv`. -/
def lvlGhost (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (y : KArgs (wKV M L) ConLecheX86.Prove.F7.UV) :
    TArgs (llqT (wTg y.x.tv)) :=
  ⟨⟨y.σ, y.x.img, (y.x.tv, y.x.kept.mem.fr.llq.ws), y.lo, y.lim⟩, y.x.kept.leqv⟩

omit [XHost] in
/-- The two answer codes are the same three numbers: `LvlC.ocode` (the native form's) and `F7.obCode` (the
knot form's) agree on `some true`, `some false` and `none`. -/
theorem ocode_eq_obCode (o : Option Bool) : ocode o = ConLecheX86.Prove.F7.obCode o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

/-- The knot image after a level call: the store's image and the other tables' image are the call's, T12 is
the new table, the LLQ tenant's words are the call's table, the environment, the H area and the other kept tables
are the call's own. -/
def lvlImg (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (x : KImg (wKV M L)) (img' : StoreImg2)
    (vi' : wT.Img × List (BitVec 64)) (tab' : DImg) : KImg (wKV M L) :=
  ⟨img', vi'.1, x.env, withLlq { x.kept with leqv := tab' } ⟨vi'.2⟩, x.hs⟩

omit [XHost] in
/-- A level node in `LvlC`'s wording is one in the whole view's (a copy of BridgeF4's private `isLevelN_of_isLB`,
pads K2). -/
private theorem isLevelN_of_isL_Part85 {st : ConLecheX86.Model.Store} {h : Nat}
    (hL : ConLecheX86.Prove.Lvl.LvlC.IsL st h) : ConLecheX86.Prove.View.IsLevelN st h := by
  obtain ⟨v, hv⟩ := hL
  simp only [ConLecheX86.Model.Store.viewL?] at hv
  split at hv
  · next l heq => exact ⟨l, heq⟩
  · exact absurd hv (by simp)

omit [XHost] in
/-- The lsimp cell of a level node (unit `h + 4`, inside its six units) is no pad of the store (a copy of
BridgeF4's private `not_padAt_lsimpB`, pads K2). -/
private theorem not_padAt_lsimp_Part85 {st : ConLecheX86.Model.Store} {h : Nat}
    (hL : ConLecheX86.Prove.Lvl.LvlC.IsL st h) : ¬ st.PadAt (h + 4) := by
  obtain ⟨l, hl⟩ := isLevelN_of_isL_Part85 hL
  intro hp
  cases hn : st.nodes[h]? with
  | none => simp [ConLecheX86.Model.Store.node?, hn] at hl
  | some ent =>
    have he : ent.node = .l l := by simpa [ConLecheX86.Model.Store.node?, hn] using hl
    refine hp.2 h ent hn ⟨Nat.le_add_right h 4, ?_⟩
    rw [he]; simp [ConLecheX86.Model.Node.units, ConLecheX86.Model.Node.small, ConLecheX86.Model.Node.words]

omit [XHost] in
private theorem kpads_of_lgrow_Part85 {st st' : ConLecheX86.Model.Store}
    {img img' : ConLecheX86.Prove.Store.StoreImg2} (htop : img.top = st.top)
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img') :
    ConLecheX86.F2.Prove.F7.KPadsKept st st' img img' := by
  intro u hu hp
  rcases hg.old u (by rw [htop]; exact hu) with h | ⟨g, rfl, hL⟩
  · exact h
  · exact absurd hp (not_padAt_lsimp_Part85 hL)

set_option maxRecDepth 8000 in
/-- **The post of the bridge**: what the native contract leaves gives what the knot form promises. -/
theorem lvl_postOf (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (K : LvlViewLink M L) (n : Nat)
    (y : KArgs (wKV M L) ConLecheX86.Prove.F7.UV)
    (t : MachineData) (hr14 : t.noMem.regs.r14.toBitVec = y.S) (hr15 : t.noMem.regs.r15.toBitVec = y.B)
    (hargs : (lvlEquivC (wKV M L) n).args y t.noMem) (s : MachineData) :
    ((equivNC (llqT (wTg y.x.tv))).post (lvlGhost M L y) t.noMem s ∗ lvlFrame M L y.S y.B y.x y.φ y.e ⊢
      (lvlEquivC (wKV M L) n).post y t.noMem s) := by
  obtain ⟨-, -, hregs, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hstore, -, henvW, hhW, hkept⟩ := hrep
  show (equivNC (llqT (wTg y.x.tv))).post _ _ _ ∗ _ ⊢ (rmC (wKV M L) _ _ n).post _ _ _
  simp only [equivNC, lvTC, rmC, lvlGhost, sepExists_sepConj]
  refine sepExists_elim fun σ' => sepExists_elim fun img' => sepExists_elim fun vi' =>
    sepExists_elim fun tab' => ?_
  simp only [sepConj_assoc]
  refine pure_elim fun hb => ?_
  obtain ⟨v, hrun, hres, hP⟩ := hb
  have hlen : tab'.ws.length = y.x.kept.leqv.ws.length := by
    rw [hP.tok.len, hP.tgeom.2, ← hkept.1.side.qshape.len]
  have hlq : y.x.kept.mem.fr.llq.ws.length = vi'.2.length :=
    (llq_entryM M hstore hkept).1.trans hP.tabs.2.1.symm
  refine entails_trans ?_ (sepExists_intro v)
  refine entails_trans ?_ (sepExists_intro σ')
  refine entails_trans ?_ (sepExists_intro (lvlImg M L y.x img' vi' tab'))
  refine entails_trans ?_ (sepExists_intro y.φ)
  refine entails_trans ?_ (pure_intro ⟨?_, ?_, ?_, ?_, hP.ext, Nat.le_refl _,
    kpads_of_lgrow_Part85 hstore.top hP.grow⟩)
  ·
    rw [hr14, hr15,
      lvl_mem_eq M L y.S y.B y.lo t.noMem.regs.rsp.toBitVec.toNat (lvlImg M L y.x img' vi' tab') y.φ y.e y.lim]
    simp only [lvlImg, withLlq, sepConj_assoc]
    exact fun _ hm => hm
  ·
    rw [← hregs.1, ← hregs.2.1]; exact hrun
  ·
    show s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F7.obCode v
    rw [← ocode_eq_obCode]; exact hres
  ·
    refine ⟨hP.imgOK, hP.tabs.1.1, ?_, L.h_step hhW hP.ext, ?_⟩
    · exact ConLecheX86.F2.Prove.F7.EnvOKW.of_lstep henvW hstore hP.imgOK.wf2 hP.ext hP.grow hP.fresh hP.decl
    · refine keptOKW_withLlqM M (k := { y.x.kept with leqv := tab' }) (f := ⟨vi'.2⟩) ?_
        (llqOK_of_post hP.imgOK hP.ls hP.tabs.2.1 hP.tabs.2.2.1)
      exact K.keptStep y.fe y.x.img img' y.x.kept { y.x.kept with leqv := tab' } y.σ σ' hkept hstore
        hP.imgOK hP.ls hP.grow hP.ext hP.only hP.fresh hP.decl hP.natRes hP.strRes hP.rbits rfl hP.tok hP.trel
        hP.tgeom.1 hP.tgeom.2 (ConLecheX86.Hand.LlqReplay.isEquiv_above (ConLecheX86.Hand.LlqReplay.LvInv.of_lsRel hstore.wf
          (lsRel_of_keptOKW M y.fe y.x.img y.x.kept y.σ hkept)) hrun).2.ls
  ·
    exact ⟨⟨hP.grow.len, hP.grow.top, hP.grow.tabs, hP.grow.keep⟩,
      hP.tabs.1.2, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hP.tgeom.1, hlen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        memSame_withLlq y.x.kept tab' ⟨vi'.2⟩ hlq⟩⟩

/-- **`lvl_equiv`: the native contract gives the knot form at the map's view, at every rank**. -/
theorem lvlEquivC_of_native (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (K : LvlViewLink M L) (n : Nat)
    (h : ∀ vi0 : StoreTImg, (equivNC (llqT (wTg vi0))).Meets 0 (Kraken.Labels.label! "lvl_equiv")) :
    (lvlEquivC (wKV M L) n).Meets 0 (Kraken.Labels.label! "lvl_equiv") := by
  refine (ConLecheX86.Compose.Bridge.RfvK.uC_meets h).refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨hr14, hr15, hregs, hrep, _hfn, _hft, hlim, hneed⟩ := hargs
  obtain ⟨hkacc, -, hstk⟩ := hacc
  obtain ⟨hstore, htabs, henvW, hhW, hkept⟩ := hrep
  obtain ⟨hsacc, htacc, _heacc, _hhacc, hkacc'⟩ := hkacc
  have hllqW := llq_accM M (B := y.B) hkacc' (llq_entryM M hstore hkept).1
  obtain ⟨-, -, -, -, hleqvW, -⟩ := hkacc'
  have hub : y.a.u < 2 ^ 32 ∧ y.a.v < 2 ^ 32 := ⟨hregs.2.2.2.2.1, hregs.2.2.2.2.2⟩
  have hdok : DOK y.x.kept.leqv := hkept.1.side.qshape
  refine ⟨⟨y.x.tv, lvlGhost M L y⟩, lvlFrame M L y.S y.B y.x y.φ y.e, ?_, ?_, ?_,
    fun s => lvl_postOf M L K n y t hr14 hr15
      ⟨hr14, hr15, hregs, ⟨hstore, htabs, henvW, hhW, hkept⟩, _hfn, _hft, hlim, hneed⟩ s,
    fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (rmC (wKV M L) _ _ n).pre y t.noMem ⊢ _
    simp only [rmC, ConLecheX86.Compose.Bridge.RfvK.uC, equivNC, lvlGhost, lvTC]
    rw [hr14, hr15, lvl_mem_eq M L y.S y.B y.lo t.noMem.regs.rsp.toBitVec.toNat y.x y.φ y.e y.lim]
    exact fun _ hm => hm
  ·
    refine ⟨hstore, ⟨⟨htabs, rfl, rfl, rfl⟩, llq_entryM M hstore hkept⟩,
      lsRel_of_keptOKW M y.fe y.x.img y.x.kept y.σ hkept, hdok,
      ConLecheX86.Compose.LinkF8.leqvRel_of_side hkept.1.side hkept.1.leqvVals, hlim, hneed, ?_, ?_⟩
    · exact ⟨hregs.1 ▸ hub.1, hregs.1 ▸ hregs.2.2.1⟩
    · exact ⟨hregs.2.1 ▸ hub.2, hregs.2.1 ▸ hregs.2.2.2.1⟩
  ·
    refine ⟨hr15 ▸ hr14 ▸ hsacc, ⟨hr14 ▸ htacc, hr14 ▸ hllqW⟩, ?_, hstk⟩
    show WrOK y.x.kept.leqv.base (16 * y.x.kept.leqv.cap)
    rw [show 16 * y.x.kept.leqv.cap = 8 * y.x.kept.leqv.ws.length from by
      simp only [DImg.cap, hdok.len]; lia]
    exact hleqvW

/-- **`lvl_equiv` placed anywhere meets its knot form**, given the native level theorem at every entry
image. -/
theorem lvl_equiv_meetsK (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (K : LvlViewLink M L)
    (hnp : ∀ vi0 : StoreTImg, (equivNC (llqT (wTg vi0))).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (n : Nat) :
    (lvlEquivC (wKV M L) n).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
  lvlEquivC_of_native M L K n hnp

/-- The native ghost at a knot entry for a level-LIST call. -/
def lvlLsGhost (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (y : KArgs (wKV M L) HH) :
    TArgs (llqT (wTg y.x.tv)) :=
  ⟨⟨y.σ, y.x.img, (y.x.tv, y.x.kept.mem.fr.llq.ws), y.lo, y.lim⟩, y.x.kept.leqv⟩

omit [XHost] in
/-- `sigEqL` lends the caller no memory of its own (its `KSig.xcells` is the default `emp`). -/
theorem sigEqL_xcells (a : HH) : sigEqL.xcells a = emp := rfl

set_option maxRecDepth 8000 in
/-- **The post of the bridge** for `lvl_equiv_list`. -/
theorem lvlLs_postOf (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (K : LvlViewLink M L) (n : Nat)
    (y : KArgs (wKV M L) HH) (t : MachineData)
    (hr14 : t.noMem.regs.r14.toBitVec = y.S) (hr15 : t.noMem.regs.r15.toBitVec = y.B)
    (hargs : (equivListK (wKV M L) n).args y t.noMem) (s : MachineData) :
    ((equivListNC (llqT (wTg y.x.tv))).post (lvlLsGhost M L y) t.noMem s ∗ lvlFrame M L y.S y.B y.x y.φ y.e ⊢
      (equivListK (wKV M L) n).post y t.noMem s) := by
  obtain ⟨-, -, hregs, hrep, -, -, -, -⟩ := hargs
  obtain ⟨hstore, -, henvW, hhW, hkept⟩ := hrep
  show (equivListNC (llqT (wTg y.x.tv))).post _ _ _ ∗ _ ⊢ (rmC (wKV M L) _ _ n).post _ _ _
  simp only [equivListNC, lvTC, rmC, lvlLsGhost, sigEqL_xcells, sepExists_sepConj]
  refine sepExists_elim fun σ' => sepExists_elim fun img' => sepExists_elim fun vi' =>
    sepExists_elim fun tab' => ?_
  simp only [sepConj_assoc]
  refine pure_elim fun hb => ?_
  obtain ⟨v, hrun, hres, hP⟩ := hb
  have hlen : tab'.ws.length = y.x.kept.leqv.ws.length := by
    rw [hP.tok.len, hP.tgeom.2, ← hkept.1.side.qshape.len]
  have hlq : y.x.kept.mem.fr.llq.ws.length = vi'.2.length :=
    (llq_entryM M hstore hkept).1.trans hP.tabs.2.1.symm
  refine entails_trans ?_ (sepExists_intro v)
  refine entails_trans ?_ (sepExists_intro σ')
  refine entails_trans ?_ (sepExists_intro (lvlImg M L y.x img' vi' tab'))
  refine entails_trans ?_ (sepExists_intro y.φ)
  refine entails_trans ?_ (pure_intro ⟨?_, ?_, ?_, ?_, hP.ext, Nat.le_refl _,
    kpads_of_lgrow_Part85 hstore.top hP.grow⟩)
  ·
    rw [hr14, hr15,
      lvl_mem_eq M L y.S y.B y.lo t.noMem.regs.rsp.toBitVec.toNat (lvlImg M L y.x img' vi' tab') y.φ y.e y.lim]
    simp only [lvlImg, withLlq, sepConj_assoc]
    exact fun _ hm => hm
  ·
    rw [← hregs.1, ← hregs.2.1]; exact hrun
  ·
    exact hres
  ·
    refine ⟨hP.imgOK, hP.tabs.1.1, ?_, L.h_step hhW hP.ext, ?_⟩
    · exact ConLecheX86.F2.Prove.F7.EnvOKW.of_lstep henvW hstore hP.imgOK.wf2 hP.ext hP.grow hP.fresh hP.decl
    · refine keptOKW_withLlqM M (k := { y.x.kept with leqv := tab' }) (f := ⟨vi'.2⟩) ?_
        (llqOK_of_post hP.imgOK hP.ls hP.tabs.2.1 hP.tabs.2.2.1)
      exact K.keptStep y.fe y.x.img img' y.x.kept { y.x.kept with leqv := tab' } y.σ σ' hkept hstore
        hP.imgOK hP.ls hP.grow hP.ext hP.only hP.fresh hP.decl hP.natRes hP.strRes hP.rbits rfl hP.tok hP.trel
        hP.tgeom.1 hP.tgeom.2 (ConLecheX86.Hand.LvlAbove.isEquivLsHF2_above (ConLecheX86.Hand.LlqReplay.LvInv.of_lsRel hstore.wf
          (lsRel_of_keptOKW M y.fe y.x.img y.x.kept y.σ hkept)) hrun).2.ls
  ·
    exact ⟨⟨hP.grow.len, hP.grow.top, hP.grow.tabs, hP.grow.keep⟩,
      hP.tabs.1.2, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hP.tgeom.1, hlen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        memSame_withLlq y.x.kept tab' ⟨vi'.2⟩ hlq⟩⟩

/-- **`lvl_equiv_list`: the native contract gives the knot form at the map's view, at every rank**. -/
theorem equivListK_of_native (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (K : LvlViewLink M L) (n : Nat)
    (h : ∀ vi0 : StoreTImg, (equivListNC (llqT (wTg vi0))).Meets 0 (Kraken.Labels.label! "lvl_equiv_list")) :
    (equivListK (wKV M L) n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") := by
  refine (ConLecheX86.Compose.Bridge.RfvK.uC_meets h).refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨hr14, hr15, hregs, hrep, _hfn, _hft, hlim, hneed⟩ := hargs
  obtain ⟨hkacc, -, hstk⟩ := hacc
  obtain ⟨hstore, htabs, henvW, hhW, hkept⟩ := hrep
  obtain ⟨hsacc, htacc, _heacc, _hhacc, hkacc'⟩ := hkacc
  have hllqW := llq_accM M (B := y.B) hkacc' (llq_entryM M hstore hkept).1
  obtain ⟨-, -, -, -, hleqvW, -⟩ := hkacc'
  have hdok : DOK y.x.kept.leqv := hkept.1.side.qshape
  refine ⟨⟨y.x.tv, lvlLsGhost M L y⟩, lvlFrame M L y.S y.B y.x y.φ y.e, ?_, ?_, ?_,
    fun s => lvlLs_postOf M L K n y t hr14 hr15
      ⟨hr14, hr15, hregs, ⟨hstore, htabs, henvW, hhW, hkept⟩, _hfn, _hft, hlim, hneed⟩ s,
    fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (rmC (wKV M L) _ _ n).pre y t.noMem ⊢ _
    simp only [rmC, ConLecheX86.Compose.Bridge.RfvK.uC, equivListNC, lvTC, sigEqL_xcells]
    rw [hr14, hr15, lvl_mem_eq M L y.S y.B y.lo t.noMem.regs.rsp.toBitVec.toNat y.x y.φ y.e y.lim]
    exact fun _ hm => hm
  ·
    refine ⟨hstore, ⟨⟨htabs, rfl, rfl, rfl⟩, llq_entryM M hstore hkept⟩,
      lsRel_of_keptOKW M y.fe y.x.img y.x.kept y.σ hkept, hdok,
      ConLecheX86.Compose.LinkF8.leqvRel_of_side hkept.1.side hkept.1.leqvVals, hlim, hneed, ?_, ?_, ?_, ?_⟩
    · exact hregs.1 ▸ hregs.2.2.1
    · exact hregs.2.1 ▸ hregs.2.2.2.1
    · exact hregs.1 ▸ hregs.2.2.2.2.1
    · exact hregs.2.1 ▸ hregs.2.2.2.2.2
  ·
    refine ⟨hr15 ▸ hr14 ▸ hsacc, ⟨hr14 ▸ htacc, hr14 ▸ hllqW⟩, ?_, hstk⟩
    show WrOK y.x.kept.leqv.base (16 * y.x.kept.leqv.cap)
    rw [show 16 * y.x.kept.leqv.cap = 8 * y.x.kept.leqv.ws.length from by
      simp only [DImg.cap, hdok.len]; lia]
    exact hleqvW

/-- **`lvl_equiv_list` placed anywhere meets its knot form**, given the native level-list theorem at every
entry image. -/
theorem lvl_equiv_list_meetsK (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) (K : LvlViewLink M L)
    (hnp : ∀ vi0 : StoreTImg, (equivListNC (llqT (wTg vi0))).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (n : Nat) :
    (equivListK (wKV M L) n).Meets 0 (Kraken.Labels.label! "lvl_equiv_list") :=
  equivListK_of_native M L K n hnp

/-! ## The view link at the map -/

omit [XHost] in
theorem keptStepM (M : LMapF2) {L2 : Lim2} (fe : EnvV) (img img' : StoreImg2) (kp kp' : KeptW) (σ σ' : RState)
    (hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img kp σ) (hok : StoreImgOK2 σ.store img)
    (hok' : StoreImgOK2 σ'.store img')
    (hls : LsRel σ' img'.us) (hg : LGrow σ'.store img img') (hx : σ.store.Ext σ'.store)
    (honly : σ' = { σ with store := σ'.store, lsimp := σ'.lsimp, leqvC := σ'.leqvC })
    (hfresh : ConLecheX86.F2.Prove.F7.LFresh σ.store σ'.store img')
    (hdecl : σ'.store.decl = σ.store.decl) (hnr : σ'.store.natRes = σ.store.natRes)
    (hsr : σ'.store.strRes = σ.store.strRes) (hR : ConLecheX86.Prove.View.StoreStepR σ.store σ'.store)
    (hkeq : kp' = { kp with leqv := kp'.leqv }) (hdok : DOK kp'.leqv)
    (hrel : LeqvRel σ' kp'.leqv)
    (hbase : kp'.leqv.base = kp.leqv.base) (hlg : kp'.leqv.lg = kp.leqv.lg)
    (_hlsg : ∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) :
    ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img' kp' σ' := by
  have hk' : ConLecheX86.F2.Prove.View.WholeM.withLsp kp' (ConLecheX86.Model.Layout.C_LIMB / 8) =
      { ConLecheX86.F2.Prove.View.WholeM.withLsp kp (ConLecheX86.Model.Layout.C_LIMB / 8) with
        leqv := (ConLecheX86.F2.Prove.View.WholeM.withLsp kp' (ConLecheX86.Model.Layout.C_LIMB / 8)).leqv } := by
    rw [hkeq] <;> rfl
  have hrule : σ'.ruleC = σ.ruleC := by rw [honly]
  have hlog : σ'.sideLog = σ.sideLog := by rw [honly]
  have hside : ConLecheX86.Prove.View.SideRel σ' kp.rule kp'.leqv ∧
      ConLecheX86.Prove.View.LeqvVals kp'.leqv :=
    ConLecheX86.Compose.LinkF8.sideRel_of_leqvRel hkept.1.side hrule hlog (by rw [honly]) hrel hdok
  have hrq : kp'.rule = kp.rule := by rw [hkeq]
  have hlen : kp'.leqv.ws.length = kp.leqv.ws.length := by
    rw [hdok.len, hlg, ← hkept.1.side.qshape.len]
  have h' := ConLecheX86.F2.Prove.View.keptOKW_of_leqv_step
    (k := ConLecheX86.F2.Prove.View.WholeM.withLsp kp (ConLecheX86.Model.Layout.C_LIMB / 8))
    (k' := ConLecheX86.F2.Prove.View.WholeM.withLsp kp' (ConLecheX86.Model.Layout.C_LIMB / 8))
    ⟨ConLecheX86.F2.Prove.View.WholeM.keptOKW_withLsp _ hkept.1,
      ConLecheX86.F2.Prove.View.WholeM.keptMore_toOld hkept.2⟩
    hok hok' hls hg hx hfresh honly hk' (hrq ▸ hside.1) hside.2 ⟨hdecl, hnr, hsr⟩ hR ⟨hbase, hlg, hlen⟩
  have hl : kp'.lsp.length = M.cLimb / 8 := by
    rw [hkeq]; exact hkept.2.limbLen
  exact ⟨ConLecheX86.F2.Prove.View.WholeM.keptOKW_ofLsp _ h'.1,
    ConLecheX86.F2.Prove.View.WholeM.keptMore_ofOld _ h'.2 hl⟩

/-- **`LvlViewLink` at the map, with no hypothesis left**. -/
theorem lvlViewLinkM (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2) : LvlViewLink M L where
  keptStep := keptStepM M

/-! ## The closed lifts at the map -/

/-- **`lvl_equiv`'s knot form at the map's view, from the native contract alone**. -/
theorem lvl_equiv_meetsK_closedM (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2)
    (hnp : ∀ vi0 : StoreTImg, (equivNC (llqT (wTg vi0))).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (n : Nat) :
    (lvlEquivC (wKV M L) n).Meets 0 (Kraken.Labels.label! "lvl_equiv") :=
  lvl_equiv_meetsK M L (lvlViewLinkM M L) hnp n

/-- **`lvl_equiv_list`'s knot form at the map's view, from the native contract alone**. -/
theorem lvl_equiv_list_meetsK_closedM (M : LMapF2) {L2 : Lim2} (L : WholeLaws L2)
    (hnp : ∀ vi0 : StoreTImg, (equivListNC (llqT (wTg vi0))).Meets 0 (Kraken.Labels.label! "lvl_equiv_list"))
    (n : Nat) :
    (equivListK (wKV M L) n).Meets 0
      (Kraken.Labels.label! "lvl_equiv_list") :=
  lvl_equiv_list_meetsK M L (lvlViewLinkM M L) hnp n

end ConLecheX86.F2.Compose.Bridge.LvlM

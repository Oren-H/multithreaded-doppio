import ConLecheX86.Hand.LvlAbove
import ConLecheX86.Hand.Compose.LlqKnot
import ConLecheX86.F2.Prove.Lvl.EquivC
import ConLecheX86.Prove.Lvl.EquivModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.Laws.KeptStep
import ConLecheX86.Compose.LinkF8.LeqvRelB
import ConLecheX86.F2.Prove.F7.EnvLStep
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.Compose.Bridge.RfvK
import X86WP.Mech.Conseq
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Compose.Bridge.WTg
import ConLecheX86.F2.Compose.LinkF8.Ct
import ConLecheX86.F2.Compose.LinkF8.Rule
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.SlcModel
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Prove.Kept.CtGet
import ConLecheX86.F2.Prove.Kept.CtPut
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.Kept.RulePutC
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Nat.NatNode
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Whole2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.GoC
import ConLecheX86.F2.Prove.Walk.GoCode
import ConLecheX86.F2.Prove.Walk.GoModel
import ConLecheX86.F2.Prove.Walk.InstRevStable
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.RangeM
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Lvl.LeqFn
import ConLecheX86.F2.Prove.Lvl.LeqTop
import ConLecheX86.F2.Prove.Lvl.LeqRest1A
import ConLecheX86.F2.Prove.Lvl.LeqRest1B
import ConLecheX86.F2.Prove.Lvl.LeqRest2
import ConLecheX86.F2.Prove.Lvl.LeqImax2
import ConLecheX86.F2.Prove.Lvl.LeqImax3
import ConLecheX86.F2.Prove.Lvl.Split
import ConLecheX86.F2.Prove.Lvl.FlatMeets
import ConLecheX86.F2.Prove.Lvl.Nf.Top
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Pilot.NatAddRun
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.All

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Lvl.LvlC ConLecheX86.Prove.Lvl.EquivN
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN
open ConLecheX86.F2.Prove.View (WholeLaws wholeKView wT keptOKW KeptW)
open ConLecheX86.Hand.Prove.Lvl.LlqT (llqT LlqI LsAt)
open ConLecheX86.Hand.Prove.Lvl.LeqLlq (llqBase)
open ConLecheX86.Hand.Compose.LlqKnot (withLlq irTailNoLlq irTailW_split llq_entry llq_acc llqOK_of_post memSame_withLlq)

namespace ConLecheX86.F2.Compose.Bridge
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost] {L2 : Lim2}

/-! ## 1. The native form at the knot's concrete view -/

/-- **`LKeep` at `wTg i0`**: the `wTGeom i0 i` conjunct does not mention the
store's image at all, so an lsimp write leaves it untouched and the `storeT.ok` half is `hk`'s. -/
theorem lkeep_wTg (hk : F2.Prove.Lvl.LvlC.LKeep ConLecheX86.Prove.Store.storeT2) (i0 : StoreTImg) :
    F2.Prove.Lvl.LvlC.LKeep (wTg i0) :=
  fun hwf hl h => ⟨hk hwf hl h.1, h.2⟩

omit [XHost] in
private theorem isLevelN_of_isLB {st : Store} {h : Nat} (hL : ConLecheX86.Prove.Lvl.LvlC.IsL st h) :
    ConLecheX86.Prove.View.IsLevelN st h := by
  obtain ⟨v, hv⟩ := hL
  simp only [Store.viewL?] at hv
  split at hv
  · next l heq => exact ⟨l, heq⟩
  · exact absurd hv (by simp)

omit [XHost] in
/-- The lsimp cell of a level node (unit `h + 4`, inside its six units) is no pad of the store (pads K2). -/
private theorem not_padAt_lsimpB {st : Store} {h : Nat} (hL : ConLecheX86.Prove.Lvl.LvlC.IsL st h) :
    ¬ st.PadAt (h + 4) := by
  obtain ⟨l, hl⟩ := isLevelN_of_isLB hL
  intro hp
  cases hn : st.nodes[h]? with
  | none => simp [Store.node?, hn] at hl
  | some ent =>
    have he : ent.node = .l l := by simpa [Store.node?, hn] using hl
    refine hp.2 h ent hn ⟨Nat.le_add_right h 4, ?_⟩
    rw [he]; simp [Node.units, Node.small, Node.words]

omit [XHost] in
private theorem kpads_of_lgrowB {st st' : Store} {img img' : StoreImg2} (htop : img.top = st.top)
    (hg : ConLecheX86.F2.Prove.Lvl.LvlC.LGrow st' img img') :
    ConLecheX86.F2.Prove.F7.KPadsKept st st' img img' := by
  intro u hu hp
  rcases hg.old u (by rw [htop]; exact hu) with h | ⟨g, rfl, hL⟩
  · exact h
  · exact absurd hp (not_padAt_lsimpB hL)

/-- **The LLQ law of a tier's view**: the kept tables' cells hold `lvl_leq_core`'s answer table LLQ at `llqBase S`
as one factor, `R ∗ (llqBase S ↦₆₄* q)`. At a state the view stands for, the table has `2^21` words, every slot's
promise holds at the state's store and image (`LlqI`), and its bytes are writable. Every table `q'` of `2^21` words
is the table of kept tables `k'` with the same other factor `R` and the knot's geometry, and the view stands for a
later state at `k'` when it stands for it at the old kept tables, every slot's promise of `q'` holds and the
lsimp relation holds. -/
def LvlLlqLaw (T : F2.Prove.F11.TierI) : Prop :=
  ∀ (fe : EnvV) (S B : BitVec 64) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → T.V.keptAcc S B x.kept →
    ∃ (R : SepProp) (q : List (BitVec 64)), T.V.keptCells S B x.kept = (R ∗ (llqBase S ↦₆₄* q)) ∧
      q.length = 2 ^ 21 ∧ LlqI σ.store x.img q ∧ WrOK (llqBase S) 16777216 ∧
      ∀ q' : List (BitVec 64), q'.length = 2 ^ 21 → ∃ k' : T.V.Kept,
        T.V.keptCells S B k' = (R ∗ (llqBase S ↦₆₄* q')) ∧ T.V.keptGeom x.kept k' ∧
        ∀ (σ' : RState) (img' : StoreImg2) (vi' : T.V.T.Img),
          KRep T.V fe ⟨img', vi', x.env, x.kept, x.hs⟩ σ' → LlqI σ'.store img' q' →
          F2.Prove.Lvl.LvlC.LsRel σ' img'.us → KRep T.V fe ⟨img', vi', x.env, k', x.hs⟩ σ'

structure LvlLaws (T : F2.Prove.F11.TierI) : Prop where
  /-- the lsimp law: what the knot view knows of a state gives the level memo relation. -/
  ls : ∀ (fe : EnvV) (x : KImg T.V) (σ : RState), KRep T.V fe x σ → F2.Prove.Lvl.LvlC.LsRel σ x.img.us
  step : ∀ (fe : EnvV) (S : BitVec 64) (x : KImg T.V) (σ σ' : RState) (img' : StoreImg2) (vi' : T.V.T.Img),
    KRep T.V fe x σ → F2.Prove.Lvl.LvlC.LPost T.V.T S σ σ' x.img img' vi' →
    (∀ u v, σ.lsimp.get? u = some v → σ'.lsimp.get? u = some v) →
    KRep T.V fe ⟨img', vi', x.env, x.kept, x.hs⟩ σ'
  /-- **the LLQ law** (`LvlLlqLaw`): the answer table LLQ is one factor of the kept tables' cells, true at the
  entry, and any later table of the same length is again kept tables of the view. -/
  llq : LvlLlqLaw T

theorem lkid_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeL h).isSome) : h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := GenMk.live_of_decodeL hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  omega

omit [XHost] in
/-- The two answer codes are the same three numbers: `LvlC.ocode` and `F11.ob3K`. -/
theorem ocode_eq_ob3K (o : Option Bool) :
    ConLecheX86.Prove.Lvl.LvlC.ocode o = ConLecheX86.Prove.F11.ob3K o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem lvlEquivK_of_equivK (T : F2.Prove.F11.TierI) {nd d : Nat} {e : Int64} (hnd : 48 ≤ nd)
    (h : (F2.Prove.Lvl.Equiv.equivK T.V fuelTop).Meets d e) :
    (F2.Prove.F11.lvlEquivK T nd).Meets d e := by
  refine h.refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨hr14, hr15, hregs, hrep, hφ, hφ', hlim, hneed⟩ := hargs
  obtain ⟨hdi, hsi, hdu, hdv⟩ := hregs
  refine ⟨{ y with a := (⟨y.a.u, y.a.v⟩ : ConLecheX86.Prove.Lvl.Equiv.HH) }, emp, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (F2.Prove.F7.rmC T.V _ _ _).pre y t.noMem ⊢ _
    simp only [F2.Prove.F7.rmC, sepConj_emp]
    exact fun _ hm => hm
  ·
    replace hneed : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
    refine ⟨hr14, hr15, ⟨hdi, hsi, ⟨hdi ▸ lkid_lt hrep.1 hdu, hdi ▸ hdu⟩,
      ⟨hsi ▸ lkid_lt hrep.1 hdv, hsi ▸ hdv⟩⟩, hrep, hφ', hφ', hlim, ?_⟩
    show y.lo.toNat + 48 ≤ t.noMem.regs.rsp.toBitVec.toNat
    omega
  · exact hacc
  ·
    intro s
    simp only [F2.Prove.F7.rmC, sepConj_emp]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => ?_
    refine entails_trans ?_ (sepExists_intro v)
    refine entails_trans ?_ (sepExists_intro σ')
    refine entails_trans ?_ (sepExists_intro x')
    refine entails_trans ?_ (sepExists_intro φ')
    simp only [sepConj_assoc]
    refine pure_elim fun hb => ?_
    obtain ⟨hrun, hres, hrep', hgeom, hext, hle, hext_pk⟩ := hb
    refine entails_trans ?_ (pure_intro ⟨?_, ?_, hrep', hgeom, hext, hle, hext_pk⟩)
    · exact fun _ hm => hm
    ·
      show (T.I.isEquivL y.a.u y.a.v) y.σ = _
      rw [T.isEquivL_eq]; exact hrun
    ·
      show (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = _
      rw [BitVec.toNat_setWidth, hres, ← ocode_eq_ob3K]
      have : ConLecheX86.Prove.Lvl.LvlC.ocode v < 2 ^ 32 := by
        unfold ConLecheX86.Prove.Lvl.LvlC.ocode; split <;> omega
      omega

/-- The knot image after a level call at a tier's view with the LLQ table: the store's image and the other tables'
image are the call's, the kept tables `k'` hold the call's table, the environment and the H area are unchanged. -/
def lvlLeqImgL (T : F2.Prove.F11.TierI) (x : KImg T.V) (img' : StoreImg2) (vi' : T.V.T.Img)
    (k' : T.V.Kept) : KImg T.V :=
  ⟨img', vi', x.env, k', x.hs⟩

/-- The frame a level call gives back untouched at a tier's view with the LLQ table: the environment's cells, the H
area, the kept tables' cells other than the table (`R`), the fuel and tower words. -/
def lvlLeqFrameL (T : F2.Prove.F11.TierI) (S B : BitVec 64) (x : KImg T.V) (φ : Nat) (e : Bool)
    (R : SepProp) : SepProp :=
  T.V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ R ∗
    FuelCell S φ ∗ ConLecheX86.Prove.F7.TowerCell S e

def tgT (T : F2.Prove.F11.TierI) (i0 : T.V.T.Img) : Tables2 :=
  { T.V.T with ok := fun st img i => T.V.T.ok st img i ∧ T.V.tGeom i0 i }

set_option maxRecDepth 8000 in
/-- **The entry memory of a level call out of the knot's, with the LLQ table**: when the kept tables'
cells are `R` and the table `q`, the knot's cells and words are the native's cells at `llqT (tgT T i0)` with the
other tables' image `(x.tv, q)`, the stack area, and `lvlLeqFrameL` with `R`. -/
theorem lvlLeq_pre_eqL (T : F2.Prove.F11.TierI) (i0 : T.V.T.Img) (S B lim lo : BitVec 64) (r : Nat)
    (x : KImg T.V) (φ : Nat) (e : Bool) (R : SepProp) (q : List (BitVec 64))
    (hs : T.V.keptCells S B x.kept = (R ∗ (llqBase S ↦₆₄* q))) :
    (KCells T.V S B x ∗ KnotWords S lim φ e ∗ emp ∗ memRegion lo (r - lo.toNat)) =
      ((F2.Prove.Lvl.LvlC.LCells (llqT (tgT T i0)) B S x.img (x.tv, q) lim ∗ memRegion lo (r - lo.toNat)) ∗
        lvlLeqFrameL T S B x φ e R) := by
  simp only [F2.Prove.F7.KCells, KnotWords, F2.Prove.Lvl.LvlC.LCells, lvlLeqFrameL, emp_sepConj,
    ConLecheX86.Prove.F7.LimitCell, hs, llqT, tgT]
  ac_rfl

/-- A level post at `llqT (tgT T i0)` is one at `T.V.T` at the first half of the image. -/
theorem lpost_of_llqtgT (T : F2.Prove.F11.TierI) (i0 : T.V.T.Img) {S : BitVec 64}
    {σ σ' : RState} {img img' : StoreImg2} {vi' : T.V.T.Img × List (BitVec 64)}
    (h : F2.Prove.Lvl.LvlC.LPost (llqT (tgT T i0)) S σ σ' img img' vi') :
    F2.Prove.Lvl.LvlC.LPost T.V.T S σ σ' img img' vi'.1 :=
  ⟨h.imgOK, h.tabs.1.1, h.tacc.1, h.ls, h.grow, h.ext, h.only, h.fresh, h.decl, h.natRes, h.strRes, h.rbits⟩

set_option maxRecDepth 8000 in
theorem lvlLeqK_of_leqC (T : F2.Prove.F11.TierI) (L : LvlLaws T) {nd d : Nat}
    {e : Int64} (hnd : 32 ≤ nd)
    (h : ∀ vi0 : T.V.T.Img, (F2.Prove.Lvl.LvlC.leqC (llqT (tgT T vi0))).Meets d e) :
    (F2.Prove.F11.Leaf.lvlLeqK T nd).Meets d e := by
  refine (RfvK.uC_meets h).refine ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨hr14, hr15, hregs, hrep, _hφ, hφ', hlim, hneed⟩ := hargs
  obtain ⟨hdi, hsi, hdu, hdv⟩ := hregs
  obtain ⟨hkacc, -, hstk⟩ := hacc
  replace hneed : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hls := L.ls y.fe y.x y.σ hrep
  obtain ⟨R, q, hsplit, hlen, hI, hW, hset⟩ := L.llq y.fe y.S y.B y.x y.σ hrep hkacc.2.2.2.2
  refine ⟨⟨y.x.tv, ⟨y.σ, y.x.img, (y.x.tv, q), y.lo, y.lim⟩⟩,
    lvlLeqFrameL T y.S y.B y.x y.φ y.e R, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ he => he⟩
  ·
    show (F2.Prove.F7.rmC T.V _ _ _).pre y t.noMem ⊢ _
    simp only [F2.Prove.F7.rmC, RfvK.uC, F2.Prove.Lvl.LvlC.leqC, F2.Prove.Lvl.LvlC.lvC]
    rw [hr14, hr15, lvlLeq_pre_eqL T y.x.tv y.S y.B y.lim y.lo t.noMem.regs.rsp.toBitVec.toNat y.x y.φ y.e R q
      hsplit]
    exact fun _ hm => hm
  ·
    refine ⟨hrep.1, ⟨⟨hrep.2.1, T.V.tGeom_refl y.x.tv⟩, hlen, hI, ⟨y.σ, rfl, hls⟩⟩, hls, hlim, ?_, ?_, ?_⟩
    · show y.lo.toNat + 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · exact ⟨hdi ▸ lkid_lt hrep.1 hdu, hdi ▸ hdu⟩
    · exact ⟨hsi ▸ lkid_lt hrep.1 hdv, hsi ▸ hdv⟩
  ·
    refine ⟨hr15 ▸ hr14 ▸ hkacc.1, ?_, hstk⟩
    rw [hr14]
    exact ⟨hkacc.2.1, hW⟩
  ·
    intro s
    simp only [F2.Prove.F7.rmC, RfvK.uC, F2.Prove.Lvl.LvlC.leqC, F2.Prove.Lvl.LvlC.lvC,
      sepExists_sepConj]
    refine sepExists_elim fun σ' => sepExists_elim fun img' => sepExists_elim fun vi' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hb => ?_
    obtain ⟨v, hrun, hres, hP⟩ := hb
    have hrep0 := L.step y.fe t.noMem.regs.r14.toBitVec y.x y.σ σ' img' vi'.1 hrep
      (lpost_of_llqtgT T y.x.tv hP)
      (ConLecheX86.Hand.LvlAbove.leqLHF2_above (ConLecheX86.Hand.LlqReplay.LvInv.of_lsRel hrep.1.wf hls) hrun).2.ls
    obtain ⟨k', hsplit', hkg, hk'⟩ := hset vi'.2 hP.tabs.2.1
    have hrep' : KRep T.V y.fe (lvlLeqImgL T y.x img' vi'.1 k') σ' :=
      hk' σ' img' vi'.1 hrep0 hP.tabs.2.2.1 hP.ls
    have hgeom : KGeom T.V y.x (lvlLeqImgL T y.x img' vi'.1 k') :=
      ⟨⟨hP.grow.len, hP.grow.top, hP.grow.tabs, hP.grow.keep⟩, hP.tabs.1.2, rfl, rfl, hkg⟩
    show _ ⊢ (rmC T.V _ _ _).post y t.noMem s
    refine entails_trans ?_ (sepExists_intro v)
    refine entails_trans ?_ (sepExists_intro σ')
    refine entails_trans ?_ (sepExists_intro (lvlLeqImgL T y.x img' vi'.1 k'))
    refine entails_trans ?_ (sepExists_intro y.φ)
    refine entails_trans ?_ (pure_intro ⟨?_, ?_, hrep', hgeom, hP.ext, Nat.le_refl _,
      kpads_of_lgrowB hrep.1.top hP.grow⟩)
    ·
      rw [hr14, hr15, lvlLeq_pre_eqL T y.x.tv y.S y.B y.lim y.lo t.noMem.regs.rsp.toBitVec.toNat
        (lvlLeqImgL T y.x img' vi'.1 k') y.φ y.e R vi'.2 hsplit']
      simp only [lvlLeqImgL, sepConj_assoc]
      exact fun _ hm => hm
    ·
      show (T.I.leqL y.a.u y.a.v) y.σ = _
      rw [T.leqL_eq, ← hdi, ← hsi]; exact hrun
    ·
      show (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = _
      rw [BitVec.toNat_setWidth, hres, ← ocode_eq_ob3K]
      have : ConLecheX86.Prove.Lvl.LvlC.ocode v < 2 ^ 32 := by
        unfold ConLecheX86.Prove.Lvl.LvlC.ocode; split <;> omega
      omega

end ConLecheX86.F2.Compose.Bridge

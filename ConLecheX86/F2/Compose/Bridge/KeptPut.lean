import ConLecheX86.Compose.Bridge.KeptPut
import ConLecheX86.Prove.View.RBits
import ConLecheX86.F2.Compose.Bridge.KeptGet
import ConLecheX86.F2.Compose.Bridge.KeptPutFacts
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Prove.Kept.ModelLink
import ConLecheX86.Prove.Kept.LocTie
import ConLecheX86.Prove.Kept.PutOK
import ConLecheX86.M3k.Fresh
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.ModelLinkPut
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs fCells FreshWords FreshW NameOK)

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

/-! ## Units and stores -/

theorem putWords_refl (st : Store) (us : List (BitVec 32)) : PutWords st us us := ⟨rfl, fun _ => Or.inl rfl⟩

theorem putWords_of_freshW {st : Store} {us us' : List (BitVec 32)} (h : FreshW st us us') :
    PutWords st us us' :=
  ⟨h.1, fun j => (h.2 j).elim Or.inl (fun hj => Or.inr (Or.inl hj))⟩

/-- A write of unit `h + 4` or `h + 5` of an expression node `h` that is not 12 bytes is a put's change. -/
theorem putWords_set {st : Store} {us us1 : List (BitVec 32)} (hw : PutWords st us us1) {h : Nat}
    (hE : IsE st h) (hs : st.smallAt h = false) {u : Nat} (hu : u = h + 4 ∨ u = h + 5) (w : BitVec 32) :
    PutWords st us (us1.set u w) := by
  refine ⟨by rw [List.length_set]; exact hw.1, fun j => ?_⟩
  by_cases hj : j = u
  · subst hj
    exact Or.inr (Or.inr ⟨h, hu, hE, hs⟩)
  · have e : (us1.set u w).getD j 0#32 = us1.getD j 0#32 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
    rw [e]; exact hw.2 j

/-- T1's write. -/
theorem putWords_putT1 {st : Store} {us us1 : List (BitVec 32)} (hw : PutWords st us us1) {h : Nat}
    (hE : IsE st h) (hs : st.smallAt h = false) (v : Nat) :
    PutWords st us (us1.set (h + 4) (BitVec.ofNat 32 v)) :=
  putWords_set hw hE hs (Or.inl rfl) _

/-- T2's write. -/
theorem putWords_putT2 {st : Store} {us us1 : List (BitVec 32)} (hw : PutWords st us us1) {h : Nat}
    (hE : IsE st h) (hs : st.smallAt h = false) (v : Nat) :
    PutWords st us (us1.set (h + 5) (BitVec.ofNat 32 v)) :=
  putWords_set hw hE hs (Or.inr rfl) _

theorem storePut_refl (st : Store) (img : StoreImg2) : StorePut st st img img := ⟨rfl, rfl, putWords_refl _ _⟩

/-! ## The model state after a put -/

/-- **A put moves nothing but the five tables and T15**. -/
theorem putU_shape (L : Lim2) (σ : RState) (st1 : Store) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    PutShape σ (({ σ with store := st1 } : RState).putUF2 L fe e sl k v) := by
  unfold PutShape
  rw [ConLecheX86.F2.Prove.Kept.M.putU_def]
  split
  · cases e <;> cases sl <;> (try rfl) <;>
      (simp only [RState.putURaw2, RState.putURaw, RState.xPut]; split <;> (try split) <;> rfl)
  · split
    · rfl
    · rfl

/-- **The memo liveness after a refresh and a unary put of a live value**. -/
theorem memoLive_put {L : Lim2} {σ s1 : RState} {fe : EnvV} {a : Handle} (hl : MemoLive σ)
    (hf : σ.freshFor fe a = some s1) (hx : σ.store.Ext s1.store) {v : Handle} (hv : LiveE σ.store v) (e : Bool)
    (sl : Slot) : MemoLive (s1.putUF2 L fe e sl a v) := by
  rw [memoLive_iff] at hl ⊢
  rw [freshFor_shape hf]
  exact live'_putU (live'_store hl hx) (LiveE.ext hx hv) fe e sl a

/-! ## The knot's memory at a put -/

/-- The area `[lo, R)`: the put's 72 bytes and what `kr_fresh`'s cells name. -/
theorem area72 {lo R : BitVec 64} (h : lo.toNat + 72 ≤ R.toNat) :
    memRegion lo (R.toNat - lo.toNat) =
      (memRegion (R - 72#64) (R.toNat - (R - 72#64).toNat) ∗
        memRegion lo ((R - 56#64 - 16#64).toNat - lo.toNat)) := by
  have hR := R.isLt
  have e1 : (R - 72#64).toNat = R.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e2 : (R - 56#64 - 16#64).toNat = R.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, show R.toNat - (R.toNat - 72) = 72 by lia]
  exact ConLecheX86.Compose.Bridge.area_split (d := 72) h

theorem putURaw_loc (L : Lim2) (s : RState) (e : Bool) (sl : Slot) (k v : Handle) :
    (s.putURaw2 L e sl k v).loc = s.loc ∧ (s.putURaw2 L e sl k v).lgen = s.lgen ∧
      (s.putURaw2 L e sl k v).localLog = s.localLog := by
  cases e <;> cases sl <;> (try exact ⟨rfl, rfl, rfl⟩) <;>
    exact ConLecheX86.Compose.Bridge.Kept.putURaw_loc s _ _ k v

theorem geom_of_put {st st' : Store} {img img' : StoreImg2} (h : StorePut st st' img img') :
    ConLecheX86.F2.Prove.F7.Geom img img' := by
  obtain ⟨-, hi, hw⟩ := h
  rw [hi]
  exact ⟨hw.1, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem storePut_pads {st st' : Store} {img img' : StoreImg2} (h : StorePut st st' img img') :
    ConLecheX86.F2.Prove.F7.KPadsKept st st' img img' := by
  obtain ⟨hst, -, hw⟩ := h
  have hn : st'.nodes = st.nodes := by
    have e := congrArg Store.nodes hst
    exact e
  refine ConLecheX86.F2.Prove.F7.KPadsKept.of_cover fun (u : Nat) hoff => ?_
  rcases hw.2 u with hu | ⟨hs, -⟩ | ⟨g, hg, ⟨n, hgn⟩, hsm⟩
  · exact hu
  · exfalso
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some hv
    have hpos := Node.units_pos ent.node
    have h2 : u < u + ent.node.units := by lia
    exact hoff u ent (by rw [hn]; exact hent) ⟨Nat.le_refl _, h2⟩
  · exfalso
    obtain ⟨ent, hent, hen⟩ := ConLecheX86.Prove.Store.node?_eq_some hgn
    have hsm' : (Node.e n).small = false := by
      unfold Store.smallAt at hsm; rw [hgn] at hsm; exact hsm
    have h3 := ConLecheX86.Compose.Bridge.Kept.three_le_words_e n
    have hu6 : ent.node.units = 2 * (Node.e n).words := by
      rw [hen]; simp only [Node.units, hsm', Bool.false_eq_true, ite_false]
    have h1 : g ≤ u := by lia
    have h2 : u < g + ent.node.units := by lia
    exact hoff g ent (by rw [hn]; exact hent) ⟨h1, h2⟩

variable {V : ConLecheX86.F2.Prove.F7.KView} [XHost] {L2 : ConLecheX86.Model.Lim2}

/-! ## `kr_x_put` -/

omit [XHost] in
/-- The X-map after `kr_x_put` has the geometry it had. -/
theorem xAfter_geom (x : ConLecheX86.F2.Prove.Kept.XPut.Args) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.XPut.xAfter x img').mbase = x.t.mbase ∧
      (ConLecheX86.F2.Prove.Kept.XPut.xAfter x img').slots.length = x.t.slots.length ∧
      ((ConLecheX86.F2.Prove.Kept.XPut.xAfter x img').rbase, (ConLecheX86.F2.Prove.Kept.XPut.xAfter x img').base2) = (x.t.rbase, x.t.base2) ∧
      (ConLecheX86.F2.Prove.Kept.XPut.xAfter x img').recs.length = x.t.recs.length := by
  unfold ConLecheX86.F2.Prove.Kept.XPut.xAfter
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ConLecheX86.Compose.Bridge.Kept.putK_geom _ _ _ _

omit [XHost] in
/-- **T15's geometry is the one it had** after `kr_x_put`. -/
theorem lAfter_geom (x : ConLecheX86.F2.Prove.Kept.XPut.Args) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.XPut.lAfter x img').base = x.l.base ∧
      (ConLecheX86.F2.Prove.Kept.XPut.lAfter x img').ws.length = x.l.ws.length ∧
      (ConLecheX86.F2.Prove.Kept.XPut.lAfter x img').gen = x.l.gen := by
  unfold ConLecheX86.F2.Prove.Kept.XPut.lAfter
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · refine ⟨rfl, ?_, rfl⟩
      simp only [LImg.put, List.length_set]
    · exact ⟨rfl, rfl, rfl⟩

omit [XHost] in
/-- **`kr_x_put`'s post as a store step**. -/
theorem xPost_store {x : ConLecheX86.F2.Prove.Kept.XPut.Args} {st' : Store} {img' : StoreImg2}
    (hok : StoreImgOK2 x.fx.st x.fx.img) (hpost : ConLecheX86.F2.Prove.Kept.XPut.Post x st' img') :
    StorePut x.fx.st st' x.fx.img img' ∧ StoreImgOK2 st' img' := by
  unfold ConLecheX86.F2.Prove.Kept.XPut.Post at hpost
  split at hpost
  · obtain ⟨rfl, rfl⟩ := hpost; exact ⟨storePut_refl _ _, hok⟩
  · split at hpost
    · obtain ⟨hs, hok1, himg1, hw⟩ := hpost
      exact ⟨⟨ConLecheX86.Prove.Kept.Fresh.freshStore_res hs, himg1, putWords_of_freshW hw⟩, hok1⟩
    · obtain ⟨rfl, rfl⟩ := hpost; exact ⟨storePut_refl _ _, hok⟩

/-- The rest of the knot's memory at `kr_x_put`; `R` is the kept tables' rest without `S_LIT_RES`. -/
def putFrameX (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (φ : Nat) (R : SepProp) : SepProp :=
  F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗ R ∗ FuelCell S φ

/-- **The knot's memory at `kr_x_put`**: `kr_fresh`'s cells, the X-map and the tower, the area's
top, the rest. -/
theorem pre_putX (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (fx : FArgs) (hov : fx.ovl = F.ovl x.tv x.env) (R : SepProp)
    (hR : K.rest S B x.kept = (((S + 704#64) ↦₆₄ fx.lit) ∗ R)) (hlim : fx.lim = lim)
    (Rsp : BitVec 64) (hR72 : fx.lo.toNat + 72 ≤ Rsp.toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗
        memRegion fx.lo (Rsp.toNat - fx.lo.toNat)) =
      (((fCells B S fx x.img (Rsp - 56#64) ∗ (XCells S (K.xi x.kept) ∗ ConLecheX86.Prove.Kept.TowerCell S e ∗
          (LCells S (K.li x.kept) ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li x.kept).gen)))) ∗
        memRegion (Rsp - 72#64) (Rsp.toNat - (Rsp - 72#64).toNat)) ∗ putFrameX K F S B x φ R) := by
  unfold ConLecheX86.F2.Prove.F7.KCells KnotWords LimitCell fCells putFrameX
  rw [← sepConj_assoc (V.T.cells S x.tv), F.cells, K.cells, hR, emp_sepConj, area72 hR72, hov, hlim]
  simp only [LGCells]
  show _ = ((((_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ (_ ∗ ConLecheX86.Prove.F7.TowerCell S e ∗ (_ ∗ _))) ∗ _) ∗ _)
  ac_rfl

omit [XHost] in
theorem putUMF2_runK (L : Lim2) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) (s₀ : RState) :
    putUMF2 L fe e sl k v s₀ =
      match s₀.freshFor fe k with
      | some s' => .ok ((), s'.putUF2 L fe e sl k v)
      | none => .error .exhausted := by
  unfold putUMF2
  show StateT.bind (freshH fe k) (fun _ => modify fun s => s.putUF2 L fe e sl k v) s₀ = _
  unfold StateT.bind
  rw [ConLecheX86.Link.freshH_run]
  cases s₀.freshFor fe k <;> rfl

theorem xPutK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 72 ≤ np)
    (h : ConLecheX86.F2.Prove.Kept.XPut.xPutC.Meets 72 (Kraken.Labels.label! "kr_x_put")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xPutK V
      (fun fe e f h v => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e
        (ConLecheX86.Compose.Bridge.Kept.xSlot e f) h v) np).Meets 0 (Kraken.Labels.label! "kr_x_put") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨⟨hdi, hsi', hdx, hla, hlv⟩, hf4⟩, hrep, -, -, hslack, hneed⟩ := hargs
  obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
  obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
  obtain ⟨hne0, -, hcap, hl1, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
  obtain ⟨hvne0, -, -, -, hv32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlv
  obtain ⟨⟨hSA, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hwm, ⟨hwr, -⟩, -, -, hwl, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hneed' : y.lo.toNat + np ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hR72 : y.lo.toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat := by lia
  let fx : FArgs := ⟨y.σ.store, y.x.img, y.fe, F.ovl y.x.tv y.x.env, F.lit y.x.kept, y.lim, y.lo, y.a.h⟩
  have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
    ⟨hsok, ConLecheX86.Link.decodeE_isSome_of_view hsok.wf2.toWF (Option.get_mem hla), hfo, hfl0, hfl1,
      fun h0 => (envV_ovl_nil h0) ▸ hname, by show y.lo.toNat + 16 ≤ y.lim.toNat; unfold cStackSlack at hslack; lia⟩
  let xa : ConLecheX86.F2.Prove.Kept.XPut.Args :=
    ⟨fx, K.xi y.x.kept, y.e, y.a.h, y.a.f % 2 ^ 32, y.a.v, K.li y.x.kept, t.noMem.regs.rdx.toBitVec⟩
  have hargsC : ConLecheX86.F2.Prove.Kept.XPut.xPutC.args xa t.noMem :=
    ⟨hdi, rfl, hl1, hcap, by rw [hsi'], by rw [hdx]; exact Nat.mod_eq_of_lt hv32, hfok, hkr.x.ok,
      (K.lrel hkept).ok, rfl, hR72, fun h => by have h2 : y.a.f % 2 ^ 32 = 4 := h.2; lia⟩
  refine ⟨(xa, t.noMem.regs.rsp.toBitVec - 72#64), putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept), ?_,
    ⟨hargsC, ?_⟩,
    ⟨⟨by rw [h15, h14]; exact hSA, StackArea.below hstk hR72, hwm, hwr, hwl⟩, stackArea_top hstk hR72⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      ((fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx fx.img (t.noMem.regs.rsp.toBitVec - 56#64) ∗
        (XCells t.noMem.regs.r14.toBitVec (K.xi y.x.kept) ∗
          ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
            (LCells t.noMem.regs.r14.toBitVec (K.li y.x.kept) ∗
              ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen)))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept)
    rw [h14, h15, pre_putX K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR72]
    exact SepProp.entails_refl _
  · show (t.noMem.regs.rsp.toBitVec - 72#64).toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat
    generalize t.noMem.regs.rsp.toBitVec = R at hR72 ⊢
    have hr := R.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  · intro s
    show ((∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜ConLecheX86.F2.Prove.Kept.XPut.Post xa st' img'⌝ ∗
        (fCells t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec fx img' (t.noMem.regs.rsp.toBitVec - 56#64) ∗
          (XCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.XPut.xAfter xa img') ∗
            ConLecheX86.Prove.Kept.TowerCell t.noMem.regs.r14.toBitVec y.e ∗
              (LCells t.noMem.regs.r14.toBitVec (ConLecheX86.F2.Prove.Kept.XPut.lAfter xa img') ∗
                ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li y.x.kept).gen))))) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameX K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept) ⊢ _
    rw [h14, h15]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hpost => ?_
    obtain ⟨hsp, hsok'⟩ := xPost_store (x := xa) hsok hpost
    cases hk : XImg.xslot y.e (y.a.f % 2 ^ 32) with
    | none =>
      have hp := hpost
      unfold ConLecheX86.F2.Prove.Kept.XPut.Post at hp
      rw [show XImg.xslot xa.e xa.f = none from hk] at hp
      obtain ⟨rfl, rfl⟩ := hp
      have hxa : ConLecheX86.F2.Prove.Kept.XPut.xAfter xa fx.img = K.xi y.x.kept :=
        ConLecheX86.F2.Prove.Kept.XPut.xAfter_none (x := xa) (img' := fx.img) (show XImg.xslot xa.e xa.f = none from hk)
      have hlaf : ConLecheX86.F2.Prove.Kept.XPut.lAfter xa fx.img = K.li y.x.kept :=
        ConLecheX86.F2.Prove.Kept.XPut.lAfter_none (x := xa) (img' := fx.img) (show XImg.xslot xa.e xa.f = none from hk)
      refine Entails.sepExists_right () (Entails.sepExists_right y.σ
        (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
      refine Entails.pure_right ⟨?_, trivial, hrep, kgeom_refl _, ext_refl _, Nat.le_refl _,
        ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
      · show ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 y.fe y.e (ConLecheX86.Compose.Bridge.Kept.xSlot y.e y.a.f)
          y.a.h y.a.v y.σ = .ok ((), y.σ)
        have hs : ConLecheX86.Compose.Bridge.Kept.xSlot y.e y.a.f = .whnfCoreCheap := by
          unfold ConLecheX86.Compose.Bridge.Kept.xSlot; rw [hk]; rfl
        rw [hs]
        cases y.e <;> rfl
      · rw [hxa, hlaf,
          pre_putX K F y.S y.B y.x y.lim y.φ y.e fx rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR72,
          ← sepConj_assoc]
        exact SepProp.entails_refl _
    | some kk =>
      obtain ⟨s1, hf1, hst', hkr', hput⟩ :=
        ConLecheX86.F2.Prove.Kept.link_x_put (x := xa) hkr rfl hfok rfl hk ha32 hvne0 hv32 hpost
      have hs1 := freshFor_shape hf1
      have hst1 : s1.store = st' := by rw [← hst', putU_store]
      have hsp' : StorePut y.σ.store (s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v).store
          y.x.img img' := by
        rw [hst']; exact hsp
      have hext : y.σ.store.Ext s1.store := by rw [hst1]; exact ext_of_res hsp.1
      have hlive' := memoLive_put (L := L2) (K.live hkept) hf1 hext hlv y.e (slotOfF (y.a.f % 2 ^ 32))
      have hshape : PutShape y.σ (s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v) := by
        have := putU_shape L2 y.σ s1.store y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v
        rwa [← hs1] at this
      obtain ⟨g1, g2, g3, g4⟩ := xAfter_geom xa img'
      obtain ⟨gl1, gl2, gl3⟩ := lAfter_geom xa img'
      have hlocS1 : LocRel s1 (K.li y.x.kept) :=
        LocRel.of_eq (K.lrel hkept) (by rw [hs1]) (by rw [hs1]) (by rw [hs1])
      have hsid8 : kk < 8 := Nat.lt_trans (ConLecheX86.F2.Prove.Kept.XPut.xslot_lt hk) (by decide)
      have hqv : X86WP.Heap.fld (t.noMem.regs.rdx.toBitVec).toNat 0 32 = y.a.v := by
        show t.noMem.regs.rdx.toBitVec.toNat / 2 ^ 0 % 2 ^ 32 = y.a.v
        rw [Nat.pow_zero, Nat.div_one, hdx]
        exact Nat.mod_eq_of_lt hv32
      have hlrel' : LocRel (s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v)
          (ConLecheX86.F2.Prove.Kept.XPut.lAfter xa img') := by
        rw [hput]
        cases hn : ConLecheX86.F2.Prove.Kept.nres img'.us y.a.h with
        | false =>
          rw [if_neg (by simp [hn]),
            ConLecheX86.F2.Prove.Kept.XPut.lAfter_clear (x := xa) (img' := img') hk hn]
          obtain ⟨e1, e2, e3⟩ := putURaw_loc L2 s1 y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v
          exact LocRel.of_eq hlocS1 e1 e2 e3
        | true =>
          by_cases hz : fx.ovl = 0#64
          · rw [if_pos (by simp [hn]), if_neg (fun hne => hne hz),
              ConLecheX86.F2.Prove.Kept.XPut.lAfter_out (x := xa) (img' := img') hk hz]
            exact hlocS1
          · rw [if_pos (by simp [hn]), if_pos hz,
              ConLecheX86.F2.Prove.Kept.XPut.lAfter_lm (x := xa) (img' := img') hk hn hz]
            exact putL hlocS1 ha32 hsid8 hqv
      have hllS1 : LocLive s1 := LocLive.of_loc (K.llive hkept) (by rw [hs1]) hext
      have hllive' : LocLive (s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v) := by
        rw [hput]
        cases hn : ConLecheX86.F2.Prove.Kept.nres img'.us y.a.h with
        | false =>
          rw [if_neg (by simp [hn])]
          obtain ⟨e1, -, -⟩ := putURaw_loc L2 s1 y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v
          exact LocLive.of_loc hllS1 e1 (by rw [ConLecheX86.F2.Prove.Kept.M.putURaw2_store]; exact ext_refl _)
        | true =>
          by_cases hz : fx.ovl = 0#64
          · rw [if_pos (by simp [hn]), if_neg (fun hne => hne hz)]
            exact hllS1
          · rw [if_pos (by simp [hn]), if_pos hz]
            exact LocLive.putL hllS1 (LiveE.ext hext hlv)
      obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
        K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
          (by rw [putU_store]; exact ConLecheX86.Prove.View.RBase.freshFor hsok.wf2.toWF (K.rbase hkept) rfl rfl
                hfok.2.1 hf1)
          g1 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 gl1 gl2 rfl rfl rfl rfl
      have hsok'' : StoreImgOK2 (s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v).store img' := by
        rw [hst']; exact hsok'
      have hext' : y.σ.store.Ext (s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v).store := by
        rw [putU_store]; exact hext
      refine Entails.sepExists_right ()
        (Entails.sepExists_right (s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v)
        (Entails.sepExists_right ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
      refine Entails.pure_right ⟨?_, trivial,
        ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
        ⟨geom_of_put hsp, V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', Nat.le_refl _, storePut_pads hsp'⟩ ?_
      · show ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 y.fe y.e (ConLecheX86.Compose.Bridge.Kept.xSlot y.e y.a.f)
          y.a.h y.a.v y.σ = .ok ((), s1.putUF2 L2 y.fe y.e (slotOfF (y.a.f % 2 ^ 32)) y.a.h y.a.v)
        have hs : ConLecheX86.Compose.Bridge.Kept.xSlot y.e y.a.f = slotOfF (y.a.f % 2 ^ 32) := by
          unfold ConLecheX86.Compose.Bridge.Kept.xSlot; rw [hk]; rfl
        rw [hs, ConLecheX86.F2.Prove.F7.Infer.Entry.putKept_of_kept (xslot_kept' hk), putUMF2_runK]
        have : y.σ.freshFor y.fe y.a.h = some s1 := hf1
        rw [this]
      · rw [pre_putX K F y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ y.e fx rfl _
          ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR72, ← sepConj_assoc]
        unfold putFrameX
        dsimp only
        rw [hxi, hpi, hhi, hli, ht1, ht2, gl3]
        exact SepProp.entails_refl _

/-! ## `kr_type_put`, at the joined contract -/

/-! ## The image after the plain write -/

omit [XHost] in
/-- Two image updates of the unit list in a row are one. -/
theorem img_with_us_trans {a b : StoreImg2} (h : b = { a with us := b.us }) (u : List (BitVec 32)) :
    ({ b with us := u } : StoreImg2) = { a with us := u } :=
  (congrArg (fun z : StoreImg2 => ({ z with us := u } : StoreImg2)) h).trans rfl

omit [XHost] in
/-- **The plain write `wImg` is a put's change** (unit `h + 4` of a node that is not 12 bytes; nothing for a
12-byte node, whose T1 goes to T1M), over a put `us → img.us` already made at the store `st`, with the image `img`
of the store `st1` that has the same nodes. -/
theorem wImg_putWords {x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ} {st st1 : Store} {us : List (BitVec 32)}
    {img : StoreImg2} (hw : PutWords st us img.us) (hok : StoreImgOK2 st1 img) (hE1 : IsE st1 x.h)
    (hE : IsE st x.h) (hsm : st1.smallAt x.h = st.smallAt x.h) :
    PutWords st us (ConLecheX86.F2.Prove.Kept.TypePut.wImg x img).us ∧
      StoreImgOK2 st1 (ConLecheX86.F2.Prove.Kept.TypePut.wImg x img) ∧
      ConLecheX86.F2.Prove.Kept.TypePut.wImg x img =
        { img with us := (ConLecheX86.F2.Prove.Kept.TypePut.wImg x img).us } := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.wImg
  cases hs : ConLecheX86.F2.Prove.Kept.smallU img.us x.h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs1 : st1.smallAt x.h = false := by
      rw [← ConLecheX86.F2.Prove.Kept.smallU_eq hok hE1]; exact hs
    have hs0 : st.smallAt x.h = false := by rw [← hsm]; exact hs1
    exact ⟨putWords_putT1 hw hE hs0 _, ConLecheX86.F2.Compose.Bridge.Kept.StoreImgOK.putT1 hok hE1 hs1 _, trivial⟩
  · exact ⟨hw, hok, rfl⟩

omit [XHost] in
/-- **`kr_type_put`'s post at the joined contract as a store step**. The eager arm is `kr_x_put`'s own, by
`xPost_store` at `TypePut.xargs`; the two plain arms are the write `wImg` (unit `h + 4`, or nothing in the arena
for a 12-byte node), after `kr_fresh` on the arm whose R bit was set. -/
theorem typePostJ_store {x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ} {st' : Store} {img' : StoreImg2}
    (hok : StoreImgOK2 x.fx.st x.fx.img) (hE : IsE x.fx.st x.h)
    (hpost : ConLecheX86.F2.Prove.Kept.TypePut.PostJ x st' img') :
    StorePut x.fx.st st' x.fx.img img' ∧ StoreImgOK2 st' img' := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.PostJ at hpost
  split at hpost
  · exact xPost_store (x := ConLecheX86.F2.Prove.Kept.TypePut.xargs x) hok hpost
  · split at hpost
    · obtain ⟨img1, hs, hok1, ⟨himg1, hw⟩, rfl⟩ := hpost
      have hst := ConLecheX86.Prove.Kept.Fresh.freshStore_res hs
      have hE' : IsE st' x.h := (isE_res hst).2 hE
      have hsm : st'.smallAt x.h = x.fx.st.smallAt x.h :=
        (congrArg (fun z : Store => z.smallAt x.h) hst).trans rfl
      split
      · exact ⟨⟨hst, himg1, putWords_of_freshW hw⟩, hok1⟩
      · obtain ⟨hpw, hok2, heq⟩ := wImg_putWords (x := x) (putWords_of_freshW hw) hok1 hE' hE hsm
        exact ⟨⟨hst, heq.trans (img_with_us_trans himg1 _), hpw⟩, hok2⟩
    · obtain ⟨rfl, rfl⟩ := hpost
      obtain ⟨hpw, hok2, heq⟩ := wImg_putWords (x := x) (putWords_refl _ _) hok hE hE rfl
      exact ⟨⟨rfl, heq, hpw⟩, hok2⟩

omit [XHost] in
/-- The X-map after the joined put has the geometry it had: `kr_x_put`'s on the eager arm, the identity on the
plain one. -/
theorem xAfterJ_geom (x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ x img').mbase = x.xt.mbase ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ x img').slots.length = x.xt.slots.length ∧
      ((ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ x img').rbase, (ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ x img').base2) = (x.xt.rbase, x.xt.base2) ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ x img').recs.length = x.xt.recs.length := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ
  split
  · exact xAfter_geom (ConLecheX86.F2.Prove.Kept.TypePut.xargs x) img'
  · exact ⟨rfl, rfl, rfl, rfl⟩

omit [XHost] in
/-- T15 after the joined put keeps its base, its length and its generation. -/
theorem lAfterJ_geom (x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ) (img' : StoreImg2) :
    (ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ x img').base = x.l.base ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ x img').ws.length = x.l.ws.length ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ x img').gen = x.l.gen := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ
  split
  · exact lAfter_geom (ConLecheX86.F2.Prove.Kept.TypePut.xargs x) img'
  · split
    · refine ⟨rfl, ?_, rfl⟩
      simp only [LImg.put, List.length_set]
    · exact ⟨rfl, rfl, rfl⟩

omit [XHost] in
theorem mAfterJ_geom (x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ) (img' : StoreImg2) :
    ((ConLecheX86.F2.Prove.Kept.TypePut.mAfterJ x img').base, (ConLecheX86.F2.Prove.Kept.TypePut.mAfterJ x img').bbase) =
        (x.m.base, x.m.bbase) ∧
      (ConLecheX86.F2.Prove.Kept.TypePut.mAfterJ x img').lg = x.m.lg := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.mAfterJ
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · unfold ConLecheX86.F2.Prove.Kept.sidePut
        split
        · exact ⟨rfl, rfl⟩
        · split
          · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

omit [XHost] in
/-- Plain tower, the R bit clear after `kr_fresh`: no phase write, T15 is the image it was. -/
theorem lAfterJ_clear {x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ} {img' : StoreImg2} (he : x.e = false)
    (hn : ConLecheX86.F2.Prove.Kept.nres img'.us x.h = false) :
    ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ x img' = x.l := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ
  rw [if_neg (by rw [he]; decide), if_neg (fun hc => by rw [hn] at hc; exact Bool.noConfusion hc.1)]

omit [XHost] in
/-- Plain tower, outside a phase (`S_OVL_N = 0`): `lm_put` is not reached, T15 unchanged. -/
theorem lAfterJ_out {x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ} {img' : StoreImg2} (he : x.e = false)
    (hz : x.fx.ovl = 0#64) : ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ x img' = x.l := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ
  rw [if_neg (by rw [he]; decide), if_neg (fun hc => hc.2 hz)]

omit [XHost] in
/-- Plain tower inside a phase, R bit still set: the write `kr_type_put` makes by its tail jump to `lm_put`, at
`sid = 6`, of the whole `rdx` (`BitVec.ofNat 64 x.v`). -/
theorem lAfterJ_lm {x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ} {img' : StoreImg2} (he : x.e = false)
    (hn : ConLecheX86.F2.Prove.Kept.nres img'.us x.h = true) (hz : ¬ x.fx.ovl = 0#64) :
    ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ x img' = x.l.put (Slot.infer.sid x.e) x.h (BitVec.ofNat 64 x.v) := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ
  rw [if_neg (by rw [he]; decide), if_pos ⟨hn, hz⟩, he]
  rfl

omit [XHost] in
/-- Eager tower: the tail jump to `kr_x_put` at memo `3`, so T15 after is that call's own. -/
theorem lAfterJ_eager {x : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ} {img' : StoreImg2} (he : x.e = true) :
    ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ x img' =
      ConLecheX86.F2.Prove.Kept.XPut.lAfter (ConLecheX86.F2.Prove.Kept.TypePut.xargs x) img' := by
  unfold ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ
  rw [if_pos (by rw [he])]

/-! ## The knot's memory at `kr_type_put` -/

/-- The rest of the knot's memory at `kr_type_put`: as `putFrameX`, without T1M's cells, which are
`kr_type_put`'s own (`cellsJ`); `R` is the kept tables' rest without `S_LIT_RES`. -/
def putFrameJ (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (φ : Nat) (R : SepProp) : SepProp :=
  F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ T2MCells S (K.t2m x.kept) ∗ R ∗ FuelCell S φ

/-- **The knot's memory at `kr_type_put`**: `kr_type_put`'s cells (`cellsJ`: `kr_fresh`'s, the X-map, the
tower, T15 with its generation word, T1M), the area's top, the rest. -/
theorem pre_putJ (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (xa : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ) (hov : xa.fx.ovl = F.ovl x.tv x.env)
    (R : SepProp) (hR : K.rest S B x.kept = (((S + 704#64) ↦₆₄ xa.fx.lit) ∗ R)) (hlim : xa.fx.lim = lim)
    (Rsp : BitVec 64) (hR72 : xa.fx.lo.toNat + 72 ≤ Rsp.toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ xa.e ∗ emp ∗
        memRegion xa.fx.lo (Rsp.toNat - xa.fx.lo.toNat)) =
      ((ConLecheX86.F2.Prove.Kept.TypePut.cellsJ B S xa (K.xi x.kept) x.img (K.li x.kept) (K.t1m x.kept) Rsp ∗
        memRegion (Rsp - 72#64) (Rsp.toNat - (Rsp - 72#64).toNat)) ∗ putFrameJ K F S B x φ R) := by
  unfold ConLecheX86.F2.Prove.F7.KCells KnotWords LimitCell ConLecheX86.F2.Prove.Kept.TypePut.cellsJ fCells
    putFrameJ
  rw [← sepConj_assoc (V.T.cells S x.tv), F.cells, K.cells, hR, emp_sepConj, area72 hR72, hov, hlim]
  simp only [LGCells]
  show _ = (((((_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ (_ ∗ ConLecheX86.Prove.F7.TowerCell S xa.e ∗ (_ ∗ _))) ∗ _) ∗ _) ∗ _)
  ac_rfl

/-! ## The model's put -/

theorem typePutK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (L : PutLaws V) {np : Nat} (hn : 72 ≤ np)
    (h : ConLecheX86.F2.Prove.Kept.TypePut.typePutCJ.Meets 72 (Kraken.Labels.label! "kr_type_put")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typePutK V
      (fun fe e => ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 fe e .infer) np).Meets 0
      (Kraken.Labels.label! "kr_type_put") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi', hla, hlb⟩, hrep, -, -, hslack, hneed⟩ := hargs
  obtain ⟨hsok, htok, henv, hhok, hkept⟩ := id hrep
  obtain ⟨hfo, hname⟩ := F.ok hsok htok henv
  obtain ⟨hfl0, hfl1⟩ := F.litOK hsok hkept
  obtain ⟨hne0, hlen3, hcap, -, ha32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hla
  obtain ⟨hbne0, -, -, -, hb32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsok hlb
  obtain ⟨⟨hSA, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hwm, ⟨hwr, -⟩, -, -, hwl, hsa1, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hneed' : y.lo.toNat + np ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hR72 : y.lo.toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat := by lia
  let fx : FArgs := ⟨y.σ.store, y.x.img, y.fe, F.ovl y.x.tv y.x.env, F.lit y.x.kept, y.lim, y.lo, y.a.a⟩
  have hfok : ConLecheX86.F2.Prove.Kept.TypePut.FreshOK fx :=
    ⟨hsok, ConLecheX86.Link.decodeE_isSome_of_view hsok.wf2.toWF (Option.get_mem hla), hfo, hfl0, hfl1,
      fun h0 => (envV_ovl_nil h0) ▸ hname, by show y.lo.toNat + 16 ≤ y.lim.toNat; unfold cStackSlack at hslack; lia⟩
  have hl2 : (y.a.a : Nat) + 2 < y.x.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlen3
  let xa : ConLecheX86.F2.Prove.Kept.TypePut.ArgsJ :=
    ⟨fx, K.xi y.x.kept, y.e, y.a.a, y.a.b, K.li y.x.kept, K.t1m y.x.kept⟩
  have hargsC : ConLecheX86.F2.Prove.Kept.TypePut.typePutCJ.args xa t.noMem :=
    ⟨hdi, rfl, hl2, hcap, by rw [hsi']; exact Nat.mod_eq_of_lt hb32, hfok, hkr.x.ok, (K.lrel hkept).ok,
      hkr.t12.t1ok, hR72⟩
  have hsacc : T1Wr t.noMem.regs.r15.toBitVec (K.t1m y.x.kept) := by
    rw [h15]; exact hsa1.wr hkr.t12.side1.ok
  refine ⟨(xa, t.noMem.regs.rsp.toBitVec - 72#64), putFrameJ K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept), ?_,
    ⟨hargsC, ?_⟩,
    ⟨⟨by rw [h15, h14]; exact hSA, StackArea.below hstk hR72, hwm, hwr, hwl, hsacc⟩, stackArea_top hstk hR72⟩, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (ConLecheX86.F2.Prove.Kept.TypePut.cellsJ t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec xa
          (K.xi y.x.kept) y.x.img (K.li y.x.kept) (K.t1m y.x.kept) t.noMem.regs.rsp.toBitVec ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameJ K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept)
    rw [h14, h15, pre_putJ K F y.S y.B y.x y.lim y.φ xa rfl _ (F.litCells y.S y.B y.x.kept) rfl _ hR72]
    exact SepProp.entails_refl _
  · show (t.noMem.regs.rsp.toBitVec - 72#64).toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat
    generalize t.noMem.regs.rsp.toBitVec = R at hR72 ⊢
    have hr := R.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  · intro s
    show ((∃∗ st' : Store, ∃∗ img' : StoreImg2, ⌜ConLecheX86.F2.Prove.Kept.TypePut.PostJ xa st' img'⌝ ∗
        ConLecheX86.F2.Prove.Kept.TypePut.cellsJ t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec xa
          (ConLecheX86.F2.Prove.Kept.TypePut.xAfterJ xa img') img'
          (ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ xa img') (ConLecheX86.F2.Prove.Kept.TypePut.mAfterJ xa img')
          t.noMem.regs.rsp.toBitVec) ∗
        memRegion (t.noMem.regs.rsp.toBitVec - 72#64)
          (t.noMem.regs.rsp.toBitVec.toNat - (t.noMem.regs.rsp.toBitVec - 72#64).toNat)) ∗
        putFrameJ K F y.S y.B y.x y.φ (F.krest y.S y.B y.x.kept) ⊢ _
    rw [h14, h15]
    simp only [sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hpost => ?_
    obtain ⟨hsp, hsok'⟩ := typePostJ_store (x := xa) hsok (live_isE hla) hpost
    obtain ⟨s1, hf1, hst', hkr', hput⟩ :=
      ConLecheX86.F2.Prove.Kept.link_type_put (x := xa) hkr rfl hfok rfl ha32 hbne0 hb32 hpost
    have hs1 := freshFor_shape hf1
    have hst1 : s1.store = st' := by rw [← hst', putU_store]
    have hsp' : StorePut y.σ.store (s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b).store y.x.img img' := by
      rw [hst']; exact hsp
    have hext : y.σ.store.Ext s1.store := by rw [hst1]; exact ext_of_res hsp.1
    have hlive' := memoLive_put (L := L2) (K.live hkept) hf1 hext hlb y.e .infer
    have hshape : PutShape y.σ (s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b) := by
      have := putU_shape L2 y.σ s1.store y.fe y.e .infer y.a.a y.a.b
      rwa [← hs1] at this
    obtain ⟨g1, g2, g3, g4⟩ := xAfterJ_geom xa img'
    obtain ⟨gl1, gl2, gl3⟩ := lAfterJ_geom xa img'
    obtain ⟨gm1, gm2⟩ := mAfterJ_geom xa img'
    have hlocS1 : LocRel s1 (K.li y.x.kept) :=
      LocRel.of_eq (K.lrel hkept) (by rw [hs1]) (by rw [hs1]) (by rw [hs1])
    have hllS1 : LocLive s1 := LocLive.of_loc (K.llive hkept) (by rw [hs1]) hext
    have hqv : X86WP.Heap.fld (BitVec.ofNat 64 y.a.b : BitVec 64).toNat 0 32 = y.a.b := by
      show (BitVec.ofNat 64 y.a.b : BitVec 64).toNat / 2 ^ 0 % 2 ^ 32 = y.a.b
      rw [Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hb32 (by decide : (2 : Nat) ^ 32 < 2 ^ 64)),
        Nat.mod_eq_of_lt hb32]
    have hlrel' : LocRel (s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b)
        (ConLecheX86.F2.Prove.Kept.TypePut.lAfterJ xa img') := by
      rw [hput]
      cases he : y.e with
      | false =>
        cases hn : ConLecheX86.F2.Prove.Kept.nres img'.us y.a.a with
        | false =>
          rw [if_neg (by simp [hn]), lAfterJ_clear (x := xa) (img' := img') he hn]
          obtain ⟨e1, e2, e3⟩ := putURaw_loc L2 s1 y.e .infer y.a.a y.a.b
          exact LocRel.of_eq hlocS1 e1 e2 e3
        | true =>
          by_cases hz : fx.ovl = 0#64
          · rw [if_pos (by simp [hn]), if_neg (fun hne => hne hz),
              lAfterJ_out (x := xa) (img' := img') he hz]
            exact hlocS1
          · rw [if_pos (by simp [hn]), if_pos hz,
              lAfterJ_lm (x := xa) (img' := img') he hn hz]
            exact putL hlocS1 ha32 (show Slot.infer.sid y.e < 8 by rw [he]; decide) hqv
      | true =>
        have hk4 : XImg.xslot (ConLecheX86.F2.Prove.Kept.TypePut.xargs xa).e
            (ConLecheX86.F2.Prove.Kept.TypePut.xargs xa).f = some (Slot.infer.sid y.e) := by
          show XImg.xslot y.e 3 = some (Slot.sid y.e Slot.infer)
          rw [he]; rfl
        rw [lAfterJ_eager (x := xa) (img' := img') he]
        cases hn : ConLecheX86.F2.Prove.Kept.nres img'.us y.a.a with
        | false =>
          rw [if_neg (by simp [hn]),
            ConLecheX86.F2.Prove.Kept.XPut.lAfter_clear (x := ConLecheX86.F2.Prove.Kept.TypePut.xargs xa)
              (img' := img') hk4 hn]
          obtain ⟨e1, e2, e3⟩ := putURaw_loc L2 s1 y.e .infer y.a.a y.a.b
          exact LocRel.of_eq hlocS1 e1 e2 e3
        | true =>
          by_cases hz : fx.ovl = 0#64
          · rw [if_pos (by simp [hn]), if_neg (fun hne => hne hz),
              ConLecheX86.F2.Prove.Kept.XPut.lAfter_out (x := ConLecheX86.F2.Prove.Kept.TypePut.xargs xa)
                (img' := img') hk4 hz]
            exact hlocS1
          · rw [if_pos (by simp [hn]), if_pos hz,
              ConLecheX86.F2.Prove.Kept.XPut.lAfter_lm (x := ConLecheX86.F2.Prove.Kept.TypePut.xargs xa)
                (img' := img') hk4 hn hz]
            exact putL hlocS1 ha32 (show Slot.infer.sid y.e < 8 by rw [he]; decide) hqv
    have hllive' : LocLive (s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b) := by
      rw [hput]
      cases hn : ConLecheX86.F2.Prove.Kept.nres img'.us y.a.a with
      | false =>
        rw [if_neg (by simp [hn])]
        obtain ⟨e1, -, -⟩ := putURaw_loc L2 s1 y.e .infer y.a.a y.a.b
        exact LocLive.of_loc hllS1 e1
          (by rw [ConLecheX86.F2.Prove.Kept.M.putURaw2_store]; exact ext_refl _)
      | true =>
        by_cases hz : fx.ovl = 0#64
        · rw [if_pos (by simp [hn]), if_neg (fun hne => hne hz)]
          exact hllS1
        · rw [if_pos (by simp [hn]), if_pos hz]
          exact LocLive.putL hllS1 (LiveE.ext hext hlb)
    obtain ⟨k', hk'ok, hgeom, hxi, hpi, hhi, hli, ht1, ht2, hrest⟩ :=
      K.back hkept hsok ⟨hsp', hshape⟩ hkr' hlrel' hlive' hllive'
        (by
          rw [putU_store]
          exact ConLecheX86.Prove.View.RBase.freshFor hsok.wf2.toWF (K.rbase hkept) rfl rfl hfok.2.1 hf1)
        g1 g2 g3 g4 rfl rfl rfl rfl (K.hbound hkept).1 gl1 gl2 gm1 gm2 rfl rfl
    have hsok'' : StoreImgOK2 (s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b).store img' := by
      rw [hst']; exact hsok'
    have hext' : y.σ.store.Ext (s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b).store := by
      rw [putU_store]; exact hext
    refine Entails.sepExists_right () (Entails.sepExists_right (s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b)
      (Entails.sepExists_right ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨?_, trivial,
      ⟨hsok'', L.t_put htok hsok hsok'' hsp', L.env_put henv hsok hsok'' hsp', V.h_step hhok hext', hk'ok⟩,
      ⟨geom_of_put hsp, V.tGeom_refl _, rfl, rfl, hgeom⟩, hext', Nat.le_refl _, storePut_pads hsp'⟩ ?_
    · show ConLecheX86.F2.Prove.F7.Infer.Entry.putKept L2 y.fe y.e .infer y.a.a y.a.b y.σ =
        .ok ((), s1.putUF2 L2 y.fe y.e .infer y.a.a y.a.b)
      rw [ConLecheX86.F2.Prove.F7.Infer.Entry.putKept_of_kept rfl, putUMF2_runK]
      have : y.σ.freshFor y.fe y.a.a = some s1 := hf1
      rw [this]
    · rw [pre_putJ K F y.S y.B ⟨img', y.x.tv, y.x.env, k', y.x.hs⟩ y.lim y.φ xa rfl _
        ((hrest y.S y.B).trans (F.litCells y.S y.B y.x.kept)) rfl _ hR72, ← sepConj_assoc]
      unfold putFrameJ
      dsimp only
      rw [hxi, hpi, hhi, hli, ht1, ht2]
      exact SepProp.entails_refl _

end ConLecheX86.F2.Compose.Bridge.Kept

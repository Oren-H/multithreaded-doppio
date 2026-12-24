import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptWholeView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Blk.InstallView
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.Prove.View.Whole
import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Compose.Bridge.KeptLbv
import ConLecheX86.Prove.View.LitView
import ConLecheX86.Compose.Bridge.Ovl
import ConLecheX86.Tactic.XentU2
import X86WP.Mech.Conseq
import X86WP.Heap.Extra

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf

namespace ConLecheX86.F2.Compose.Bridge

/-! ## The model: the lookup facts at the new view -/

theorem ovl_findH_none_of_mem {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : F2.Prove.Env.EnvRep st V img e) {c : CInfoH} (hc : c ∈ V.ovl) :
    V.base.findH st c.cv.name = none := by
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem (List.mem_reverse.mpr hc)
  have hrec := hr.ovl j c (by rw [List.getElem?_eq_getElem hj, hjc])
  have hn : j < e.n := by rw [← hr.ovl_len]; simpa using hj
  obtain ⟨-, hnw, v, hv⟩ := hr.fresh j hn
  have hname : ConLecheX86.Prove.Env.entName e j = c.cv.name := hrec.2.1
  rw [hname] at hnw hv
  have hd := ((hr.word c.cv.name v hv).1).mpr hnw
  unfold EnvT.findH
  rw [hd]

/-- No prefix table names a handle the prefix does not declare. -/
theorem ovl_findTable_none {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : F2.Prove.Env.EnvRep st V img e) {T : Handle} (hT : V.base.findH st T = none) :
    V.base.tables.toList.reverse.find? (fun tb => tb.structName == T) = none := by
  rw [List.find?_eq_none]
  intro tb htb hp
  have hm : tb ∈ V.base.tables.toList := List.mem_reverse.mp htb
  rw [hr.tables] at hm
  obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hm
  unfold ConLecheX86.Prove.Env.tableOfK at hk
  split at hk
  · rename_i c o hc ho
    split at hk
    · cases hk
      have hname : c.cv.name = T := by simpa [ConLecheX86.Prove.Env.tableAt] using hp
      have hd := hr.own_decl k c hc
      rw [hname] at hd
      unfold EnvT.findH at hT
      rw [hd] at hT
      have hT' : V.base.consts[k]? = none := hT
      rw [hc] at hT'
      exact absurd hT' (by simp)
    · exact absurd hk (by simp)
  · exact absurd hk (by simp)

/-- A push leaves the table lookup as it was when the pushed name is no prefix name. -/
theorem ovl_findTableV_push {st : Store} {fe : EnvV} {c : CInfoH} {img : StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg} (hr : F2.Prove.Env.EnvRep st fe img e)
    (hf : fe.base.findH st c.cv.name = none) (T : Handle) :
    (fe.pushOvl c).findTableV st T = fe.findTableV st T := by
  cases hb : (c.cv.name == T)
  · have hv : (fe.pushOvl c).findV st T = fe.findV st T := by
      simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, hb]
    unfold EnvV.findTableV
    rw [hv]
    rfl
  · have hT : c.cv.name = T := by simpa using hb
    subst hT
    have hn := ovl_findTable_none hr hf
    unfold EnvV.findTableV
    rw [show (fe.pushOvl c).base = fe.base from rfl, hn]
    simp only [ite_self]

/-- **A push keeps the lookup facts** when the pushed constant holds `PushOK` and its name is no prefix name. -/
theorem ovl_lookupOK_push {st : Store} {fe : EnvV} {c : CInfoH} {img : StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg} (h : G2.LookupOK st fe) (hr : F2.Prove.Env.EnvRep st fe img e)
    (hf : fe.base.findH st c.cv.name = none) (hc : G2.PushOK st c) : G2.LookupOK st (fe.pushOvl c) where
  names := ConLecheX86.Compose.Bridge.ovl_found_push (P := CNames st) h.names hc.1
  types := ConLecheX86.Compose.Bridge.ovl_found_push (P := fun c => (st.decodeE c.cv.type).isSome = true) h.types hc.2.1
  tctors := fun T tb ht => h.tctors T tb (by rw [← ovl_findTableV_push hr hf]; exact ht)
  lives := ConLecheX86.Compose.Bridge.ovl_found_push (P := ConstLive st) h.lives hc.2.2.1
  tbodies := fun T tb ht => h.tbodies T tb (by rw [← ovl_findTableV_push hr hf]; exact ht)
  decs := ConLecheX86.Compose.Bridge.ovl_found_push (P := ConstDecs st) h.decs hc.2.2.2

/-- Where a view `fe0` finds a constant at a later store `st1`, when the view `fe1` at `st1` is `fe0` with records
pushed in front: by `fe0`'s overlay (then also at the earlier store `st0`), or by the prefix (then also `fe1` finds
it: no overlay name is a prefix name). -/
theorem ovl_popped_find {st0 st1 : Store} {fe0 fe1 : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : F2.Prove.Env.EnvRep st1 fe1 img e) (hb : fe1.base = fe0.base) (new : List CInfoH)
    (hov : fe1.ovl = new ++ fe0.ovl) {n : Handle} {c : CInfoH} (hf : fe0.findV st1 n = some c) :
    fe0.findV st0 n = some c ∨ fe1.findV st1 n = some c := by
  cases ho : fe0.ovl.find? (fun c => c.cv.name == n) with
  | some c0 =>
    left
    unfold EnvV.findV at hf ⊢
    rw [ho] at hf ⊢
    exact hf
  | none =>
    right
    have hf' : fe0.base.findH st1 n = some c := by
      unfold EnvV.findV at hf; rw [ho] at hf; exact hf
    have hnew : new.find? (fun c => c.cv.name == n) = none := by
      cases hn : new.find? (fun c => c.cv.name == n) with
      | none => rfl
      | some c' =>
        exfalso
        have hm : c' ∈ fe1.ovl := by rw [hov]; exact List.mem_append_left _ (List.mem_of_find?_eq_some hn)
        have hname : c'.cv.name = n := by simpa using List.find?_some hn
        have hz := ovl_findH_none_of_mem hr hm
        rw [hname, hb, hf'] at hz
        exact absurd hz (by simp)
    unfold EnvV.findV
    rw [hov, List.find?_append, hnew, ho, hb]
    exact hf'

/-- **The caller's fact for a pop** (`ovlPopToICN`'s `LookupOK`) when the pop goes back to an earlier view `fe0`
(the view `fe1` at the pop is `fe0` with records pushed in front, over the same prefix): from `fe0`'s lookup facts at
an earlier store `st0`, the store's growth, and the lookup facts and `EnvRep` of `fe1` at the pop (all in `KRep`). -/
theorem ovl_lookupOK_popped {st0 st1 : Store} {fe0 fe1 : EnvV} {img : StoreImg2}
    {e : ConLecheX86.Prove.Env.EnvImg} (h0 : G2.LookupOK st0 fe0) (hx : st0.Ext st1) (h1 : G2.LookupOK st1 fe1)
    (hr : F2.Prove.Env.EnvRep st1 fe1 img e) (hb : fe1.base = fe0.base) (new : List CInfoH)
    (hov : fe1.ovl = new ++ fe0.ovl) : G2.LookupOK st1 fe0 where
  names := fun n c hf => (ovl_popped_find (st0 := st0) hr hb new hov hf).elim
    (fun h => CNames.ext hx (h0.names n c h)) (fun h => h1.names n c h)
  types := fun n c hf => (ovl_popped_find (st0 := st0) hr hb new hov hf).elim
    (fun h => isSome_decodeE_of_ext hx (h0.types n c h)) (fun h => h1.types n c h)
  lives := fun n c hf => (ovl_popped_find (st0 := st0) hr hb new hov hf).elim
    (fun h => ConstLive.ext hx (h0.lives n c h)) (fun h => h1.lives n c h)
  decs := fun n c hf => (ovl_popped_find (st0 := st0) hr hb new hov hf).elim
    (fun h => ConstDecs.ext hx (h0.decs n c h)) (fun h => h1.decs n c h)
  tctors := fun T tb ht => by
    unfold EnvV.findTableV at ht
    split at ht
    · rename_i hs
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      rcases ovl_popped_find (st0 := st0) hr hb new hov hc with h | h
      · refine IsNameN.ext hx (h0.tctors T tb ?_)
        unfold EnvV.findTableV
        simp only [h, Option.isSome_some, ↓reduceIte]
        exact ht
      · refine h1.tctors T tb ?_
        unfold EnvV.findTableV
        simp only [h, hb, Option.isSome_some, ↓reduceIte]
        exact ht
    · exact absurd ht (by simp)
  tbodies := fun T tb ht => by
    unfold EnvV.findTableV at ht
    split at ht
    · rename_i hs
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      rcases ovl_popped_find (st0 := st0) hr hb new hov hc with h | h
      · intro bd hbd
        refine isSome_decodeE_of_ext hx (h0.tbodies T tb ?_ bd hbd)
        unfold EnvV.findTableV
        simp only [h, Option.isSome_some, ↓reduceIte]
        exact ht
      · refine h1.tbodies T tb ?_
        unfold EnvV.findTableV
        simp only [h, hb, Option.isSome_some, ↓reduceIte]
        exact ht
    · exact absurd ht (by simp)

structure OvlLaws [XHost] (L2 : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) : Prop where
  hOK : ∀ {fe fe' : EnvV} {st : Store} {hs : List (BitVec 32)}, fe'.base = fe.base → fe'.wk = fe.wk →
    W.hOK fe st hs → W.hOK fe' st hs
  keptOK : ∀ {fe fe' : EnvV} {img : StoreImg2} {k : W.Kept} {σ : RState}, fe'.base = fe.base → fe'.wk = fe.wk →
    fe'.ovl.length = fe.ovl.length → W.keptOK fe img k σ → W.keptOK fe' img k σ
  kept : Nonempty (ConLecheX86.F2.Compose.Bridge.Kept.KeptKRel L2 W)

/-- The cells of the pairs' second home without its room and its number. -/
def homeRest (S : BitVec 64) (h : ConLecheX86.F2.Prove.Kept.PairHome.HImg) : SepProp := ((S + 3864#64) ↦₆₄ h.base) ∗ (h.base ↦₆₄* h.ws)

/-- The room's and the number's words apart. -/
theorem homeCells_eq (S : BitVec 64) (h : ConLecheX86.F2.Prove.Kept.PairHome.HImg) : ConLecheX86.F2.Prove.Kept.PairHome.HCells S h =
    (((S + 3856#64) ↦₃₂ BitVec.ofNat 32 h.room) ∗ ((S + 3860#64) ↦₃₂ BitVec.ofNat 32 h.num) ∗ homeRest S h) := rfl

/-- The same behind a rise of the number: the room is its bound. -/
theorem homeCells_rise (S : BitVec 64) (h : ConLecheX86.F2.Prove.Kept.PairHome.HImg) : ConLecheX86.F2.Prove.Kept.PairHome.HCells S (ConLecheX86.Prove.Kept.riseH h) =
    (((S + 3856#64) ↦₃₂ BitVec.ofNat 32 ConLecheX86.F2.Prove.Kept.PairHome.hBound) ∗ ((S + 3860#64) ↦₃₂ BitVec.ofNat 32 (h.num + 1)) ∗ homeRest S h) := rfl

section Bridges

variable [XHost]

theorem ovlPushIC_of_ovlPushC (L2 : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (hW : OvlLaws L2 W) (CR : ConLecheX86.Prove.Env.EnvImg → BitVec 64 → CInfoH → Prop)
    (hCR : ∀ e r c, CR e r c →
      ∃ o, r = e.rb + BitVec.ofNat 64 (8 * o) ∧ ConLecheX86.Prove.Env.CRecOK e.rws e.rt o c) (nd : Nat)
    (h : F2.Prove.Env.ovlPushC.Meets 0 (Kraken.Labels.label! "ovl_push")) :
    (ConLecheX86.F2.Prove.F11.G2.ovlPushICN ⟨ConLecheX86.F2.Prove.F7.KView.withEnv W, K, I, hI, hN⟩ CR nd).Meets 0 (Kraken.Labels.label! "ovl_push") := by
  obtain ⟨KK⟩ := hW.kept
  have hbg : ∀ s : RState, I.bumpGen s = { s with lgen := s.lgen + 1 } := fun _ => by rw [hI]; rfl
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hrdi, hname, hpush⟩, hrep, hφ, hslack, hneed, hroom⟩, hcr⟩ := hargs
  obtain ⟨o, hro, hcrec⟩ := hCR _ _ _ hcr
  obtain ⟨hka, hra, -, hsa⟩ := hacc
  obtain ⟨hsok, htok, ⟨henv, hnames, htypes, htctors, hlives, htbodies, hdecs, hflags, hwkN, hdec, hdw, hfx,
      hov⟩,
    hhok, hkok⟩ := hrep
  obtain ⟨hsacc, htacc, heacc, hhacc, hkacc⟩ := hka
  refine ⟨⟨y.σ.store, y.fe, y.x.img, y.x.env, y.a.c, o, y.φ, (KK.li y.x.kept).gen, (KK.hi y.x.kept).room, (KK.hi y.x.kept).num, KK.lenW y.x.kept⟩,
    W.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.Prove.Kept.XCells y.S (KK.xi y.x.kept) ∗ ConLecheX86.Prove.Kept.PairCells y.S (KK.pi y.x.kept) ∗ homeRest y.S (KK.hi y.x.kept) ∗
        ConLecheX86.Prove.Kept.LCells y.S (KK.li y.x.kept) ∗ ConLecheX86.Prove.Store.T1MCells y.S (KK.t1m y.x.kept) ∗
        ConLecheX86.Prove.Store.T2MCells y.S (KK.t2m y.x.kept) ∗ KK.lenRest y.S y.B y.x.kept) ∗ LimitCell y.S y.lim ∗
      TowerCell y.S false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ _ he => he⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (emp ∗ emp) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img ∗
        ConLecheX86.Prove.Env.EnvCells t.noMem.regs.r14.toBitVec y.x.env ∗
        ConLecheX86.Prove.Env.FuelCell t.noMem.regs.r14.toBitVec y.φ ∗
        ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (KK.li y.x.kept).gen) ∗
        ((t.noMem.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 (KK.hi y.x.kept).room) ∗
        ((t.noMem.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 (KK.hi y.x.kept).num) ∗
        ((t.noMem.regs.r14.toBitVec + 3888#64) ↦₃₂ KK.lenW y.x.kept)) ∗ _
    rw [h14, h15]
    simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.F2.Prove.F7.KView.withEnv, ConLecheX86.Prove.Env.FuelCell, FuelCell, KK.cells, KK.lenCells,
      ConLecheX86.Prove.Kept.LGCells, homeCells_eq, emp_sepConj, SepProp.sepConj_assoc]
    xentU2
  ·
    refine ⟨hsok, henv, hcrec, hname, ?_, ?_⟩
    · show t.noMem.regs.rdi.toBitVec = y.x.env.rb + BitVec.ofNat 64 (8 * o)
      rw [hrdi, hro]
    · show y.φ < 2 ^ 64
      have : y.φ ≤ fuelTop := hφ
      unfold fuelTop at this; lia
  ·
    refine ⟨?_, heacc⟩
    show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
    rw [h14, h15]; exact hsacc
  ·
    intro s
    dsimp only [F2.Prove.Env.ovlPushC, ConLecheX86.F2.Prove.F11.G2.ovlPushICN, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC]
    rw [sepExists_sepConj]
    refine sepExists_elim fun e' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun f' => ?_
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun ⟨henv', hgeo, hf', hws', het', hoff', _, _, hgen, hnum⟩ => ?_
    have hfresh : y.fe.base.findH y.σ.store y.a.c.cv.name = none :=
      ovl_findH_none_of_mem henv' (List.mem_cons.mpr (Or.inl rfl))
    have hL := ovl_lookupOK_push ⟨hnames, htypes, htctors, hlives, htbodies, hdecs⟩ henv hfresh hpush
    have hg28 := ConLecheX86.Prove.Kept.LocRel.gen_lt_limit_of_mod (KK.lrel hkok) hgen
    have hcnt : y.fe.ovl.length < 1048576 := by
      have h1 : e'.n ≤ 1048576 := henv'.n_le
      have h2 : (y.a.c :: y.fe.ovl).length = e'.n := henv'.ovl_len
      rw [List.length_cons] at h2
      lia
    have hn31 : (KK.hi y.x.kept).num < ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT := by
      have h1 := (KK.hbound hkok).1
      have h2 := (KK.hbound hkok).2
      simp only [ConLecheX86.Hand.Kept.FrHome.NUM_LIMIT, ConLecheX86.Prove.Kept.C_OVL] at h1 h2 ⊢
      have h3 : (KK.hi y.x.kept).num % 2 ^ 32 < 2 ^ 31 := hnum
      lia
    obtain ⟨k', hkok', hkg, hxi, hpi, hhi, hli, ht1m, ht2m, hrest⟩ := KK.bump y.a.c hkok hg28 hn31 hcnt
    have hlen : KK.lenW k' = BitVec.ofNat 32 e'.n := (KK.lenOK hkok').trans (congrArg _ henv'.ovl_len)
    refine Entails.sepExists_right () (Entails.sepExists_right { y.σ with lgen := y.σ.lgen + 1 }
      (Entails.sepExists_right { y.x with env := e', kept := k' } (Entails.sepExists_right f'
        (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨by rw [← hbg]; rfl, trivial,
      ⟨hsok, htok, ⟨henv', hL.names, hL.types, hL.tctors, hL.lives, hL.tbodies, hL.decs, hflags, hwkN,
        hdec, hdw, hfx.of_wk rfl,
        hov.push (ConLecheX86.Prove.F11.Blk.IPfx.decCI_isSome hsok.wf hpush.2.2.2 hpush.2.1 hpush.1 hpush.2.2.1
          hpush.2.2.2.2.2.2)⟩,
        hW.hOK (fe := y.fe) (fe' := y.fe.pushOvl y.a.c) rfl rfl hhok,
        hkok'⟩,
      ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, W.tGeom_refl _, rfl, hkg,
        ConLecheX86.Prove.Env.EnvGrow.of_keep hgeo het' hws' hoff'⟩,
      ⟨hsacc, htacc, ConLecheX86.Prove.Env.EnvAcc.of_geom heacc hgeo, hhacc, W.keptGeom_acc hkg hkacc⟩,
      Store.Ext.refl _, hf', fun _ _ _ => rfl, Nat.le_refl _, hroom⟩)
    rw [pure_sepConj_of_true rfl, h14, h15]
    simp only [ConLecheX86.F2.Prove.F7.KCells, KnotWords, ConLecheX86.F2.Prove.F7.KView.withEnv, ConLecheX86.Prove.Env.FuelCell, FuelCell, KK.cells, KK.lenCells,
      ConLecheX86.Prove.Kept.LGCells, hxi, hpi, hhi, homeCells_rise, hli, ht1m, ht2m, hrest, hlen, ConLecheX86.Compose.Bridge.lcells_gen, emp_sepConj, SepProp.sepConj_assoc]
    xentU2

theorem ovlPopToIC_of_ovlPopToC (L2 : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
    (hI : I = ConLecheX86.F2.Prove.F11.indCtxK K I.checkConstantVal false) (hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x))
    (hW : OvlLaws L2 W) (nd : Nat)
    (h : F2.Prove.Env.ovlPopToC.Meets 0 (Kraken.Labels.label! "ovl_pop_to")) :
    (ConLecheX86.F2.Prove.F11.G2.ovlPopToICN ⟨ConLecheX86.F2.Prove.F7.KView.withEnv W, K, I, hI, hN⟩ nd).Meets 0 (Kraken.Labels.label! "ovl_pop_to") := by
  obtain ⟨KK⟩ := hW.kept
  have hbg : ∀ s : RState, I.bumpGen s = { s with lgen := s.lgen + 1 } := fun _ => by rw [hI]; rfl
  refine Contract.Meets.refine h ?_
  intro y t m R hargs hacc _
  obtain ⟨⟨h14, h15, hrdi, hrep, hφ, hslack, hneed, hroom⟩, hnp⟩ := hargs
  obtain ⟨hka, hra, -, hsa⟩ := hacc
  obtain ⟨hsok, htok, ⟨henv, -, -, -, -, -, -, hflags, hwkN, hdec, hdw, hfx, hov⟩, hhok, hkok⟩ := hrep
  obtain ⟨hsacc, htacc, heacc, hhacc, hkacc⟩ := hka
  refine ⟨⟨y.σ.store, y.fe, y.x.img, y.x.env, y.a.v, (KK.li y.x.kept).gen, (KK.hi y.x.kept).room, (KK.hi y.x.kept).num, KK.lenW y.x.kept⟩,
    W.T.cells y.S y.x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      (ConLecheX86.Prove.Kept.XCells y.S (KK.xi y.x.kept) ∗ ConLecheX86.Prove.Kept.PairCells y.S (KK.pi y.x.kept) ∗ homeRest y.S (KK.hi y.x.kept) ∗
        ConLecheX86.Prove.Kept.LCells y.S (KK.li y.x.kept) ∗ ConLecheX86.Prove.Store.T1MCells y.S (KK.t1m y.x.kept) ∗
        ConLecheX86.Prove.Store.T2MCells y.S (KK.t2m y.x.kept) ∗ KK.lenRest y.S y.B y.x.kept) ∗
      KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat), ?_, ⟨hsok, henv, hrdi⟩, ?_, ?_,
    fun _ _ => trivial, fun _ _ he => he.elim⟩
  ·
    show ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
        (emp ∗ emp) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat) ⊢
      (StoreCells2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img ∗
        ConLecheX86.Prove.Env.EnvCells t.noMem.regs.r14.toBitVec y.x.env ∗
        ((t.noMem.regs.r14.toBitVec + 528#64) ↦₃₂ BitVec.ofNat 32 (KK.li y.x.kept).gen) ∗
        ((t.noMem.regs.r14.toBitVec + 3856#64) ↦₃₂ BitVec.ofNat 32 (KK.hi y.x.kept).room) ∗
        ((t.noMem.regs.r14.toBitVec + 3860#64) ↦₃₂ BitVec.ofNat 32 (KK.hi y.x.kept).num) ∗
        ((t.noMem.regs.r14.toBitVec + 3888#64) ↦₃₂ KK.lenW y.x.kept)) ∗ _
    rw [h14, h15]
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv, KK.cells, KK.lenCells, ConLecheX86.Prove.Kept.LGCells, homeCells_eq, emp_sepConj,
      SepProp.sepConj_assoc]
    xentU2
  ·
    refine ⟨?_, heacc⟩
    show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
    rw [h14, h15]; exact hsacc
  ·
    intro s
    dsimp only [F2.Prove.Env.ovlPopToC, ConLecheX86.F2.Prove.F11.G2.ovlPopToICN, ConLecheX86.F2.Prove.F11.ibWC, ConLecheX86.F2.Prove.F11.ibC]
    rw [SepProp.sepConj_assoc]
    refine pure_elim fun henv' => ?_
    have hgeo : ConLecheX86.Prove.Env.EnvGeom y.x.env (ConLecheX86.Prove.Env.popImg y.x.env y.a.v) :=
      ⟨rfl, rfl, rfl, rfl, rfl, by rw [henv'.mws_len, henv.mws_len], rfl, rfl⟩
    have hn : y.fe.ovl.length = y.x.env.n := henv.ovl_len
    by_cases hp : y.a.v < y.fe.ovl.length
    ·
      have hp' : y.a.v < y.x.env.n := by lia
      obtain ⟨k', hkok', hkg, hxi, hpi, hhi, hli, ht1m, ht2m, hrest⟩ := KK.bumpPop y.a.v hkok hp
      have hlen : KK.lenW k' = BitVec.ofNat 32 y.a.v := by
        rw [KK.lenOK hkok', show (y.fe.popOvlTo y.a.v).ovl.length = min y.a.v y.x.env.n from henv'.ovl_len, Nat.min_eq_left (Nat.le_of_lt hp')]
      refine Entails.sepExists_right () (Entails.sepExists_right { y.σ with lgen := y.σ.lgen + 1 }
        (Entails.sepExists_right
          { y.x with env := ConLecheX86.Prove.Env.popImg y.x.env y.a.v, kept := k' }
          (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt ?_))))
      refine entails_trans ?_ (SepProp.pure_intro ⟨by first | (rw [if_pos hp, ← hbg]; rfl) | (dsimp only; rw [if_pos hp, ← hbg]; rfl), trivial,
        ⟨hsok, htok, ⟨henv', hnp.names, hnp.types, hnp.tctors, hnp.lives, hnp.tbodies, hnp.decs, hflags,
          hwkN, hdec, hdw, hfx.of_wk rfl,
          hov.pop _⟩,
          hW.hOK (fe := y.fe) (fe' := y.fe.popOvlTo y.a.v) rfl rfl hhok, hkok'⟩,
        ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, W.tGeom_refl _, rfl, hkg,
          ConLecheX86.Prove.Env.EnvGrow.of_keep hgeo rfl rfl rfl⟩,
        ⟨hsacc, htacc, ConLecheX86.Prove.Env.EnvAcc.of_geom heacc hgeo, hhacc, W.keptGeom_acc hkg hkacc⟩,
        Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩)
      rw [pure_sepConj_of_true rfl, h14, h15, if_pos hp', if_pos hp', if_pos hp', if_pos hp']
      simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv, KK.cells, KK.lenCells, ConLecheX86.Prove.Kept.LGCells, hxi, hpi, hhi, homeCells_rise, hli, ht1m, ht2m, hrest, hlen, ConLecheX86.Compose.Bridge.lcells_gen,
        emp_sepConj, SepProp.sepConj_assoc]
      xentU2
    ·
      have hp' : ¬ y.a.v < y.x.env.n := by lia
      refine Entails.sepExists_right () (Entails.sepExists_right y.σ
        (Entails.sepExists_right { y.x with env := ConLecheX86.Prove.Env.popImg y.x.env y.a.v }
          (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt ?_))))
      refine entails_trans ?_ (SepProp.pure_intro ⟨by first | (rw [if_neg hp]; rfl) | (dsimp only; rw [if_neg hp]; rfl), trivial,
        ⟨hsok, htok, ⟨henv', hnp.names, hnp.types, hnp.tctors, hnp.lives, hnp.tbodies, hnp.decs, hflags,
          hwkN, hdec, hdw, hfx.of_wk rfl,
          hov.pop _⟩,
          hW.hOK (fe := y.fe) (fe' := y.fe.popOvlTo y.a.v) rfl rfl hhok,
          hW.keptOK (fe := y.fe) (fe' := y.fe.popOvlTo y.a.v) rfl rfl
            (by show (List.drop _ y.fe.ovl).length = _; rw [List.length_drop]; lia) hkok⟩,
        ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, W.tGeom_refl _, rfl, W.keptGeom_refl _,
          ConLecheX86.Prove.Env.EnvGrow.of_keep hgeo rfl rfl rfl⟩,
        ⟨hsacc, htacc, ConLecheX86.Prove.Env.EnvAcc.of_geom heacc hgeo, hhacc, hkacc⟩, Store.Ext.refl _,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩)
      rw [pure_sepConj_of_true rfl, h14, h15, if_neg hp', if_neg hp', if_neg hp', if_neg hp']
      simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.F7.KView.withEnv, KK.cells, KK.lenCells, ConLecheX86.Prove.Kept.LGCells, homeCells_eq, emp_sepConj,
        SepProp.sepConj_assoc]
      xentU2

end Bridges

end ConLecheX86.F2.Compose.Bridge

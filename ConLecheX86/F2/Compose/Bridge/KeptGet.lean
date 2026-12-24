import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.Compose.Bridge.KeptGet
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.Prove.Kept.TypeGet
import ConLecheX86.Prove.Kept.XGetC
import ConLecheX86.Prove.Kept.ModelT12
import ConLecheX86.Prove.Kept.ModelX
import ConLecheX86.Prove.Kept.LocTie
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
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.F7.Infer.Entry
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Kept ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.Infer.Entry
open_if_ns ConLecheX86.F2.Prove.F7.Infer.Entry

namespace ConLecheX86.F2.Compose.Bridge.Kept
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.Kept

/-! ## Small facts -/

variable {V : ConLecheX86.F2.Prove.F7.KView}

theorem kgeom_refl (x : ConLecheX86.F2.Prove.F7.KImg V) : ConLecheX86.F2.Prove.F7.KGeom V x x :=
  ⟨⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, V.tGeom_refl _, rfl, rfl, V.keptGeom_refl _⟩

private theorem live_ne_zero2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hl : LiveE st h) : h ≠ 0 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, -⟩ := hn
  have hs := (hok.wf2.span h ent he).1
  rintro rfl
  exact absurd hs (by decide)

variable [XHost] {L2 : ConLecheX86.Model.Lim2}

/-- **The overlay count is zero exactly outside an overlay** (`FreshEnv.ok`), in the form `link_type_get` and
`XRel.ans` take. -/
theorem ovl_n_iff (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V}
    {σ : RState} (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ) :
    (F.ovl x.tv x.env).toNat = 0 ↔ fe.ovl.isEmpty = true := by
  obtain ⟨hsi, htok, henv, -, -⟩ := hrep
  rw [List.isEmpty_iff, ← (F.ok hsi htok henv).1]
  constructor
  · intro h0
    exact BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  · intro h0
    rw [h0]
    rfl

theorem ovl_len (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V} {σ : RState} (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ) :
    (F.ovl x.tv x.env).toNat < 2 ^ 32 ∧ K.lenW x.kept = BitVec.ofNat 32 (F.ovl x.tv x.env).toNat := by
  obtain ⟨hsi, htok, henv, -, hkept⟩ := hrep
  obtain ⟨h1, h2⟩ := F.len hsi htok henv
  have h3 : (F.ovl x.tv x.env).toNat = fe.ovl.length := by rw [h1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide))
  exact ⟨by rw [h3]; exact h2, by rw [h3]; exact K.lenOK hkept⟩

/-! ## `kr_type_get` -/

/-- The ghost of a `kr_type_get` call at the knot image `x`: the arena units, T1M, the X-map, the tower, the
key, the overlay count, T15. -/
abbrev typeArgs (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (x : ConLecheX86.F2.Prove.F7.KImg V) (e : Bool) (h : Nat) :
    ConLecheX86.F2.Prove.Kept.TypeGet.Args :=
  ⟨x.img.us, K.t1m x.kept, K.xi x.kept, e, h, (F.ovl x.tv x.env).toNat, K.li x.kept⟩

/-- The rest of the knot's memory at `kr_type_get`. -/
def typeFrame (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (M : SepProp) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 S x.img.tapp ∗
      HotCellsLam2 S x.img.tlam ∗
      HotCellsPi2 S x.img.tpi) ∗
    F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ T2MCells S (K.t2m x.kept) ∗ K.lenRest S B x.kept ∗ LimitCell S lim ∗ FuelCell S φ ∗ M

/-- The knot's memory at `kr_type_get`, reordered: the call's cells in front. -/
theorem pre_type (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (h : Nat) (M : SepProp) (hl : K.lenW x.kept = BitVec.ofNat 32 (F.ovl x.tv x.env).toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M) =
      (ConLecheX86.F2.Prove.Kept.TypeGet.Cells S B (typeArgs K F x e h) ∗ typeFrame K F S B x lim φ M) := by
  have h1 : (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M) =
      ((V.T.cells S x.tv ∗ V.envCells S B x.env) ∗ StoreCells2 B S x.img ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
        V.keptCells S B x.kept ∗ KnotWords S lim φ e ∗ M) := by
    unfold ConLecheX86.F2.Prove.F7.KCells
    rw [emp_sepConj]
    ac_rfl
  rw [h1, F.cells, K.cells, K.lenCells, hl]
  unfold ConLecheX86.F2.Prove.Kept.TypeGet.Cells typeArgs typeFrame StoreCells2 KnotWords LGCells
  show _ = (((X86WP.Heap.pointsToWords32 B x.img.us) ∗
      (XCells S (K.xi x.kept) ∗ ConLecheX86.Prove.F7.TowerCell S e) ∗
      (((S + 536#64) ↦₆₄ BitVec.ofNat 64 (F.ovl x.tv x.env).toNat) ∗ ((S + 3888#64) ↦₃₂ BitVec.ofNat 32 (F.ovl x.tv x.env).toNat)) ∗
      (LCells S (K.li x.kept) ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li x.kept).gen)) ∗
      T1MCells S (K.t1m x.kept)) ∗ _)
  rw [show BitVec.ofNat 64 (F.ovl x.tv x.env).toNat = F.ovl x.tv x.env by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  ac_rfl

/-- **A T15 hit of a kept state is a live node** (`KeptKRel.llive`, `LocLive.getL`). -/
theorem llive_get (K : KeptKRel L2 V) {fe : EnvV} {img : StoreImg2} {k : V.Kept} {σ : RState}
    (hk : V.keptOK fe img k σ) : ∀ sid h w, σ.getL sid h = some w → LiveE σ.store w :=
  fun _ _ _ hg => (K.llive hk).getL hg

theorem typeGetK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng)
    (h : ConLecheX86.F2.Prove.Kept.TypeGet.typeGetC.Meets 72 (Kraken.Labels.label! "kr_type_get")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK V (fun fe e h => probeU fe e .infer h) ng).Meets 0
      (Kraken.Labels.label! "kr_type_get") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, -, -, -, hneed⟩ := hargs
  have hneed' : y.lo.toNat + ng ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, hlen3, hcap, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, hB, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, ⟨hrb, hb2⟩, -, -, hwl, ht1, -⟩ := K.acc hka
  have hE := live_isE hlive
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  have hsok := hkr.t12.t1ok
  have hsm := ConLecheX86.F2.Prove.Kept.smallU_eq hsi hE
  have hl := ConLecheX86.Prove.Kept.get_eq hlr hh32 (sid_lt y.e .infer)
  have h6 : y.σ.getL (Slot.infer.sid y.e) y.a ≠ some 0 := fun h0 =>
    (ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi (llive_get K hkept _ _ _ h0)).1 rfl
  have hval := ConLecheX86.F2.Prove.Kept.link_type_get (x := typeArgs K F y.x y.e y.a) hkr.t12 hkr.x hE hsm hh32
    hn hl h6
  refine ⟨(typeArgs K F y.x y.e y.a, y.lo),
    typeFrame K F y.S y.B y.x y.lim y.φ emp, ?_,
    ⟨⟨hdi, by dsimp only [typeArgs]; lia,
      fun hs => ConLecheX86.F2.Prove.Kept.len5_of_isE hsi hE (by rw [← hsm]; exact hs),
      by dsimp only [typeArgs]; lia, hkr.x.ok, (ovl_len K F hrep).1, hlr.ok, hsok⟩,
      by show y.lo.toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat; lia⟩,
    ⟨⟨by rw [h14]; exact RdOK.of_wr hS, by rw [h15]; exact hB, RdOK.of_wr hm, RdOK.of_wr hrb,
      RdOK.of_wr hwl, by dsimp only [typeArgs]; rw [hsok.len]; exact RdOK.of_wr ht1.1, RdOK.of_wr hb2⟩, hstk⟩, ?_, fun _ h => h,
    fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (ConLecheX86.F2.Prove.Kept.TypeGet.Cells t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec
        (typeArgs K F y.x y.e y.a) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, h15, pre_type K F y.S y.B y.x y.lim y.φ y.e y.a _ (ovl_len K F hrep).2]
    simp only [typeFrame, sepConj_emp]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.F2.Prove.Kept.TypeGet.res (typeArgs K F y.x y.e y.a)⌝ ∗
      ConLecheX86.F2.Prove.Kept.TypeGet.Cells t.noMem.regs.r14.toBitVec t.noMem.regs.r15.toBitVec
        (typeArgs K F y.x y.e y.a)) ∗ memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    rw [h14, h15, sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right ((y.σ.getU y.e .infer y.a).or
        (if !y.fe.ovl.isEmpty then y.σ.getL (Slot.infer.sid y.e) y.a else none))
      (Entails.sepExists_right y.σ (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨?_, resOH_of_opt (fun w hw => probe_live (K.live hkept) (llive_get K hkept) hw) hval hr,
      hrep, kgeom_refl _, ext_refl _, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    · show probeU y.fe y.e .infer y.a y.σ = _
      rw [probeU_run]
      cases y.σ.getU y.e .infer y.a <;> rfl
    rw [pre_type K F y.S y.B y.x y.lim y.φ y.e y.a _ (ovl_len K F hrep).2]
    simp only [typeFrame, sepConj_emp]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-! ## `kr_x_get` -/

/-- The ghost of a `kr_x_get` call: the X-map, the tower, the memo number (read as `esi`), the key, the overlay
count, T15. -/
abbrev xArgs (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (x : ConLecheX86.F2.Prove.F7.KImg V) (e : Bool) (f h : Nat) :
    XGet.Args :=
  ⟨K.xi x.kept, e, f, h, (F.ovl x.tv x.env).toNat, K.li x.kept⟩

/-- The rest of the knot's memory at `kr_x_get`. -/
def xFrame (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (M : SepProp) : SepProp :=
  StoreCells2 B S x.img ∗ F.rest S B x.tv x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
    PairCells S (K.pi x.kept) ∗ ConLecheX86.F2.Prove.Kept.PairHome.HCells S (K.hi x.kept) ∗ T1MCells S (K.t1m x.kept) ∗ T2MCells S (K.t2m x.kept) ∗ K.lenRest S B x.kept ∗
    LimitCell S lim ∗ FuelCell S φ ∗ M

/-- The knot's memory at `kr_x_get`, reordered: the call's cells in front. -/
theorem pre_x (K : KeptKRel L2 V) (F : FreshEnv L2 V K) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (e : Bool) (f h : Nat) (M : SepProp) (hl : K.lenW x.kept = BitVec.ofNat 32 (F.ovl x.tv x.env).toNat) :
    (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M) =
      (XGet.cells S (xArgs K F x e f h) ∗ xFrame K F S B x lim φ M) := by
  have h1 : (ConLecheX86.F2.Prove.F7.KCells V S B x ∗ KnotWords S lim φ e ∗ emp ∗ M) =
      ((V.T.cells S x.tv ∗ V.envCells S B x.env) ∗ StoreCells2 B S x.img ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
        V.keptCells S B x.kept ∗ KnotWords S lim φ e ∗ M) := by
    unfold ConLecheX86.F2.Prove.F7.KCells
    rw [emp_sepConj]
    ac_rfl
  rw [h1, F.cells, K.cells, K.lenCells, hl]
  unfold XGet.cells XGet.OvlNCell xArgs xFrame KnotWords LGCells
  show _ = (((LCells S (K.li x.kept) ∗ ((S + 528#64) ↦₃₂ BitVec.ofNat 32 (K.li x.kept).gen)) ∗
      (XCells S (K.xi x.kept) ∗ ConLecheX86.Prove.F7.TowerCell S e ∗
        (((S + 536#64) ↦₆₄ BitVec.ofNat 64 (F.ovl x.tv x.env).toNat) ∗ ((S + 3888#64) ↦₃₂ BitVec.ofNat 32 (F.ovl x.tv x.env).toNat)))) ∗ _)
  rw [show BitVec.ofNat 64 (F.ovl x.tv x.env).toNat = F.ovl x.tv x.env by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  ac_rfl

/-- **`kr_x_get`'s answer is the model's probe** (`xProbe`) at the memo number read as `esi`, inside an overlay
too: a kept number by `XRel.ans`, an unkept one by `xprobe_none` (both `none`, the machine without `lm_get`). -/
theorem xget_valJ (K : KeptKRel L2 V) (F : FreshEnv L2 V K)
    {fe : EnvV} {x : ConLecheX86.F2.Prove.F7.KImg V} {σ : RState} (hrep : ConLecheX86.F2.Prove.F7.KRep V fe x σ)
    (e : Bool) (f : Nat) {h : Nat} (hh : h < 2 ^ 32) :
    ∃ v, xProbe fe e f h σ = .ok (v, σ) ∧ dec32 (XGet.ans (xArgs K F x e (f % 2 ^ 32) h)) = v ∧
      ∀ w, v = some w → LiveE σ.store w := by
  have hn := ovl_n_iff K F hrep
  obtain ⟨hsi, -, -, -, hkept⟩ := hrep
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  cases hk : XImg.xslot e (f % 2 ^ 32) with
  | none =>
    refine ⟨none, by rw [xprobe_none fe e f h hk]; rfl, ?_, fun _ hw => by cases hw⟩
    show dec32 (XGet.ans ⟨K.xi x.kept, e, f % 2 ^ 32, h, (F.ovl x.tv x.env).toNat, K.li x.kept⟩) = none
    unfold XGet.ans
    rw [hk]
    rfl
  | some k =>
    have hs : xSlot e f = slotOfF (f % 2 ^ 32) := by unfold xSlot; rw [hk]; rfl
    have hk8 : k < 8 := by rw [← xslot_sid hk]; exact sid_lt e _
    have hl := ConLecheX86.Prove.Kept.get_eq hlr hh hk8
    have h6 : σ.getL k h ≠ some 0 := fun h0 => live_ne_zero2 hsi (llive_get K hkept _ _ _ h0) rfl
    refine ⟨_, ?_, XRel.ans hkr.x hh hk hn hl h6, fun w hw => probe_live (K.live hkept) (llive_get K hkept) hw⟩
    rw [xProbe, hs, ite_eq_left (show (XImg.xslot e (f % 2 ^ 32)).isSome = true by simp [hk]), probeU_run]
    cases σ.getU e (slotOfF (f % 2 ^ 32)) h <;> rfl

theorem xGetK_of_meets (K : KeptKRel L2 V) (F : FreshEnv L2 V K) {ng : Nat} (hng : 72 ≤ ng)
    (h : ConLecheX86.Prove.Kept.XGet.xGetC.Meets 72 (Kraken.Labels.label! "kr_x_get")) :
    (ConLecheX86.F2.Prove.F7.Infer.Entry.xGetK V xProbe ng).Meets 0 (Kraken.Labels.label! "kr_x_get") := by
  refine Contract.Meets.refine (ConLecheX86.Compose.Bridge.meets_area h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨⟨hdi, hsi', hlive⟩, hf4⟩, hrep, -, -, -, hneed⟩ := hargs
  have hneed' : y.lo.toNat + ng ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hsi, -, -, -, hkept⟩ := id hrep
  obtain ⟨-, -, -, -, hh32⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hsi hlive
  obtain ⟨⟨⟨hS, -, -, -, -⟩, -, -, -, hka⟩, -, hstk⟩ := hacc
  obtain ⟨hm, ⟨hrb, hb2⟩, -, -, hwl, -, -⟩ := K.acc hka
  have hkr := K.krel hkept
  have hlr := K.lrel hkept
  obtain ⟨v, hrun, hdv, hlv⟩ := xget_valJ K F hrep y.e y.a.f hh32
  refine ⟨(xArgs K F y.x y.e (y.a.f % 2 ^ 32) y.a.h, y.lo),
    xFrame K F y.S y.B y.x y.lim y.φ emp, ?_,
    ⟨⟨hkr.x.ok, hlr.ok, hdi, hh32, by rw [hsi'], (ovl_len K F hrep).1, fun h => by have h2 : y.a.f % 2 ^ 32 = 4 := h.2; lia⟩, by show y.lo.toNat + 72 ≤ t.noMem.regs.rsp.toBitVec.toNat; lia⟩,
    ⟨⟨by rw [h14]; exact RdOK.of_wr hS, RdOK.of_wr hm, RdOK.of_wr hrb, RdOK.of_wr hwl, RdOK.of_wr hb2⟩, hstk⟩, ?_, fun _ h => h,
    fun _ _ h => False.elim h⟩
  · show (ConLecheX86.F2.Prove.F7.KCells V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗ emp ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ⊢
      (ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e (y.a.f % 2 ^ 32) y.a.h) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _
    rw [h14, pre_x K F y.S y.B y.x y.lim y.φ y.e (y.a.f % 2 ^ 32) y.a.h _ (ovl_len K F hrep).2]
    simp only [xFrame, sepConj_emp]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)
  · intro s
    show ((⌜s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.Kept.XGet.ans (xArgs K F y.x y.e (y.a.f % 2 ^ 32) y.a.h)⌝ ∗
      ConLecheX86.Prove.Kept.XGet.cells t.noMem.regs.r14.toBitVec (xArgs K F y.x y.e (y.a.f % 2 ^ 32) y.a.h)) ∗
        memRegion y.lo (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ _ ⊢ _
    rw [h14, sepConj_assoc, sepConj_assoc]
    refine Entails.pure_left fun hr => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right y.σ
      (Entails.sepExists_right y.x (Entails.sepExists_right y.φ ?_)))
    refine Entails.pure_right ⟨hrun, resOH_of_opt hlv hdv hr, hrep, kgeom_refl _, ext_refl _, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _⟩ ?_
    rw [pre_x K F y.S y.B y.x y.lim y.φ y.e (y.a.f % 2 ^ 32) y.a.h _ (ovl_len K F hrep).2]
    simp only [xFrame, sepConj_emp]
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

end ConLecheX86.F2.Compose.Bridge.Kept

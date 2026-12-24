import ConLecheX86.F2.Prove.F9.ArenaUnits
import ConLecheX86.F2.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.F2.Prove.View.WholeLaws
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG fvW)
open ConLecheX86.Model (Lim2)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Flush.Tiers (scrBase)
open ConLecheX86.Compose.OuterCap (CapG)
open ConLecheX86.F2.Compose.OuterCap (CapPureM CapTie theOuterCM)
open ConLecheX86.Prove.Store (StoreImgOK2 StoreImg2 Grow2 StoreAcc2)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap

/-- The arena's units lie inside the map's region, in both maps. -/
theorem arena_words_endB {M : LMap} {L : Nat} (hM : M.Is L) : M.arena + 4 * M.arenaWords ≤ M.endB := by
  rcases hM with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · decide
  · exact Nat.le_refl _

/-! ## The units from the top on are free -/

/-- The image with other units from the top on. -/
theorem StoreImgOK2_of_us [XHost] {st : ConLecheX86.Model.Store} {img : StoreImg2} (hok : StoreImgOK2 st img)
    (us1 : List (BitVec 32)) (hlen : us1.length = img.us.length)
    (hag : ∀ j, j < st.top → us1.getD j 0 = img.us.getD j 0) : StoreImgOK2 st { img with us := us1 } := by
  have hp : ∀ top : Nat, ConLecheX86.Model.placeU top (.e (.app 0 0)) = top := fun _ => rfl
  have h := ConLecheX86.F2.Prove.Store.GenChunkMk.StoreImgOK2.pad (.e (.app 0 0)) hok us1 hlen
    (fun j hj => hag j (by rw [← hok.top]; exact hj)) (by rw [hp]; exact hok.wf2.top_le)
    (fun hlt => absurd hlt (by rw [hp]; exact Nat.lt_irrefl _))
  exact h

/-- Such a change is a step of the store that makes nothing. -/
theorem storeStep2_of_us {st : ConLecheX86.Model.Store} {img : StoreImg2} (hok : StoreImgOK2 st img)
    (us1 : List (BitVec 32)) (hlen : us1.length = img.us.length)
    (hag : ∀ j, j < st.top → us1.getD j 0 = img.us.getD j 0) :
    ConLecheX86.F2.Prove.F7.StoreStep2 st st img { img with us := us1 } := by
  refine ConLecheX86.F2.Prove.F7.StoreStep2.mk' ⟨hlen, fun j hj => hag j (by rw [← hok.top]; exact hj), Nat.le_refl _,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ?_ rfl rfl rfl (ConLecheX86.Prove.View.StoreStepR.refl st)
  intro h ent h1 h2
  rw [h1] at h2; cases h2

section
variable [XHost] {L2 : Lim2} (F11 Front : Outer L2) (Mc : LMap) (Ln : Nat)

/-- **The layout with other arena units.** -/
def setUs {F11 Front : Outer L2} {Mc : LMap} {Ln : Nat} (g : DG (theOuterCM F11 Front Mc Ln)) (us1 : List (BitVec 32)) :
    DG (theOuterCM F11 Front Mc Ln) :=
  { g with w := { g.w with img := { g.w.img with us := us1 } } }

/-- The view's cells besides its pure parts and the arena's units. -/
def restUs (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) : SepProp :=
  ((S + 1256#64) ↦₆₄ ConLecheX86.F2.Prove.F9.IfaceWhole.topW (theOuterCM F11 Front Mc Ln) S B g) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 S g.w.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 S g.w.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 S g.w.img.tpi ∗
    F2.Prove.View.wT.cells S g.w.tv ∗ ConLecheX86.Prove.F9.IfaceWhole.EnvCellsR S g.w.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) g.w.hs ∗ F2.Prove.View.WholeM.keptCellsW M S B g.w.kept ∗
    ConLecheX86.Prove.F7.KnotWords S g.lim g.phi false ∗
    (F2.Compose.OuterAll.C16.theOuter F11 Front).cells S B σ g.o.1 ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TAPP_MARK) ↦₆₄ g.o.2.tappMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TLAM_MARK) ↦₆₄ g.o.2.tlamMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TPI_MARK) ↦₆₄ g.o.2.tpiMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_TGEN_MARK) ↦₆₄ g.o.2.tgenMark) ∗
    ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_FLUSH_N) ↦₆₄ g.o.2.flushN) ∗
      ((S + BitVec.ofNat 64 ConLecheX86.Model.Layout.S_ENV_SCAN) ↦₆₄ g.o.2.envScan)

theorem restUs_setUs (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln))
    (us1 : List (BitVec 32)) : restUs F11 Front Mc Ln M S B σ (setUs g us1) = restUs F11 Front Mc Ln M S B σ g := rfl

/-- `VTCM`: its two pure parts, the arena's units, the rest. -/
theorem vt_us (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) :
    VTCM F11 Front Mc Ln M S B σ g =
      (⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g⌝ ∗
        (⌜CapPureM Mc Ln σ g.o.2⌝ ∗ ((X86WP.Heap.pointsToWords32 B g.w.img.us) ∗ restUs F11 Front Mc Ln M S B σ g))) := by
  unfold VTCM restUs
  ac_rfl

/-- **The view's pure facts hold at other units from the top on.** -/
theorem pureW_setUs {M : LMap} {S B : BitVec 64} {σ : St L2} {g : DG (theOuterCM F11 Front Mc Ln)}
    (hW : F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g) (us1 : List (BitVec 32))
    (hlen : us1.length = g.w.img.us.length)
    (hag : ∀ j, j < σ.rs.store.top → us1.getD j 0 = g.w.img.us.getD j 0) :
    F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ (setUs g us1) := by
  obtain ⟨⟨hso, ⟨hb, hg, hp⟩, henv, hh, hk⟩, hacc, hphi, hhs, hz, hc⟩ := hW
  have hst := storeStep2_of_us hso us1 hlen hag
  have hk' := F2.Prove.View.WholeM.kept_stepM M (F2.Prove.View.wholeLaws L2) hk hso (ConLecheX86.Model.Store.Ext.refl _) hst
  refine ⟨⟨StoreImgOK2_of_us hso us1 hlen hag,
    ⟨hb, hg, ConLecheX86.F2.Prove.Store.GenChunkMk.PayloadOK2.of_agree hso.wf2 hp hag⟩,
    (F2.Prove.View.wholeLaws L2).env_step henv hso (ConLecheX86.Model.Store.Ext.refl _) hst, hh, hk'⟩, fun hA => ?_, hphi, hhs,
    ConLecheX86.Prove.Store.TabsZeroOK2.of_tabs hz rfl rfl rfl, hc⟩
  obtain ⟨h1, h2, h3, h4⟩ := hacc hA
  exact ⟨h1.of_geom hlen ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h2, h3, h4⟩

/-! ## The room behind the parse's part, before and after the write -/

/-- **The top room after `cap_tiers`**: `topRoom` with the fact that the unit at the top `top` of the units `us` and the
room's is 0, in the small map. -/
def topRoomZ (M : LMap) (B : BitVec 64) (us : List (BitVec 32)) (top : Nat) (small : BitVec 64) : SepProp :=
  ∃∗ wt : List (BitVec 32), ⌜wt.length = M.arenaWords - M.arenaLimit ∧ (small ≠ 0#64 → (us ++ wt).getD top 0 = 0 ∧ (us ++ wt).getD (top + 1) 0 = 0)⌝ ∗
    X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) wt

/-- The view and the room without the state words and the units: the pure facts, the room's length, the cells. -/
def xrC (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln)) (wt : List (BitVec 32)) :
    SepProp :=
  ⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g⌝ ∗ (⌜CapPureM Mc Ln σ g.o.2⌝ ∗
    (⌜wt.length = M.arenaWords - M.arenaLimit⌝ ∗ restUs F11 Front Mc Ln M S B σ g))

/-- **The view and the room give one list of units.** -/
theorem v_inC (M : LMap) (hle : M.arenaLimit ≤ M.arenaWords) (S B : BitVec 64) (σ : St L2)
    (g : DG (theOuterCM F11 Front Mc Ln)) (hcap : σ.core.store.cap = M.arenaLimit) :
    VTCM F11 Front Mc Ln M S B σ g ∗ topRoom M S B ⊢ ∃∗ wt : List (BitVec 32),
      ⌜(g.w.img.us ++ wt).length = M.arenaWords ∧ CapPureM Mc Ln σ g.o.2⌝ ∗
        (X86WP.Heap.pointsToWords32 B (g.w.img.us ++ wt) ∗ xrC F11 Front Mc Ln M S B σ g wt) := by
  rw [vt_us]
  simp only [topRoom]
  rw [sepConj_sepExists]
  refine sepExists_elim (fun wt => ?_)
  refine entails_trans ?_ (sepExists_intro wt)
  refine entails_trans (Entails.of_eq
    (Q := ⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g⌝ ∗
      (⌜CapPureM Mc Ln σ g.o.2⌝ ∗ (⌜wt.length = M.arenaWords - M.arenaLimit⌝ ∗
        (((X86WP.Heap.pointsToWords32 B g.w.img.us) ∗ (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) wt)) ∗
          restUs F11 Front Mc Ln M S B σ g)))) (by ac_rfl)) ?_
  refine pure_elim (fun hW => pure_elim (fun hC => pure_elim (fun hwt => ?_)))
  have hlen : g.w.img.us.length = M.arenaLimit := hW.1.1.arena.len.trans hcap
  refine Entails.pure_right ⟨by rw [List.length_append, hlen, hwt]; omega, hC⟩ ?_
  rw [X86WP.Heap.WordList.words32_append, hlen]
  unfold xrC
  exact sepConj_mono_right (Entails.pure_right hW (Entails.pure_right hC (Entails.pure_right hwt (Entails.refl _))))

/-- **After the write the view and the room stand at a layout with other units from the top on**, and the unit at the
top is 0 in the small map. `ws`: the units after the write, equal to the old ones or with 0 at the top. -/
theorem v_backC (M : LMap) (S B : BitVec 64) (σ : St L2) (g : DG (theOuterCM F11 Front Mc Ln))
    (wt : List (BitVec 32)) (hcap : σ.core.store.cap = M.arenaLimit)
    (hP : CapPureM Mc Ln σ g.o.2 → g.o.2.small ≠ 0#64 → g.w.img.top + 1 < M.arenaWords) (hn : (g.w.img.us ++ wt).length = M.arenaWords)
    (ws : List (BitVec 32))
    (hws : CapPureM Mc Ln σ g.o.2 → ws = if g.o.2.small = 0#64 then g.w.img.us ++ wt else
      ((g.w.img.us ++ wt).set g.w.img.top 0#32).set (g.w.img.top + 1) 0#32) :
    X86WP.Heap.pointsToWords32 B ws ∗ xrC F11 Front Mc Ln M S B σ g wt ⊢
      ∃∗ g1 : DG (theOuterCM F11 Front Mc Ln),
        ⌜∃ us1 : List (BitVec 32), g1 = setUs g us1 ∧ us1.length = g.w.img.us.length ∧
          ∀ j, j < σ.rs.store.top → us1.getD j 0 = g.w.img.us.getD j 0⌝ ∗
        (VTCM F11 Front Mc Ln M S B σ g1 ∗ topRoomZ M B g1.w.img.us g1.w.img.top g1.o.2.small) := by
  unfold xrC
  refine entails_trans (Entails.of_eq
    (Q := ⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ g⌝ ∗
      (⌜CapPureM Mc Ln σ g.o.2⌝ ∗ (⌜wt.length = M.arenaWords - M.arenaLimit⌝ ∗
        (X86WP.Heap.pointsToWords32 B ws ∗ restUs F11 Front Mc Ln M S B σ g)))) (by ac_rfl)) ?_
  refine pure_elim (fun hW => pure_elim (fun hC => pure_elim (fun hwt => ?_)))
  have hws := hws hC
  have hP := hP hC
  have hlen : g.w.img.us.length = M.arenaLimit := hW.1.1.arena.len.trans hcap
  have htop : g.w.img.top = σ.rs.store.top := hW.1.1.top
  obtain ⟨us1, wt1, h1, h2, h3, h4, h5⟩ : ∃ us1 wt1 : List (BitVec 32), ws = us1 ++ wt1 ∧
      us1.length = g.w.img.us.length ∧ wt1.length = wt.length ∧
      (∀ j, j < σ.rs.store.top → us1.getD j 0 = g.w.img.us.getD j 0) ∧
      (g.o.2.small ≠ 0#64 → (us1 ++ wt1).getD g.w.img.top 0 = 0 ∧ (us1 ++ wt1).getD (g.w.img.top + 1) 0 = 0) := by
    have hle : g.w.img.top ≤ g.w.img.us.length := by rw [htop, hW.1.1.arena.len]; exact hW.1.1.wf2.top_le
    have hul : g.w.img.us.length ≤ M.arenaWords := by rw [← hn, List.length_append]; omega
    have hlw : ws.length = M.arenaWords := by
      rw [hws]; split
      · exact hn
      · rw [List.length_set, List.length_set]; exact hn
    have hag : ∀ j, j < g.w.img.top → ws.getD j 0 = (g.w.img.us ++ wt).getD j 0 := by
      intro j hj
      rw [hws]; split
      · rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          ← List.getD_eq_getElem?_getD]
    have h0 : g.o.2.small ≠ 0#64 → ws.getD g.w.img.top 0 = 0 ∧ ws.getD (g.w.img.top + 1) 0 = 0 := by
      intro hs
      have hlt := hP hs
      rw [hws, ite_eq_right hs]
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [List.length_set]; omega)]; rfl
    refine ⟨ws.take g.w.img.us.length, ws.drop g.w.img.us.length, (List.take_append_drop _ _).symm, ?_, ?_,
      fun j hj => ?_, fun hs => by rw [List.take_append_drop]; exact h0 hs⟩
    · rw [List.length_take, hlw]; omega
    · rw [List.length_drop, hlw, ← hn, List.length_append]; omega
    · rw [← htop] at hj
      have hj' : j < g.w.img.us.length := Nat.lt_of_lt_of_le hj hle
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj', ← List.getD_eq_getElem?_getD, hag j hj,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hj', ← List.getD_eq_getElem?_getD]
  refine entails_trans ?_ (sepExists_intro (setUs g us1))
  refine Entails.pure_right ⟨us1, rfl, h2, h4⟩ ?_
  have hW1 := pureW_setUs F11 Front Mc Ln hW us1 h2 h4
  rw [vt_us, restUs_setUs]
  unfold topRoomZ
  rw [sepConj_sepExists]
  refine entails_trans ?_ (sepExists_intro wt1)
  have e1 : (setUs g us1).w.img.us = us1 := rfl
  have e2 : (setUs g us1).w.img.top = g.w.img.top := rfl
  have e3 : (setUs g us1).o.2 = g.o.2 := rfl
  rw [e1, e2, e3]
  refine entails_trans ?_ (Entails.of_eq
    (P := ⌜F2.Prove.F9.IfaceWholeM.PureW (theOuterCM F11 Front Mc Ln) M S B σ (setUs g us1)⌝ ∗
      (⌜CapPureM Mc Ln σ g.o.2⌝ ∗ (⌜wt1.length = M.arenaWords - M.arenaLimit ∧
          (g.o.2.small ≠ 0#64 → (us1 ++ wt1).getD g.w.img.top 0 = 0 ∧ (us1 ++ wt1).getD (g.w.img.top + 1) 0 = 0)⌝ ∗
        (((X86WP.Heap.pointsToWords32 B us1) ∗ (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * M.arenaLimit)) wt1)) ∗
          restUs F11 Front Mc Ln M S B σ g)))) (by ac_rfl))
  refine Entails.pure_right hW1 (Entails.pure_right hC (Entails.pure_right ⟨h3.trans hwt, h5⟩ ?_))
  rw [h1, X86WP.Heap.WordList.words32_append, h2, hlen]
  exact Entails.refl _

end

end ConLecheX86.F2.Prove.F9.ClCheckCap

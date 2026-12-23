import ConLecheX86.F2.Compose.Bridge.NestOccKR
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.NestN (NOA)
open ConLecheX86.F2.Prove.F11.StreamClosedK (meets_refine_res storeRest)
open ConLecheX86.F2.Compose.Bridge.RfvK (keptOf walkW)
open ConLecheX86.F2.Compose.Bridge.RfvKM (kept_splitM keptOK_walkM kept_walkLenM kept_stampsM)
open ConLecheX86.F2.Compose.Bridge.NestOccKR (regsN nestOccKRR nestOccKRR_regs nestOcc_T resB_of)

namespace ConLecheX86.F2.Compose.Bridge.NestOccKRM

variable [XHost]

/-! ## The frame and the memory, at the map's view -/

section WholeM

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- **The frame** of the call at the map's view. -/
def frameNM (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (φ : Nat) (e : Bool)
    (R : SepProp) : SepProp :=
  storeRest S x.img ∗ ConLecheX86.F2.Prove.View.wT.cells S x.tv ∗ ConLecheX86.F2.Prove.View.wEnvCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ R ∗ ConLecheX86.Prove.F7.FuelCell S φ ∗
    ConLecheX86.Prove.F7.TowerCell S e

/-- The new image at the map's view: the walk's generation and area replaced (`NestOccKR.imgOf`). -/
def imgOfM (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (g : BitVec 32)
    (ws : List (BitVec 64)) : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨x.img, x.tv, x.env, keptOf x.kept g ws, x.hs⟩

/-- The knot's pre at the map's view is the native's cells beside the frame (`NestOccKR.pre_eq`), with `R` the
kept tables' cells besides the walk words as `RfvKM.kept_splitM` hands them over. -/
theorem pre_eqM (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (lim : BitVec 64)
    (φ : Nat) (e : Bool) (W Mm R : SepProp)
    (hR0 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B x.kept = (R ∗ walkW S x.kept)) :
    (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x ∗
        KnotWords S lim φ e ∗ W ∗ Mm) =
      (((X86WP.Heap.pointsToWords32 B x.img.us) ∗ W ∗
          ConLecheX86.Prove.F11.WalkCells S lim x.kept.gen x.kept.wb x.kept.walk ∗ Mm) ∗
        frameNM M L S B x φ e R) := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView]
  rw [hR0]
  simp only [StoreCells2, storeRest, walkW, KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.F11.WalkCells, frameNM]
  ac_rfl

/-- The native's cells after the call beside the frame are the knot's cells of the new image, at the map's view
(`NestOccKR.post_eq`). -/
theorem post_eqM (S B : BitVec 64)
    (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (lim : BitVec 64)
    (φ : Nat) (e : Bool) (g : BitVec 32) (ws : List (BitVec 64)) (W Mm R : SepProp)
    (hR : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M S B (keptOf x.kept g ws) =
      (R ∗ walkW S (keptOf x.kept g ws))) :
    (((X86WP.Heap.pointsToWords32 B x.img.us) ∗ W ∗ ConLecheX86.Prove.F11.WalkCells S lim g x.kept.wb ws ∗ Mm) ∗
        frameNM M L S B x φ e R) =
      (ConLecheX86.F2.Prove.F7.KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B (imgOfM M L x g ws) ∗
        KnotWords S lim φ e ∗ W ∗ Mm) := by
  simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfM]
  rw [hR]
  simp only [StoreCells2, storeRest, walkW, keptOf, KnotWords, ConLecheX86.Prove.F7.LimitCell,
    ConLecheX86.Prove.F11.WalkCells, frameNM]
  ac_rfl

end WholeM

/-! ## The bridge, at the map's view -/

/-- **`ib_nest_occ` in the knot form at the map's view, at any register predicate that gives `regsN`**. -/
theorem nestOccK_liftM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)
    (R : RState → NOA → MachineData → Prop) (hR : ∀ σ x t, R σ x t → regsN σ x t)
    {nd d : Nat} {lbl : Int64} (hnd : 48 ≤ nd)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (h : ConLecheX86.F2.Prove.F11.nestOccK.Meets d lbl) :
    (nestOccKRR T R nd).Meets d lbl := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, hRy, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hdi, hsi, hdx, hcx, h8, hlive, hlen⟩ := hR _ _ _ hRy
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hwl : y.x.kept.walk.length = aWords := kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := kept_stampsM hrep.2.2.2.2
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + 1048576 ≤ y.lim.toNat := hslack
  have h8e : (t.noMem.regs.r8.toBitVec.setWidth 32).toNat = y.a.e := by
    rw [BitVec.toNat_setWidth, h8, Nat.mod_eq_of_lt h32]
  obtain ⟨Rk, hRk⟩ := kept_splitM M y.S y.B y.x.kept
  have hRk0 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept = (Rk ∗ walkW y.S y.x.kept) :=
    hRk y.x.kept.gen y.x.kept.walk
  refine ⟨⟨⟨y.σ.store, y.x.img.us, y.lim, y.x.kept.gen, y.x.kept.wb, y.x.kept.walk, y.lo⟩, y.a.nA, y.a.hs⟩,
    frameNM M L y.S y.B y.x y.φ y.e Rk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    dsimp only [nestOccKRR, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F11.nestOccK]
    rw [h14, h15]
    exact Entails.of_eq (pre_eqM M L y.S y.B y.x y.lim y.φ y.e _ _ Rk hRk0)
  ·
    refine ⟨hrep.1.wf2, hrep.1.arena, hdi, ?_, hlen, ?_, hwl, hst, ?_, ?_, hwfit _ _ _ hrep⟩
    · show t.noMem.regs.rsi.toBitVec = BitVec.ofNat 64 y.a.hs.length
      apply BitVec.eq_of_toNat_eq
      have := BitVec.isLt t.noMem.regs.rsi.toBitVec
      rw [BitVec.toNat_ofNat]
      omega
    · show (y.σ.store.viewE? (t.noMem.regs.r8.toBitVec.setWidth 32).toNat).isSome = true
      rw [h8e]; exact hlive
    · show y.lo.toNat + 48 ≤ y.lim.toNat
      omega
    · show y.lo.toNat + 48 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨?_, ?_, ?_, ?_, ?_, harea⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by omega))
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
  ·
    intro s hr
    have hr' : s.regs.rax.toBitVec =
        if noccP y.σ.store y.a.hs y.a.lo y.a.hi y.a.e = true then 1#64 else 0#64 := by
      have e0 := hr
      dsimp only [ConLecheX86.F2.Prove.F11.nestOccK] at e0
      rw [hdx, hcx, h8e] at e0
      exact e0
    have hm := nestOcc_T ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ hwf y.a.hs y.a.lo
      y.a.hi hlive h32
    dsimp only [nestOccKRR, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.F11.nestOccK]
    rw [sepExists_sepConj]
    refine sepExists_elim fun gm => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hwa => ?_
    obtain ⟨hl', hs', _⟩ := hwa
    have hkrep : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe
        (imgOfM M L y.x gm.1 gm.2) y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, keptOK_walkM hrep.2.2.2.2 hl' hs'⟩
    have hgeom : ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x
        (imgOfM M L y.x gm.1 gm.2) :=
      ⟨⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    refine Entails.sepExists_right (noccP y.σ.store y.a.hs y.a.lo y.a.hi y.a.e)
      (Entails.sepExists_right y.σ (Entails.sepExists_right (imgOfM M L y.x gm.1 gm.2)
        (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨hm, resB_of _ hr', hkrep, hgeom, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩)
    rw [h14, h15]
    exact Entails.of_eq (post_eqM M L y.S y.B y.x y.lim y.φ y.e gm.1 gm.2 _ _ Rk (hRk gm.1 gm.2))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he

theorem nestOccKR_of_nestOccKM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd d : Nat} {lbl : Int64} (hnd : 48 ≤ nd)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (h : ConLecheX86.F2.Prove.F11.nestOccK.Meets d lbl) :
    (ConLecheX86.F2.Prove.F11.NestN.nestOccKR T nd).Meets d lbl := by
  rw [← nestOccKRR_regs]
  exact nestOccK_liftM M L T hV _ (fun _ _ _ h => h) hnd hwfit h

end ConLecheX86.F2.Compose.Bridge.NestOccKRM

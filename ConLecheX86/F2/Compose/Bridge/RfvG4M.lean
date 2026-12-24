import ConLecheX86.F2.Compose.Bridge.KeptNum
import ConLecheX86.F2.Compose.Bridge.RfvG4
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.F2.Compose.Bridge (freshT wTg dwT FreshFrom storeStep_of_fresh)
open ConLecheX86.F2.Compose.Bridge.RfvK
open ConLecheX86.F2.Compose.Bridge.KeptNum
open ConLecheX86.F2.Compose.Bridge.RfvG4

namespace ConLecheX86.F2.Compose.Bridge.RfvG4M

variable [XHost]

section Knot

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- The native's ghost at a knot call, at the map's view. -/
def argsOfGM (dm : Nat) (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.G4.RfA)
    (t : MachineData) :
    Σ i : IxG, ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64 :=
  ⟨(y.x.tv, y.σ.store, max 48 (ddOf dm y.lim t.regs.rsp.toBitVec), y.a.mws),
    (⟨y.σ.store, y.x.img, y.x.tv, y.a.f, twoOf y.x.kept, y.lim⟩, y.lo)⟩

/-- What the native does not touch, at the map's view. -/
def frameOfGM (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.G4.RfA) : SepProp :=
  ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    othersTwo M y.S y.x.kept ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

/-- The new image, at the map's view. -/
def imgOfGM (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.G4.RfA)
    (img' : StoreImg2) (vi' : StoreTImg) (c' : ConLecheX86.F2.Prove.Walk.TwoSt) (hc : ConLecheX86.F2.Prove.Walk.TwoOK c') :
    KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', y.x.env, setTwo y.x.kept c' hc, y.x.hs⟩

end Knot

/-- **`ib_replace_fvars` at a read-only FVMAP meets the knot form at the MAP's whole view**, wherever the
native meets `rfvTopC` at every entry view `rfvV vi0 st0` and reservation `dd` (with `dd + 32`). -/
theorem replaceFVarsRK_of_rfvTopCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2}
    (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat}
    (hnd : 80 ≤ nd) (hdm : 80 + dm ≤ cStackSlack)
    (_hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32)
        (Kraken.Labels.label! "ib_replace_fvars")) :
    (replaceFVarsRK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine (natUG_meets h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive, hfok⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.a.mA := hdi
  have hwl : y.x.kept.walk.length = aWords := hrep.2.2.2.2.1.walkLen
  have hna := twoAcc_of hrep.2.2.2.2 hka.2.2.2.2 hka.1.state
  refine ⟨argsOfGM M L dm y t.noMem, frameOfGM M L y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [replaceFVarsRK, ConLecheX86.F2.Prove.F7.rmC, uC, natCG, withArea, lendC, ownG, qF, argsOfGM,
      frameOfGM, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.Walk.TwoWalk, ConLecheX86.F2.Prove.View.WholeM.wholeKView, cells_twoOf, h14', h15', hdi',
      rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [lent_pre]
    exact entails_refl _
  ·
    refine ⟨⟨hrep.1, ⟨⟨⟨⟨hrep.2.1, rfl, rfl, rfl⟩, hD _ _ _ hrep⟩, ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _⟩,
      rfl, rfl, rfl⟩, hfok, ?_, ?_, twoOK hrep.2.2.2.2 hka.2.2.2.2, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show t.noMem.regs.rsi.toBitVec.toNat < 2 ^ 32
      rw [hsi]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlive
    · show (y.σ.store.decodeE t.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [hsi]; exact decode_of_live hwf hlive
    · show 48 + dm ≤ y.lim.toNat
      lia
    · intro hle
      change y.lim.toNat ≤ t.noMem.regs.rsp.toBitVec.toNat at hle
      show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ max 48 (ddOf dm y.lim t.noMem.regs.rsp.toBitVec) + y.lim.toNat
      unfold ddOf
      simp only [hle, ↓reduceIte]
      lia
    · show 64 ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
    · show 80 ≤ max 48 (ddOf dm y.lim t.noMem.regs.rsp.toBitVec) + 32
      lia
    · show y.lo.toNat + (max 48 (ddOf dm y.lim t.noMem.regs.rsp.toBitVec) + 32) ≤ t.noMem.regs.rsp.toBitVec.toNat
      unfold ddOf
      split <;> lia
  ·
    refine ⟨⟨?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hka.1
    · show storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hka.2.1
    · show ConLecheX86.F2.Prove.Walk.TwoAcc t.noMem.regs.r14.toBitVec (twoOf y.x.kept)
      rw [h14]; exact hna
  ·
    intro s
    simp only [uC, natCG, withArea, lendC, ownG, qF', argsOfGM]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun c' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hrun, hok', hv', _, hgr, hc', hwb⟩ := hP
    replace hwb : c'.wb = y.x.kept.wb := hwb
    obtain ⟨⟨⟨⟨hT', hg'⟩, _⟩, hfr⟩, hdl⟩ := hv'
    have hrun' : ConLecheX86.F2.Prove.F11.Replace.rfv y.a.f y.a.e y.σ.store =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hsi]; exact hrun
    obtain ⟨_, hext, hdec⟩ :=
      ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf hfok (decode_of_live hwf hlive) hrun'
    have hstep : StoreStep2 y.σ.store st' y.x.img img' := storeStep_of_fresh hgr hfr hdl
      (ConLecheX86.F2.Prove.F11.Replace.rfv_rstep hwf hfok (decode_of_live hwf hlive) hrun').2.2.2
    have hm : @replaceFVarsF2 RState I y.a.f y.a.e y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) :=
      ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVars_T
        ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ hwf hfok hrun'
    have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hrep.1 hext hstep
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hext hstep
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfGM M L y img' vi' c' hc')
        { y.σ with store := st' } :=
      ⟨hok', hT', (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).env_step hrep.2.2.1 hrep.1 hext hstep,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).h_step hrep.2.2.2.1 hext,
        keptOK_setTwo hkept c' hc'⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfGM M L y img' vi' c' hc') :=
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hg', rfl, rfl,
        geom_setTwo _ c' hc' hwl⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOfGM M L y img' vi' c' hc') (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, ⟨rfl, live_of_decode hdec⟩, hkrep, hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.Walk.TwoWalk, ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfGM, cells_setTwo M _ _ y.x.kept c' hc' hwb, frameOfGM, h14', h15', hdi', rfvV, declT, freshT, dwT, wTg,
      ConLecheX86.F2.Prove.View.wT]
    rw [lent_post]
    exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.RfvG4M

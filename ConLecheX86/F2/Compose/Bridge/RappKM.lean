import ConLecheX86.F2.Compose.Bridge.RappK
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.RfvK
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappRStep
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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

namespace ConLecheX86.F2.Compose.Bridge.RappKM

variable [XHost]

section Knot

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- The native's ghost at a knot call. -/
def argsOfM (dm : Nat)
    (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.ReplaceK.RAA)
    (t : MachineData) : Σ i : Ix, ConLecheX86.F2.Prove.F11.Rapp.PTA (rfvV i.1 i.2.1) × BitVec 64 :=
  ⟨(y.x.tv, y.σ.store, ddOf dm y.lim t.regs.rsp.toBitVec),
    (⟨y.σ.store, y.x.img, y.x.tv, y.a.names, y.x.kept.walk, y.x.kept.wb, y.x.kept.gen, y.lim⟩, y.lo)⟩

/-- What the native does not touch. -/
def frameOfM
    (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.ReplaceK.RAA)
    (R : SepProp) : SepProp :=
  ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

/-- The new image. -/
def imgOfM
    (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.ReplaceK.RAA)
    (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', y.x.env, keptOf y.x.kept gen' ws', y.x.hs⟩

end Knot

theorem replaceAppsK_of_rappTopCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat}
    (hnd : 48 ≤ nd) (hdm : 96 + dm ≤ cStackSlack)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rapp.rappTopC (rfvV vi0 st0) dm dd).Meets (dd + 48)
        (Kraken.Labels.label! "ib_replace_apps")) :
    (ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_apps") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine (RappK.natU_meets h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hus, hcx, hfit, h8, hlive⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  have hwl : y.x.kept.walk.length = aWords := RfvKM.kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := RfvKM.kept_stampsM hrep.2.2.2.2
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.a.p := hdi
  have he32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlive
  obtain ⟨R, hR⟩ := RfvKM.kept_splitM M y.S y.B y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept = (R ∗ walkW y.S y.x.kept) :=
    hR y.x.kept.gen y.x.kept.walk
  refine ⟨argsOfM M L dm y t.noMem, frameOfM M L y R, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.ReplaceK.replaceAppsK, ConLecheX86.F2.Prove.F7.rmC, uC, RappK.natC, withArea,
      ConLecheX86.F2.Prove.F11.Rapp.rappTopC, argsOfM, frameOfM, ConLecheX86.F2.Prove.F7.KCells,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR0, walkW, h14', h15', hdi', rfvV, declT, freshT, dwT, wTg,
      ConLecheX86.F2.Prove.View.wT]
    rw [ConLecheX86.Compose.Bridge.RappK.perm_pre]
    exact entails_refl _
  ·
    refine ⟨⟨hrep.1, ⟨⟨⟨⟨hrep.2.1, rfl, rfl, rfl⟩, hD _ _ _ hrep⟩,
      ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _⟩, rfl, rfl, rfl⟩, hsi, ?_, ?_, ?_, ?_, hwl,
      hwfit _ _ _ hrep, hst, ?_, ?_, ?_⟩, ?_⟩
    · show t.noMem.regs.rdx.toBitVec.toNat < 2 ^ 32
      rw [hdx]; exact hus
    · show t.noMem.regs.rcx.toBitVec.toNat + t.noMem.regs.rsi.toBitVec.toNat ≤ 2 ^ 64
      rw [hcx, hsi]; exact hfit
    · show t.noMem.regs.r8.toBitVec.toNat < 2 ^ 32
      rw [h8]; exact he32
    · show (y.σ.store.decodeE t.noMem.regs.r8.toBitVec.toNat).isSome
      rw [h8]; exact decode_of_live hwf hlive
    · show 48 + dm ≤ y.lim.toNat
      omega
    · intro hle
      change y.lim.toNat ≤ t.noMem.regs.rsp.toBitVec.toNat at hle
      show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ ddOf dm y.lim t.noMem.regs.rsp.toBitVec + y.lim.toNat
      unfold ddOf
      simp only [hle, ↓reduceIte]
      omega
    · show 48 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show y.lo.toNat + (ddOf dm y.lim t.noMem.regs.rsp.toBitVec + 48) ≤ t.noMem.regs.rsp.toBitVec.toNat
      unfold ddOf
      split <;> omega
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hka.1
    · show storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hka.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
    · show WrOK (t.noMem.regs.r14.toBitVec + 532#64) 4
      rw [h14]; exact hka.1.1.sub 532 4 (by omega)
    · show RdOK (t.noMem.regs.r14.toBitVec + 928#64) 8
      rw [h14]; exact RdOK.of_wr (hka.1.1.sub 928 8 (by omega))
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
  ·
    intro s
    simp only [uC, RappK.natC, withArea, ConLecheX86.F2.Prove.F11.Rapp.rappTopC, argsOfM]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hrun, hok', hv', _, hgr, hl', hs', _⟩ := hP
    obtain ⟨⟨⟨⟨hT', hg'⟩, _⟩, hfr⟩, hdl⟩ := hv'
    have hrun' : ConLecheX86.F2.Prove.F11.Replace.rapp y.a.names y.a.us 0 y.a.n y.a.e y.σ.store =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdx, ← hcx, ← h8]; exact hrun
    obtain ⟨_, hext, hdec⟩ := ConLecheX86.F2.Prove.F11.Replace.rapp_grows y.a.names y.a.us 0 y.a.n y.a.e
      y.σ.store _ _ hwf.toWF (decode_of_live hwf hlive) hrun'
    have hstep : StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_fresh hgr hfr hdl
        (ConLecheX86.F2.Prove.F11.Replace.rapp_rstep y.a.names y.a.us 0 y.a.n y.a.e y.σ.store _ _ hwf.toWF
          (decode_of_live hwf hlive) hrun').2.2.2
    have hm : @replaceAppsF2 RState I y.a.names y.a.us 0 y.a.n y.a.e y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) :=
      ConLecheX86.F2.Prove.F11.Replace.replaceApps_run y.a.names y.a.us 0 y.a.n I
        (ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩)
        (ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩)
        hwf.toWF he32 hrun'
    have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hrep.1 hext hstep
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hext hstep
    have hkrep : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe
        (imgOfM M L y img' vi' gen' ws') { y.σ with store := st' } :=
      ⟨hok', hT', (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).env_step hrep.2.2.1 hrep.1 hext hstep,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).h_step hrep.2.2.2.1 hext, RfvKM.keptOK_walkM hkept hl' hs'⟩
    have hgeom : ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x
        (imgOfM M L y img' vi' gen' ws') :=
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hg', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOfM M L y img' vi' gen' ws') (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_
      (SepProp.pure_intro ⟨hm, ⟨rfl, live_of_decode hdec⟩, hkrep, hgeom, hext, Nat.le_refl _,
        ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hgr.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F11.WalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfM, hR, keptOf_wb, keptOf_gen,
      keptOf_walk, walkW, frameOfM, h14', h15', hdi', rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [ConLecheX86.Compose.Bridge.RappK.perm_post]
    exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.RappKM

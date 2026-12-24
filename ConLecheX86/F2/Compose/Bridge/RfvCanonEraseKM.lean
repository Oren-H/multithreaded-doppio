import ConLecheX86.F2.Compose.Bridge.RfvCanonK
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Compose.Bridge.RfvEraseK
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

namespace ConLecheX86.F2.Compose.Bridge.RfvCanonEraseKM

variable [XHost]

/-! ## The canon arm -/

section KnotC

variable {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- The native's ghost at a knot call, at the map's view. -/
def argsOfCM (dm : Nat) (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.RfcArgs) (t : MachineData) :
    Σ i : ConLecheX86.F2.Compose.Bridge.RfvCanonK.IxC, ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64 :=
  ⟨(y.x.tv, y.σ.store, ddOf dm y.lim t.regs.rsp.toBitVec, y.a.mws, y.a.pfvs),
    (⟨y.σ.store, y.x.img, y.x.tv, .canon (y.a.pfvs.map BitVec.toNat), y.x.kept.walk, y.x.kept.wb, y.x.kept.gen,
      y.lim⟩, y.lo)⟩

/-- What the native does not touch, at the map's view. -/
def frameOfCM (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.RfcArgs) (R : SepProp) : SepProp :=
  ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

/-- The new image, at the map's view. -/
def imgOfCM (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.RfcArgs) (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', y.x.env, keptOf y.x.kept gen' ws', y.x.hs⟩

end KnotC

theorem replaceCanonK_of_rfvTopCM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat}
    (hnd : 32 ≤ nd) (hdm : 80 + dm ≤ cStackSlack)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars")) :
    (ConLecheX86.F2.Prove.F11.replaceCanonK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine (ConLecheX86.F2.Compose.Bridge.RfvCanonK.natUC_meets h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive, hlv, hcm⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, ⟨hra, hrl⟩, harea⟩ := hacc
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  have hwl : y.x.kept.walk.length = aWords := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_stampsM hrep.2.2.2.2
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.a.mA := hdi
  have hok : ConLecheX86.F2.Compose.Bridge.RfvCanonK.CanonOK y.a.mA y.a.mws y.a.pfvs := by
    refine ⟨hcm.1, hcm.2.1, hcm.2.2, ?_, hrl⟩
    have hra' : RdOK y.a.mA (8 * y.a.mws.length) := hra
    rw [hcm.1] at hra'
    exact hra'
  have hfok : FvMapOK y.σ.store (.canon (y.a.pfvs.map BitVec.toNat)) := by
    show ∀ x ∈ y.a.pfvs.map BitVec.toNat, (y.σ.store.decodeE x).isSome
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact decode_of_live hwf (hlv v hv)
  have hown : ∀ {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V), x.F = .canon (y.a.pfvs.map BitVec.toNat) →
      ConLecheX86.F2.Compose.Bridge.RfvCanonK.ownC y.a.mws y.a.pfvs x t.noMem = ConLecheX86.Prove.F11.RfcArgs.cells y.a := fun x hF => by
    rw [ConLecheX86.F2.Compose.Bridge.RfvCanonK.ownC_of hF
      (show ConLecheX86.F2.Compose.Bridge.RfvCanonK.CanonOK t.noMem.regs.rdi.toBitVec y.a.mws y.a.pfvs from hdi' ▸ hok)]
    exact congrArg (fun M => (M ↦₆₄ᵣ* y.a.mws) ∗ ((y.a.mws.getD 1 0#64) ↦₃₂ᵣ* y.a.pfvs)) hdi'
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_splitM M y.S y.B y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept = (R ∗ walkW y.S y.x.kept) :=
    hR y.x.kept.gen y.x.kept.walk
  refine ⟨argsOfCM M L dm y t.noMem, frameOfCM M L y R, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.replaceCanonK, ConLecheX86.F2.Prove.F7.rmC, uC, ConLecheX86.F2.Compose.Bridge.RfvCanonK.natCC, withArea, lendC, argsOfCM, frameOfCM, ConLecheX86.F2.Prove.F7.KCells,
      ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR0, walkW, h14', h15',
      hown, qF, rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [perm_pre]
    exact entails_refl _
  ·
    refine ⟨⟨hrep.1, ⟨⟨⟨⟨hrep.2.1, rfl, rfl, rfl⟩, hD _ _ _ hrep⟩, ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _⟩, rfl, rfl, rfl⟩, hfok, ?_, ?_,
      hwl, hwfit _ _ _ hrep, hst, ?_, ?_, ?_⟩, ?_⟩
    · show t.noMem.regs.rsi.toBitVec.toNat < 2 ^ 32
      rw [hsi]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlive
    · show (y.σ.store.decodeE t.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [hsi]; exact decode_of_live hwf hlive
    · show 48 + dm ≤ y.lim.toNat
      omega
    · intro hle
      change y.lim.toNat ≤ t.noMem.regs.rsp.toBitVec.toNat at hle
      show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ ddOf dm y.lim t.noMem.regs.rsp.toBitVec + y.lim.toNat
      unfold ddOf
      simp only [hle, ↓reduceIte]
      omega
    · show 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show y.lo.toNat + (ddOf dm y.lim t.noMem.regs.rsp.toBitVec + 32) ≤ t.noMem.regs.rsp.toBitVec.toNat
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
    simp only [uC, ConLecheX86.F2.Compose.Bridge.RfvCanonK.natCC, withArea, lendC, hown, qF', argsOfCM]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hrun, hok', hv', _, hgr, hl', hs', _⟩ := hP
    obtain ⟨⟨⟨⟨hT', hg'⟩, _⟩, hfr⟩, hdl⟩ := hv'
    have hrun' : ConLecheX86.F2.Prove.F11.Replace.rfv (.canon (y.a.pfvs.map BitVec.toNat)) y.a.e y.σ.store =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hsi]; exact hrun
    obtain ⟨_, hext, hdec⟩ := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf hfok (decode_of_live hwf hlive) hrun'
    have hstep : StoreStep2 y.σ.store st' y.x.img img' := storeStep_of_fresh hgr hfr hdl
      (ConLecheX86.F2.Prove.F11.Replace.rfv_rstep hwf hfok (decode_of_live hwf hlive) hrun').2.2.2
    have hm : @targetCanonParamsF2 RState I (y.a.pfvs.map BitVec.toNat) y.a.e y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) :=
      ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVars_T ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ hwf hfok hrun'
    have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hrep.1 hext hstep
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hext hstep
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfCM M L y img' vi' gen' ws')
        { y.σ with store := st' } :=
      ⟨hok', hT', (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).env_step hrep.2.2.1 hrep.1 hext hstep,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).h_step hrep.2.2.2.1 hext,
        ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM hkept hl' hs'⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfCM M L y img' vi' gen' ws') :=
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hg', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOfCM M L y img' vi' gen' ws') (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, ⟨rfl, live_of_decode hdec⟩, hkrep, hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      imgOfCM, hR, keptOf_wb, keptOf_gen, keptOf_walk, walkW, frameOfCM, h14', h15',
      rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [perm_post]
    exact entails_refl _

/-! ## The erase arm -/

section KnotE

variable {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

/-- The native's ghost at a knot call, at the map's view. -/
def argsOfEM (dm : Nat) (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.RfeArgs) (t : MachineData) :
    Σ i : ConLecheX86.F2.Compose.Bridge.RfvEraseK.IxE, ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64 :=
  ⟨(y.x.tv, y.σ.store, ddOf dm y.lim t.regs.rsp.toBitVec, y.a.mws),
    (⟨y.σ.store, y.x.img, y.x.tv, .erase, y.x.kept.walk, y.x.kept.wb, y.x.kept.gen, y.lim⟩, y.lo)⟩

/-- What the native does not touch, at the map's view. -/
def frameOfEM (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.RfeArgs) (R : SepProp) : SepProp :=
  ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

/-- The new image, at the map's view. -/
def imgOfEM (y : KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) ConLecheX86.Prove.F11.RfeArgs) (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32)
    (ws' : List (BitVec 64)) : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', y.x.env, keptOf y.x.kept gen' ws', y.x.hs⟩

end KnotE

theorem replaceEraseK_of_rfvTopCM {L2 : Lim2} (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI)
    (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat}
    (hnd : 32 ≤ nd) (hdm : 80 + dm ≤ cStackSlack)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32) (Kraken.Labels.label! "ib_replace_fvars")) :
    (ConLecheX86.F2.Prove.F11.replaceEraseK T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine (ConLecheX86.F2.Compose.Bridge.RfvEraseK.natUE_meets h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive, hem⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, hra, harea⟩ := hacc
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  have hwl : y.x.kept.walk.length = aWords := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_stampsM hrep.2.2.2.2
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.a.mA := hdi
  have hok : ConLecheX86.F2.Compose.Bridge.RfvEraseK.EraseOK y.a.mA y.a.mws := by
    refine ⟨hem.1, hem.2, ?_⟩
    have hra' : RdOK y.a.mA (8 * y.a.mws.length) := hra
    rw [hem.1] at hra'
    exact hra'
  have hown : ∀ {V : Tables2} (x : ConLecheX86.F2.Prove.F11.Rfv.TA V), x.F = .erase →
      ConLecheX86.F2.Compose.Bridge.RfvEraseK.ownE y.a.mws x t.noMem = (y.a.mA ↦₆₄* y.a.mws) := fun x hF => by
    rw [ConLecheX86.F2.Compose.Bridge.RfvEraseK.ownE_of hF (show ConLecheX86.F2.Compose.Bridge.RfvEraseK.EraseOK t.noMem.regs.rdi.toBitVec y.a.mws from hdi' ▸ hok)]
    exact congrArg (· ↦₆₄* y.a.mws) hdi'
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_splitM M y.S y.B y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept = (R ∗ walkW y.S y.x.kept) :=
    hR y.x.kept.gen y.x.kept.walk
  refine ⟨argsOfEM M L dm y t.noMem, frameOfEM M L y R, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.replaceEraseK, ConLecheX86.F2.Prove.F7.rmC, uC, ConLecheX86.F2.Compose.Bridge.RfvEraseK.natCE, withArea, lendC, argsOfEM, frameOfEM, ConLecheX86.Prove.F11.RfeArgs.cells,
      ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR0, walkW, h14', h15',
      hown, qF, rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [perm_pre]
    exact entails_refl _
  ·
    refine ⟨⟨hrep.1, ⟨⟨⟨⟨hrep.2.1, rfl, rfl, rfl⟩, hD _ _ _ hrep⟩, ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _⟩, rfl, rfl, rfl⟩, trivial, ?_, ?_,
      hwl, hwfit _ _ _ hrep, hst, ?_, ?_, ?_⟩, ?_⟩
    · show t.noMem.regs.rsi.toBitVec.toNat < 2 ^ 32
      rw [hsi]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hlive
    · show (y.σ.store.decodeE t.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [hsi]; exact decode_of_live hwf hlive
    · show 48 + dm ≤ y.lim.toNat
      omega
    · intro hle
      change y.lim.toNat ≤ t.noMem.regs.rsp.toBitVec.toNat at hle
      show t.noMem.regs.rsp.toBitVec.toNat + 48 + dm ≤ ddOf dm y.lim t.noMem.regs.rsp.toBitVec + y.lim.toNat
      unfold ddOf
      simp only [hle, ↓reduceIte]
      omega
    · show 32 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show y.lo.toNat + (ddOf dm y.lim t.noMem.regs.rsp.toBitVec + 32) ≤ t.noMem.regs.rsp.toBitVec.toNat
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
    simp only [uC, ConLecheX86.F2.Compose.Bridge.RfvEraseK.natCE, withArea, lendC, hown, qF', argsOfEM]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hrun, hok', hv', _, hgr, hl', hs', _⟩ := hP
    obtain ⟨⟨⟨⟨hT', hg'⟩, _⟩, hfr⟩, hdl⟩ := hv'
    have hrun' : ConLecheX86.F2.Prove.F11.Replace.rfv .erase y.a.e y.σ.store = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hsi]; exact hrun
    have hfok : FvMapOK y.σ.store .erase := trivial
    obtain ⟨_, hext, hdec⟩ := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf hfok (decode_of_live hwf hlive) hrun'
    have hstep : StoreStep2 y.σ.store st' y.x.img img' := storeStep_of_fresh hgr hfr hdl
      (ConLecheX86.F2.Prove.F11.Replace.rfv_rstep hwf hfok (decode_of_live hwf hlive) hrun').2.2.2
    have hm : @eraseFVarTysF2 RState I y.a.e y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) :=
      ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVars_T ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ hwf hfok hrun'
    have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hrep.1 hext hstep
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hext hstep
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfEM M L y img' vi' gen' ws')
        { y.σ with store := st' } :=
      ⟨hok', hT', (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).env_step hrep.2.2.1 hrep.1 hext hstep,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).h_step hrep.2.2.2.1 hext,
        ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM hkept hl' hs'⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfEM M L y img' vi' gen' ws') :=
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hg', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOfEM M L y img' vi' gen' ws') (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, ⟨rfl, live_of_decode hdec⟩, hkrep, hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hstep.1.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      imgOfEM, hR, keptOf_wb, keptOf_gen, keptOf_walk, walkW, frameOfEM, ConLecheX86.Prove.F11.RfeArgs.cells, h14', h15',
      rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [perm_post]
    exact entails_refl _

end ConLecheX86.F2.Compose.Bridge.RfvCanonEraseKM

/-! Axiom print. -/

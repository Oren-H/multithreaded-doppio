import ConLecheX86.F2.Compose.Bridge.RfvIC
import ConLecheX86.F2.Compose.Bridge.RfvKM
import ConLecheX86.F2.Compose.Bridge.MentAnyIM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.WalkFuelK
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

namespace ConLecheX86.F2.Compose.Bridge.CbcXM

section Rfv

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
open ConLecheX86.Compose.Bridge.RfvIC (roPlain_FvmRO fvmRO_fvRO IxI perm_preI perm_postI)
open ConLecheX86.F2.Compose.Bridge.RfvIC (ownRO natCI natUI_meets)

variable [XHost]

section Ib

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH)
  (I : IndCtx RState)
  (I_eq : I = ConLecheX86.F2.Prove.F11.indCtxK K IndCtx.checkConstantVal false)
  (cn : ∀ (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)), (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x).NoRO)

/-- The tier at the whole view. -/
abbrev tierWM : ConLecheX86.F2.Prove.F11.TierI := ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩

/-- The native's ghost at an F11 call. -/
def argsOfIM (dm : Nat) (y : IArgs (tierWM M L K I I_eq cn) ConLecheX86.Prove.F11.G4.RfA) (t : MachineData) :
    Σ i : IxI, ConLecheX86.F2.Prove.F11.Rfv.TA (rfvV i.1 i.2.1) × BitVec 64 :=
  ⟨(y.x.tv, y.σ.store, ddOf dm y.lim t.regs.rsp.toBitVec, y.a.mws),
    (⟨y.σ.store, y.x.img, y.x.tv, y.a.f, y.x.kept.walk, y.x.kept.wb, y.x.kept.gen, y.lim⟩, y.lo)⟩

/-- What the native does not touch: the environment, the H area, the other kept tables, the fuel and tower
words, and the W_IB room. -/
def frameOfIM (y : IArgs (tierWM M L K I I_eq cn) ConLecheX86.Prove.F11.G4.RfA) (R : SepProp) : SepProp :=
  ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    R ∗ ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false ∗
    IbRoom y.S y.rb y.rt y.rl

/-- The new image. -/
def imgOfIM (y : IArgs (tierWM M L K I I_eq cn) ConLecheX86.Prove.F11.G4.RfA) (img' : StoreImg2) (vi' : StoreTImg)
    (gen' : BitVec 32) (ws' : List (BitVec 64)) : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', y.x.env, keptOf y.x.kept gen' ws', y.x.hs⟩

end Ib

set_option maxHeartbeats 1600000 in
theorem replaceFVarsIC_of_rfvTopCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat}
    (hnd : 32 ≤ nd) (hdm : 80 + dm ≤ cStackSlack)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32)
        (Kraken.Labels.label! "ib_replace_fvars")) :
    (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine (natUI_meets h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hlive, hfok⟩, hrep, _, hslack, hneed, hroom⟩ := hargs
  obtain ⟨hka, hra, _, harea⟩ := hacc
  have hwf : y.σ.store.WF2 := hrep.1.wf2
  have hwl : y.x.kept.walk.length = aWords := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_stampsM hrep.2.2.2.2
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + cStackSlack ≤ y.lim.toNat := hslack
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdi' : t.regs.rdi.toBitVec = y.a.mA := hdi
  obtain ⟨R, hR⟩ := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_splitM M y.S y.B y.x.kept
  have hR0 : ConLecheX86.F2.Prove.View.WholeM.keptCellsW M y.S y.B y.x.kept = (R ∗ walkW y.S y.x.kept) :=
    hR y.x.kept.gen y.x.kept.walk
  refine ⟨argsOfIM M L K I I_eq cn dm y t.noMem, frameOfIM M L K I I_eq cn y R, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC, ConLecheX86.F2.Prove.F11.ibC, uC, natCI, withArea,
      lendC, ownRO, qF, argsOfIM, frameOfIM, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords,
      ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, hR0,
      walkW, h14', h15', hdi', rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [perm_preI]
    exact entails_refl _
  ·
    refine ⟨⟨hrep.1, ⟨⟨⟨⟨hrep.2.1, rfl, rfl, rfl⟩, hD _ _ _ hrep⟩,
      ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _⟩, rfl, rfl, rfl⟩, hfok,
      ?_, ?_, hwl, hwfit _ _ _ hrep, hst, ?_, ?_, ?_⟩, ?_⟩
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
    simp only [uC, natCI, withArea, lendC, ownRO, qF', argsOfIM]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hrun, hok', hv', hvacc, hgr, hl', hs', _⟩ := hP
    obtain ⟨⟨⟨⟨hT', hg'⟩, _⟩, hfr⟩, hdl⟩ := hv'
    have hrun' : ConLecheX86.F2.Prove.F11.Replace.rfv y.a.f y.a.e y.σ.store =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hsi]; exact hrun
    obtain ⟨_, hext, hdec⟩ := ConLecheX86.F2.Prove.F11.Replace.rfv_grows hwf hfok (decode_of_live hwf hlive) hrun'
    have hstep : StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_fresh hgr hfr hdl
        (ConLecheX86.F2.Prove.F11.Replace.rfv_rstep hwf hfok (decode_of_live hwf hlive) hrun').2.2.2
    have hm : @replaceFVarsF2 RState I y.a.f y.a.e y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) :=
      ConLecheX86.F2.Prove.F11.ReplaceK.replaceFVars_T ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ hwf hfok hrun'
    have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hrep.2.2.2.2 hrep.1 hext hstep
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfIM M L K I I_eq cn y img' vi' gen' ws')
        { y.σ with store := st' } :=
      ⟨hok', hT', (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).env_step hrep.2.2.1 hrep.1 hext hstep, (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).h_step hrep.2.2.2.1 hext,
        ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM hkept hl' hs'⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfIM M L K I I_eq cn y img' vi' gen' ws') :=
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hg', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    have hacc' : KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B (imgOfIM M L K I I_eq cn y img' vi' gen' ws') :=
      ⟨ConLecheX86.Prove.Store.StoreAcc2.of_geom hka.1 hgr.len hgr.tabs, by rw [← h14']; exact hvacc,
        hka.2.2.1, hka.2.2.2.1, ConLecheX86.F2.Compose.Bridge.MentAnyIM.keptAcc_keptOfM (M := M) (S := y.S) (B := y.B) hka.2.2.2.2 (hl'.trans hwl.symm)⟩
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right
      { y.σ with store := st' } (Entails.sepExists_right (imgOfIM M L K I I_eq cn y img' vi' gen' ws')
        (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, ⟨rfl, live_of_decode hdec⟩, hkrep,
      ConLecheX86.F2.Prove.F11.IGeom.of_kgeom _ hgeom, hacc', hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hgr.old, Nat.le_refl _, hroom⟩)
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj, sepConj_emp]
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.F11.WalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfIM, hR, keptOf_wb, keptOf_gen,
      keptOf_walk, walkW, frameOfIM, h14', h15', hdi', rfvV, declT, freshT, dwT, wTg, ConLecheX86.F2.Prove.View.wT]
    rw [perm_postI]
    exact entails_refl _

/-- **B80 at the whole view**: `replaceFVarsIC_of_rfvTopC` with the walk area's fit discharged by the whole
view's own law. -/
theorem replaceFVarsIC_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {dm nd : Nat}
    (hnd : 32 ≤ nd) (hdm : 80 + dm ≤ cStackSlack)
    (hD : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.F11.Rfv.rfvTopC (rfvV vi0 st0) dm dd).Meets (dd + 32)
        (Kraken.Labels.label! "ib_replace_fvars")) :
    (ConLecheX86.F2.Prove.F11.G4.replaceFVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_replace_fvars") :=
  replaceFVarsIC_of_rfvTopCM M L T hV hnd hdm (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) hD h

end Rfv

/-! ## `ib_fvar_range` in the F11 I-form over the map -/

section Fvar

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Compose.Bridge.WalkFuelK (meets_refine_res ent_of_eq)
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

section Ib

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (K : EnvV → Nat → Bool → KnotH) (I : IndCtx RState)
  (I_eq : I = ConLecheX86.F2.Prove.F11.indCtxK K IndCtx.checkConstantVal false)
  (cn : ∀ (S B : BitVec 64) (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)), (KCells (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) S B x).NoRO)

/-- The tier at the whole view. -/
abbrev tierWFM : ConLecheX86.F2.Prove.F11.TierI := ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩

/-- The native's ghost at an F11 call (model state the knot's `RState`). -/
def argsOfM (y : IArgs (tierWFM M L K I I_eq cn) E1) : ConLecheX86.F2.Prove.F11.G0.FArgs RState :=
  ⟨y.σ, y.x.img, y.lim, y.x.kept.gen, y.x.kept.wb, y.x.kept.walk, y.lo⟩

/-- What the native does not touch: the knot's frame (tower `false`) and the W_IB room. -/
def frameOfM (y : IArgs (tierWFM M L K I I_eq cn) E1) : SepProp :=
  ConLecheX86.F2.Compose.Bridge.WalkFuelK.storeRest y.S y.x.img ∗ wT.cells y.S y.x.tv ∗ wEnvCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept ∗
    ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S false ∗
    IbRoom y.S y.rb y.rt y.rl

/-- The new image: the walk memo's generation and area replaced. -/
def imgOfM (y : IArgs (tierWFM M L K I I_eq cn) E1) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨y.x.img, y.x.tv, y.x.env, ConLecheX86.F2.Compose.Bridge.RfvK.keptOf y.x.kept gen' ws', y.x.hs⟩

end Ib

set_option maxHeartbeats 1600000 in
theorem fvarRangeIC_of_fvarRangeCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat}
    {entry : Int64} (hnd : 16 ≤ nd)
    (hwfit : ∀ fe (x : KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ, KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (h : (@ConLecheX86.F2.Prove.F11.G0.fvarRangeC _ RState T.I).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hstI : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  refine meets_refine_res h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hlive⟩, hrep, _, hslack, hneed, hroom⟩ := hargs
  obtain ⟨hka, _, _, harea⟩ := hacc
  have hwf : y.σ.store.WF := hrep.1.wf
  have hwl : y.x.kept.walk.length = aWords := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_walkLenM hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := ConLecheX86.F2.Compose.Bridge.RfvKM.kept_stampsM hrep.2.2.2.2
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + 1048576 ≤ y.lim.toNat := hslack
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have h32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive
  have hmod : t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32 = y.a.e := by
    rw [show t.noMem.regs.rdi.toBitVec.toNat = y.a.e from hdi]; exact Nat.mod_eq_of_lt h32
  refine ⟨argsOfM M L K I I_eq cn y, frameOfM M L K I I_eq cn y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.G4.fvarRangeIC, ConLecheX86.F2.Prove.F11.ibC, ConLecheX86.F2.Prove.F11.G0.fvarRangeC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM, frameOfM, ConLecheX86.F2.Compose.Bridge.WalkFuelK.storeRest, KCells,
      StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.WholeM.keptRestW, h14', h15', wT]
    refine ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl
  ·
    refine ⟨?_, ?_, hwl, hst, hwfit _ _ _ hrep, ?_, ?_⟩
    · show ConLecheX86.F2.Prove.F11.G0.ArenaR (I.store y.σ) y.x.img
      rw [hstI]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
    · show ((I.store y.σ).viewE? (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
      rw [hstI, hmod]; exact hlive
    · show y.lo.toNat + 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show y.lo.toNat + 48 ≤ y.lim.toNat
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
    intro s hres
    obtain ⟨r, hr, hrax⟩ := hres
    change @fvarB RState I coreWalkFuel (t.noMem.regs.rdi.toBitVec.toNat % 2 ^ 32) y.σ = .ok (r, y.σ) at hr
    rw [hmod] at hr
    simp only [ConLecheX86.F2.Prove.F11.G0.fvarRangeC, ConLecheX86.F2.Prove.F11.G0.Arena, G0.StackMem, argsOfM]
    simp only [sepExists_sepConj]
    refine sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hl', hs'⟩ := hP
    have hkrep : KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe (imgOfM M L K I I_eq cn y gen' ws') y.σ :=
      ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, ConLecheX86.F2.Compose.Bridge.RfvKM.keptOK_walkM hrep.2.2.2.2 hl' hs'⟩
    have hgeom : KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x (imgOfM M L K I I_eq cn y gen' ws') :=
      ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    have hacc' : KAcc (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.S y.B (imgOfM M L K I I_eq cn y gen' ws') :=
      ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, ConLecheX86.F2.Compose.Bridge.MentAnyIM.keptAcc_keptOfM (M := M) (S := y.S) (B := y.B) hka.2.2.2.2 (hl'.trans hwl.symm)⟩
    refine Entails.sepExists_right r (Entails.sepExists_right y.σ
      (Entails.sepExists_right (imgOfM M L K I I_eq cn y gen' ws') (Entails.sepExists_right y.φ
        (Entails.sepExists_right y.rt ?_))))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hr, hrax, hkrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom _ hgeom, hacc', Store.Ext.refl _,
      Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom⟩)
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    simp only [KCells, StoreCells2, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F11.WalkCells,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfM, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
      ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Compose.Bridge.RfvK.keptOf, frameOfM,
      ConLecheX86.F2.Compose.Bridge.WalkFuelK.storeRest, h14', h15', wT]
    refine ent_of_eq ?_
    try simp only [emp_sepConj, sepConj_emp]
    ac_rfl

theorem fvarRangeIC_wholeM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {nd : Nat} (hnd : 16 ≤ nd)
    {entry : Int64} (h : (@ConLecheX86.F2.Prove.F11.G0.fvarRangeC _ RState T.I).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.G4.fvarRangeIC T nd).Meets 0 entry :=
  fvarRangeIC_of_fvarRangeCM M L T hV hnd (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) h

end Fvar

end ConLecheX86.F2.Compose.Bridge.CbcXM

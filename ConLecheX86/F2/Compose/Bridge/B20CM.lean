import ConLecheX86.F2.Compose.Bridge.B20C
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.StoreTables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Model ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.F7 ConLecheX86.Prove.View ConLecheX86.Prove.Kept ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Prove.F11.Iota.PartsOf (LLA)
open ConLecheX86.Compose.Bridge.B20 (runStoreW_of ent_of_eq)
open ConLecheX86.F2.Compose.Bridge.B20 (Ix liftV natC natU_meets)
open ConLecheX86.F2.Compose.Bridge.B20C (lift_Tc)

namespace ConLecheX86.F2.Compose.Bridge.B20CM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

variable [XHost]

section Knot

variable (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

def argsOfM (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) LLA) (t : MachineData) :
    Σ i : Ix, ConLecheX86.F2.Prove.Walk.LooseArgs (liftV i.1 i.2.1) × BitVec 64 :=
  ⟨(y.x.tv, y.σ.store, t.regs.rsp.toBitVec.toNat - y.lo.toNat - 16),
    (⟨y.σ.store, y.x.img, y.x.tv, y.x.kept.walk, y.x.kept.wb, y.x.kept.gen, y.lim⟩, y.lo)⟩

/-- What the native does not touch, at the map's view (`B20C.frameOf` with the map's `keptRestW`). -/
def frameOfM (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) LLA) : SepProp :=
  ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept ∗
    ConLecheX86.Prove.F7.FuelCell y.S y.φ ∗ ConLecheX86.Prove.F7.TowerCell y.S y.e

/-- The new image at the map's view (`B20C.imgOf`). -/
def imgOfM (y : ConLecheX86.F2.Prove.F7.KArgs (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) LLA)
    (img' : StoreImg2) (vi' : StoreTImg) (gen' : BitVec 32) (ws' : List (BitVec 64)) :
    ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) :=
  ⟨img', vi', y.x.env, { y.x.kept with gen := gen', walk := ws' }, y.x.hs⟩

end Knot

section Twin

open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Kept
  ConLecheX86.F2.Prove.Walk

variable (M : LMap) {L2 : ConLecheX86.Model.Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

set_option maxHeartbeats 1600000 in
theorem liftLooseCK_of_liftLooseC'M 
    (hkwl : ∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → k.walk.length = aWords)
    (hkst : ∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → StampsLe k.gen k.walk)
    (hkw : ∀ {fe img k σ} {gen' : BitVec 32} {ws' : List (BitVec 64)},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → ws'.length = aWords →
      StampsLe gen' ws' →
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k gen' ws') σ)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {mk nd : Nat}
    {entry : Int64} (hnd : 16 ≤ nd) (hmk : 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    (h : ∀ (vi0 : StoreTImg) (st0 : Store) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC' (liftV vi0 st0) mk dd).Meets (dd + 16) entry) :
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  refine Contract.Meets.refine (natU_meets h) ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, _, _, hslack, hneed⟩ := hargs
  obtain ⟨hka, _, harea⟩ := hacc
  have hwf2 : y.σ.store.WF2 := hrep.1.wf2
  have hwf : y.σ.store.WF := hwf2.toWF
  have hwl : y.x.kept.walk.length = aWords := hkwl hrep.2.2.2.2
  have hst : StampsLe y.x.kept.gen y.x.kept.walk := hkst hrep.2.2.2.2
  simp only at hneed
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have hslack' : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat := hslack
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  refine ⟨argsOfM M L y t.noMem, frameOfM M L y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show _ ⊢ _
    simp only [ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.Compose.Bridge.RfvK.uC,
      natC, ConLecheX86.Compose.Bridge.withArea, ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC',
      ConLecheX86.F2.Prove.Walk.liftLooseC, ConLecheX86.Prove.Walk.LiftCells, argsOfM, frameOfM,
      ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW,
      ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Prove.View.walkCellsW,
      h14', h15', liftV, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT,
      ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.View.wT]
    refine ConLecheX86.Compose.Bridge.B20.ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl
  ·
    refine ⟨⟨⟨hrep.1, ⟨⟨⟨hrep.2.1, rfl, rfl, rfl⟩, hD _ _ _ hrep⟩,
      ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _⟩, ?_, ?_, hwl, hwfit _ _ _ hrep, hst, ?_, ?_⟩, ?_⟩, ?_⟩
    · show t.noMem.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlive
    · show (y.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat).isSome
      rw [hdi]; exact ConLecheX86.F2.Compose.Bridge.RfvK.decode_of_live hwf2 hlive
    · show 48 + mk ≤ y.lim.toNat
      omega
    · intro hle
      change y.lim.toNat ≤ t.noMem.regs.rsp.toBitVec.toNat at hle
      show t.noMem.regs.rsp.toBitVec.toNat + 32 + mk ≤
        (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat - 16) + y.lim.toNat
      omega
    · show 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · show y.lo.toNat + (t.noMem.regs.rsp.toBitVec.toNat - y.lo.toNat - 16 + 16) ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hka.1
    · show storeT2.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hka.2.1
    · show WrOK y.x.kept.wb (8 * aWords)
      rw [← hwl]; first | exact hka.2.2.2.2.2.2.2.2.2 | exact hka.2.2.2.2.2.2.2.2.2.1
  ·
    intro s
    simp only [ConLecheX86.Compose.Bridge.RfvK.uC, natC, ConLecheX86.Compose.Bridge.withArea,
      ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseC', ConLecheX86.F2.Prove.Walk.liftLooseC, argsOfM]
    simp only [sepConj_sepExists, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun gen' => sepExists_elim fun ws' => ?_
    simp only [sepConj_pure_left_comm, sepConj_assoc]
    refine pure_elim fun hP => ?_
    obtain ⟨hrun, hok', hv', _, hgr, hl', hs', _⟩ := hP
    obtain ⟨⟨⟨hT', hg'⟩, _⟩, hfr⟩ := hv'
    rw [hsi, hdi, hdx] at hrun
    have hdE := ConLecheX86.F2.Compose.Bridge.RfvK.decode_of_live hwf2 hlive
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdE
    have hnev : liftLBWF2 memoNever y.σ.store y.a.n y.a.e y.a.c = some (s.regs.rax.toBitVec.toNat, st') := by
      rw [ConLecheX86.F2.Prove.Walk.liftLBW_policy_indep memoNever memoAlways hwf hdE]; exact hrun
    obtain ⟨_, hgrows, hdec⟩ := ConLecheX86.Link.liftLBW_specF2 hwf hE hrun
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hstep : StoreStep2 y.σ.store st' y.x.img img' :=
      ConLecheX86.F2.Compose.Bridge.storeStep_of_fresh hgr hfr ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hwf hok'.wf2.toWF hgrows)
    have hm : @liftLooseBVarsFastF2 RState I coreWalkFuel y.a.n y.a.c y.a.e y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' }) :=
      lift_Tc ⟨ConLecheX86.F2.Prove.View.WholeM.wholeKView M L, K, I, I_eq, cn⟩ hnev
    have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hrep.1 hext hstep
        | exact (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).kept_step hrep.2.2.2.2 hext hstep
    have hkrep : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe
        (imgOfM M L y img' vi' gen' ws') { y.σ with store := st' } :=
      ⟨hok', hT', (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).env_step hrep.2.2.1 hrep.1 hext hstep,
        (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L).h_step hrep.2.2.2.1 hext,
        hkw hkept hl' hs'⟩
    have hgeom : ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.x
        (imgOfM M L y img' vi' gen' ws') :=
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hg', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hl'.trans hwl.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩
    have hlv := ConLecheX86.Compose.Bridge.RfvK.live_of_decode (st := st') (h := s.regs.rax.toBitVec.toNat)
      (by rw [hdec]; rfl)
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (imgOfM M L y img' vi' gen' ws') (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (SepProp.pure_intro ⟨hm, ⟨rfl, hlv⟩, hkrep, hgeom, hext, Nat.le_refl _,
      ConLecheX86.F2.Prove.F7.KPadsKept.of_old hrep.1.top hgr.old⟩)
    simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell,
      ConLecheX86.Prove.Walk.LiftCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, imgOfM,
      ConLecheX86.F2.Prove.View.WholeM.keptCellsW, ConLecheX86.F2.Prove.View.WholeM.keptRestW, ConLecheX86.F2.Prove.View.walkCellsW,
      frameOfM, h14', h15', liftV, ConLecheX86.F2.Compose.Bridge.freshT, ConLecheX86.F2.Compose.Bridge.dwT,
      ConLecheX86.F2.Compose.Bridge.wTg, ConLecheX86.F2.Prove.View.wT]
    refine ConLecheX86.Compose.Bridge.B20.ent_of_eq ?_
    simp only [emp_sepConj, sepConj_emp]
    ac_rfl

theorem liftLooseCK_meetsM 
    (hkwl : ∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → k.walk.length = aWords)
    (hkst : ∀ {k : ConLecheX86.F2.Prove.View.KeptW} {fe img σ},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → StampsLe k.gen k.walk)
    (hkw : ∀ {fe img k σ} {gen' : BitVec 32} {ws' : List (BitVec 64)},
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img k σ → ws'.length = aWords →
      StampsLe gen' ws' →
      ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 fe img (ConLecheX86.F2.Compose.Bridge.RfvK.keptOf k gen' ws') σ)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {mk nd : Nat}
    (hnd : 16 ≤ nd) (hmk : 48 + mk ≤ ConLecheX86.Prove.F7.cStackSlack)
    (hwfit : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      x.kept.wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (hD : ∀ fe (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) σ,
      ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ → DeclWordOK2 σ.store x.img.us)
    {k : Nat} (hk : X86WP.XInfixAt ConLecheX86.F2.Prove.Walk.LiftCode.code k)
    (cal : ∀ vi0 : StoreTImg, ConLecheX86.F2.Prove.Walk.Callees
      (ConLecheX86.F2.Compose.Bridge.dwT (ConLecheX86.F2.Compose.Bridge.wTg vi0)) mk) :
    (ConLecheX86.F2.Prove.F11.Iota.PartsOf.liftLooseCK T nd).Meets 0 (Kraken.Labels.label! "lift_loose") :=
  liftLooseCK_of_liftLooseC'M M L hkwl hkst hkw T hV hnd hmk hwfit hD fun vi0 st0 dd =>
    have c := ConLecheX86.F2.Compose.Bridge.Walk.Callees.fresh (cal vi0) st0
    ConLecheX86.F2.Prove.Walk.LiftGo.liftLoose_meets hk (liftV vi0 st0) mk dd c.keep c.decl c.app c.lam c.pi
      c.bvar c.letE c.proj c.wrap

end Twin

end ConLecheX86.F2.Compose.Bridge.B20CM

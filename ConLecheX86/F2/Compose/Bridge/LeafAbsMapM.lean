import ConLecheX86Text.Version14
import ConLecheX86.F2.Compose.Bridge.LeafAbsA
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Compose.Bridge.Reindex
import ConLecheX86.F2.Compose.Bridge.DeclHDM
import ConLecheX86.F2.Compose.Bridge.WalkFitM
import ConLecheX86.F2.Compose.Bridge.MakerKM
import ConLecheX86.F2.Prove.View.WholeM
import ConLecheX86.F2.Prove.F0.LayoutMap
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Tactic.XentU2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.View ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.View ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.LeafAbsMapM
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge
open ConLecheX86.F2.Compose.Bridge.LeafAbsA (absV keptNew fixA liveE_decodes)
variable {L2 : ConLecheX86.Model.Lim2}

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The bridge at one reservation and one entry state** (one `Contract.Meets.refine`). -/
theorem fixA_ofM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {mk nd : Nat} {entry : Int64}
    (hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState), ConLecheX86.F2.Prove.F7.KRep T.V fe x σ → DeclWordOK2 σ.store x.img.us)
    (hwfit : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)) (σ : RState), ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) fe x σ →
      (x.kept : ConLecheX86.F2.Prove.View.KeptW).wb.toNat + 8 * aWords ≤ 2 ^ 64)
    (h : ∀ (st0 : Store) (vi0 : StoreTImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.walkAbsRangeC (absV vi0 st0) mk dd).Meets (dd + 16) entry)
    (hnd : 16 ≤ nd) (hmk : 48 + mk ≤ cStackSlack)
    (dd : Nat) (st0 : Store) (vi0 : T.V.T.Img) :
    (fixA T nd dd st0 vi0).Meets 0 entry := by
  obtain ⟨V, K, I, I_eq, cn⟩ := T
  subst hV
  have hst : ∀ s, I.store s = s.store := ConLecheX86.F2.Prove.F11.TierI.store_eq ⟨_, K, I, I_eq, cn⟩
  have hset : ∀ s st, I.setStore s st = { s with store := st } := ConLecheX86.F2.Prove.F11.TierI.setStore_eq ⟨_, K, I, I_eq, cn⟩
  refine Contract.Meets.refine (meets_area (h st0 vi0 dd)) ?_
  intro y t _m _R hargs hacc _hm
  have h14 := hargs.1.1
  have h15 := hargs.1.2.1
  have hdi := hargs.1.2.2.1.1
  have hsi := hargs.1.2.2.1.2.1
  have hdx := hargs.1.2.2.1.2.2.1
  have hcx := hargs.1.2.2.1.2.2.2.1
  have hlive := hargs.1.2.2.1.2.2.2.2
  have hrep : ConLecheX86.F2.Prove.F7.KRep (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) y.fe y.x y.σ := hargs.1.2.2.2.1
  have hslack := hargs.1.2.2.2.2.2.2.1
  have hneed := hargs.1.2.2.2.2.2.2.2
  have hdd := hargs.2.1
  have hst0 := hargs.2.2.1
  have hvi0 := hargs.2.2.2
  obtain ⟨hso, hwt, henv, hh, -⟩ :
      StoreImgOK2 y.σ.store y.x.img ∧ ConLecheX86.F2.Prove.View.wT.ok y.σ.store y.x.img y.x.tv ∧
        ConLecheX86.F2.Prove.View.wEnvOK y.fe y.σ.store y.x.img y.x.env ∧ hOKW y.fe y.σ.store y.x.hs ∧
        ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := id hrep
  have hkept : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe y.x.img y.x.kept y.σ := hrep.2.2.2.2
  have hk : ConLecheX86.F2.Prove.View.KeptOKW L2 y.fe y.x.img y.x.kept y.σ := by first | exact hkept.1 | exact hkept
  obtain ⟨⟨hsa, hta, hea, hra, hka'⟩, -, harea⟩ :
      (StoreAcc2 y.B y.S y.x.img ∧ ConLecheX86.F2.Prove.View.wT.acc y.S y.x.tv ∧ ConLecheX86.F2.Prove.View.wEnvAcc y.S y.B y.x.env ∧
          RdOK (y.S + 8192#64) (4 * y.x.hs.length) ∧ ConLecheX86.F2.Prove.View.WholeM.keptAccW M y.S y.B y.x.kept) ∧
        True ∧ StackArea y.lo t.noMem.regs.rsp.toBitVec := hacc
  have hde : (y.σ.store.decodeE y.a.e).isSome := liveE_decodes hso.wf2 hlive
  have hdi' : (y.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat).isSome := by rw [hdi]; exact hde
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hde
  refine ⟨(⟨y.σ.store, y.x.img, y.x.tv, y.x.kept.walk, y.x.kept.wb, y.x.kept.gen, y.lim⟩, y.lo),
    ConLecheX86.F2.Prove.View.wEnvCells y.S y.B y.x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
      ConLecheX86.F2.Prove.View.WholeM.keptRestW M y.S y.x.kept ∗ FuelCell y.S y.φ ∗ TowerCell y.S y.e, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ he => he⟩
  ·
    simp only [fixA, ConLecheX86.F2.Prove.F11.Leaf.absRangeK, ConLecheX86.F2.Prove.F7.rmC, withArea, ConLecheX86.F2.Prove.Walk.walkAbsRangeC, absV, freshT, dwT, wTg, ConLecheX86.F2.Prove.F7.KCells,
      KnotWords, LimitCell, LiftCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW, F2.Prove.View.KeptW.lbvI, ConLecheX86.F2.Prove.View.wT]
    rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
    xentU2
  ·
    refine ⟨⟨hso, ⟨⟨⟨hwt, ?_⟩, ?_⟩, ?_⟩, ?_, ?_, hk.walkLen, hwfit y.fe y.x y.σ hrep, hk.stamps,
      ?_, ?_, ?_⟩, ?_⟩
    · show ConLecheX86.F2.Prove.View.wTGeom vi0 y.x.tv
      rw [hvi0]; exact ⟨rfl, rfl, rfl⟩
    · show DeclWordOK2 y.σ.store y.x.img.us
      exact hD y.fe y.x y.σ hrep
    · show FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact ConLecheX86.F2.Compose.Bridge.FreshFrom.refl _ _
    · show t.noMem.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact (MkApp.kid_facts2 hso hde).2.2
    · exact hdi'
    · show 48 + mk ≤ y.lim.toNat
      omega
    · show 16 ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 32 + mk ≤ dd + y.lim.toNat
      omega
    · show y.lo.toNat + (dd + 16) ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, hta, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · have hw := hka'.2.2.2.2.2
      rw [hk.walkLen] at hw
      first | exact hw | exact hw.1
  ·
    intro s
    simp only [withArea, ConLecheX86.F2.Prove.Walk.walkAbsRangeC, sepExists_sepConj_left]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' =>
      Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun gen' =>
      Entails.sepExists_elim fun ws' => ?_
    simp only [sepConj_assoc]
    refine Entails.pure_left fun ⟨hrun, hso', ⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, _, hgr, hlen', hsl', _⟩ => ?_
    have hrun' : absRangeWF2 memoNever y.σ.store y.a.e y.a.d y.a.k y.a.c =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hsi, ← hdx, ← hcx,
        ConLecheX86.F2.Prove.Walk.absRangeW_policy_indep memoNever memoAlways hso.wf hdi']
      exact hrun
    obtain ⟨-, hgrows, hdec'⟩ := ConLecheX86.Link.absRangeW_specF2 hso.wf hE hrun'
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hnew' : FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : ConLecheX86.F2.Prove.View.wTGeom y.x.tv vi' := by rw [← hvi0] at hgeo; exact hgeo
    have hstep : ConLecheX86.F2.Prove.F7.StoreStep2 y.σ.store st' y.x.img img' := ⟨hgr, hnew', hgrows.decl, hgrows.natRes, hgrows.strRes,
      ConLecheX86.Prove.View.storeStepR_of_grows hso.wf hso'.wf hgrows⟩
    have hkk : ConLecheX86.F2.Prove.View.WholeM.keptOKW M L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first
      | exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
      | exact ConLecheX86.F2.Prove.View.WholeM.kept_stepM M L hkept hso hext hstep
    have hk1 : ConLecheX86.F2.Prove.View.KeptOKW L2 y.fe img' y.x.kept { y.σ with store := st' } := by
      first | exact hkk.1 | exact hkk
    have hlivr : LiveE st' s.regs.rax.toBitVec.toNat := by
      obtain ⟨v, hv⟩ := ConLecheX86.Link.IotaRec.viewE_isSome_of_decodeE hdec'
      unfold LiveE; rw [hv]; rfl
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat
      (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (⟨img', vi', y.x.env, keptNew y.x.kept gen' ws', y.x.hs⟩ :
        ConLecheX86.F2.Prove.F7.KImg (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L))
      (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨?_, ⟨rfl, hlivr⟩,
      ⟨hso', hvok', L.env_step henv hso hext hstep, L.h_step hh hext,
        ⟨⟨hk1.krel, hk1.t89, hk1.t11, hk1.side, hk1.leqvVals, hk1.inst, hlen', hsl', hk1.lrel, hk1.lbound, hk1.lbvLen, hk1.lbvFit, hk1.lbvOK, hk1.geom⟩, { hkk.2 with }⟩⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hgeo', rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hlen'.trans hk.walkLen.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ConLecheX86.F2.Prove.Kept.MemoTable.MemSame.refl _⟩⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    · simp only [fixA, ConLecheX86.F2.Prove.F11.Leaf.absRangeK, ConLecheX86.F2.Prove.F7.rmC, ConLecheX86.F2.Prove.Walk.walkAbsRangeC, absV, freshT, dwT, wTg, ConLecheX86.F2.Prove.F7.KCells,
        KnotWords, LimitCell, LiftCells, ConLecheX86.F2.Prove.View.WholeM.wholeKView, ConLecheX86.F2.Prove.View.WholeM.keptCellsW, F2.Prove.View.KeptW.lbvI, ConLecheX86.F2.Prove.View.wT, keptNew]
      rw [show t.regs.r14.toBitVec = y.S from h14, show t.regs.r15.toBitVec = y.B from h15]
      xentU2
    · show @abstractRangeFastF2 RState I coreWalkFuel y.a.e y.a.d y.a.k y.a.c y.σ =
        .ok (s.regs.rax.toBitVec.toNat, { y.σ with store := st' })
      rw [show ({ y.σ with store := st' } : RState) = I.setStore y.σ st' from (hset y.σ st').symm]
      exact runStoreW_of (by rw [hst]; exact hrun')

theorem leafAbsRangeK_of_absRangeCM (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2) (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {mk : Nat}
    {entry : Int64}
    (h : ∀ (st0 : Store) (vi0 : StoreTImg) (dd : Nat),
      (ConLecheX86.F2.Prove.Walk.walkAbsRangeC (absV vi0 st0) mk dd).Meets (dd + 16) entry)
    (nd : Nat) (hnd : 16 ≤ nd) (hmk : 48 + mk ≤ cStackSlack) :
    (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 entry := by
  have hD : ∀ (fe : EnvV) (x : ConLecheX86.F2.Prove.F7.KImg T.V) (σ : RState), ConLecheX86.F2.Prove.F7.KRep T.V fe x σ →
      DeclWordOK2 σ.store x.img.us := by
    rw [hV]; exact ConLecheX86.F2.Compose.Bridge.DeclHDM.declWordOK_wholeM M L
  intro a R ra t hcall hargs hacc hstk
  have hlo : a.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2
  exact fixA_ofM M L T hV hD (ConLecheX86.F2.Compose.Bridge.WalkFitM.hwfit_wholeM M L) h hnd hmk
    (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat - 16)
    a.σ.store a.x.tv
    a R ra t hcall ⟨hargs, by omega, rfl, rfl⟩ hacc hstk

theorem leafAbsRangeK_checker2M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.abs_range k) (nd : Nat) (hnd : 16 ≤ nd)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range") :=
  leafAbsRangeK_of_absRangeCM M L T hV
    (fun st0 vi0 dd =>
      ConLecheX86.F2.Compose.Supply.Abs.absRange_native hk hap hla hpi hbv hle hpr hwr st0 vi0 dd)
    nd hnd (by simp only [ConLecheX86.Prove.F7.cStackSlack]; omega)

theorem leafAbsRangeK_f5b1M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.abs_range k) (nd : Nat) (hnd : 16 ≤ nd)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (ConLecheX86.F2.Prove.F11.Leaf.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range") :=
  leafAbsRangeK_checker2M M L T hV hk nd hnd hap hla hpi hbv hle hpr hwr

theorem g4AbsRangeK_checker2M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ConLecheX86.F2.Prove.View.WholeLaws L2)
    (T : ConLecheX86.F2.Prove.F11.TierI) (hV : T.V = ConLecheX86.F2.Prove.View.WholeM.wholeKView M L) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version14.fn.abs_range k) (nd : Nat) (hnd : 16 ≤ nd)
    {kap kla kpi kbv kle kpr kwr : Nat}
    (hap : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app kap)
    (hla : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_lam kla)
    (hpi : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_pi kpi)
    (hbv : XInfixAt ConLecheX86.Text.F2.fn.st_mk_bvar kbv)
    (hle : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_let kle)
    (hpr : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_proj kpr)
    (hwr : XInfixAt ConLecheX86.Text.F2.fn.walk_wrap kwr) :
    (ConLecheX86.F2.Prove.F11.G4.absRangeK T nd).Meets 0 (Kraken.Labels.label! "abs_range") :=
  ConLecheX86.F2.Compose.Bridge.Reindex.g4AbsRangeK_of_leaf
    (leafAbsRangeK_checker2M M L T hV hk nd hnd hap hla hpi hbv
      hle hpr hwr)

end ConLecheX86.F2.Compose.Bridge.LeafAbsMapM

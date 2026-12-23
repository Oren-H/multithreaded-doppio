import ConLecheX86.F2.Prove.F5.InstLiftK
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Compose.Bridge.DeclT
import ConLecheX86.F2.Compose.Bridge.MakerLeaf
import ConLecheX86.F2.Compose.Bridge.MkProjK
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.Prove.View.RBitsIntern
import ConLecheX86.Prove.F5.InstLiftKDw
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11.Tbl (ILA)
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Prove.F11 (IbList)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.F2.Compose.Bridge (FreshFrom freshT dwT storeStep_of_fresh)
open ConLecheX86.Prove.F5.InstLift (valsOf rangeAt ilKind VsOK)
open ConLecheX86.Prove.F5.InstLiftK (runStoreW_ok decode_live live_of_decode valsOf_u32s vsOK_of valsDec_of range_eq
  sigZ)
open ConLecheX86.Prove.F7 (LiveE KnotWords LimitCell FuelCell TowerCell cStackSlack)

namespace ConLecheX86.F2.Prove.F5.InstLiftK

open ConLecheX86.F2.Prove.F7 (KView KImg KArgs KCells KRep rmC StoreStep2)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F5.InstLift (Args instLiftC instLiftW_policy_indep)

/-- The native's view with the names' declaration words: `ilT` with `dwT` under `freshT`. -/
def ilTd (V : KView) (st0 : Store) (tv0 : V.T.Img) : Tables2 := freshT (dwT (geomT V tv0)) st0

theorem ilTd_cells' (V : KView) (st0 : Store) (tv0 : V.T.Img) (S : BitVec 64) (vi : (ilTd V st0 tv0).Img) :
    (ilTd V st0 tv0).cells S vi = V.T.cells S vi := rfl

variable [XHost]

/-- The native's ghost at a knot call (`natArgs` at `ilTd`). -/
def natArgsD (T : TierI) (IV : ILView T.V) (st0 : Store) (tv0 : T.V.T.Img) (y : KArgs T.V ILA) :
    Args (ilTd T.V st0 tv0) :=
  ⟨y.σ.store, y.x.img, y.x.tv, IV.walk y.x.kept, IV.wb y.x.kept, IV.gen y.x.kept, y.lim, u32s y.a.vs,
    IV.ilTop y.x.kept, IV.ilK y.x.kept⟩

set_option maxHeartbeats 4000000 in
/-- **The bridge at one grant, from the native at `ilTd`** (`fixK_of` with the declaration words from `hD`). -/
theorem fixK_of_dw (T : TierI) (IV : ILView T.V) {nd mk dd : Nat} {entry : Int64} (st0 : Store) (tv0 : T.V.T.Img)
    (hD : ∀ fe (x : KImg T.V) σ, KRep T.V fe x σ → DeclWordOK2 σ.store x.img.us)
    (hmk : 48 + mk ≤ cStackSlack) (hnd : 16 ≤ nd)
    (h : (withArea (instLiftC (ilTd T.V st0 tv0) mk dd) (dd + 16)).Meets 0 entry) :
    (fixK T nd dd st0 tv0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hle, hlv, h4, _⟩, hrep, -, -, hslack, hneed⟩, hdd, hst0, hvi0⟩ := hargs
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdw : DeclWordOK2 y.σ.store y.x.img.us := hD y.fe y.x y.σ hrep
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, -, -, hka⟩, hxacc, harea⟩ := hacc
  have hxacc' : RdOK (y.a.top - BitVec.ofNat 64 (4 * y.a.vs.length)) (4 * y.a.vs.length) := hxacc
  obtain ⟨hwl, hsl, hfit⟩ := IV.ok hkept
  have hwf := hso.wf
  have he32 : y.a.e < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hle
  have hv32 : ∀ v ∈ y.a.vs, v < 2 ^ 32 := fun v hv => ConLecheX86.Prove.F7.LiveE.lt32 hwf (hlv v hv)
  have hr := range_eq hsi hdx
  have hlen : (u32s y.a.vs).length = y.a.vs.length := List.length_map ..
  refine ⟨(natArgsD T IV st0 tv0 y, y.lo), frameOf T IV y, ?_, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show (instLiftKZ T nd).pre y t.noMem ⊢ _
    refine Entails.of_eq ?_
    simp only [instLiftKZ, rmC, sigZ, withArea, instLiftC, natArgsD, frameOf, KCells, KnotWords, LimitCell,
      LiftCells, IV.cells, ilTd_cells', IbList, hr, h14', h15']
    simp only [sepConj_assoc]
    ac_nf
  ·
    refine ⟨⟨hso, ⟨⟨⟨hwt, ?_⟩, hdw⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, hwl, hfit, hsl, ?_, ?_, ?_⟩, ?_⟩
    · show T.V.tGeom tv0 y.x.tv
      rw [← hvi0]; exact T.V.tGeom_refl _
    · show FreshFrom st0 y.σ.store y.x.img
      rw [← hst0]; exact FreshFrom.refl _ _
    · show t.noMem.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact he32
    · show (y.σ.store.decodeE t.noMem.regs.rdi.toBitVec.toNat).isSome
      rw [hdi]; exact decode_live hwf hle
    · show (u32s y.a.vs).length = t.noMem.regs.rdx.toBitVec.toNat
      rw [hdx, hlen]
    · show 4 * (u32s y.a.vs).length ≤ t.noMem.regs.rsi.toBitVec.toNat
      rw [hsi, hlen]; exact h4
    · intro c hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hv32 v hv)]
      exact decode_live hwf (hlv v hv)
    · show 48 + mk ≤ y.lim.toNat
      omega
    · omega
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 32 + mk ≤ dd + y.lim.toNat
      omega
    · show y.lo.toNat + (dd + 16) ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show T.V.T.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := IV.acc hka
      rw [hwl] at hw
      exact hw
    · show RdOK (rangeAt t.noMem) (4 * (u32s y.a.vs).length)
      rw [hr, hlen]; exact hxacc'
    · show WrOK (t.noMem.regs.r14.toBitVec + 472#64) 16
      have hwS : WrOK y.S 4096 := by obtain ⟨h1, -⟩ := hsa; exact h1
      rw [h14]; exact hwS.sub 472 16 (by omega)
  ·
    intro s
    show _ ⊢ (instLiftKZ T nd).post y t.noMem s
    simp only [withArea, instLiftC, natArgsD, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun gen' => sepExists_elim fun ws' => sepExists_elim fun n1 => sepExists_elim fun n2 => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨hrun, hso', ⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, _, hgr, hlen', hsl', hlf⟩ => ?_
    have hrun1 : instLiftWF2 memoAlways y.σ.store y.a.e y.a.vs.toArray.reverse y.a.d =
        some (s.regs.rax.toBitVec.toNat, st') := by
      rw [← hdi, ← hcx, ← valsOf_u32s hv32]; exact hrun
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (decode_live hwf hle)
    have hvs := vsOK_of hwf hlv
    obtain ⟨-, hgrows, hdec⟩ := ConLecheX86.Link.instLiftW_specF2 hwf hE (valsDec_of E hvs) hrun1
    have hext : y.σ.store.Ext st' := hgrows.ext
    have hnew' : FreshFrom y.σ.store st' img' := by rw [← hst0] at hnew; exact hnew
    have hgeo' : T.V.tGeom y.x.tv vi' := by rw [← hvi0] at hgeo; exact hgeo
    have hstep : StoreStep2 y.σ.store st' y.x.img img' :=
      storeStep_of_fresh hgr hnew' ⟨hgrows.decl, hgrows.natRes, hgrows.strRes⟩
        (ConLecheX86.Prove.View.storeStepR_of_grows hwf hso'.wf hgrows)
    have hk1 : T.V.keptOK y.fe img' y.x.kept { y.σ with store := st' } :=
      T.V.kept_step hkept hso hext hstep
    have hk2 : T.V.keptOK y.fe img' (IV.upd y.x.kept gen' ws' n1 n2) { y.σ with store := st' } :=
      IV.upd_ok hk1 hlen' hsl' hlf
    have hmodel := model_ok T (σ := y.σ)
      ((instLiftW_policy_indep memoNever memoAlways hwf hvs y.a.e y.a.d).trans hrun1)
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat (Entails.sepExists_right { y.σ with store := st' }
      (Entails.sepExists_right (newImg T IV y img' vi' gen' ws' n1 n2) (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨hmodel, ⟨rfl, live_of_decode hdec⟩,
      ⟨hso', hvok', T.V.env_step henv hso hext hstep, T.V.h_step hh hext, hk2⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs⟩, hgeo', rfl, rfl, IV.upd_geom _ _ _ _ _ (hlen'.trans hwl.symm)⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    refine Entails.of_eq ?_
    simp only [newImg, frameOf, sigZ, KCells, KnotWords, LimitCell, LiftCells, IV.cells, IV.upd_gen, IV.upd_wb,
      IV.upd_walk, IV.upd_top, IV.upd_k, IV.upd_rest, ilTd_cells', IbList, hr, h14', h15']
    simp only [sepConj_assoc]
    ac_nf

theorem instLiftKZ_of_native_dw (T : TierI) (IV : ILView T.V) {nd mk : Nat} {entry : Int64}
    (hD : ∀ fe (x : KImg T.V) σ, KRep T.V fe x σ → DeclWordOK2 σ.store x.img.us)
    (hnd : 16 ≤ nd) (hmk : 48 + mk ≤ cStackSlack)
    (h : ∀ (st0 : Store) (tv0 : T.V.T.Img) (dd : Nat), (instLiftC (ilTd T.V st0 tv0) mk dd).Meets (dd + 16) entry) :
    (instLiftKZ T nd).Meets 0 entry := by
  intro a R ra t hcall hargs hacc hstk
  exact fixK_of_dw T IV a.σ.store a.x.tv hD hmk hnd
    (meets_area (h a.σ.store a.x.tv (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 16))) a R ra t hcall
    ⟨hargs, show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 16 + 16) by
      have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.2.2.2.2.2.2.2
      omega, rfl, rfl⟩
    hacc hstk

end ConLecheX86.F2.Prove.F5.InstLiftK

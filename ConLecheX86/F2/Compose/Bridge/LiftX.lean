import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F5.InstLiftKDw
import ConLecheX86.Compose.Bridge.MakerLListX
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F11 (IbList)
open ConLecheX86.Prove.F11.Leaf (u32s)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.Compose.Bridge (withArea meets_area)
open ConLecheX86.F2.Compose.Bridge (FreshFrom freshT dwT storeStep_of_fresh)
open ConLecheX86.Compose.Bridge.MakerLListX (envCells_u32s envAcc_rdOK)
open ConLecheX86.Prove.F5.InstLift (valsOf rangeAt ilKind VsOK)
open ConLecheX86.Prove.F5.InstLiftK (runStoreW_ok decode_live live_of_decode valsOf_u32s vsOK_of valsDec_of range_eq)
open ConLecheX86.Prove.F7 (LiveE KnotWords LimitCell FuelCell TowerCell cStackSlack)

namespace ConLecheX86.F2.Compose.Bridge.LiftX

open ConLecheX86.F2.Prove.F7 (KView KImg KArgs KCells KRep rmC StoreStep2)
open ConLecheX86.F2.Prove.F11 (TierI)
open ConLecheX86.F2.Prove.F5.InstLift (Args instLiftC instLiftW_policy_indep)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumAcc)
open ConLecheX86.F2.Prove.F5.InstLiftK (ILView ilTd ilTd_cells' model_ok geomT)

variable [XHost]

/-! ## One contract, two locations: the argument split -/

/-- The contract with one more argument fact. Its memory, outcome and access facts are the contract's own, so a
function meets it as soon as it meets the contract for the arguments that satisfy `p`. -/
def withArgs {α : Type} (c : Contract α) (p : α → Prop) : Contract α :=
  { c with args := fun a t => c.args a t ∧ p a }

/-- **Two argument classes, two proofs**: a function that meets `withArgs c p` and `withArgs c (not p)` meets
`c`. `withArgs` changes only `args`, so both sides' `Outcome` is `c`'s. -/
theorem meets_of_withArgs {α : Type} {c : Contract α} {p : α → Prop} {d : Nat} {entry : Int64}
    (h1 : (withArgs c p).Meets d entry) (h2 : (withArgs c (fun a => ¬ p a)).Meets d entry) :
    c.Meets d entry := by
  intro x R ra t hcall hargs
  by_cases hp : p x
  · exact h1 x R ra t hcall ⟨hargs, hp⟩
  · exact h2 x R ra t hcall ⟨hargs, hp⟩

theorem own_of_instLiftK (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {entry : Int64}
    (h : (ConLecheX86.F2.Prove.F11.Tbl.instLiftK T nd).Meets 0 entry) :
    (withArgs (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd)
      (fun a => a.a.loc = ConLecheX86.F2.Prove.F11.Iota.PA.ULoc.own)).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨hargs', hloc⟩ := hargs
  simp only [ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK, ConLecheX86.Prove.F11.Leaf.xa] at hargs' hacc ⊢
  obtain ⟨hk, hxarg⟩ := hargs'
  simp only [hloc] at hxarg hacc
  simp only [hloc, rmC] at hacc ⊢
  refine ⟨{ S := y.S, B := y.B, fe := y.fe, x := y.x, σ := y.σ, φ := y.φ, e := y.e, lo := y.lo,
            lim := y.lim, a := ⟨y.a.e, y.a.top, y.a.vs, y.a.d⟩ }, emp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [withArgs, ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK, ConLecheX86.Prove.F11.Leaf.xa, hloc, rmC,
      ConLecheX86.F2.Prove.F11.Tbl.instLiftK]
    first
      | xentU
      | exact _root_.X86WP.Heap.Entails.of_eq (by ac_rfl)
  · exact hk
  · simp only [withArgs, ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK, ConLecheX86.Prove.F11.Leaf.xa, hloc, rmC,
      ConLecheX86.F2.Prove.F11.Tbl.instLiftK] at hacc ⊢
    exact hacc
  · intro s
    simp only [withArgs, ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK, ConLecheX86.Prove.F11.Leaf.xa, hloc, rmC,
      ConLecheX86.F2.Prove.F11.Tbl.instLiftK]
    first
      | xentU
      | exact _root_.X86WP.Heap.Entails.of_eq (by ac_rfl)
  · exact fun _ h => h
  · exact fun _ _ h => h

/-! ## The env case, step one: the window carved out of the KNOT VIEW's environment cells -/

theorem envCells_window (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (S B : BitVec 64) (e : T.V.Env)
    (A : BitVec 64) (hs : List Handle) {fe : EnvV} {st : Store} {im : StoreImg2}
    (hok : T.V.envOK fe st im e)
    (hu : ConLecheX86.F2.Prove.F11.Iota.PA.EnvU32At (L.img e) A hs) :
    ∃ G, T.V.envCells S B e = X86WP.Heap.pointsToWords32 A (u32s hs) ∗ G := by
  have hrep := L.ok fe st im e hok
  obtain ⟨G, hG⟩ := envCells_u32s S (L.img e) A hs hrep.et_le hrep.rt_le hu
  exact ⟨G, by rw [L.cells S B e, hG]⟩

theorem envWindow_rdOK (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (S B : BitVec 64) (e : T.V.Env)
    (A : BitVec 64) (hs : List Handle) {fe : EnvV} {st : Store} {im : StoreImg2}
    (hok : T.V.envOK fe st im e) (hacc : T.V.envAcc S B e)
    (hu : ConLecheX86.F2.Prove.F11.Iota.PA.EnvU32At (L.img e) A hs) :
    RdOK A (4 * hs.length) :=
  have hrep := L.ok fe st im e hok
  envAcc_rdOK (L.img e) A hs hrep.et_le hrep.rt_le (L.acc S B e hacc) hu

section Env

/-- The native's ghost at an env-case call (`natArgsD` for `IlfA`). -/
def natArgsX (T : TierI) (IV : ILView T.V) (st0 : Store) (tv0 : T.V.T.Img)
    (y : KArgs T.V ConLecheX86.F2.Prove.F11.Iota.PA.IlfA) : Args (ilTd T.V st0 tv0) :=
  ⟨y.σ.store, y.x.img, y.x.tv, IV.walk y.x.kept, IV.wb y.x.kept, IV.gen y.x.kept, y.lim, u32s y.a.vs,
    IV.ilTop y.x.kept, IV.ilK y.x.kept, IV.num y.x.kept⟩

def frameOfX (T : TierI) (IV : ILView T.V) (y : KArgs T.V ConLecheX86.F2.Prove.F11.Iota.PA.IlfA) (G : SepProp) :
    SepProp :=
  G ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗
    IV.rest y.S y.B y.x.kept ∗ FuelCell y.S y.φ ∗ TowerCell y.S y.e

def newImgX (T : TierI) (IV : ILView T.V) (y : KArgs T.V ConLecheX86.F2.Prove.F11.Iota.PA.IlfA) (img' : StoreImg2)
    (vi' : T.V.T.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (n1 n2 : BitVec 64) (c' : NumSt) (hc : NumOK c') : KImg T.V :=
  ⟨img', vi', y.x.env, IV.upd y.x.kept gen' ws' n1 n2 c' hc, y.x.hs⟩

/-- The X form's env case at one grant `dd + 16 = rsp - lo`, entry store `st0` and tables image `tv0`. -/
def fixKX (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd dd : Nat) (st0 : Store)
    (tv0 : T.V.T.Img) : Contract (KArgs T.V ConLecheX86.F2.Prove.F11.Iota.PA.IlfA) :=
  { ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd with
    args := fun a t => (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd).args a t ∧
      a.a.loc = ConLecheX86.F2.Prove.F11.Iota.PA.ULoc.env ∧
      t.regs.rsp.toBitVec.toNat = a.lo.toNat + (dd + 16) ∧ a.σ.store = st0 ∧ a.x.tv = tv0 }

set_option maxHeartbeats 4000000 in
theorem fixKX_of_dw (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (IV : ILView T.V) {nd mk dd : Nat}
    {entry : Int64} (st0 : Store) (tv0 : T.V.T.Img)
    (hD : ∀ fe (x : KImg T.V) σ, KRep T.V fe x σ → DeclWordOK2 σ.store x.img.us)
    (hmk : 48 + mk ≤ cStackSlack) (hnd : 80 ≤ nd)
    (h : (withArea (instLiftC (ilTd T.V st0 tv0) mk dd) (dd + 16)).Meets 0 entry) :
    (fixKX T L nd dd st0 tv0).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _m _R hargs hacc _hm
  obtain ⟨⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hle, hlv, h4, _⟩, hrep, -, -, hslack, hneed⟩, hxarg⟩,
    hlocE, hdd, hst0, hvi0⟩ := hargs
  simp only [ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK, ConLecheX86.Prove.F11.Leaf.xa, hlocE] at hxarg
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  have h14' : t.regs.r14.toBitVec = y.S := h14
  have h15' : t.regs.r15.toBitVec = y.B := h15
  have hdw : DeclWordOK2 y.σ.store y.x.img.us := hD y.fe y.x y.σ hrep
  obtain ⟨hso, hwt, henv, hh, hkept⟩ := hrep
  obtain ⟨⟨hsa, hta, henvacc, -, hka⟩, -, harea⟩ := hacc
  obtain ⟨G, hG⟩ := envCells_window T L y.S y.B y.x.env
    (y.a.top - BitVec.ofNat 64 (4 * y.a.vs.length)) y.a.vs henv hxarg
  have hxacc' : RdOK (y.a.top - BitVec.ofNat 64 (4 * y.a.vs.length)) (4 * y.a.vs.length) :=
    envWindow_rdOK T L y.S y.B y.x.env _ y.a.vs henv henvacc hxarg
  obtain ⟨hwl, hsl, hfit⟩ := IV.ok hkept
  have hwf := hso.wf
  have he32 : y.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hso.wf2 hle
  have hv32 : ∀ v ∈ y.a.vs, v < 2 ^ 32 := fun v hv => ConLecheX86.F2.Prove.F7.LiveE.lt32 hso.wf2 (hlv v hv)
  have hr := range_eq hsi hdx
  have hlen : (u32s y.a.vs).length = y.a.vs.length := List.length_map ..
  refine ⟨(natArgsX T IV st0 tv0 y, y.lo), frameOfX T IV y G, ?_, ?_, ?_, ?_,
    fun _ _ => trivial, fun _ _ h => h⟩
  ·
    show (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd).pre y t.noMem ⊢ _
    refine Entails.of_eq ?_
    simp only [ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK, ConLecheX86.Prove.F11.Leaf.xa, hlocE, rmC, withArea,
      instLiftC, natArgsX, frameOfX, KCells, KnotWords, LimitCell, LiftCells, IV.cells, ilTd_cells', IbList, hr,
      h14', h15', hG, emp_sepConj]
    simp only [sepConj_assoc]
    ac_nf
  ·
    refine ⟨⟨hso, ⟨⟨⟨hwt, ?_⟩, hdw⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, hwl, hfit, hsl, ?_, ?_, ?_, IV.numOk _, ?_⟩, ?_⟩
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
      lia
    · lia
    · intro _
      show t.noMem.regs.rsp.toBitVec.toNat + 32 + mk ≤ dd + y.lim.toNat
      lia
    · lia
    · show y.lo.toNat + (dd + 16) ≤ t.noMem.regs.rsp.toBitVec.toNat
      lia
  ·
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, harea⟩
    · show StoreAcc2 t.noMem.regs.r15.toBitVec t.noMem.regs.r14.toBitVec y.x.img
      rw [h14, h15]; exact hsa
    · show T.V.T.acc t.noMem.regs.r14.toBitVec y.x.tv
      rw [h14]; exact hta
    · have hw := IV.acc hka
      rw [hwl] at hw
      refine ⟨hw, ?_⟩
      show NumAcc t.noMem.regs.r14.toBitVec
      rw [h14]; exact IV.numAcc hka
    · show RdOK (rangeAt t.noMem) (4 * (u32s y.a.vs).length)
      rw [hr, hlen]; exact hxacc'
    · show WrOK (t.noMem.regs.r14.toBitVec + 472#64) 16
      have hwS : WrOK y.S 4096 := by obtain ⟨h1, -⟩ := hsa; exact h1
      rw [h14]; exact hwS.sub 472 16 (by lia)
  ·
    intro s
    show _ ⊢ (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd).post y t.noMem s
    simp only [withArea, instLiftC, natArgsX, sepExists_sepConj]
    refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun vi' =>
      sepExists_elim fun gen' => sepExists_elim fun ws' => sepExists_elim fun n1 =>
        sepExists_elim fun n2 => sepExists_elim fun c' => ?_
    simp only [sepConj_assoc]
    refine pure_elim fun ⟨hrun, hso', ⟨⟨⟨hvok', hgeo⟩, _⟩, hnew⟩, _, hgr, hlen', hsl', hc', hlf⟩ => ?_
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
    have hk2 : T.V.keptOK y.fe img' (IV.upd y.x.kept gen' ws' n1 n2 c' hc') { y.σ with store := st' } :=
      IV.upd_ok hk1 hlen' hsl' hlf
    have hmodel := model_ok T (σ := y.σ)
      ((instLiftW_policy_indep memoNever memoAlways hwf hvs y.a.e y.a.d).trans hrun1)
    refine Entails.sepExists_right s.regs.rax.toBitVec.toNat
      (Entails.sepExists_right { y.σ with store := st' }
        (Entails.sepExists_right (newImgX T IV y img' vi' gen' ws' n1 n2 c' hc')
          (Entails.sepExists_right y.φ ?_)))
    refine entails_trans ?_ (pure_intro ⟨hmodel, ⟨rfl, live_of_decode hdec⟩,
      ⟨hso', hvok', T.V.env_step henv hso hext hstep, T.V.h_step hh hext, hk2⟩,
      ⟨⟨hgr.len, hgr.top, hgr.tabs, hgr.keep⟩, hgeo', rfl, rfl, IV.upd_geom _ _ _ _ _ _ _ (hlen'.trans hwl.symm)⟩,
      hext, Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.of_old hso.top hgr.old⟩)
    refine Entails.of_eq ?_
    simp only [newImgX, frameOfX, hlocE, KCells, KnotWords,
      LimitCell, LiftCells, IV.cells, IV.upd_gen, IV.upd_wb, IV.upd_walk, IV.upd_top, IV.upd_k, IV.upd_num,
      IV.upd_rest, ilTd_cells', hr, h14', h15', hG, emp_sepConj]
    simp only [sepConj_assoc]
    ac_nf

theorem instLiftXK_env_of_native_dw (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (IV : ILView T.V)
    {nd mk : Nat} {entry : Int64}
    (hD : ∀ fe (x : KImg T.V) σ, KRep T.V fe x σ → DeclWordOK2 σ.store x.img.us)
    (hnd : 80 ≤ nd) (hmk : 48 + mk ≤ cStackSlack)
    (h : ∀ (st0 : Store) (tv0 : T.V.T.Img) (dd : Nat),
      (instLiftC (ilTd T.V st0 tv0) mk dd).Meets (dd + 16) entry) :
    (withArgs (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd)
      (fun a => ¬ (a.a.loc = ConLecheX86.F2.Prove.F11.Iota.PA.ULoc.own))).Meets 0 entry := by
  intro a R ra t hcall hargs
  have hlocE : a.a.loc = ConLecheX86.F2.Prove.F11.Iota.PA.ULoc.env := by
    cases hl : a.a.loc with
    | own => exact absurd hl hargs.2
    | env => rfl
  exact fixKX_of_dw T L IV a.σ.store a.x.tv hD hmk hnd
    (meets_area (h a.σ.store a.x.tv (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 16))) a R ra t hcall
    ⟨hargs.1, hlocE,
      show t.regs.rsp.toBitVec.toNat = a.lo.toNat + (t.regs.rsp.toBitVec.toNat - a.lo.toNat - 16 + 16) by
        have hlo : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hargs.1.1.2.2.2.2.2.2.2
        lia,
      rfl, rfl⟩

end Env

/-! ## The two halves glued -/

theorem instLiftXK_meets_of (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) {entry : Int64}
    (hown : (ConLecheX86.F2.Prove.F11.Tbl.instLiftK T nd).Meets 0 entry)
    (henv : (withArgs (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd)
      (fun a => ¬ (a.a.loc = ConLecheX86.F2.Prove.F11.Iota.PA.ULoc.own))).Meets 0 entry) :
    (ConLecheX86.F2.Prove.F11.Iota.PA.instLiftXK T L nd).Meets 0 entry :=
  meets_of_withArgs (own_of_instLiftK T L nd hown) henv

end ConLecheX86.F2.Compose.Bridge.LiftX

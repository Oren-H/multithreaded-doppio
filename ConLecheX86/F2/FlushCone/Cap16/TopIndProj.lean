import ConLecheX86.F2.FlushCone.Cap16.TopIndMem
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PartTopValue
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
import ConLecheX86.F2.FlushCone.Cap16.PromoteZero
import ConLecheX86.F2.FlushCone.Cap16.TopIndPhase
import ConLecheX86.F2.FlushCone.Cap16.TopIndStep
import ConLecheX86.F2.FlushCone.Cap16.TopIndZ
import ConLecheX86.F2.Flush.TiledS2Flush
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.TopIndProj

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells u32At tableOfK)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.TopValue (Spat)
open ConLecheX86.Prove.Cap16.TopValue (rsp40 rsp48)

/-! ## The table in ENV's halves -/

/-! ## The ghost after the table -/

section Ghosts

variable {V : Tables2}

/-- The ghost values of the call. -/
def projArgs (x : PromoArgs2 V) (gh : Ghost V) (p : Nat) : ProjArgs V :=
  { src := x.st, sus := gh.sc, st := gh.st, img := gh.img, vi := gh.vi, sb := x.sb, lim := x.lim,
    lo := x.lo, lr := x.lr, eb := gh.e.eb, off := p, tab := ConLecheX86.Prove.Cap16.TopInd.tabOf gh.e.ews p }

/-- The renaming after the table: along its constructor and bodies, as `cap_promote_proj` walks them. -/
abbrev rhoP (gh : Ghost V) (p : Nat) (tab' : ProjTab) : Handle → Handle :=
  TopCrec.rhoList gh.rho (ConLecheX86.Prove.Cap16.TopInd.tabOf gh.e.ews p).hs tab'.hs

def pConsts (gh : Ghost V) (k0 : Nat) (c : CInfoH) (p : Nat) (tab' : ProjTab) : Array CInfoH :=
  gh.V.consts.setIfInBounds k0 (CInfoH.mapH (rhoP gh p tab') c)

def afterProj (x : PromoArgs2 V) (gh : Ghost V) (k0 : Nat) (c : CInfoH) (p : Nat) (st' : Store)
    (img' : StoreImg2) (vi' : V.Img) (tab' : ProjTab) : Ghost V :=
  { st := st', img := img', vi := vi', e := gh.e.setHalves (2 * p) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab'),
    V := ⟨pConsts gh k0 c p tab', ((List.range (pConsts gh k0 c p tab').size).filterMap
      (tableOfK ⟨⟨pConsts gh k0 c p tab', gh.V.tables⟩, [], x.fe.wk⟩
        (setHalves gh.e.ews (2 * p) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab')) gh.e.off)).toArray⟩,
    rho := rhoP gh p tab', i := gh.i, sc := gh.sc }

/-- What `projC`'s post says, at the call's ghost, without the access fact (which `BodyMem` carries). -/
def ProjPost (x : PromoArgs2 V) (gh : Ghost V) (p : Nat) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (tab' : ProjTab) : Prop :=
  PromotedList x.sb x.st gh.st st' (ConLecheX86.Prove.Cap16.TopInd.tabOf gh.e.ews p).hs tab'.hs ∧
    tab'.nparams = (ConLecheX86.Prove.Cap16.TopInd.tabOf gh.e.ews p).nparams ∧ tab'.w3 = (ConLecheX86.Prove.Cap16.TopInd.tabOf gh.e.ews p).w3 ∧
    tab'.bodies.length = (ConLecheX86.Prove.Cap16.TopInd.tabOf gh.e.ews p).bodies.length ∧
    StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ Grow2 gh.img img' ∧ LitResOK st' x.lr ∧
    ScratchOK x.st img'.us gh.sc.old ∧ SrcAgree x.st st' x.sb ∧ st'.decl = gh.st.decl ∧
    (∀ (hh : Handle) (w : NodeN), st'.node? hh = some (.n w) → gh.st.node? hh = none →
      F2.Prove.Env.nw img'.us hh = 0) ∧
    F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top ∧
    ConLecheX86.Model.Store.PadsOK2 st' img'.us

end Ghosts

variable [XHost]

/-- **The step of the table** (`AtCtors -> AtDone`'s phase): the invariant after `cap_promote_proj` on the
IND's projection table at `c5 ≠ 0`, for the ghost `afterProj`. -/
def ProjStep (V : Tables2) : Prop :=
  ∀ (x : PromoArgs2 V) (gh : Ghost V) (k0 : Nat) (v : CValH) (caps : IndCapsH)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tab' : ProjTab),
    (∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us) →
    x.st.WF2 → EnvAtBoundary2 x → AtCtors x gh →
    x.fe.base.consts[k0]? = some (.indInfo v caps) → x.e.off[k0]? = some gh.i →
    offTab gh ≠ 0 → ProjPost x gh (offTab gh) st' img' vi' tab' →
    Inv x (afterProj x gh k0 (.indInfo v caps) (offTab gh) st' img' vi' tab') CInfoH.mapH CInfoH.hs

/-- **No table** (`c5 = 0`): `cap_promote_proj` returns at once, and the phase after the constructors IS the
phase after the table, at the same ghost. -/
def ProjZero (V : Tables2) : Prop :=
  ∀ (x : PromoArgs2 V) (gh : Ghost V) (k0 : Nat) (v : CValH) (caps : IndCapsH),
    x.st.WF2 → EnvAtBoundary2 x → AtCtors x gh →
    x.fe.base.consts[k0]? = some (.indInfo v caps) → x.e.off[k0]? = some gh.i →
    offTab gh = 0 → Inv x gh CInfoH.mapH CInfoH.hs

/-! ## The cells at the call -/

/-- **What a table call does not touch.** -/
def FrP {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData) (gh : Ghost V)
    (p : Nat) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Saved t ∗
    (ConLecheX86.Prove.Cap16.TopInd.PHole t.regs.r14.toBitVec gh.e p (4 + ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews p) ∗ PromoTopCell t.regs.r14.toBitVec x.P ∗
      ((t.regs.r14.toBitVec + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 x.pl) ∗
      ScanCell t.regs.r14.toBitVec x.e x.ss ∗ R)

/-- The cells of `projC`'s `pre` (at `tab`) or `post` (at `tab'`, `img'`, `vi'`), at the arm's ghost. -/
abbrev PCells {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (p : Nat) (B S r : BitVec 64) (img : StoreImg2)
    (vi : V.Img) (tab : ProjTab) : SepProp :=
  (projArgs x gh p).toCallArgs.cells B S img vi r ∗
    ((S + BitVec.ofNat 64 O_ENV_BASE) ↦₆₄ (projArgs x gh p).eb) ∗
    ProjCells ((projArgs x gh p).eb + BitVec.ofNat 64 (8 * (projArgs x gh p).off)) tab

/-- **The cells at the table call.** -/
theorem call_mem_proj {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData)
    (gh : Ghost V) (p : Nat) (hb : 2 * p + 4 + ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews p ≤ 2 * gh.e.ews.length)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    Spat x R ra t gh ⊢
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        (PCells x gh p t.regs.r15.toBitVec t.regs.r14.toBitVec
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) gh.img gh.vi (ConLecheX86.Prove.Cap16.TopInd.tabOf gh.e.ews p) ∗
          FrP x R ra t gh p) := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  simp only [Spat, FrP, PCells, projArgs, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells,
    ConLecheX86.Prove.F5c.StackCells, hlim, O_ENV_BASE]
  rw [env_carve _ gh.e (2 * p) (4 + ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews p) (by lia), ConLecheX86.Prove.Cap16.TopInd.halves_proj gh.e.ews p hb,
    ConLecheX86.Prove.Cap16.TopInd.projCells_halves, addr_list, ConLecheX86.Prove.Cap16.TopInd.hole_proj,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

/-- **The cells after the table call**: the callee's post cells, its return cell and `FrP` are `Top.Mem` at
the ghost `afterProj`. -/
theorem ret_mem_proj {V : Tables2} (x : PromoArgs2 V) (R : SepProp) (ra : Int64) (t : MachineData)
    (gh : Ghost V) (k0 : Nat) (c : CInfoH) (p : Nat)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tab' : ProjTab)
    (hb : 2 * p + 4 + ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews p ≤ 2 * gh.e.ews.length)
    (hlen : tab'.bodies.length = ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews p)
    (hlim : gh.img.limit = x.pl) (hT : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat) :
    memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) 8 ∗
        (PCells x gh p t.regs.r15.toBitVec t.regs.r14.toBitVec
            (t.regs.rsp.toBitVec - BitVec.ofNat 64 frame - 8#64) img' vi' tab' ∗
          FrP x R ra t gh p) ⊢
      Spat x R ra t (afterProj x gh k0 c p st' img' vi' tab') := by
  have h40 := rsp40 t.regs.rsp.toBitVec (by lia)
  have h48 := rsp48 t.regs.rsp.toBitVec (by lia)
  have hpl : (ConLecheX86.Prove.Cap16.TopInd.projHalves tab').length = 4 + ConLecheX86.Prove.Cap16.TopInd.tabNF gh.e.ews p := by rw [ConLecheX86.Prove.Cap16.TopInd.projHalves_length, hlen]
  have hb' : 2 * p + (ConLecheX86.Prove.Cap16.TopInd.projHalves tab').length ≤ 2 * gh.e.ews.length := by rw [hpl]; lia
  simp only [Spat, FrP, PCells, afterProj, projArgs, ConLecheX86.F2.Prove.Cap16.CallArgs.cells, ConLecheX86.F2.Prove.Cap16.Top.Mem, ZoneCells,
    ConLecheX86.Prove.F5c.StackCells, hlim, O_ENV_BASE]
  rw [← env_fill _ gh.e (2 * p) (ConLecheX86.Prove.Cap16.TopInd.projHalves tab') hb', hpl, ConLecheX86.Prove.Cap16.TopInd.projCells_halves, addr_list, ConLecheX86.Prove.Cap16.TopInd.hole_proj,
    memRegion_split_below (n := 8) (lo := x.lo) (r := t.regs.rsp.toBitVec - BitVec.ofNat 64 frame)
      (by rw [h40]; lia), h48]
  xent

end ConLecheX86.F2.Prove.Cap16.TopInd

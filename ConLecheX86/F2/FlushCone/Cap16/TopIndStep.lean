import ConLecheX86.F2.FlushCone.Cap16.TopIndPhase
import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.TopListRen
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PromoteArea
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopTable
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
import ConLecheX86.FlushCone.Cap16.TopIndStep

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg u32At)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove.Cap16.TopInd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.TopInd

open ConLecheX86.Prove.Cap16.Top (code Cut curAll hsAll curCtors curAll_ind_arm mapH_ind mapCv TabRow IsMapH isMapH_mapH not_isMapH_mapCv not_isMapH_id c5Of_setHalves_out frame Saved)
open ConLecheX86.Prove.Cap16.EnvFrame
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote
open_if_ns ConLecheX86.F2.Prove.Cap16 ConLecheX86.F2.Prove.Cap16.Top ConLecheX86.F2.Prove.Cap16.EnvFrame

variable [XHost]

def offAll {V : Tables2} (gh : Ghost V) : Nat := u32At gh.e.ews (gh.i + 4) 0

def offCtors {V : Tables2} (gh : Ghost V) : Nat := u32At gh.e.ews (gh.i + 4) 1

def offTab {V : Tables2} (gh : Ghost V) : Nat := u32At gh.e.ews (gh.i + 5) 0

def listArgs {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (off : Nat) : ListArgs V :=
  { src := x.st, sus := scrW x, st := gh.st, img := gh.img, vi := gh.vi, sb := x.sb, lim := x.lim,
    lo := x.lo, lr := x.lr, a := gh.e.eb + BitVec.ofNat 64 (8 * off + 4), hs := ConLecheX86.Prove.Cap16.TopInd.listHs gh.e.ews off,
    eb := gh.e.eb, off := off }

def vSet {V : Tables2} (gh : Ghost V) (k0 : Nat) (c : CInfoH) : EnvT :=
  ⟨gh.V.consts.setIfInBounds k0 c, gh.V.tables⟩

/-- The renaming after the list at `off`, promoted to `hs'`. -/
abbrev rhoL {V : Tables2} (gh : Ghost V) (off : Nat) (hs' : List (BitVec 32)) : Handle → Handle :=
  TopCrec.rhoList gh.rho ((ConLecheX86.Prove.Cap16.TopInd.listHs gh.e.ews off).map (·.toNat)) (hs'.map (·.toNat))

def afterList {V : Tables2} (gh : Ghost V) (k0 : Nat) (row : (Handle → Handle) → CInfoH) (off : Nat)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (hs' : List (BitVec 32)) : Ghost V :=
  { st := st', img := img', vi := vi', e := gh.e.setHalves (2 * off + 1) hs',
    V := vSet gh k0 (row (rhoL gh off hs')), rho := rhoL gh off hs', i := gh.i }

/-- **`cap_promote_list`'s post at `listArgs`, its pure part** (`listC.post`, conjunct for conjunct, with the
ghost's fields read off). -/
def ListPost {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (off : Nat) (st' : Store) (img' : StoreImg2)
    (vi' : V.Img) (hs' : List (BitVec 32)) : Prop :=
  PromotedList x.sb x.st gh.st st' ((ConLecheX86.Prove.Cap16.TopInd.listHs gh.e.ews off).map (·.toNat)) (hs'.map (·.toNat)) ∧
    StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ Grow2 gh.img img' ∧ LitResOK st' x.lr ∧
    ScratchOK x.st img'.us (scrW x) ∧ SrcAgree x.st st' x.sb ∧ st'.decl = gh.st.decl ∧
    (∀ (hh : Handle) (w : NodeN), st'.node? hh = some (.n w) → gh.st.node? hh = none →
      F2.Prove.Env.nw img'.us hh = 0) ∧
    hs'.length = (ConLecheX86.Prove.Cap16.TopInd.listHs gh.e.ews off).length ∧
    F2.Flush.Promote.CacheZero2 st' img'.us gh.st.top ∧
    ConLecheX86.Model.Store.PadsOK2 st' img'.us

def AllStep (V : Tables2) : Prop :=
  ∀ (x : PromoArgs2 V) (gh : Ghost V) (k0 : Nat) (v : CValH) (caps : IndCapsH)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (hs' : List (BitVec 32)),
    (∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us) →
    x.st.WF2 → EnvAtBoundary2 x → AtArm x gh →
    x.fe.base.consts[k0]? = some (.indInfo v caps) → x.e.off[k0]? = some gh.i →
    ListPost x gh (offAll gh) st' img' vi' hs' →
    AtAll x (afterList gh k0 (fun ρ => curAll ρ (.indInfo v caps)) (offAll gh) st' img' vi' hs')

def CtorsStep (V : Tables2) : Prop :=
  ∀ (x : PromoArgs2 V) (gh : Ghost V) (k0 : Nat) (v : CValH) (caps : IndCapsH)
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (hs' : List (BitVec 32)),
    (∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us) →
    x.st.WF2 → EnvAtBoundary2 x → AtAll x gh →
    x.fe.base.consts[k0]? = some (.indInfo v caps) → x.e.off[k0]? = some gh.i →
    ListPost x gh (offCtors gh) st' img' vi' hs' →
    AtCtors x (afterList gh k0 (fun ρ => curCtors ρ (.indInfo v caps)) (offCtors gh) st' img' vi' hs')

end ConLecheX86.F2.Prove.Cap16.TopInd

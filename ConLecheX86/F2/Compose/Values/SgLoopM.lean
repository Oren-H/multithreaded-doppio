import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Values.SgLoopOf
import ConLecheX86.F2.Compose.Values.SgGatesGeo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F9.PinsC (PinsCIR defeqDCR inferDCR)
open ConLecheX86.F2.Prove.F9.PinsC.C16 (PinsVIR)
open ConLecheX86.F2.Prove.F9.IfaceWhole (Outer IfaceWholeLawsR DG)
open ConLecheX86.F2.Prove.F9.Sg
open ConLecheX86.F2.Compose.Values.ArmsGeoM (armsGeoM)
open ConLecheX86.F2.Compose.Values.F9PinsCompM.C16

namespace ConLecheX86.F2.Compose.Values.SgGatesOf

variable [XHost]

/-- **The places of the loop's chain in the host**: its own four functions and the six helpers it shares with
`div_mod_pin`. -/
structure LoopPlaces : Prop where
  loop : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.Loop.code k
  attempt : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.Try.code k
  guard : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.Cert.codeGuard k
  check : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.Cert.codeCheck k
  subst : ∃ k, XInfixAt ConLecheX86.F2.Prove.F9.Sg.Cert.codeSubst k
  termGuard : ∃ k, XInfixAt ConLecheX86.Text.F2.fn.pin_term_guard k
  tpGuard : ∃ k, XInfixAt ConLecheX86.Text.F2.fn.dm_tp_guard k
  tpCheck : ∃ k, XInfixAt ConLecheX86.Text.F2.fn.dm_tp_check k
  subst0 : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.subst_const0 k
  substAll : ∃ k, XInfixAt ConLecheX86.Text.F2.fn.subst_const_all k

section Whole

variable (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (O : Outer L2) {rd : Parse.LineReader}
  {room : Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)

/-- **The contracts of the functions outside the chain** at the composition's view. -/
structure LoopCallees : Prop where
  sca : ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.SubstConstAllMeetsF2
  envFind : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")
  resolve : ConLecheX86.F2.Prove.F9.Cr.crTopC.Meets 0 (Kraken.Labels.label! "consts_resolve")
  variant : ∃ d, d ≤ 1024 ∧ ConLecheX86.F2.Prove.PinsC16.pnVariantEC.Meets d (Kraken.Labels.label! "pn_variant")
  wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  letE : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let")
  proj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj")
  fvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  infer : (inferDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 (Kraken.Labels.label! "infer")
  defeq : (defeqDCR (ConLecheX86.F2.Prove.F9.Arms.WholeM.armsWhole M O L)).Meets 0 (Kraken.Labels.label! "defeq")

variable {M O L}

/-- **`sg_loop` at every restriction `AAM`.** -/
theorem loop_AAM (hPl : LoopPlaces) (hCa : LoopCallees M O L) (area : DG O → BitVec 64)
    (hkeep : ∀ i0 σ g σ' g', (armsGeoM M O L i0).Grows σ g σ' g' →
      area (show DG O from g) = area (show DG O from g'))
    (hPC : ∀ (i0 : StoreTImg) (W : BitVec 64),
      PinsCIR (AAM M O L area i0 W (hkeep i0)) (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0))
    (hPVI : ∀ (i0 : StoreTImg) (W : BitVec 64),
      PinsVIR (AAM M O L area i0 W (hkeep i0)) (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) W)
    (i0 : StoreTImg) (W S : BitVec 64) :
    (loopA (AAM M O L area i0 W (hkeep i0)) S).Meets 0 (Kraken.Labels.label! "sg_loop") := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩, ⟨_, h8⟩, ⟨_, h9⟩, ⟨_, h10⟩⟩ := hPl
  obtain ⟨d, hd, hPV⟩ := hCa.variant
  exact loop_of (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) S h1 h2 h3 h4 h5 h6 h7 h8 h9 W (hPC i0 W)
    (hPVI i0 W) (ConLecheX86.F2.Compose.Bridge.dwT_keep (ConLecheX86.F2.Compose.Bridge.wTg_keep i0))
    (fun _ _ _ h => h.2)
    (ConLecheX86.F2.Compose.Bridge.mkVC_dw (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
      (projOfNative_closed (ConLecheX86.F2.Compose.Bridge.genPartG i0) hCa.proj 0))
    (ConLecheX86.F2.Compose.Values.F9PinsComp.C16.TC i0) (hPC i0 W)
    (ConLecheX86.F2.Compose.Bridge.MkFQWTg.mkFQ_dwg i0) (laws_AAM M O L area i0 W (hkeep i0))
    (atDecl_AAM M O L area i0 W (hkeep i0)) (fun _ _ _ _ hg => hg.1) d hd hCa.envFind hCa.resolve hPV hCa.wrap
    (ConLecheX86.F2.Compose.Bridge.ScaHypsDw.C16.substConstAll_dw hCa.sca letEOfNative_closed projOfNative_closed h10
      (ConLecheX86.F2.Compose.Bridge.genPartG i0) (ConLecheX86.F2.Compose.Bridge.wTg_keep i0) (dm := 0) (by decide)
      hCa.app hCa.lam hCa.pi hCa.letE hCa.proj)
    hCa.app hCa.fvar (inferDC_AAM M O L area i0 W (hkeep i0) hCa.infer)
    (defeqDC_AAM M O L area i0 W (hkeep i0) hCa.defeq)

end Whole

end ConLecheX86.F2.Compose.Values.SgGatesOf

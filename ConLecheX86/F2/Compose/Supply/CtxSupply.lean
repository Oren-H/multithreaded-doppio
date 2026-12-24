import ConLecheX86.F2.Compose.Bridge.CtxKnotM
import ConLecheX86.F2.Compose.Supply.CtxCloseSupply
import ConLecheX86.F2.Compose.Supply.CtxGnSupply
import ConLecheX86.Compose.Supply.PartFields
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.DeclTKeep
import ConLecheX86.F2.Compose.Bridge.WalkWk
import ConLecheX86.F2.Compose.Supply.CallsMakers
import ConLecheX86.F2.Prove.Ctx.CtxOpenMeets
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.View.CtxFreeM
import ConLecheX86.F2.Compose.Supply.Abs
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.Walk.CtxCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Compose.Supply (cNeed cNeed_slack)

namespace ConLecheX86.F2.Compose.Supply.CtxSupply

abbrev C3 : Program := ConLecheX86.Text.Version37.code
abbrev RO : Program := ConLecheX86.Text.Version37.rodata

/-- The knot's view over the map. -/
abbrev KVm [XHost] (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2) : ConLecheX86.F2.Prove.F7.KView :=
  ConLecheX86.F2.Prove.F7.KView.withEnv (ConLecheX86.F2.Prove.View.WholeM.wholeKView M L)

variable {V : ConLecheX86.F2.Compose.Views}

/-- **`ctx_close` at the map's knot view**, with any stack need from 48 bytes on. -/
theorem ctxClose_c3N {nd : Nat} (hnd : 48 ≤ nd) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.ctxCloseC (KVm M L) nd).Meets 0 (Kraken.Labels.label! "ctx_close") := by
  intro _ _
  exact ConLecheX86.F2.Compose.Supply.CtxCloseSupply.ctxClose_c3G ConLecheX86.F2.Compose.Supply.CtxGnSupply.gnCal_c3 hnd M L

def closeNeed : Nat := 64

theorem closeNeed_slack : closeNeed + 512 ≤ ConLecheX86.Prove.F7.cStackSlack := by
  simp only [closeNeed, ConLecheX86.Prove.F7.cStackSlack]; lia

/-- **`ctx_close` at the map's knot view.** -/
theorem ctxClose_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.ctxCloseC (KVm M L) closeNeed).Meets 0 (Kraken.Labels.label! "ctx_close") := by
  intro _ _
  exact ctxClose_c3N (by decide) M L

/-! ## The opening -/

/-- **`st_mk_fvar`** at the tables of `ctx_open`'s bridge. -/
theorem fvar_viewO [XHost] (vi0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar")) :
    (ConLecheX86.F2.Prove.Store.mkFVarVC (ConLecheX86.F2.Compose.Bridge.CtxKept.viewO vi0)).Meets 0 (Kraken.Labels.label! "st_mk_fvar") :=
  ConLecheX86.F2.Compose.Bridge.mkVC_dw (fun _ _ _ _ hm => by
    unfold Store.mkFVar2 at hm
    split at hm
    · exact ConLecheX86.F2.Compose.Bridge.dw_internE hm
    · cases hm) (ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0) h)

/-- **`st_mk_fvar_n`** at the tables of `ctx_open`'s bridge. -/
theorem fvarN_viewO [XHost] (vi0 : StoreTImg) (h : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarNC.Meets 0 (Kraken.Labels.label! "st_mk_fvar_n")) :
    (ConLecheX86.F2.Prove.Store.mkFVarNVC (ConLecheX86.F2.Compose.Bridge.CtxKept.viewO vi0)).Meets 0 (Kraken.Labels.label! "st_mk_fvar_n") :=
  ConLecheX86.F2.Compose.Bridge.mkVC_dw (fun _ _ _ _ hm => ConLecheX86.F2.Compose.Bridge.dw_internE hm)
    (ConLecheX86.F2.Compose.Bridge.B11.mkFVarNVC_of_native (ConLecheX86.F2.Compose.Bridge.genPartG vi0) h)

/-- **`ctx_open` at the map's knot view**, with any stack need from 32 bytes on. -/
theorem ctxOpen_c3N {nd : Nat} (hnd : 32 ≤ nd) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.ctxOpenC (KVm M L) nd).Meets 0 (Kraken.Labels.label! "ctx_open") := by
  intro _ _
  obtain ⟨k, hk⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_ctx
  obtain ⟨_, hfv⟩ := HostOf.placed (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  have hk' : XInfixAt ConLecheX86.F2.Prove.Walk.CtxCode.code k := by
    rw [← ConLecheX86.F2.Prove.Walk.CtxCode.code_eq_text] at hk; exact hk.append_left
  have h1 := ConLecheX86.F2.Compose.Supply.PartCalls.mkFVarC_at_call (ro := RO) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_fvar
  have h2 := ConLecheX86.F2.Prove.Store.GenMk.st_mk_fvar_n_meets_d10 hfv
  exact ConLecheX86.F2.Compose.Bridge.CtxKnotM.ctxOpenK_of_native M L (n := 0 + 32) hnd fun vi0 =>
    ConLecheX86.F2.Prove.Ctx.ctxOpen_meets hk' (fvarN_viewO vi0 h2) (fvar_viewO vi0 h1) (ConLecheX86.F2.Compose.Bridge.CtxKept.viewO_place vi0)

/-- **`ctx_open` at the map's knot view.** -/
theorem ctxOpen_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost] [HostOf C3 RO], (ConLecheX86.F2.Prove.F7.ctxOpenC (KVm M L) cNeed).Meets 0 (Kraken.Labels.label! "ctx_open") := by
  intro _ _
  exact ctxOpen_c3N (by decide) M L

/-- **The map's knot view says nothing of what stands open.** -/
theorem ctxFree_c3M (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) (L : ∀ [XHost], ConLecheX86.F2.Prove.View.WholeLaws V.L2) :
    ∀ [XHost], ConLecheX86.F2.Prove.F7.CtxFree (KVm M L) := by
  intro _
  exact ConLecheX86.F2.Prove.View.CtxFreeM.ctxFree_wholeM M L

end ConLecheX86.F2.Compose.Supply.CtxSupply

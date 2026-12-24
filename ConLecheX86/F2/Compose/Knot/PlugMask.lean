import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Knot.PlugDBC
import ConLecheX86.F2.Compose.Bridge.MkProjKM
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F7.Mask.ProjMask
import ConLecheX86.F2.Prove.F7.Mask.WalkT2
import ConLecheX86.F2.Prove.F7.Mask.WalkMeets
import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.F2.Prove.F7.StkView
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.View.StkWhole
import ConLecheX86.F2.Prove.Store.MkProj2Text

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.F7 (KView propPwC mkProjK)
open ConLecheX86.F2.Prove.F7.Mask (MaskMeets)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView wholeStk)
open ConLecheX86.F2.Compose.Bridge.KnotArmsM (KV)

namespace ConLecheX86.F2.Compose.Knot.PlugMask

/-- The stack below `proj_mask`'s return address: its own frame and eight heads' (304 bytes), and what `prop_pw` and `st_mk_proj` take. -/
def maskNeed (np : Nat) : Nat := 304 + np

/-- **`proj_mask` at every map.** -/
theorem maskAt [XHost] [HostOf ConLecheX86.Text.Version26.code ConLecheX86.Text.Version26.rodata] :
    ∀ (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat}, M.Is Lb → ∀ V : ConLecheX86.F2.Compose.Views, MaskMeets (KV M V.WL) (maskNeed 288) := by
  intro M _ hM V
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_proj_mask
  obtain ⟨_, hkp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version26.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj
  have hpw := ConLecheX86.F2.Compose.Knot.PlugDBC.propPwAt M hM V
  have hmp := ConLecheX86.F2.Compose.Bridge.L10M.mkProjK_wholeM M V.WL (ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 hkp) 288
  exact ConLecheX86.F2.Prove.F7.MaskTop.proj_mask_of (wholeStk M V.WL) hk 288
    (ConLecheX86.F2.Prove.F7.Mask.walk_meets _ (ConLecheX86.F2.Prove.F7.MaskTop.walk_placed hk) 288 (Nat.le_refl _) hpw (Nat.le_refl _) hmp (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M V.WL)
      (ConLecheX86.F2.Prove.F7.Mask.Pj.t2Law_wholeM M V.WL) _)

end ConLecheX86.F2.Compose.Knot.PlugMask

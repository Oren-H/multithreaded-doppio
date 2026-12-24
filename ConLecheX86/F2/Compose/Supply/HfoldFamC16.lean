import ConLecheX86.Carry.Tie
import ConLecheX86Text.Version37
import ConLecheX86.Prove.F9.DeclTbl30C16
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86Text.Checker3C16
import ConLecheX86.F2.Prove.F9.DeclTbl30C16R
import ConLecheX86.F2.Cap16.DrvFoldText

open Kraken.X64

namespace ConLecheX86.F2.Compose.Supply.HfoldFam

open Kraken.X64.Parser X86WP X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Prove.F9.Decl (Iface)
open ConLecheX86.Prove.F9.Flush (FlushI)

set_option maxRecDepth 100000 in
theorem f2_drv_fold_infix : ConLecheX86.Text.Version37.fn.drv_fold <:+: ConLecheX86.Text.Version37.code := by
  delta ConLecheX86.Text.Version37.code
  infix_tree

variable {ro : Program}

theorem hfold_fam (IM : CallArgs → ∀ [XHost], Iface)
    (LM : ∀ (a : CallArgs), ∀ [XHost], FlushI (IM a))
    (KM : ∀ (a : CallArgs), ∀ [XHost], ConLecheX86.F2.Prove.F9.FlushR.MemoSplit (LM a))
    (CM : ∀ (a : CallArgs), ∀ [XHost], ∃ Cu, ConLecheX86.F2.Cap16.DrvFoldR.CurLaws (IM a) (LM a) Cu)
    (NM : ∀ (a : CallArgs), ∀ [XHost], ConLecheX86.F2.Prove.F9.FlushR.StartStep (LM a))
    (EM : ∀ (a : CallArgs), ∀ [XHost], ConLecheX86.F2.Prove.F9.FlushR.RiseStep (LM a))
    (hstep : ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      (ConLecheX86.Prove.F9.ArmX.stepXC (IM a)).Meets 0 (Kraken.Labels.label! "decl_step"))
    (hflush : ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      (ConLecheX86.F2.Prove.F9.FlushR.flushCR (IM a) (LM a)).Meets 0 (Kraken.Labels.label! "cap_flush")) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version37.code ro],
      (ConLecheX86.Prove.F9.ArmX.withTbl
        (ConLecheX86.Prove.F9.Decl.Cap16Fold.foldFC (IM a) (LM a))).Meets 0
          (Kraken.Labels.label! "drv_fold") := by
  intro a _ _
  obtain ⟨_, hk⟩ := HostOf.placed (ro := ro) f2_drv_fold_infix
  obtain ⟨_, hC⟩ := CM a
  exact ConLecheX86.F2.Prove.F9.Tbl30C16R.drvFoldXFR_meets_code (IM a) (LM a) (KM a) hC (NM a) (EM a)
    (ConLecheX86.F2.Cap16.DrvFoldR.codeR_eq_text ▸ hk) (hstep a) (hflush a)

end ConLecheX86.F2.Compose.Supply.HfoldFam

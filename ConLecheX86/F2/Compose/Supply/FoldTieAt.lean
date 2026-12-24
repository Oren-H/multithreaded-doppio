import ConLecheX86Text.Version30
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.FrPost.TwinCarry
import ConLecheX86.F2.Compose.Supply.HfoldFamC16
import ConLecheX86.F2.Compose.Supply.TwinModelAt
import ConLecheX86.Hand.F2.Compose.FrPost.TwinCarryR
import ConLecheX86.Hand.F2.Compose.ViewsR
import ConLecheX86.F2.Prove.F9.FlushIfaceR
import ConLecheX86.F2.Compose.ValueFamilyMText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Flush (FlushI)
open ConLecheX86.F2.Compose.ValueM (mapAtOf viewsAt outerAt)

namespace ConLecheX86.F2.Compose.Supply.HclImcMAt

theorem fold_twinAt {ro : Program}
    (F1 : ∀ (a : CallArgs), ∀ [XHost], FlushI (ConLecheX86.F2.Compose.ValueM.IM a))
    (F2 : ∀ (a : CallArgs), ∀ [XHost], FlushI (MMi a).I)
    (hmemo : ∀ (a : CallArgs), ∀ [XHost], ConLecheX86.F2.Prove.F9.FlushR.MemoSplit (F2 a))
    (hcur : ∀ (a : CallArgs), ∀ [XHost], ∃ Cu, ConLecheX86.F2.Cap16.DrvFoldR.CurLaws (MMi a).I (F2 a) Cu)
    (hstart : ∀ (a : CallArgs), ∀ [XHost], ConLecheX86.F2.Prove.F9.FlushR.StartStep (F2 a))
    (hrise : ∀ (a : CallArgs), ∀ [XHost], ConLecheX86.F2.Prove.F9.FlushR.RiseStep (F2 a))
    (hFl : ∀ (a : CallArgs), ∀ [XHost], (F2 a).Fl = (F1 a).Fl)
    (hbnd : ∀ (a : CallArgs), ∀ [XHost], (F2 a).bnd = (F1 a).bnd)
    (hTiled : ∀ (a : CallArgs), ∀ [XHost], (F2 a).Tiled = (F1 a).Tiled)
    (hstep : ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "decl_step"))
    (hflush : ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      (ConLecheX86.F2.Prove.F9.FlushR.flushCR (ConLecheX86.F2.Compose.ValueM.IM a) (F1 a)).Meets 0
        (Kraken.Labels.label! "cap_flush")) :
    ∀ (a : CallArgs), ∀ [XHost] [HostOf ConLecheX86.Text.Version30.code ro],
      (ConLecheX86.Prove.F9.Decl.Tbl30C16.foldXFC (MMi a).I (F2 a)).Meets 0
        (Kraken.Labels.label! "drv_fold") :=
  ConLecheX86.F2.Compose.Supply.HfoldFam.hfold_fam (fun a => fun [XHost] => (MMi a).I) F2 hmemo hcur hstart hrise
    (fun a => fun [XHost] [HostOf ConLecheX86.Text.Version30.code ro] =>
      ConLecheX86.F2.Compose.FrPost.TwinCarry.stepXC_meets_twinR (mapAtOf a).M
        (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)
        (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR
        (Kraken.Labels.label! "decl_step") (hstep a))
    (fun a => fun [XHost] [HostOf ConLecheX86.Text.Version30.code ro] =>
      ConLecheX86.F2.Compose.FrPost.TwinCarry.flushC_meets_twinR (mapAtOf a).M
        (outerAt ((mapAtOf a).M.lim2 a.b.size) (mapAtOf a).M (mapAtOf a).Lw)
        (viewsAt (mapAtOf a).M (mapAtOf a).Lw (mapAtOf a).is a.b.size).LR
        (Kraken.Labels.label! "cap_flush") (F1 a) (F2 a) (hFl a) (hbnd a) (hTiled a) (hflush a))

end ConLecheX86.F2.Compose.Supply.HclImcMAt

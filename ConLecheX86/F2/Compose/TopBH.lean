import ConLecheX86Text.Version30
import ConLecheX86.F2.Compose.TopBXH
import ConLecheX86.F2.Compose.ValueFamilyFlushDF
import ConLecheX86.F2.Compose.Supply.FoldTieAt
import ConLecheX86.Hand.Own.Top
import ConLecheX86.F2.Prove.F9.FlushIfaceR
import ConLecheX86.Hand.F2.Prove.F9.CurLawsLAt

open Kraken.X64

open X86WP X86WP.Heap SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Check (CallArgs Code)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Compose.B (C R)
open ConLecheX86.F2.Prove.F9.FlushInst (DeclFacts2)
open ConLecheX86.F2.Compose.ValueM (mapAtOf)
open ConLecheX86.F2.Compose.Supply.TwinApply (LAt memoAt startsAt risesAt)

namespace ConLecheX86.F2.Compose.TopB

open ConLecheX86.F2.Compose.Supply (FrSideM Hfr2M)

theorem twoStepF2_H
    (H : System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs),
      ConLecheX86.F2.Compose.BelowTop.DeclStep.BelowHyps2 ((mapAtOf a).M.lim2 a.b.size))
    (DF : System.Platform.numBits = 64 → ∀ [XHost] (a : CallArgs), DeclFacts2 ((mapAtOf a).M.lim2 a.b.size))
    (hstep : ∀ (_ : System.Platform.numBits = 64) (a : CallArgs) [XHost] [HostOf C R],
      (ConLecheX86.Prove.F9.ArmX.stepXC (ConLecheX86.F2.Compose.ValueM.IM a)).Meets 0
        (Kraken.Labels.label! "decl_step"))
    (hflush : ∀ (h64 : System.Platform.numBits = 64) (a : CallArgs) [XHost] [HostOf C R],
      (ConLecheX86.F2.Prove.F9.FlushR.flushCR (ConLecheX86.F2.Compose.ValueM.IMc a)
        (ConLecheX86.F2.Compose.ValueM.LMc (fun a => DF h64 a) a)).Meets 0 (Kraken.Labels.label! "cap_flush"))
    (F : System.Platform.numBits = 64 → ∀ (k0 k1 : Nat) [XHost] [HostOf C R], Code C k0 → Code R k1 →
      FrSideM k0 k1)
    (hfr2 : ∀ (h64 : System.Platform.numBits = 64) (k0 k1 : Nat) [XHost] [HostOf C R] (hc : Code C k0)
      (hr : Code R k1), Hfr2M k0 k1 (F h64 k0 k1 hc hr)) :
    ConLecheX86.Hand.Own.Top.TwoStepF2Own :=
  twoStepF2_E DF (fun h64 => fun [XHost] => ConLecheX86.F2.Compose.ValueM.dfaAt (fun a => H h64 a))
    (fun h64 => fun [XHost] [HostOf C R] a =>
      ConLecheX86.F2.Compose.Supply.HclImcMAt.fold_twinAt (ro := ConLecheX86.Text.Version30.rodata)
        (fun a => fun [XHost] => ConLecheX86.F2.Compose.ValueM.LMc (fun a => DF h64 a) a)
        (fun a => fun [XHost] => LAt (ConLecheX86.F2.Compose.ValueM.dfaAt (fun a => H h64 a)) a)
        (fun a => fun [XHost] => memoAt (ConLecheX86.F2.Compose.ValueM.dfaAt (fun a => H h64 a)) a)
        (fun a => fun [XHost] => ConLecheX86.F2.Prove.F9.Cur.curLaws_at (mapAtOf a).M _ _ (mapAtOf a).Lw _ (ConLecheX86.F2.Compose.ValueM.dfaAt (fun a => H h64 a) a))
        (fun a => fun [XHost] => startsAt (ConLecheX86.F2.Compose.ValueM.dfaAt (fun a => H h64 a)) a)
        (fun a => fun [XHost] => risesAt (ConLecheX86.F2.Compose.ValueM.dfaAt (fun a => H h64 a)) a)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hstep h64) (hflush h64) a)
    F hfr2

end ConLecheX86.F2.Compose.TopB

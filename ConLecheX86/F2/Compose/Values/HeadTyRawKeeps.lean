import ConLecheX86.F2.Compose.Values.KeepsU5
import ConLecheX86.F2.Models.HeadTyRaw

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepIota
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.F2.Compose.Values.KeepsU5

structure RawKeep (F : RawFns) : Prop where
  first : ∀ fe h, KDeclKeep (F.first fe h)
  mark : ∀ h, KDeclKeep (F.mark h)
  lr : ∀ fe h t acc, KDeclKeep (F.lr fe h t acc)
  mt : ∀ fe h dom acc ta, KDeclKeep (F.mt fe h dom acc ta)

theorem kDeclKeep_keptTypeH (eager : Bool) (a : H) : KDeclKeep (keptTypeH eager a) :=
  kDeclKeep_of_stateSame (by unfold keptTypeH; exact kStateSame_get_pure _)

theorem kDeclKeep_rawHeadH {first : EnvV → H → RM Bool} (hf : ∀ fe h, KDeclKeep (first fe h)) (eager : Bool) (fe : EnvV) (e h : H) (n : Nat) :
    KDeclKeep (rawHeadH first eager fe e h n) := by
  unfold rawHeadH
  split
  · exact kDeclKeep_pure _
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
  split
  · unfold rawTyH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE h)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (hf fe h) (fun b => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_keptTypeH false h) (fun o => ?_)
        split
        · exact kDeclKeep_pure _
        · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun s => ?_)
          split <;> exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

end ConLecheX86.F2.Compose.Values.KeepsU5

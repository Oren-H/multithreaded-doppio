import ConLecheX86.Prove.F11.Blk.DecDLive
import ConLecheX86.Prove.F11.Blk.DecDRuleCtor
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F9.ArmsWholeStated
import ConLecheX86.Hand.F2.Prove.F11.Blk.ArmBridgeR
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Blk

theorem rbLive_of_decD {st : Store} (hwf : st.WF) (x : RbA) {nP : Nat}
    (h : (st.decD (.indDecl x.block nP)).isSome) : RbLive st x where
  cv := ConLecheX86.Prove.F11.Blk.DecDLive.decD_ind_cv h
  rhs := by
    intro c hc ru hru
    cases c with
    | recInfo v mI rP isK rs =>
      exact ConLecheX86.Prove.F11.Blk.DecDLive.decD_ind_rhs hwf h _ hc v mI rP isK rs rfl ru hru
    | _ => simp [recRules] at hru
  rhsLive := by
    intro c hc ru hru
    cases c with
    | recInfo v mI rP isK rs =>
      exact ConLecheX86.Prove.F11.Blk.DecDLive.decD_ind_rhsLive h _ hc v mI rP isK rs rfl ru hru
    | _ => simp [recRules] at hru
  ctor := by
    intro c hc ru hru
    cases c with
    | recInfo v mI rP isK rs =>
      exact ConLecheX86.Prove.F11.Blk.DecDRuleCtor.decD_ind_ruleCtor h _ hc v mI rP isK rs rfl ru hru
    | _ => simp [recRules] at hru

variable [XHost]

end ConLecheX86.F2.Prove.F11.Blk

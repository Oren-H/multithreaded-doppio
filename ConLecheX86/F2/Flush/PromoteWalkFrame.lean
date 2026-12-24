import ConLecheX86.F2.Flush.PromoteWalk
import X86WP.Mech.Conseq

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (WalkCells)

namespace ConLecheX86.F2.Flush.Promote

variable [XHost]

theorem CapPromoteMeets2.withWalk {V : Tables2} (h : CapPromoteMeets2 V) : CapPromoteMeetsW V := by
  refine Contract.Meets.refine h (fun y t _m _R hargs hacc _hsat =>
    ⟨y.x, WalkCells t.noMem.regs.r14.toBitVec y.gen y.wb y.aws, Entails.refl _, hargs.1, hacc.1, fun s => ?_,
      fun _ _ => trivial, fun _ _ he => he⟩)
  refine sepConj_mono_right ?_
  refine Entails.trans ?_ (sepExists_intro y.gen)
  refine Entails.trans ?_ (sepExists_intro y.aws)
  exact pure_intro ⟨hargs.2.1, hargs.2.2.1⟩

end ConLecheX86.F2.Flush.Promote

import ConLecheX86.F2.Prove.Walk.LrTopC
import ConLecheX86.F2.Prove.Walk.LrTopView

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Kept.MemoTable

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

variable [XHost]

/-- **The contract of `inst_lr` over the kept answers.** -/
noncomputable def topCL (V : Tables2) (g : TblImg) (fe : EnvV) (dm dd : Nat) : Contract (Lr.TopArgs (imL V g fe)) :=
  { Lr.topC (imL V g fe) Lr.topFl dm dd with
    args := fun x t => (Lr.topC (imL V g fe) Lr.topFl dm dd).args x t ∧ (x.e.n = 0 → fe.base.findH x.st x.cn = some x.c) ∧ x.ks.length < 2 ^ 32 }

end ConLecheX86.F2.Prove.Walk.LrTop

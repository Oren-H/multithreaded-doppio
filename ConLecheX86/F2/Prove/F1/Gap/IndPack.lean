import ConLecheX86.F2.Prove.F1.Gap.DecStep
import ConLecheX86.Prove.F1.PgInd

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse
open ConLeche.Frontend (DeclRec)
open ConLecheX86.Prove.F1 (line)
open ConLecheX86.Prove.F1.PgInd (IArgs BaseCells lrecOf reset)
open ConLecheX86.Prove.F1.Obj (Cells ObjCells IndLRec Span IndApartAt)

namespace ConLecheX86.F2.Prove.F1.Gap.PgL

/-- The ghost values of a call of `pg_ind`. -/
structure IndGA where
  x : IArgs
  ids : GIds

/-- **What `pg_ind` gives**: the value's text decodes to `dN`, and what LREC and the areas hold is `dN` by places. -/
def IndResG (y : IndGA) (rdx : BitVec 64) (c' : Cells) : Prop :=
  ∃ q v dN d, rdx = y.x.p + BitVec.ofNat 64 q ∧ q ≤ y.x.L.length ∧ 0x0A#8 ∉ y.x.L.take q ∧
    ConLeche.Json.parseValue (ConLeche.Json.skipWs (line y.x.L)) = some (v, (line y.x.L).drop q) ∧ ConLecheX86.Prove.F1.decodeInductive v = .ok dN ∧ SamePl y.ids (.decl dN) (.decl d) ∧
    IndLRec (lrecOf c'.IA.W) c' d ∧ (reset y.x.c).Keep c' (Span 0 10) (fun _ => False) ∧ c'.OK ∧ IndApartAt (lrecOf c'.IA.W) c' d

variable [XHost]

/-- **`pg_ind`'s contract by places.** -/
def pgIndG : Contract IndGA where
  pre y t := ConLecheX86.Prove.F1.PgInd.pgIndC.pre y.x t ∗ IdCells y.x.S y.ids
  args y t := ConLecheX86.Prove.F1.PgInd.pgIndC.args y.x t ∧ FarOK y.ids.m y.ids.r y.ids.toIdImg y.ids.g y.ids.cs y.ids.F y.ids.fs ∧ LineIn y.ids.cs y.x.p y.x.L
  post y _ s := ∃∗ c' : Cells, ⌜IndResG y s.regs.rdx.toBitVec c'⌝ ∗
    (((y.x.p ↦ᵣ y.x.L) ∗ ConLecheX86.Prove.F1.Desc.DescImg ∗ ObjCells y.x.S c' ∗ BaseCells y.x.S y.x.c ∗ ((y.x.S + 1280#64) ↦₆₄* lrecOf c'.IA.W)) ∗ IdCells y.x.S y.ids)
  ends := fun y => ConLecheX86.Prove.F1.PgInd.pgIndC.ends y.x
  acc y t := ConLecheX86.Prove.F1.PgInd.pgIndC.acc y.x t ∧ (∀ c ∈ y.ids.cs, RdOK c.1 c.2.length) ∧ WrOK y.x.S 4096 ∧ y.ids.F.acc

end ConLecheX86.F2.Prove.F1.Gap.PgL

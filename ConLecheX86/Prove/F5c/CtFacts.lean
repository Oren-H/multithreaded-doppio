import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.ILPTop
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F5c.LPLend

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc FuelCell envFindC CRecAt CRecOK ListAt u32At)
open ConLecheX86.Prove.Kept (ctyRead cvalRead halfGetC)
open ConLecheX86.Prove.Kept.Fresh (FArgs NameOK)

namespace ConLecheX86.Prove.F5c.CtAt.Facts

open ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.CtAt

/-! ## The contract's pieces, by `rfl` -/

section
variable [XHost]

end

/-! ## Separation helpers -/

section
variable [XHost]

end

/-! ## The stack -/

section
variable [XHost]

end

/-! ## The walk's interns keep the literal flags (`natRes`, `strRes`) -/

section Lits

open ConLecheX86.Link

/-- Two stores with the same literal flags. -/
def LitEq (a b : Store) : Prop := b.natRes = a.natRes ∧ b.strRes = a.strRes

theorem LitEq.refl (a : Store) : LitEq a a := ⟨rfl, rfl⟩

theorem LitEq.trans {a b c : Store} (h1 : LitEq a b) (h2 : LitEq b c) : LitEq a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end Lits

/-! ## The const node, its level list, the found record -/

section Struct

open ConLecheX86.Link

end Struct

/-! ## The found record as ONE word list beside the rest of `EnvCells` -/

section Split
variable [XHost]

end Split

section Lend
variable [XHost]

end Lend

end ConLecheX86.Prove.F5c.CtAt.Facts

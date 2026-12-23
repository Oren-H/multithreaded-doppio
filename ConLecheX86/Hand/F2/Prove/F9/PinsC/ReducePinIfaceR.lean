import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg)
namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin
/-- R copy of `RecFacts` with the marking resolve step. -/
structure RecFactsR [XHost] (A : ArmsIR) : Prop where
  /-- the value of an opaque record decodes as a term -/
  valE : ∀ (d : DeclImg) (σ : DS A.C) (k : Nat) (cv : CValH) (v : Handle),
    RecOKR A d σ ⟨k, .opaqueDecl cv v⟩ → ((stOR A σ).decodeE v).isSome
  /-- a call's move of the state extends the store -/
  ext : ∀ (σ : DS A.C) (g : A.G) (σ' : DS A.C) (g' : A.G), A.Grows σ g σ' g' → (stOR A σ).Ext (stOR A σ')
end ConLecheX86.F2.Prove.F9.PinsC.ReducePin

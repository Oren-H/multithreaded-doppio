import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.PinsC.ReducePinIface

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

/-! ## The other facts the theorem takes -/

def MkQ (T : Tables2) : Prop :=
  ∀ (x : QX T) (f a h : Handle) (st' : Store) (img' : StoreImg2), QRep x → x.st.mkApp2 f a = some (h, st') →
    StoreImgOK2 st' img' → Grow2 x.img img' → T.ok st' img' x.tv →
    QRep { x with st := st', img := img' } ∧ MakeStep x { x with st := st', img := img' }

/-- **The record facts the top provides**. -/
structure RecFacts [XHost] (A : ArmsI) : Prop where
  /-- the value of an opaque record decodes as a term -/
  valE : ∀ (d : DeclImg) (σ : DS A.C) (k : Nat) (cv : CValH) (v : Handle),
    RecOK A d σ ⟨k, .opaqueDecl cv v⟩ → ((stO A σ).decodeE v).isSome
  /-- a call's move of the state extends the store -/
  ext : ∀ (σ : DS A.C) (g : A.G) (σ' : DS A.C) (g' : A.G), A.Grows σ g σ' g' → (stO A σ).Ext (stO A σ')

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin

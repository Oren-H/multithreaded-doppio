import ConLecheX86.Prove.F9.PinsC.Bridge
import ConLecheX86.Prove.F9.PinsC.Iface

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.F1.Decl (DeclImg)

namespace ConLecheX86.Prove.F9.PinsC.ReducePin

/-- **The core's store laws** (the concrete core: `rfl`). -/
structure CoreLaws (C : CoreI) : Prop where
  ws : ∀ s : C.CS, C.withStore s (C.store s) = s
  sw : ∀ (s : C.CS) (st : Store), C.store (C.withStore s st) = st

def PMCellsW (x : PMArgs) : SepProp :=
  (x.L ↦₃₂ BitVec.ofNat 32 x.as.length) ∗ X86WP.Heap.pointsToWords32 (x.L + 4#64) x.as ∗ ((x.P + 4#64) ↦₃₂ x.nm) ∗
    ((x.P + 8#64) ↦₃₂ x.ty) ∗ ((x.P + 12#64) ↦₃₂ BitVec.ofNat 32 x.ps.length) ∗ X86WP.Heap.pointsToWords32 (x.P + 16#64) x.ps

/-- The ghost of `pin_matches` over the caller's cells: `pinMatchesC`'s ghost and the caller's assertion `O`, every
heap of which holds the cells `pin_matches` reads with those values. -/
structure PMO where
  pm : PMArgs
  O : SepProp

/-- **`pin_matches` with its cells lent from the caller's `O`** (pre and post `O`, the same heap): `pinMatchesC`'s
arguments, result and access facts, and `O ⊢ PMCellsW ∗ anyHeap`. From `pinMatchesC` by `X86WP.Heap.meets_lend`
(`Lends O (PMCells pm)`: `Lends.of_entails` of the RO image of `PMCellsW pm`). -/
def pinMatchesOC [XHost] : Contract PMO where
  pre x _ := x.O
  args x t := pinMatchesC.args x.pm t ∧ (x.O ⊢ PMCellsW x.pm ∗ anyHeap)
  post x _ _ := x.O
  res x t s := pinMatchesC.res x.pm t s
  acc x t := pinMatchesC.acc x.pm t

/-! ## The other facts the theorem takes -/

def MkQ (T : Tables) : Prop :=
  ∀ (x : QX T) (f a h : Handle) (st' : Store) (img' : StoreImg), QRep x → x.st.mkApp f a = some (h, st') →
    StoreImgOK st' img' → Grow x.img img' → Fresh0 x.img img' h 2 → T.ok st' img' x.tv →
    QRep { x with st := st', img := img' } ∧ MakeStep x { x with st := st', img := img' }

/-- **The record facts the top provides**. -/
structure RecFacts [XHost] (A : ArmsI) : Prop where
  /-- the value of an opaque record decodes as a term -/
  valE : ∀ (d : DeclImg) (σ : DS A.C) (k : Nat) (cv : CValH) (v : Handle),
    RecOK A d σ ⟨k, .opaqueDecl cv v⟩ → ((stO A σ).decodeE v).isSome
  /-- a call's move of the state extends the store -/
  ext : ∀ (σ : DS A.C) (g : A.G) (σ' : DS A.C) (g' : A.G), A.Grows σ g σ' g' → (stO A σ).Ext (stO A σ')

end ConLecheX86.Prove.F9.PinsC.ReducePin

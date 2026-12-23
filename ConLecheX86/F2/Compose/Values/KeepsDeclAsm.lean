import ConLecheX86.F2.Compose.Values.F9PinsWhole
import ConLecheX86.F2.Compose.Supply.PartKeepsDecl
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Compose.Values.KeepsDeclAsm
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.F2.Compose.PartKd
open ConLecheX86.F2.Compose.Values.F9PinsWhole (AW)

namespace ConLecheX86.F2.Compose.Values.KeepsDeclAsm

variable [XHost]

theorem keepsDecl_AW (V : ConLecheX86.F2.Compose.Views)
    (h_natOp : ∀ wk W ci, KdC (AW V).C ((AW V).K.natOpArmH wk W ci))
    (h_reducePin : ∀ wk W ci v, KdC (AW V).C ((AW V).K.reducePinH wk W ci v))
    (h_divMod : ∀ pins pst inl wk W ci, KdC (AW V).C ((AW V).K.divModPinH pins pst inl wk W ci))
    (h_byteOp : ∀ wk W ci, KdC (AW V).C ((AW V).K.byteOpArmH wk W ci))
    (h_ofList : ∀ pins pst inl wk W ci, KdC (AW V).C ((AW V).K.ofListGateH pins pst inl wk W ci))
    (h_ccv : ∀ W cv aO aR aS,
      Knot.KDeclKeep (checkConstantValAtR (AW V).C (AW V).K W cv aO aR aS))
    (h_value : ∀ (cv : CValH) (v : Handle) (σ σ' : DS (AW V).C) (u : Unit),
      valueMR (AW V).C (AW V).K cv v σ = .ok (u, σ') →
        DeclFlags ((AW V).C.store σ.core) ((AW V).C.store σ'.core) ∧ σ'.env = σ.env)
    (h_prop : ∀ (cv : CValH) (σ σ' : DS (AW V).C) (u : Unit),
      propMF2 (AW V).C cv σ = .ok (u, σ') →
        DeclFlags ((AW V).C.store σ.core) ((AW V).C.store σ'.core) ∧ σ'.env = σ.env) :
    ConLecheX86.F2.Prove.F9.Arms.KeepsDeclR (AW V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro W cv aO aR aS σ σ' u h
    exact kdE_of_liftC (kdC_of_kDeclKeep (h_ccv W cv aO aR aS)) h
  ·
    intro cv v σ σ' u h
    exact ⟨(DeclFlags.parts (h_value cv v σ σ' u h).1).1, (h_value cv v σ σ' u h).2⟩
  ·
    intro cv σ σ' u h
    exact ⟨(DeclFlags.parts (h_prop cv σ σ' u h).1).1, (h_prop cv σ σ' u h).2⟩
  ·
    intro wk W ci σ σ' u h
    exact kdE_of_liftC (h_natOp wk W ci) h
  ·
    intro wk W ci v σ σ' u h
    exact kdE_of_liftC (h_reducePin wk W ci v) h
  ·
    intro wk W ci σ σ' u h
    exact kdE_of_pinC (h_divMod σ.pins σ.pst σ.inl wk W ci) h
  ·
    intro wk W ci σ σ' u h
    exact kdE_of_liftC (h_byteOp wk W ci) h
  ·
    intro wk W ci σ σ' u h
    exact kdE_of_pinC (h_ofList σ.pins σ.pst σ.inl wk W ci) h

end ConLecheX86.F2.Compose.Values.KeepsDeclAsm

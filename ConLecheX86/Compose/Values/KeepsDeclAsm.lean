import ConLecheX86.Compose.Values.StepKeepsDecl
import ConLecheX86.Compose.Supply.PartKeepsDecl

open Kraken.X64

open X86WP (XHost)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.F9.Arms
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Compose.PartKd
open ConLecheX86.Compose.Values.StepKeepsDecl
open ConLecheX86.Compose.Values.F9PinsWhole (AW)

namespace ConLecheX86.Compose.Values.KeepsDeclAsm

variable [XHost]

theorem keepsDecl_AW (V : ConLecheX86.Compose.Views)
    (h_natOp : ∀ wk W ci, KdC (AW V).C ((AW V).K.natOpArmH wk W ci))
    (h_reducePin : ∀ wk W ci v, KdC (AW V).C ((AW V).K.reducePinH wk W ci v))
    (h_divMod : ∀ pins pst inl wk W ci, KdC (AW V).C ((AW V).K.divModPinH pins pst inl wk W ci))
    (h_byteOp : ∀ wk W ci, KdC (AW V).C ((AW V).K.byteOpArmH wk W ci))
    (h_ofList : ∀ pins pst inl wk W ci, KdC (AW V).C ((AW V).K.ofListGateH pins pst inl wk W ci)) :
    KeepsDecl (AW V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro W cv aO aR aS σ σ' u h
    exact kdE_of_liftC
      (kdC_of_kDeclKeep (fun c c' a hm => ccv_decl (AW V).K knotKeeps_CW W cv aO aR aS c c' a hm)) h
  ·
    intro cv v σ σ' u h
    exact ⟨(DeclFlags.parts (valueM_decl (AW V).K knotKeeps_CW cv v σ σ' u h).1).1,
      (valueM_decl (AW V).K knotKeeps_CW cv v σ σ' u h).2⟩
  ·
    intro cv σ σ' u h
    exact ⟨(DeclFlags.parts (propM_decl knotKeeps_CW cv σ σ' u h).1).1,
      (propM_decl knotKeeps_CW cv σ σ' u h).2⟩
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

end ConLecheX86.Compose.Values.KeepsDeclAsm

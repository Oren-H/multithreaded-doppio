import ConLecheX86.Prove.F11.TpdLoop
import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.Prove.F11.Tier
import ConLecheX86.Prove.F7.Knot

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.PartTpd

open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)
open ConLecheX86.Prove.F9 (words32RO_splitB)

variable (T : TierI) [XHost]

omit [XHost] in
/-- A callee's give-up end, read off the call's memory. -/
theorem end_any3 {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

end ConLecheX86.Prove.F11.PartTpd

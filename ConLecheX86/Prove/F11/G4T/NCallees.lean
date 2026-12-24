import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.Prove.F11.Tier

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.G4T

open ConLecheX86.Prove.F11

/-- Every handle of a list is a live expression node of the store. -/
def AllLiveH (st : Store) (hs : List Handle) : Prop := ∀ h ∈ hs, LiveE st h

def ParamLvlsAt (st : Store) (lps : List Handle) (lv : Handle) : Prop :=
  ∃ us : List Handle, us.length = lps.length ∧ (∀ q ∈ lps.zip us, st.node? q.2 = some (.l (.param q.1))) ∧
    st.node? lv = some (.ls us)

/-- **The SHAPE read-only**: the header words `hdr` at `pA` and the member array `mw` at `SH_MEMBERS`, with their
access facts. -/
def ShapeRO [XHost] (pA : BitVec 64) (hdr mw : List (BitVec 64)) : SepProp :=
  ⌜RdOK pA (8 * hdr.length) ∧ RdOK (shMembers hdr) (8 * mw.length)⌝ ∗ (pA ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw)

/-! ## `ib_target_class_match` -/

namespace TargetClassMatch

variable [XHost]

end TargetClassMatch

end ConLecheX86.Prove.F11.G4T

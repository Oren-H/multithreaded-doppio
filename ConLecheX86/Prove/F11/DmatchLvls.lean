import ConLecheX86.Prove.F11.Tier
import ConLecheX86.M3a.RedBase
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.M1.LinkIntern
import ConLecheX86.M4b.StructParts

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11

/-- **SHAPE's `SH_LVLS` is `paramLevels p.lps`' value, already interned**: `lv` is a node of the level list `us`,
and `us[j]` the node `param lps[j]`, in `st`. Under `Store.WF` every intern of `paramLevels lps` is then a hit
(`Dmatch.paramLevels_hit`). -/
def ParamLvlsAt (st : Store) (lps : List Handle) (lv : Handle) : Prop :=
  ∃ us : List Handle, us.length = lps.length ∧ (∀ q ∈ lps.zip us, st.node? q.2 = some (.l (.param q.1))) ∧
    st.node? lv = some (.ls us)

/-- `ParamLvlsAt` survives the store's growth. -/
theorem ParamLvlsAt.ext {st st' : Store} {lps : List Handle} {lv : Handle} (h : ParamLvlsAt st lps lv)
    (hx : st.Ext st') : ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hz, hlv⟩ := h
  exact ⟨us, hl, fun q hq => hx.node? (hz q hq), hx.node? hlv⟩

namespace Dmatch

section Tier

variable (T : TierI)

/-! ## The run that made the nodes (readBlockShape's `paramLevels lps`) -/

end Tier

end Dmatch

end ConLecheX86.Prove.F11

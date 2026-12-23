import ConLecheX86.Compose.FrPost.Assemble
import ConLecheX86.Compose.BoolSlots

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Builtin ConLecheX86.Link
open ConLecheX86.Prove.F9.Pin (PinsOK)

namespace ConLecheX86.Compose.FrPost

/-! ## `hbools` -/

/-- **The two bool nodes at a store with the pinned slots**: from the store's invariant, the view
`PinsOK st hs` and the well-known names, slot 67 holds `const Bool.true nil` and slot 68 `const Bool.false nil`
over ONE empty level list node `nil`. -/
theorem biStore_bools_of_pins {st : Store} {hs : List (BitVec 32)} {wk : Wk}
    (hwf : st.WF) (hbi : PinsOK st hs) (hwk : WkOK st wk) :
    ∃ nil : Handle, st.node? nil = some (.ls []) ∧
      st.node? (ConLecheX86.Prove.F10.BiInit.boolW hs 67).toNat =
        some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolTrueName) nil)) ∧
      st.node? (ConLecheX86.Prove.F10.BiInit.boolW hs 68).toNat =
        some (.e (.const ((EnvV.ofT EnvT.empty wk).wk.get .boolFalseName) nil)) := by
  have hd67 : st.decodeE (hs.getD 67 0#32).toNat = some (.const ConLeche.boolTrueName []) :=
    hbi.2 67 _ ConLecheX86.Compose.BoolSlots.gH_boolTrue
  have hd68 : st.decodeE (hs.getD 68 0#32).toNat = some (.const ConLeche.boolFalseName []) :=
    hbi.2 68 _ ConLecheX86.Compose.BoolSlots.gH_boolFalse
  obtain ⟨nh, ush, hv, -, -, hn, hus⟩ := decodeE_const_inv hd67
  obtain ⟨nh', ush', hv', -, -, hn', hus'⟩ := decodeE_const_inv hd68
  have e1 : nh = wk.get .boolTrueName := decodeN_inj hwf hn (hwk .boolTrueName)
  have e2 : nh' = wk.get .boolFalseName := decodeN_inj hwf hn' (hwk .boolFalseName)
  have hnil : st.node? ush = some (.ls []) := ConLecheX86.Prove.View.ls_nil_of_decode hus
  have hnil' : st.node? ush' = some (.ls []) := ConLecheX86.Prove.View.ls_nil_of_decode hus'
  have hu : ush' = ush := by
    have a := (hwf.index _ _).2 hnil
    have b := (hwf.index _ _).2 hnil'
    rw [a] at b
    exact (Option.some.inj b).symm
  subst e1 e2
  rw [hu] at hv'
  have t67 : (ConLecheX86.Prove.F10.BiInit.boolW hs 67).toNat = (hs.getD 67 0#32).toNat := by
    simp only [ConLecheX86.Prove.F10.BiInit.boolW, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hs.getD 67 0#32).isLt (by decide))
  have t68 : (ConLecheX86.Prove.F10.BiInit.boolW hs 68).toNat = (hs.getD 68 0#32).toNat := by
    simp only [ConLecheX86.Prove.F10.BiInit.boolW, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hs.getD 68 0#32).isLt (by decide))
  refine ⟨ush, hnil, ?_, ?_⟩
  · rw [t67]; exact node?_of_viewE hv
  · rw [t68]; exact node?_of_viewE hv'

/-! ## `henv` -/

section Top

variable [XHost]

end Top

end ConLecheX86.Compose.FrPost

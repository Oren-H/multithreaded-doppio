import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.WalkPure
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind

set_option linter.unusedVariables false

namespace ConLecheX86.Prove.F11.G0.PiResult

open ConLecheX86.Prove.F11.G0.StripCode (code)
open ConLecheX86.Prove.F11.WalkPureAux (kids lt3 lt_fuel fuel_lt ok_bind)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewBind_apply)

variable {σ : Type} [IndCtx σ]

/-! ## The arena: a node's tag byte and word 1 -/

open ConLecheX86.Prove.Store (ArenaOK FieldsOK pack fld pack_toNat)
open ConLecheX86.Prove.F11 (viewE_tag viewE_fields viewE_span words_e_ge)

theorem tag_pi_iff (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) = 7 ↔ ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-- A node of the arena: its tag byte, its word 1, its place (`h + 3 ≤ |ws|`, `h < 2^32`). -/
theorem node_facts {st : Store} {img : ConLecheX86.Prove.Store.StoreImg} (har : G0.ArenaR st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (img.ws.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK img.ws h (.e v) ∧
      1 ≤ h ∧ h + 3 ≤ img.ws.length ∧ img.ws.length ≤ 2 ^ 32 := by
  obtain ⟨hwf, hao⟩ := har
  have hsp := viewE_span hwf hao hv
  have h3 := words_e_ge v
  have hcap := hwf.cap_le
  have hlen := hao.len
  have hsp2 := hsp.2
  simp only [Handle] at *
  refine ⟨viewE_tag hao hv, viewE_fields hao hv, hsp.1, by omega, by omega⟩

theorem tag_byte (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = w.toNat % 256 := by
  simp [BitVec.toNat_setWidth]

/-! ## The cut table -/

variable [XHost]

end ConLecheX86.Prove.F11.G0.PiResult

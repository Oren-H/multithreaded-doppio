import ConLecheX86.Prove.Env.LitRes
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.M4a.Names
import ConLecheX86.M1.LinkBase

open Kraken.X64

open X86WP.Heap
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.Env.LitRes

/-- **The well-known names in the H area** (`bi_init`'s post): slot `k.idx` holds `wk.get k`. -/
def WkSlots (hs : List (BitVec 32)) (wk : Wk) : Prop := ∀ k : WkN, hsl hs k.idx = wk.get k

/-- The fifteen slots with their well-known names, in the text's order. -/
def litWk : List WkN :=
  [.natName, .natZeroName, .natSuccName, .byteArrayName, .byteArrayMkName, .arrayName, .arrayMkName, .uint8Name,
    .uint8OfNatName, .listName, .listNilName, .listConsName, .stringName, .stringOfByteArrayName, .charOfNatName]

theorem litSlots_wk : litSlots = litWk.map WkN.idx := by rfl

/-- **The text's literal-name test is the model's** (`litNameH`: con-leche's `litName` and `Char.ofNat`). -/
theorem isLit_eq {hs : List (BitVec 32)} {wk : Wk} (hwk : WkSlots hs wk) (n : Nat) :
    isLit hs n = litNameH wk n := by
  have h3 : hsl hs 3 = wk.get .natName := hwk .natName
  have h4 : hsl hs 4 = wk.get .natZeroName := hwk .natZeroName
  have h5 : hsl hs 5 = wk.get .natSuccName := hwk .natSuccName
  have h94 : hsl hs 94 = wk.get .byteArrayName := hwk .byteArrayName
  have h95 : hsl hs 95 = wk.get .byteArrayMkName := hwk .byteArrayMkName
  have h96 : hsl hs 96 = wk.get .arrayName := hwk .arrayName
  have h97 : hsl hs 97 = wk.get .arrayMkName := hwk .arrayMkName
  have h98 : hsl hs 98 = wk.get .uint8Name := hwk .uint8Name
  have h99 : hsl hs 99 = wk.get .uint8OfNatName := hwk .uint8OfNatName
  have h18 : hsl hs 18 = wk.get .listName := hwk .listName
  have h19 : hsl hs 19 = wk.get .listNilName := hwk .listNilName
  have h20 : hsl hs 20 = wk.get .listConsName := hwk .listConsName
  have h16 : hsl hs 16 = wk.get .stringName := hwk .stringName
  have h100 : hsl hs 100 = wk.get .stringOfByteArrayName := hwk .stringOfByteArrayName
  have h22 : hsl hs 22 = wk.get .charOfNatName := hwk .charOfNatName
  have hb : ∀ b : Nat, (n == b) = (b == n) := fun b => by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
  unfold litNameH nameIs
  simp only [isLit, litSlots, List.any_cons, List.any_nil, Bool.or_false,
    h3, h4, h5, h94, h95, h96, h97, h98, h99, h18, h19, h20, h16, h100, h22, hb, Bool.or_assoc]

/-- A name that decodes is a name node. -/
theorem isN_of_decodeN' {st : Store} {h : Handle} {N : ConLeche.Name} (hN : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  have hi := ConLecheX86.Link.decodeN_inv hN
  cases N with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN hi⟩
  | str p x =>
    obtain ⟨ph, xh, hv, -⟩ := hi
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p k =>
    obtain ⟨ph, hv, -⟩ := hi
    exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

/-- The fifteen literal slots hold name nodes when the H area holds the well-known names and they decode
(`WkOK`). -/
theorem litNodes_of_wk {st : Store} {wk : Wk} {hs : List (BitVec 32)} (hwk : WkSlots hs wk) (hok : WkOK st wk) :
    ∀ i ∈ litSlots, ∃ v, st.node? (hsl hs i) = some (.n v) := by
  intro i hi
  rw [litSlots_wk, List.mem_map] at hi
  obtain ⟨k, -, rfl⟩ := hi
  rw [hwk k]
  exact isN_of_decodeN' (hok k)

end ConLecheX86.Prove.Env.LitRes

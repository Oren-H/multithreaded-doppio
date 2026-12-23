import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.M4a.Names
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Lit

open Kraken.X64

open X86WP.Heap
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.LitRes
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env.LitRes

/-- **`env_lit_res`'s word is installH's literal step**: with the H area holding the well-known names, the old
word standing for `st1`'s two literal flags, and every literal slot's name found at `V1 = EnvV.ofT E1 wk` iff its
name word in `us1` is nonzero, the new word stands for the flags of installH's `st2`. -/
theorem litWord_model {st1 : Store} {E1 : EnvT} {wk : Wk} {us1 : List (BitVec 32)} {hs : List (BitVec 32)}
    {lr : BitVec 64} {n : Nat} (hwk : WkSlots hs wk)
    (hdcl : ∀ i ∈ litSlots, ((EnvV.ofT E1 wk).findV st1 (hsl hs i)).isSome = true ↔ nw us1 (hsl hs i) ≠ 0)
    (hlr : LitResOK st1 lr) :
    LitResOK
      (if litNameH wk n then
        st1.setLitRes (natLitH st1 (EnvV.ofT E1 wk) wk) (litFlagsH st1 (EnvV.ofT E1 wk) wk)
      else st1)
      (litWord lr us1 hs n) := by
  have hd : ∀ i ∈ litSlots, dcl us1 hs i = ((EnvV.ofT E1 wk).findV st1 (hsl hs i)).isSome := by
    intro i hi
    have := hdcl i hi
    show (nw us1 (hsl hs i) != 0) = _
    cases h : ((EnvV.ofT E1 wk).findV st1 (hsl hs i)).isSome <;> simp_all
  have hnat : natB us1 hs = natLitH st1 (EnvV.ofT E1 wk) wk := by
    show (dcl us1 hs 3 && dcl us1 hs 4 && dcl us1 hs 5) =
      (((EnvV.ofT E1 wk).findV st1 (wk.get .natName)).isSome &&
        ((EnvV.ofT E1 wk).findV st1 (wk.get .natZeroName)).isSome &&
        ((EnvV.ofT E1 wk).findV st1 (wk.get .natSuccName)).isSome)
    rw [hd 3 (by decide), hd 4 (by decide), hd 5 (by decide)]
    rw [show hsl hs 3 = wk.get .natName from hwk .natName, show hsl hs 4 = wk.get .natZeroName from hwk .natZeroName,
      show hsl hs 5 = wk.get .natSuccName from hwk .natSuccName]
  have hbyt : byteB us1 hs = byteLitH st1 (EnvV.ofT E1 wk) wk := by
    unfold byteB byteLitH
    rw [hnat, hd 94 (by decide), hd 95 (by decide), hd 96 (by decide), hd 97 (by decide), hd 98 (by decide), hd 99 (by decide), hd 18 (by decide), hd 19 (by decide), hd 20 (by decide)]
    rw [show hsl hs 94 = wk.get .byteArrayName from hwk .byteArrayName,
      show hsl hs 95 = wk.get .byteArrayMkName from hwk .byteArrayMkName,
      show hsl hs 96 = wk.get .arrayName from hwk .arrayName,
      show hsl hs 97 = wk.get .arrayMkName from hwk .arrayMkName,
      show hsl hs 98 = wk.get .uint8Name from hwk .uint8Name,
      show hsl hs 99 = wk.get .uint8OfNatName from hwk .uint8OfNatName,
      show hsl hs 18 = wk.get .listName from hwk .listName,
      show hsl hs 19 = wk.get .listNilName from hwk .listNilName,
      show hsl hs 20 = wk.get .listConsName from hwk .listConsName]
  have hstr : strB us1 hs = strLitH st1 (EnvV.ofT E1 wk) wk := by
    unfold strB strLitH
    rw [hbyt, hd 16 (by decide), hd 100 (by decide), hd 22 (by decide)]
    rw [show hsl hs 16 = wk.get .stringName from hwk .stringName,
      show hsl hs 100 = wk.get .stringOfByteArrayName from hwk .stringOfByteArrayName,
      show hsl hs 22 = wk.get .charOfNatName from hwk .charOfNatName]
  cases hl : litNameH wk n with
  | false =>
    have hi : isLit hs n = false := by rw [isLit_eq hwk]; exact hl
    simp only [litWord, hi, Bool.false_eq_true, ↓reduceIte]
    exact hlr
  | true =>
    have hi : isLit hs n = true := by rw [isLit_eq hwk]; exact hl
    simp only [litWord, hi, ↓reduceIte]
    unfold litFlagsH
    rw [← hnat, ← hstr, ← hbyt]
    have hb : litByte us1 hs < 8 := by
      unfold litByte; cases natB us1 hs <;> cases strB us1 hs <;> cases byteB us1 hs <;> decide
    have hv : (BitVec.ofNat 8 (litByte us1 hs)).toNat = litByte us1 hs := by
      rw [BitVec.toNat_ofNat]; omega
    have hw := toNat_putW lr 0 .W8 (BitVec.ofNat 8 (litByte us1 hs)) (by decide)
    rw [hv] at hw
    have hwb : Width.bytes .W8 = 1 := rfl
    rw [hwb] at hw
    have h0 : fld (putW lr 0 .W8 (BitVec.ofNat 8 (litByte us1 hs))) 0 1 = (natB us1 hs).toNat := by
      unfold ConLecheX86.Prove.Store.fld
      rw [hw]
      unfold litByte
      cases natB us1 hs <;> cases strB us1 hs <;> cases byteB us1 hs <;> simp <;> omega
    have h1 : fld (putW lr 0 .W8 (BitVec.ofNat 8 (litByte us1 hs))) 1 1 = (strB us1 hs).toNat := by
      unfold ConLecheX86.Prove.Store.fld
      rw [hw]
      unfold litByte
      cases natB us1 hs <;> cases strB us1 hs <;> cases byteB us1 hs <;> simp <;> omega
    have h2 : fld (putW lr 0 .W8 (BitVec.ofNat 8 (litByte us1 hs))) 2 1 = (byteB us1 hs).toNat := by
      unfold ConLecheX86.Prove.Store.fld
      rw [hw]
      unfold litByte
      cases natB us1 hs <;> cases strB us1 hs <;> cases byteB us1 hs <;> simp <;> omega
    refine ⟨?_, ?_, ?_⟩
    · show _ ↔ natB us1 hs = true
      rw [h0]; cases natB us1 hs <;> simp
    · show _ ↔ strB us1 hs = true
      rw [h1]; cases strB us1 hs <;> simp
    · show _ ↔ byteB us1 hs = true
      rw [h2]; cases byteB us1 hs <;> simp

/-- At a view with no overlay, **a name node is found iff its name word is nonzero**. -/
theorem findV_ofT_isSome {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg}
    (hR : EnvRep st (EnvV.ofT E wk) img e) {h : Handle} {v : NodeN} (hv : st.node? h = some (.n v)) :
    ((EnvV.ofT E wk).findV st h).isSome = true ↔ nw img.us h ≠ 0 := by
  have hf : (EnvV.ofT E wk).findV st h = E.findH st h := rfl
  rw [hf]
  obtain ⟨h0, hk⟩ := hR.word h v hv
  have hl : e.off.length = E.consts.size := hR.off_len
  unfold EnvT.findH
  cases hd : st.declOf h with
  | zero =>
    have := h0.mp hd
    simp [this]
  | succ k =>
    have ho := hk k hd
    have hlt : k < E.consts.size := by
      have := (List.getElem?_eq_some_iff.mp ho).1
      omega
    have hne : nw img.us h ≠ 0 := fun h' => by
      have := h0.mpr h'
      omega
    simp [hlt, hne]

/-- The per-slot fact of `litWord_model` from the view, when the fifteen literal slots hold name nodes. -/
theorem litDcl_of_rep {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {hs : List (BitVec 32)}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (hn : ∀ i ∈ litSlots, ∃ v, st.node? (hsl hs i) = some (.n v)) :
    ∀ i ∈ litSlots, ((EnvV.ofT E wk).findV st (hsl hs i)).isSome = true ↔ nw img.us (hsl hs i) ≠ 0 := by
  intro i hi
  obtain ⟨v, hv⟩ := hn i hi
  exact findV_ofT_isSome hR hv

/-- **`litWord_model` on the view of the installed table** (`EnvRep.install`'s conclusion). -/
theorem litWord_model_rep {st1 : Store} {E1 : EnvT} {wk : Wk} {img1 : StoreImg2} {e1 : EnvImg}
    {hs : List (BitVec 32)} {lr : BitVec 64} {n : Nat} (hwk : WkSlots hs wk)
    (hR : EnvRep st1 (EnvV.ofT E1 wk) img1 e1) (hn : ∀ i ∈ litSlots, ∃ v, st1.node? (hsl hs i) = some (.n v))
    (hlr : LitResOK st1 lr) :
    LitResOK
      (if litNameH wk n then
        st1.setLitRes (natLitH st1 (EnvV.ofT E1 wk) wk) (litFlagsH st1 (EnvV.ofT E1 wk) wk)
      else st1)
      (litWord lr img1.us hs n) :=
  litWord_model hwk (litDcl_of_rep hR hn) hlr

end ConLecheX86.F2.Prove.Env.LitRes

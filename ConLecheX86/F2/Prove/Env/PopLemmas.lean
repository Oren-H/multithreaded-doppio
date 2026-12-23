import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

theorem mapAt_congr {e e' : EnvImg} (h1 : e'.ows = e.ows) (h2 : e'.rws = e.rws) :
    ∀ j, mapAt e' j = mapAt e j
  | 0 => rfl
  | j + 1 => by simp only [mapAt, mapAt_congr h1 h2 j, entSlot, entName, entOff, h1, h2]

theorem mapAt_popImg (e : EnvImg) (k j : Nat) : mapAt (popImg e k) j = mapAt e j :=
  mapAt_congr (e := e) (e' := popImg e k) rfl rfl j

/-- **The restore step**: entry `j`'s saved value written back into its slot undoes push `j`. -/
theorem mapAt_restore {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (h : EnvRep st V img e) {j : Nat}
    (hj : j < e.n) : (mapAt e (j + 1)).set (entSlot e j) (entPrev e j) = mapAt e j := by
  obtain ⟨hs, -, hp⟩ := h.probe j hj
  have hl : entSlot e j < (mapAt e j).length := by rw [mapAt_length]; exact hs
  rw [mapAt, List.set_set, hp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some,
    List.set_getElem_self]

/-- The newest-first list cut to its oldest entries: entry `j` (oldest first) of the kept list is entry `j` of the
whole list. -/
theorem reverse_drop_getElem? {α : Type} (l : List α) (d j : Nat) (c : α) (h : (l.drop d).reverse[j]? = some c) :
    l.reverse[j]? = some c := by
  have hrt : (l.drop d).reverse = l.reverse.take (l.length - d) := by
    rw [List.take_reverse]
    by_cases hd : d ≤ l.length
    · congr 2; omega
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  rw [hrt, List.getElem?_take] at h
  split at h
  · exact h
  · exact absurd h (by simp)

/-- Entry `j`'s words in the machine's form (`0#64` as the default). -/
theorem entPrev_eq (e : EnvImg) (j : Nat) : entPrev e j = e.ows.getD (2 * j) 0#64 := rfl
theorem entSlot_eq (e : EnvImg) (j : Nat) : entSlot e j = fld (e.ows.getD (2 * j + 1) 0#64) 0 32 := rfl

/-- **The masked slot index** (`movl 8(%r11), %ecx; andl $2097151, %ecx`): the low u32 of the word, masked to 21
bits, zero-extended; it is the u32 itself when that is a slot (`entSlot e j < SLOTS`, `EnvRep.probe`). -/
theorem slot_mask (w : BitVec 64) (h : fld w 0 32 < SLOTS) :
    BitVec.setWidth 64 (BitVec.setWidth 32 w &&& 2097151#32) = BitVec.ofNat 64 (fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (w.toNat % 2 ^ 32) &&& 2097151 = (w.toNat % 2 ^ 32) % 2 ^ 21 :=
    Nat.and_two_pow_sub_one_eq_mod _ 21
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, fld, SLOTS] at h ⊢
  rw [hm]
  omega

/-- **The view after the pop**: `popOvlTo V k` over `popImg e k`. -/
theorem EnvRep.pop {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (h : EnvRep st V img e) (k : Nat) :
    EnvRep st (V.popOvlTo k) img (popImg e k) := by
  have hlen := h.ovl_len
  refine
    { et_pos := h.et_pos, et_le := h.et_le, ews_cap := h.ews_cap, rt_le := ?_, eb_geom := h.eb_geom,
      rb_geom := h.rb_geom, ob_geom := h.ob_geom, rb_eb := h.rb_eb,
      ows_len := h.ows_len, mws_len := mapAt_length _ _, rws_len := h.rws_len, off_len := h.off_len,
      off_pos := h.off_pos, off_mono := h.off_mono, crec := h.crec, word := h.word, decl_name := h.decl_name,
      own_decl := h.own_decl, name := h.name,
      tile := h.tile, own := h.own, tables := h.tables, tables_in := h.tables_in, n_le := ?_, ovl_len := ?_,
      ovl := ?_, map := ?_, probe := ?_, fresh := ?_,
      laid := h.laid, w0 := h.w0, thm0 := h.thm0 }
  · show (if min k e.n = 0 then 0 else e.rt) ≤ e.rws.length
    split
    · exact Nat.zero_le _
    · exact h.rt_le
  · show min k e.n ≤ COVL
    have := h.n_le; omega
  · show (V.ovl.drop (V.ovl.length - k)).length = min k e.n
    rw [List.length_drop]; omega
  · intro j c hj
    show CRecOK e.rws (if min k e.n = 0 then 0 else e.rt) (entOff e j) c
    replace hj : (V.ovl.drop (V.ovl.length - k)).reverse[j]? = some c := hj
    by_cases hm : min k e.n = 0
    · exfalso
      have hd : V.ovl.drop (V.ovl.length - k) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd] at hj; simp at hj
    · simp only [hm, ↓reduceIte]
      exact h.ovl j c (reverse_drop_getElem? _ _ _ _ hj)
  · show mapAt e (min k e.n) = mapAt (popImg e k) (min k e.n)
    rw [mapAt_popImg]
  · intro j hj
    replace hj : j < min k e.n := hj
    rw [mapAt_popImg]
    exact h.probe j (by omega)
  · intro j hj
    replace hj : j < min k e.n := hj
    exact h.fresh j (by omega)

end ConLecheX86.F2.Prove.Env

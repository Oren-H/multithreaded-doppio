import ConLecheX86.F2.Store.FvrFacts2
import ConLecheX86.M3a.Asks

open Kraken.X64

namespace ConLecheX86.Prove.Store

open ConLecheX86.Model ConLecheX86.Link

theorem cls_hgt {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) :
    ∀ (h : Handle) (E : ConLeche.Expr), st.decodeE h = some E → cls us h = min 15 (hgtE E) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro E hE
    obtain ⟨ent, he, -⟩ := lt_top_of_decodeE hwf (by rw [hE]; rfl)
    obtain ⟨v, hv⟩ := node_e_of_decodeE he (by rw [hE]; rfl)
    have hc := (har.fvr h ent he).cls
    rw [hv] at hc
    have hn : st.node? h = some (.e v) := by unfold Store.node?; rw [he, ← hv]; rfl
    have hlt := hwf.kids_lt hn
    rw [decodeE_of_view hwf (viewE_of_node hn)] at hE
    show fld (hdrAt us h) 12 4 = _
    cases v with
    | bvar i => cases hE; exact hc
    | fvar i ty =>
      cases h1 : st.decodeE ty with
      | none => simp [h1] at hE
      | some T => simp only [h1, Option.map_some, Option.some.injEq] at hE; subst hE; exact hc
    | sort u =>
      cases h1 : st.decodeL u with
      | none => simp [h1] at hE
      | some T => simp only [h1, Option.map_some, Option.some.injEq] at hE; subst hE; exact hc
    | const n ls =>
      cases h1 : st.decodeN n with
      | none => simp [h1, opt2] at hE
      | some N =>
        cases h2 : st.decodeLs ls with
        | none => simp [h1, h2, opt2] at hE
        | some L => simp only [h1, h2, opt2, Option.some.injEq] at hE; subst hE; exact hc
    | natLit n => cases hE; exact hc
    | strLit x =>
      simp only at hE
      split at hE
      · cases h1 : st.decodeS x with
        | none => simp [h1] at hE
        | some S => simp only [h1, Option.map_some, Option.some.injEq] at hE; subst hE; exact hc
      · cases h1 : st.decodeB (x - byteMark) with
        | none => simp [h1] at hE
        | some S => simp only [h1, Option.map_some, Option.some.injEq] at hE; subst hE; exact hc
    | app a b =>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      cases h1 : st.decodeE a with
      | none => simp [h1, opt2] at hE
      | some A =>
        cases h2 : st.decodeE b with
        | none => simp [h1, h2, opt2] at hE
        | some B =>
          simp only [h1, h2, opt2, Option.some.injEq] at hE; subst hE
          have e1 := ih a hlt.1 A h1; have e2 := ih b hlt.2 B h2
          simp only [ClsW, hgtE] at hc ⊢; lia
    | lam a b =>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      cases h1 : st.decodeE a with
      | none => simp [h1, opt2] at hE
      | some A =>
        cases h2 : st.decodeE b with
        | none => simp [h1, h2, opt2] at hE
        | some B =>
          simp only [h1, h2, opt2, Option.some.injEq] at hE; subst hE
          have e1 := ih a hlt.1 A h1; have e2 := ih b hlt.2 B h2
          simp only [ClsW, hgtE] at hc ⊢; lia
    | forallE a b =>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      cases h1 : st.decodeE a with
      | none => simp [h1, opt2] at hE
      | some A =>
        cases h2 : st.decodeE b with
        | none => simp [h1, h2, opt2] at hE
        | some B =>
          simp only [h1, h2, opt2, Option.some.injEq] at hE; subst hE
          have e1 := ih a hlt.1 A h1; have e2 := ih b hlt.2 B h2
          simp only [ClsW, hgtE] at hc ⊢; lia
    | letE a b c =>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      cases h1 : st.decodeE a with
      | none => simp [h1, opt3] at hE
      | some A =>
        cases h2 : st.decodeE b with
        | none => simp [h1, h2, opt3] at hE
        | some B =>
          cases h3 : st.decodeE c with
          | none => simp [h1, h2, h3, opt3] at hE
          | some C =>
            simp only [h1, h2, h3, opt3, Option.some.injEq] at hE; subst hE
            have e1 := ih a hlt.1 A h1; have e2 := ih b hlt.2.1 B h2; have e3 := ih c hlt.2.2 C h3
            simp only [ClsW, hgtE] at hc ⊢; lia
    | proj n i a =>
      simp only [Node.kids, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
      cases h1 : st.decodeN n with
      | none => simp [h1, opt2] at hE
      | some N =>
        cases h2 : st.decodeE a with
        | none => simp [h1, h2, opt2] at hE
        | some A =>
          simp only [h1, h2, opt2, Option.some.injEq] at hE; subst hE
          have e1 := ih a hlt.2 A h2
          simp only [ClsW, hgtE] at hc ⊢; lia

theorem deepT_byte {st : Store} {us : List (BitVec 32)} (hwf : st.WF) (har : ArenaOK2 st us) {h : Handle} (hd : (st.decodeE h).isSome) :
    deepT st h = decide (240 ≤ ((us.getD h 0#32 >>> 8).setWidth 8 : BitVec 8).toNat) := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  have h1 := cls_hgt hwf har h E hE
  rw [cls_unit] at h1
  have h2 : ((us.getD h 0#32 >>> 8).setWidth 8 : BitVec 8).toNat = (us.getD h 0).toNat / 256 % 256 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  unfold deepT
  rw [hE, h2]
  simp only [decide_eq_decide]
  lia

end ConLecheX86.Prove.Store

import ConLecheX86.F2.Compose.HostFirst
import ConLecheX86.F2.Again.FoldMayQ
import ConLecheX86.F2.Again.SinceGaveUp
import ConLecheX86.Isa.Loose

open Kraken.X64

open X86WP X86WP.Heap
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2 (InList firstW viewImg)

namespace ConLecheX86.F2.Again

/-! ## The bytes that the store's contracts name are no keys -/

/-- **`keptOf` names byte 1 of an expression's header and bytes in the units of `FoldMay`, nothing else.** -/
theorem keptOf_kind : KindMay keptOf where
  what v r hr j hj := by
    cases v with
    | e x =>
      cases x with
      | app _ _ | lam _ _ | forallE _ _ =>
        simp only [keptOf, List.mem_singleton] at hr
        subst hr
        exact Or.inl ⟨⟨_, rfl⟩, by dsimp only at hj ⊢; omega⟩
      | const c us =>
        simp only [keptOf, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Or.inl ⟨⟨_, rfl⟩, by dsimp only at hj ⊢; omega⟩
        · refine Or.inr fun h => ?_
          dsimp only at hj ⊢
          have e : (16 + j) / 4 = 4 ∨ (16 + j) / 4 = 5 ∨ (16 + j) / 4 = 6 ∨ (16 + j) / 4 = 7 := by omega
          rcases e with e | e | e | e <;> rw [e]
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inl ⟨rfl, Or.inr rfl⟩
          · exact Or.inr ⟨⟨c, us, rfl⟩, Or.inl rfl⟩
          · exact Or.inr ⟨⟨c, us, rfl⟩, Or.inr rfl⟩
      | _ =>
        simp only [keptOf, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Or.inl ⟨⟨_, rfl⟩, by dsimp only at hj ⊢; omega⟩
        · refine Or.inr fun h => ?_
          dsimp only at hj ⊢
          have e : (16 + j) / 4 = 4 ∨ (16 + j) / 4 = 5 := by omega
          rcases e with e | e <;> rw [e]
          · exact Or.inl ⟨rfl, Or.inl rfl⟩
          · exact Or.inl ⟨rfl, Or.inr rfl⟩
    | l x =>
      simp only [keptOf, List.mem_singleton] at hr
      subst hr
      refine Or.inr fun h => ?_
      dsimp only at hj ⊢
      rw [show (16 + j) / 4 = 4 by omega]; exact rfl
    | n x =>
      simp only [keptOf, List.mem_singleton] at hr
      subst hr
      refine Or.inr fun h => ?_
      dsimp only at hj ⊢
      rw [show (16 + j) / 4 = 4 by omega]; exact rfl
    | _ => cases hr
  within v r hr := by
    cases v with
    | e x => cases x <;> simp only [keptOf, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        first
        | (rcases hr with rfl | rfl <;> simp [Node.units, Node.small, Node.words] <;> try (split <;> omega))
        | (subst hr; simp [Node.units, Node.small, Node.words])
    | l x =>
      simp only [keptOf, List.mem_singleton] at hr
      subst hr
      cases x <;> simp [Node.units, Node.small, Node.words]
    | n x =>
      simp only [keptOf, List.mem_singleton] at hr
      subst hr
      cases x <;> simp [Node.units, Node.small, Node.words]
    | _ => cases hr

/-! ## Addresses as the host counts them -/

/-- A byte of a region is a byte of the list of its addresses. -/
theorem inList_of {p : BitVec 64} {n : Nat} {x : BitVec 64} (h : InRegion p n x) : InList p n x :=
  ⟨(x - p).toNat, h, (ConLecheX86.Isa.Loose.addr_of_sub p x).symm⟩

theorem inRegion_block {p x : BitVec 64} {n : Nat} (h : ConLecheX86.Check.V2.InBlock p n x.toNat) : InRegion p n x := by
  obtain ⟨i, hi, e⟩ := h
  have e2 : x = p + BitVec.ofNat 64 i := BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  unfold InRegion
  rw [e2, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-! ## The three facts -/

variable [XHost] {a : CallArgs} {q : FrontGhost (MMi a).I}

/-- **It writes the call's work region alone.** -/
theorem firstW_inside {fl : Nat} {old : Store} (x : BitVec 64) (h : firstW a q fl old x.toNat) : InRegion a.work a.wlen x := inRegion_block h.2

/-- **It writes none of the names' handles, of DECL, of BLOCK, of ORDER.** -/
theorem firstW_kept {fl : Nat} {old : Store} : ∀ r ∈ frameParts (placesOf a q), ∀ x, InRegion r.1 r.2 x → ¬ firstW a q fl old x.toNat := by
  rintro r hr x hx ⟨⟨h1, h2, h3, h4, -⟩, -⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h1 h2 h3 h4
  simp only [frameParts, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact h4 (inList_of hx)
  · exact h1 (inList_of hx)
  · exact h2 (inList_of hx)
  · exact h3 (inList_of hx)

theorem firstW_may (hok : StoreImgOK2 (storeAt a q) (imgAt a q)) :
    MayWrite (ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (storeAt a q) (firstW a q (imgAt a q).top (storeAt a q)) := by
  refine mayWrite_of keptOf_kind hok.wf2 fun x hx hb => ?_
  obtain ⟨⟨-, -, -, -, h⟩, -⟩ := hx
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h (inList_of (by rw [hok.top]; exact hb))

end ConLecheX86.F2.Again

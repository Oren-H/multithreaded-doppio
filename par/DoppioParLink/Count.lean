import ConLeche.Verify.Frontend.Chunks
import ConLeche.Verify.Frontend.ApplyLine
import ConLeche.Verify.Frontend.Prepare
import ConLeche.Verify.ExceptBind
import ConLeche.Frontend.Prelude

/-!
# A file has no more declarations than bytes

The recombination needs that the list of declarations has at most 2^64-1 members, because the last range ends there
(`hlen` of `accOwnB_of_ranges`). con-leche's parser appends at most one declaration for a line, and a line takes at least one byte; so a
file of `n` bytes gives at most `n + 1` declarations (`parseChunks_count`), and the list with the prelude's in front has at most as many as both
files together (`prepare_count`).
-/

namespace Doppio.Par.Link

open ConLeche ConLeche.Frontend

/-- A line appends at most one declaration. -/
theorem applyLine_count {st st' : StateD} {r : LineRec} {n : Nat} (h : applyLine st r n = .ok (.inl st')) :
    st'.decls.size ≤ st.decls.size + 1 := by
  unfold applyLine at h
  split at h
  · cases r with
    | expr i e =>
      obtain ⟨x, hx, h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Sum.inl.injEq] at h
      subst h
      obtain ⟨-, m, rfl⟩ := parseExprEntryD_spec hx
      exact Nat.le_succ _
    | name i e =>
      obtain ⟨x, hx, h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Sum.inl.injEq] at h
      subst h
      obtain ⟨-, m, rfl⟩ := parseNameEntryD_spec hx
      exact Nat.le_succ _
    | level i e =>
      obtain ⟨x, hx, h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Sum.inl.injEq] at h
      subst h
      obtain ⟨m, rfl⟩ := parseLevelEntryD_spec hx
      exact Nat.le_succ _
    | decl d =>
      obtain ⟨x, -, rfl⟩ := processLineCoreD_ok h
      simp [pushDecl]
    | header =>
      simp only [applyRecord, pure, Except.pure, Except.ok.injEq, Sum.inl.injEq] at h
      subst h
      exact Nat.le_succ _
  · cases h

theorem feedChunk_count (st : StateD) (b : ByteArray) (i : USize) (n : Nat) :
    ∀ {st' : StateD} {n' : Nat} {j : USize}, feedChunk st b i n = .ok (st', n', j) →
      st'.decls.size ≤ st.decls.size + (b.size - i.toNat) := by
  fun_induction feedChunk st b i n with
  | case1 => intro _ _ _ h; cases h
  | case2 => intro _ _ _ h; cases h; exact Nat.le_add_right _ _
  | case3 => intro _ _ _ h; cases h; exact Nat.le_add_right _ _
  | case4 => intro _ _ _ h; cases h
  | case5 => intro _ _ _ h; cases h
  | case6 st i n hi r j hr hj0 st1 h1 hj ih =>
    intro _ _ _ h
    have := ih h
    have := applyLine_count h1
    have hij := USize.lt_iff_toNat_lt.mp hj
    have := usizeInBounds b i hi
    omega
  | case7 => intro _ _ _ h; cases h
  | case8 => intro _ _ _ h; cases h; exact Nat.le_add_right _ _

theorem applyFinalLine_count {st st' : StateD} {b : ByteArray} {i : USize} {n : Nat} (h : applyFinalLine st b i n = .ok st') :
    st'.decls.size ≤ st.decls.size + 1 := by
  unfold applyFinalLine at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · rename_i h1
      cases h
      exact applyLine_count h1

/-- **con-leche's parser gives at most one declaration more than the file has bytes.** -/
theorem parseChunks_count {b : ByteArray} {r : ParseResultD} (h : parseChunks [b] = .ok r) : r.decls.size ≤ b.size + 1 := by
  have hp := parseChunks_ok_parseBytes h
  have e : concatBytes [b] = b := by simp [concatBytes, ByteArray.append_empty]
  rw [e] at hp
  unfold parseBytes at hp
  split at hp
  · cases hp
  · obtain ⟨⟨st, n, tail⟩, hf, hp⟩ := exceptBind_ok hp
    have hc := feedChunk_count _ _ _ _ hf
    dsimp only at hp hc
    have h0 : StateD.init.decls.size = 0 := rfl
    split at hp
    · obtain ⟨st1, h1, hp⟩ := exceptBind_ok hp
      cases hp
      have := applyFinalLine_count h1
      show st1.decls.size ≤ _
      omega
    · cases hp
      show st.decls.size ≤ _
      omega

theorem pick_count (n : Name) (ds : Array Declaration) : (pick n ds).2.size ≤ ds.size := by
  simp only [pick, Array.eraseIdxIfInBounds]
  split
  · rw [Array.size_eraseIdx]; omega
  · exact Nat.le_refl _

theorem frontOf_count : ∀ (ps : List Declaration) (acc ds : Array Declaration),
    (frontOf acc ps ds).1.size + (frontOf acc ps ds).2.size ≤ acc.size + ps.length + ds.size
  | [], acc, ds => by simp [frontOf]
  | p :: ps, acc, ds => by
    have h := frontOf_count ps (acc.push ((pick (preludeKey p) ds).1.getD p)) (pick (preludeKey p) ds).2
    have := pick_count (preludeKey p) ds
    simp only [Array.size_push] at h
    simp only [frontOf, List.length_cons]
    omega

/-- **The prepared list has at most the declarations of the prelude and those of the file.** -/
theorem prepare_count (pre : PreludeIx) (ds : Array Declaration) :
    (preparePrelude pre ds).toList.length ≤ pre.decls.size + ds.size := by
  have h := frontOf_count pre.decls.toList #[] ds
  have hp := (hoistNatOpGround_perm Declaration.usedConsts
    ((frontOf #[] pre.decls.toList ds).1 ++ (frontOf #[] pre.decls.toList ds).2)).length_eq
  simp only [Array.length_toList, Array.size_append, List.size_toArray, List.length_nil] at h hp
  show (hoistNatOpGround _ _).1.toList.length ≤ _
  rw [Array.length_toList]
  omega

set_option maxRecDepth 100000 in
/-- con-leche's prelude text is short. -/
theorem prelude_size : builtinPreludeText.toUTF8.size ≤ 2 ^ 30 := by
  decide +kernel

/-- **The list of a file of at most 2^63 bytes has at most 2^64-1 declarations**: `hlen` of `accOwnB_of_ranges`. -/
theorem list_count {b : ByteArray} (hb : b.size ≤ 2 ^ 63) (r1 r : ParseResultD)
    (h1 : parseChunks [builtinPreludeText.toUTF8] = .ok r1) (h : parseChunks [b] = .ok r) :
    (preparePrelude ⟨r1.decls⟩ r.decls).toList.length ≤ 2 ^ 64 - 1 := by
  have := prepare_count ⟨r1.decls⟩ r.decls
  have := parseChunks_count h1
  have := parseChunks_count h
  have := prelude_size
  simp only at *
  omega

end Doppio.Par.Link

#print axioms Doppio.Par.Link.list_count

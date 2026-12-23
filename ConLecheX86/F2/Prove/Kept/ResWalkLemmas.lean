import ConLecheX86.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.Fresh
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

/-! ## The units after a mark -/

/-- `FieldsOK2` reads only units strictly after the header unit and inside the node's footprint. -/
theorem fieldsOK2_of_eq' {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (H : ∀ m, h < m → m < h + v.units → us'.getD m 0 = us.getD m 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have U : ∀ j, h < j → j + 2 ≤ h + v.units → u64At us' j = u64At us j := fun j hj1 hj2 => by
    unfold u64At; rw [H j hj1 (by omega), H (j + 1) (by omega) (by omega)]
  rcases v with ((i|⟨i, ty⟩|u|⟨n, ls⟩|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, x, b⟩|x|x|⟨sn, i, e⟩)|
    (_|u|⟨u, w⟩|⟨u, w⟩|n)|hs|(_|⟨p, x⟩|⟨p, k⟩)|x|x)
  all_goals simp only [FieldsOK2] at hf ⊢
  all_goals simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, ite_true] at H U
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · intro hx
    have hx' : x < 2 ^ 64 := hx
    simp only [hx', ite_true] at U
    rw [U _ (by omega) (by omega)]; exact hf hx
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 4 + i) (by omega) (by omega)]
    exact hf.2 i hi
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj

/-- A live node's start is not inside another live node's units. -/
theorem not_inside {st : Store} (hwf : st.WF2) {h j : Handle} {eh ej : Entry} (hh : st.nodes[h]? = some eh)
    (hj : st.nodes[j]? = some ej) {m : Nat} (hjm : j < m) (hm : m < j + ej.node.units) : m ≠ h := by
  intro e
  subst e
  have := hwf.apart j ej m eh hj hh hjm
  simp only [Handle] at this
  omega

/-- The header unit after the mark, zero-extended, is the header word with bit 10 cleared. -/
theorem hdrAt_mark (u : BitVec 32) : (u &&& ~~~1024#32).setWidth 64 = u.setWidth 64 &&& ~~~1024#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have key : ∀ j, j < 32 → (1024#32).getLsbD j = (1024#64).getLsbD j := by decide
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and, show i < 64 by omega, key i h32]
  · have : u.getLsbD i = false := BitVec.getLsbD_of_ge u i (by omega)
    simp [h32, this]

/-- **The mark keeps the arena view**, at the R set with the node added. -/
theorem ArenaOK2.mark {st : Store} {vis : HSet} {us : List (BitVec 32)} (hwf : st.WF2)
    (har : ArenaOK2 { st with res := vis } us) {h : Handle} {ent : Entry} (hent : st.nodes[h]? = some ent) :
    ArenaOK2 { st with res := vis.insert h } (us.set h (us.getD h 0 &&& ~~~1024#32)) := by
  have hlen : us.length = st.cap := har.len
  obtain ⟨hs1, hs2⟩ := hwf.span h ent hent
  have hu := Node.units_pos ent.node
  simp only [Handle] at hs1 hs2
  have htop := hwf.top_le
  have hfvr' : ∀ (j : Handle) (ej : Entry), ({ st with res := vis.insert h } : Store).nodes[j]? = some ej →
      FvrW (hdrAt (us.set h (us.getD h 0 &&& ~~~1024#32)) j) (us.set h (us.getD h 0 &&& ~~~1024#32)) ej.node := by
    intro j ej hj
    refine fvr_frame_bit hwf.toWF (fun g _ _ => ?_) hj (har.fvr j ej hj)
    by_cases hgh : g = h
    · rw [hgh]
      unfold bit11
      have e1 : hdrAt (us.set h (us.getD h 0 &&& ~~~1024#32)) h = hdrAt us h &&& ~~~1024#64 := by
        unfold hdrAt; rw [getD_set_self2 (by omega)]; exact hdrAt_mark _
      rw [e1]
      exact decide_fld11_and_not1024 _
    · exact bit11_of_getD (getD_set_ne2 (Ne.symm hgh))
  refine ⟨by simp only [List.length_set]; exact hlen, ?_, ?_, ?_, hfvr'⟩
  · rw [getD_set_ne2 (by omega)]; exact har.unit0
  · rw [getD_set_ne2 (by omega)]; exact har.unit1
  intro j ej hj
  have hj' : st.nodes[j]? = some ej := hj
  obtain ⟨hH, hF⟩ := har.node j ej hj
  by_cases hjh : j = h
  · subst hjh
    rw [hent] at hj'
    cases hj'
    refine ⟨?_, ?_⟩
    · have e1 : hdrAt (us.set j (us.getD j 0 &&& ~~~1024#32)) j = hdrAt us j &&& ~~~1024#64 := by
        unfold hdrAt; rw [getD_set_self2 (by omega)]; exact hdrAt_mark _
      rw [e1]
      have : ({ st with res := vis.insert j } : Store).resBit j = true := by
        simp [Store.resBit]
      rw [this]
      exact hdr_mark hH
    · exact fieldsOK2_of_eq' (fun m h1 _ => getD_set_ne2 (by omega)) hF
  · refine ⟨?_, ?_⟩
    · have e1 : hdrAt (us.set h (us.getD h 0 &&& ~~~1024#32)) j = hdrAt us j := by
        unfold hdrAt; rw [getD_set_ne2 (Ne.symm hjh)]
      rw [e1]
      have : ({ st with res := vis.insert h } : Store).resBit j = ({ st with res := vis } : Store).resBit j := by
        simp only [Store.resBit, Std.HashSet.contains_insert]
        have : (h == j) = false := by simp only [beq_eq_false_iff_ne]; exact Ne.symm hjh
        simp [this]
      rw [this]; exact hH
    · exact fieldsOK2_of_eq' (fun m h1 h2 => getD_set_ne2 (Ne.symm (not_inside hwf hent hj' h1 h2))) hF

/-! ## The two facts above under their first names -/

/-! ## What the walk does to the units -/

theorem FreshW.refl (st : Store) (us : List (BitVec 32)) : FreshW st us us :=
  ⟨rfl, fun _ => Or.inl rfl⟩

theorem FreshW.trans {st : Store} {us us' us'' : List (BitVec 32)} (h1 : FreshW st us us')
    (h2 : FreshW st us' us'') : FreshW st us us'' := by
  refine ⟨h2.1.trans h1.1, fun j => ?_⟩
  rcases h2.2 j with e2 | ⟨hl, e2⟩ <;> rcases h1.2 j with e1 | ⟨hl', e1⟩
  · exact Or.inl (e2.trans e1)
  · exact Or.inr ⟨hl', e2.trans e1⟩
  · exact Or.inr ⟨hl, by rw [e2, e1]⟩
  · refine Or.inr ⟨hl, ?_⟩
    rw [e2, e1, BitVec.and_assoc, BitVec.and_self]

theorem FreshW.mark {st : Store} {us us' : List (BitVec 32)} (h1 : FreshW st us us') {h : Handle} {ent : Entry}
    (hent : st.nodes[h]? = some ent) (hh : h < us'.length) :
    FreshW st us (us'.set h (us'.getD h 0 &&& ~~~1024#32)) := by
  refine FreshW.trans h1 ⟨by simp only [List.length_set], fun j => ?_⟩
  by_cases hj : j = h
  · subst hj
    refine Or.inr ⟨?_, getD_set_self2 hh⟩
    simp [Store.node?, hent]
  · exact Or.inl (getD_set_ne2 (Ne.symm hj))

/-- A unit inside a live node, past its header, is kept by the walk. -/
theorem FreshW.keep {st : Store} {us us' : List (BitVec 32)} (hf : FreshW st us us') (hwf : st.WF2) {h : Handle}
    {ent : Entry} (hent : st.nodes[h]? = some ent) {m : Nat} (hm1 : h < m) (hm2 : m < h + ent.node.units) :
    us'.getD m 0#32 = us.getD m 0#32 := by
  rcases hf.2 m with e | ⟨hs, _⟩
  · exact e
  · exfalso
    unfold Store.node? at hs
    cases hj : st.nodes[m]? with
    | none => rw [hj] at hs; simp at hs
    | some ej => exact not_inside hwf hj hent hm1 hm2 rfl

/-- A name node of a decoded name handle: at least 6 units (not a 12-byte node; 3 or more words). -/
theorem name_units {st : Store} {n : Handle} (hd : (st.decodeN n).isSome = true) :
    ∃ ent, st.nodes[n]? = some ent ∧ 6 ≤ ent.node.units := by
  obtain ⟨ent, hent, hw⟩ := name_node hd
  have hsm : ent.node.small = false := by
    rw [Store.decodeN] at hd
    cases hv : st.viewN? n with
    | none => rw [hv] at hd; simp at hd
    | some v =>
      unfold Store.viewN? Store.node? at hv
      rw [hent] at hv
      simp only [Option.map_some] at hv
      cases hk : ent.node with
      | n v' => simp [Node.small]
      | _ => rw [hk] at hv; simp at hv
  have hun : ent.node.units = 2 * ent.node.words := by unfold Node.units; rw [hsm]; simp
  exact ⟨ent, hent, by omega⟩

/-- The name test (unit `n + 4` of a name node) is kept by the walk. -/
theorem NameOK.fresh {st : Store} {V : EnvV} {us us' : List (BitVec 32)} (hn : NameOK st V us)
    (hf : FreshW st us us') (hwf : st.WF2) : NameOK st V us' := by
  intro n hd
  obtain ⟨ent, hent, hw⟩ := name_units hd
  have hk : us'.getD (n + 4) 0 = us.getD (n + 4) 0 :=
    hf.keep hwf hent (m := n + 4) (by simp only [Handle]; omega) (by simp only [Handle] at hw ⊢; omega)
  rw [u64At_low, hk, ← u64At_low]
  exact hn n hd

/-! ## A child handle read from a unit (`movl c(%r15,%rbx,4), %edi`) -/

theorem rd_unit64 {us : List (BitVec 32)} {j a : Nat} (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = a := by
  rw [BitVec.toNat_setWidth, unit_nat hf ha]; omega

theorem rd_unit64' {us us' : List (BitVec 32)} {j a : Nat} (hk : us'.getD j 0#32 = us.getD j 0#32)
    (hf : us.getD j 0 = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (us'.getD j 0#32)).toNat = a := by
  rw [hk]; exact rd_unit64 hf ha

/-- The low 32 bits of the header word `hdrAt us j` are unit `j`. -/
theorem hdrAt_lo32 (us : List (BitVec 32)) (j : Nat) : BitVec.setWidth 32 (hdrAt us j) = us.getD j 0#32 := by
  unfold hdrAt; exact BitVec.setWidth_setWidth_of_le _ (by decide)

/-- **The R bit** (bit 10 of the header unit, F_NRES): clear iff the node is in the R set. -/
theorem nres_clear2 {us : List (BitVec 32)} {j : Nat} {v : Node} {hd : Hdr} {r : Bool}
    (h : HdrOK (hdrAt us j) v hd r) : (us.getD j 0#32 &&& 1024#32 = 0#32) ↔ r = true := by
  rw [← hdrAt_lo32]; exact nres_clear h

/-- The tag compare of the dispatch, on the low byte of the header unit. -/
theorem tag_of2 {us : List (BitVec 32)} {j : Nat} {v : Node} {hd : Hdr} {r : Bool} (h : HdrOK (hdrAt us j) v hd r)
    {k : Nat} (hk32 : k < 2 ^ 32)
    (hk : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32)) = BitVec.ofNat 32 k) : tagOf v = k := by
  refine tag_of h hk32 ?_
  have : BitVec.setWidth 8 (hdrAt us j) = BitVec.setWidth 8 (us.getD j 0#32) := by
    unfold hdrAt; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  rw [this]; exact hk

/-- The tag compare of a byte test of the dispatch (`cmpb $k` on byte 0 of the header unit). -/
theorem tag_of2b {us : List (BitVec 32)} {j : Nat} {v : Node} {hd : Hdr} {r : Bool} (h : HdrOK (hdrAt us j) v hd r)
    {k : Nat} (hk8 : k < 2 ^ 8)
    (hk : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 k) : tagOf v = k := by
  refine tag_of2 h (by omega) ?_
  rw [hk]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- A failed byte test of `k` and a word test of the same byte that holds for `k` exclude each other. -/
theorem tag_b_ne {c : BitVec 8} {k : Nat} (hk8 : k < 2 ^ 8) (h1 : (c == BitVec.ofNat 8 k) = false) :
    ¬ BitVec.setWidth 32 c = BitVec.ofNat 32 k := by
  intro h2
  have e : c = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq
    have h3 := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h3 ⊢
    have := c.isLt
    omega
  simp [e] at h1

/-! ## The units of a packed field -/

/-- The low unit of a packed field: `u64At us j = pack a b` with `a < 2 ^ 32` puts `a` in unit `j`, whatever `b`. -/
theorem u64At_lo_pack {us : List (BitVec 32)} {j a b : Nat} (h : u64At us j = pack a b) (ha : a < 2 ^ 32) :
    us.getD j 0#32 = BitVec.ofNat 32 a := by
  have hn := congrArg (fun w => w.toNat % 2 ^ 32) h
  simp only [u64At_low] at hn
  have hn' : (us.getD j 0#32).toNat = (pack a b).toNat % 2 ^ 32 := hn
  apply BitVec.eq_of_toNat_eq
  rw [hn', BitVec.toNat_ofNat]
  unfold pack
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
  omega

/-- The name test reads unit `n + 4`: zero iff the low half of `u64At us (n + 4)` is zero. -/
theorem unit_zero_iff (us : List (BitVec 32)) (j : Nat) :
    us.getD j 0#32 = 0#32 ↔ (u64At us j).toNat % 2 ^ 32 = 0 := by
  have e : (us.getD j 0#32).toNat = (u64At us j).toNat % 2 ^ 32 := (u64At_low us j).symm
  constructor
  · intro h; rw [← e, h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [e, h]; rfl

/-! ## The literal flags -/

theorem lit_bit2 {w : BitVec 64} : (BitVec.setWidth 32 w &&& 4#32 = 0#32) ↔ w.getLsbD 2 = false := by
  constructor
  · intro h
    have := congrArg (fun b : BitVec 32 => b.getLsbD 2) h
    simpa using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
    by_cases h0 : i = 2
    · subst h0; simpa using h
    · have : (4#32).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat]
        rw [show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_two_pow]
        simp [Ne.symm h0]
      rw [this, Bool.and_false]

/-- **The test of a literal's flag** (`leal 2(%rax,%rax), %eax; testl %eax, 704(%r14)`, `eax` the high unit `u` of the
literal's word 1): the mask `2 + 2 u` picks the flag of the literal's own kind. -/
theorem lit_kind_test {lit : BitVec 64} {lS : Bool × Bool} {w : Nat} {u : BitVec 32}
    (hl : (lit.getLsbD 1, lit.getLsbD 2) = lS) (hu : u = (if w < byteMark then 0#32 else 1#32)) :
    (BitVec.setWidth 32 lit &&& BitVec.setWidth 32 (BitVec.setWidth 64 u + BitVec.setWidth 64 u + 2#64) = 0#32) ↔
      litFlagAt lS w = false := by
  subst hl hu
  unfold litFlagAt
  by_cases hm : w < byteMark
  · simp only [hm, ↓reduceIte]; exact lit_bit1
  · simp only [hm, ↓reduceIte]; exact lit_bit2

end ConLecheX86.F2.Prove.Kept.Fresh

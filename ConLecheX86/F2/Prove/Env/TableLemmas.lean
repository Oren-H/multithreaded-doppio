import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.TableLemmas

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

variable {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg}

/-- The ghost offsets are injective (strictly increasing). -/
theorem EnvRep.off_inj (hr : EnvRep st V img e) {k k' o : Nat} (h1 : e.off[k]? = some o)
    (h2 : e.off[k']? = some o) : k = k' := by
  have hm := hr.off_mono
  rw [List.pairwise_iff_getElem] at hm
  obtain ⟨hk, hk1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨hk', hk2⟩ := List.getElem?_eq_some_iff.mp h2
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := hm k k' hk hk' h; omega
  · exact h
  · have := hm k' k hk' hk h; omega

/-- Every base table is the table of a prefix constant `k`; its structure name has the word `off[k] > 0`. -/
theorem EnvRep.table_mem (hr : EnvRep st V img e) {t : ProjTableH} (ht : t ∈ V.base.tables.toList) :
    ∃ k c o, V.base.consts[k]? = some c ∧ e.off[k]? = some o ∧ tableOfK V e.ews e.off k = some t ∧
      t.structName = c.cv.name ∧ nw img.us t.structName = o ∧ 0 < o := by
  rw [hr.tables, List.mem_filterMap] at ht
  obtain ⟨k, -, hk⟩ := ht
  obtain ⟨c, o, hc, ho, -, -, rfl⟩ := tableOfK_some hk
  exact ⟨k, c, o, hc, ho, hk, rfl, hr.own k c o hc ho, hr.off_pos k o ho⟩

/-- **TBL, name word 0**: no table. -/
theorem findTableV_of_nw_zero (hr : EnvRep st V img e) {T : Handle} (h0 : nw img.us T = 0) :
    V.findTableV st T = none := by
  unfold EnvV.findTableV
  split
  · rw [List.find?_eq_none]
    intro t ht hp
    have ht' : t ∈ V.base.tables.toList := List.mem_reverse.mp ht
    obtain ⟨k, c, o, -, -, -, -, hw, ho⟩ := hr.table_mem ht'
    have hn : t.structName = T := by simpa using hp
    rw [hn, h0] at hw
    omega
  · rfl

/-- No overlay constant has a name whose word is not 0. -/
theorem EnvRep.ovl_nw (hr : EnvRep st V img e) {c : CInfoH} (hc : c ∈ V.ovl) : nw img.us c.cv.name = 0 := by
  have hc' : c ∈ V.ovl.reverse := List.mem_reverse.mpr hc
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc'
  have hj' : V.ovl.reverse[j]? = some c := by rw [List.getElem?_eq_getElem hj, hjc]
  have hjn : j < e.n := by
    have := hr.ovl_len; rw [List.length_reverse] at hj; omega
  have hok := hr.ovl j c hj'
  have hname : entName e j = c.cv.name := hok.2.1
  rw [← hname]
  exact (hr.fresh j hjn).2.1

/-- **TBL, name word `o ≠ 0`**: the name is that of the prefix constant `k` at offset `o`, `findV` finds it,
and the table is that of `k`. -/
theorem findTableV_of_nw (hr : EnvRep st V img e) {T : Handle} {v : NodeN} (hT : st.node? T = some (.n v))
    {o : Nat} (hw : nw img.us T = o) (ho : o ≠ 0) :
    ∃ (k : Nat) (c : CInfoH), V.base.consts[k]? = some c ∧ e.off[k]? = some o ∧ V.findV st T = some c ∧
      c.cv.name = T ∧
      V.findTableV st T =
        if kindOf e.ews o = 4 ∧ c5Of e.ews o ≠ 0 then some (tableAt e.ews (c5Of e.ews o) c) else none := by
  obtain ⟨hw0, hwk⟩ := hr.word T v hT
  have hd : st.declOf T ≠ 0 := fun h => ho (hw ▸ hw0.mp h)
  obtain ⟨k, hk⟩ : ∃ k, st.declOf T = k + 1 := Nat.exists_eq_succ_of_ne_zero hd
  have hok : e.off[k]? = some o := hw ▸ hwk k hk
  have hklt : k < V.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hok).1; rw [hr.off_len] at this; exact this
  obtain ⟨c, hc⟩ : ∃ c, V.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hklt⟩
  have hname : c.cv.name = T := hr.name T v k c hT hk hc
  have hovl : V.ovl.find? (fun c => c.cv.name == T) = none := by
    rw [List.find?_eq_none]
    intro c' hc' hp
    have hn : c'.cv.name = T := by simpa using hp
    have := hr.ovl_nw hc'
    rw [hn, hw] at this
    exact ho this
  have hfind : V.findV st T = some c := by
    unfold EnvV.findV
    rw [hovl]
    show V.base.findH st T = some c
    unfold EnvT.findH
    rw [hk]
    exact hc
  refine ⟨k, c, hc, hok, hfind, hname, ?_⟩
  have huniq : ∀ k' t', tableOfK V e.ews e.off k' = some t' → t'.structName = T → k' = k := by
    intro k' t' hk' hn
    obtain ⟨c', o', hc', ho', -, -, rfl⟩ := tableOfK_some hk'
    have hown := hr.own k' c' o' hc' ho'
    have hn' : c'.cv.name = T := hn
    rw [hn', hw] at hown
    subst hown
    exact (hr.off_inj hok ho').symm
  have hK : tableOfK V e.ews e.off k =
      if kindOf e.ews o = 4 ∧ c5Of e.ews o ≠ 0 then some (tableAt e.ews (c5Of e.ews o) c) else none := by
    unfold tableOfK; rw [hc, hok]
  unfold EnvV.findTableV
  rw [hfind]
  simp only [Option.isSome_some, ↓reduceIte]
  rw [← hK]
  have hmem : ∀ t', t' ∈ V.base.tables.toList.reverse → t'.structName = T → tableOfK V e.ews e.off k = some t' := by
    intro t' ht' hn
    have ht'' : t' ∈ V.base.tables.toList := List.mem_reverse.mp ht'
    have ht3 := ht''
    rw [hr.tables, List.mem_filterMap] at ht3
    obtain ⟨k', -, hk'⟩ := ht3
    have := huniq k' t' hk' hn
    subst this
    exact hk'
  cases hK' : tableOfK V e.ews e.off k with
  | none =>
    rw [List.find?_eq_none]
    intro t' ht' hp
    have := hmem t' ht' (by simpa using hp)
    rw [hK'] at this
    exact absurd this (by simp)
  | some t =>
    have htmem : t ∈ V.base.tables.toList.reverse := by
      rw [List.mem_reverse, hr.tables, List.mem_filterMap]
      exact ⟨k, List.mem_range.mpr hklt, hK'⟩
    have htn : t.structName = T := by
      obtain ⟨c', o', hc', ho', -, -, rfl⟩ := tableOfK_some hK'
      rw [hc] at hc'
      cases hc'
      exact hname
    cases hf : V.base.tables.toList.reverse.find? (·.structName == T) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using htn) (hf t htmem)
    | some y =>
      have hy := List.mem_of_find?_eq_some hf
      have hyp := List.find?_some hf
      have := hmem y hy (by simpa using hyp)
      rw [hK'] at this
      exact congrArg some (Option.some.inj this).symm

/-- **The found case's `TableAt`**: the IND CREC at `o` (constant `k`), its table at `p = c5 ≠ 0`. -/
theorem tableAt_of_found (hr : EnvRep st V img e) {k o : Nat} {c : CInfoH} (hc : V.base.consts[k]? = some c)
    (ho : e.off[k]? = some o) (hkind : kindOf e.ews o = 4) (hc5 : c5Of e.ews o ≠ 0) :
    TableAt e (tableAt e.ews (c5Of e.ews o) c) (e.eb + BitVec.ofNat 64 (8 * c5Of e.ews o))
      (e.eb + BitVec.ofNat 64 (8 * o)) e.eb := by
  refine ⟨o, c5Of e.ews o, c, rfl, rfl, rfl, hr.crec k c o hc ho, rfl, hkind, rfl, Nat.pos_of_ne_zero hc5, ?_, rfl⟩
  exact hr.tables_in k c o hc ho hkind hc5

namespace TblWord

/-- The name word is unit `T + 4` as a number. -/
theorem nw_eqU (us : List (BitVec 32)) (n : Nat) : nw us n = (us.getD (n + 4) 0#32).toNat := by
  unfold nw u64At
  simp only [fld, Nat.pow_zero, Nat.div_one]
  have hu : us.getD (n + 4) 0 = us.getD (n + 4) 0#32 := rfl
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (us.getD (n + 4) 0).isLt, Nat.shiftLeft_eq, hu]
  have h1 := (us.getD (n + 4) 0#32).isLt
  omega

theorem nw_ltU (us : List (BitVec 32)) (n : Nat) : nw us n < 2 ^ 32 := by
  rw [nw_eqU]; exact (us.getD (n + 4) 0#32).isLt

/-- The name-word load's value zero-extended (`movl` into `%eax`), as the name word. -/
theorem sw_nwU (us : List (BitVec 32)) (n : Nat) :
    BitVec.setWidth 64 (us.getD (n + 4) 0#32) = BitVec.ofNat 64 (nw us n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, nw_eqU]

/-- `testl %eax, %eax` not zero: the name word is not 0. -/
theorem u32_neU {u : BitVec 32} (h : (u == 0#32) = false) : u.toNat ≠ 0 := by
  intro h0
  have : u = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
  rw [this] at h
  exact absurd h (by decide)

/-- `testl %eax, %eax` zero: the name word is 0. -/
theorem u32_eqU {u : BitVec 32} (h : u = 0#32) : u.toNat = 0 := by
  rw [h]; rfl

end TblWord

end ConLecheX86.F2.Prove.Env

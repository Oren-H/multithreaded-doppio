import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Store (fld StoreImg2)
open ConLecheX86.Prove.Env.Halves

namespace ConLecheX86.F2.Prove.Cap16.EnvFrame
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.EnvFrame

/-- **Two records' tiles are apart** (`EnvRep.tile`, `off_mono`). -/
theorem tile_apart {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    {k k0 o o0 : Nat} (hk : k ≠ k0) (ho : e.off[k]? = some o) (ho0 : e.off[k0]? = some o0) {q : Nat}
    (h1 : o ≤ q) (h2 : q < o + crecSize e.ews o) : q < o0 ∨ o0 + crecSize e.ews o0 ≤ q := by
  have hl0 : k0 < e.off.length := (List.getElem?_eq_some_iff.mp ho0).1
  have hl : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
  · left
    have ht := hr.tile k o ho
    have hs : e.off[k + 1]? = some e.off[k + 1] := List.getElem?_eq_getElem (by omega)
    rw [hs, Option.getD_some] at ht
    rcases Nat.lt_or_ge (k + 1) k0 with h | h
    · have := off_lt hr.off_mono h hs ho0; omega
    · have hk1 : k + 1 = k0 := by omega
      subst hk1
      rw [hs] at ho0; have := Option.some.inj ho0; omega
  · right
    have ht := hr.tile k0 o0 ho0
    have hs : e.off[k0 + 1]? = some e.off[k0 + 1] := List.getElem?_eq_getElem (by omega)
    rw [hs, Option.getD_some] at ht
    rcases Nat.lt_or_ge (k0 + 1) k with h | h
    · have := off_lt hr.off_mono h hs ho; omega
    · have hk1 : k0 + 1 = k := by omega
      subst hk1
      rw [hs] at ho; have := Option.some.inj ho; omega

theorem tileAgree_of_apart {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    {ws' : List (BitVec 64)} {k k0 o o0 : Nat} (hk : k ≠ k0) (ho : e.off[k]? = some o)
    (ho0 : e.off[k0]? = some o0) (hw0 : WAgree e.ews ws' 0 1)
    (hout : ∀ q, q < o0 ∨ o0 + crecSize e.ews o0 ≤ q → ws'.getD q 0 = e.ews.getD q 0) :
    TileAgree e.ews ws' o :=
  ⟨fun q h1 h2 => hout q (tile_apart hr hk ho ho0 h1 h2), hw0⟩

/-- **The table of every other record is unchanged.** -/
theorem tableOfK_frame {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    {ws' : List (BitVec 64)} {k0 o0 : Nat} (ho0 : e.off[k0]? = some o0) (hw0 : WAgree e.ews ws' 0 1)
    (hout : ∀ q, q < o0 ∨ o0 + crecSize e.ews o0 ≤ q → ws'.getD q 0 = e.ews.getD q 0)
    (htails : ∀ k c o, V.base.consts[k]? = some c → e.off[k]? = some o → k ≠ k0 → TailsIn e.ews o c)
    {V' : EnvV} (hrow : ∀ k, k ≠ k0 → V'.base.consts[k]? = V.base.consts[k]?) {k : Nat} (hk : k ≠ k0) :
    tableOfK V' ws' e.off k = tableOfK V e.ews e.off k := by
  unfold tableOfK
  rw [hrow k hk]
  cases hc : V.base.consts[k]? with
  | none => rfl
  | some c =>
    cases ho : e.off[k]? with
    | none => rfl
    | some o =>
      simp only
      have ha := tileAgree_of_apart hr hk ho ho0 hw0 hout
      have ht := htails k c o hc ho hk
      obtain ⟨hkd, hc5⟩ := kind_c5_frame ha ht.1
      rw [hkd, hc5]
      by_cases hif : kindOf e.ews o = 4 ∧ c5Of e.ews o ≠ 0
      · rw [if_pos hif, if_pos hif, tableAt_frame (table_agree (hr.crec k c o hc ho) ht ha hif.1 hif.2)]
      · rw [if_neg hif, if_neg hif]

theorem EnvRep.of_write {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    {ws' : List (BitVec 64)} (hlen : ws'.length = e.ews.length) {k0 o0 : Nat} (ho0 : e.off[k0]? = some o0)
    (hw0 : WAgree e.ews ws' 0 1)
    (hout : ∀ q, q < o0 ∨ o0 + crecSize e.ews o0 ≤ q → ws'.getD q 0 = e.ews.getD q 0)
    (htails : ∀ k c o, V.base.consts[k]? = some c → e.off[k]? = some o → k ≠ k0 → TailsIn e.ews o c)
    {B' : EnvT} (hsize : B'.consts.size = V.base.consts.size)
    (hrow : ∀ k, k ≠ k0 → B'.consts[k]? = V.base.consts[k]?)
    {c0' : CInfoH} (hc0' : B'.consts[k0]? = some c0') (hcrec0 : CRecOK ws' e.et o0 c0')
    (hlaid0 : Laid.LaidOut ws' o0 c0') (hthm0 : kindOf ws' o0 = 3 → u32At ws' (o0 + 2) 1 = 0)
    (hname0 : ∀ c20, V.base.consts[k0]? = some c20 → c0'.cv.name = c20.cv.name)
    (hsize0 : crecSize ws' o0 = crecSize e.ews o0)
    (htabs : B'.tables.toList =
      (List.range B'.consts.size).filterMap (tableOfK ⟨B', V.ovl, V.wk⟩ ws' e.off))
    (htin0 : kindOf ws' o0 = 4 → c5Of ws' o0 ≠ 0 →
      c5Of ws' o0 + tableWords (fld (ws'.getD (c5Of ws' o0) 0) 32 32) ≤ e.et) :
    EnvRep st ⟨B', V.ovl, V.wk⟩ img { e with ews := ws' } := by
  have hl0 : k0 < V.base.consts.size := by
    rw [← hr.off_len]; exact (List.getElem?_eq_some_iff.mp ho0).1
  obtain ⟨c20, hc0⟩ : ∃ c20, V.base.consts[k0]? = some c20 := ⟨_, Array.getElem?_eq_getElem hl0⟩
  have hn0 := hname0 c20 hc0
  have rowB : ∀ k c, B'.consts[k]? = some c → (k = k0 ∧ c = c0') ∨ (k ≠ k0 ∧ V.base.consts[k]? = some c) := by
    intro k c hc
    by_cases hk : k = k0
    · subst hk; rw [hc0'] at hc; cases hc; exact Or.inl ⟨rfl, rfl⟩
    · rw [hrow k hk] at hc; exact Or.inr ⟨hk, hc⟩
  have rowV : ∀ (k o : Nat), e.off[k]? = some o → ∃ c, V.base.consts[k]? = some c := by
    intro k o ho
    have : k < V.base.consts.size := by rw [← hr.off_len]; exact (List.getElem?_eq_some_iff.mp ho).1
    exact ⟨_, Array.getElem?_eq_getElem this⟩
  refine
    { et_pos := hr.et_pos, et_le := ?_, ews_cap := ?_, rt_le := hr.rt_le, eb_geom := ?_,
      rb_geom := hr.rb_geom, ob_geom := hr.ob_geom, rb_eb := hr.rb_eb,
      ows_len := hr.ows_len, mws_len := hr.mws_len, rws_len := hr.rws_len, off_len := ?_,
      off_pos := hr.off_pos, off_mono := hr.off_mono, crec := ?_, word := hr.word, decl_name := hr.decl_name,
      own_decl := ?_, name := ?_, tile := ?_, own := ?_, tables := htabs, tables_in := ?_,
      n_le := hr.n_le, ovl_len := hr.ovl_len, ovl := hr.ovl, map := ?_, probe := ?_,
      fresh := hr.fresh, laid := ?_, w0 := ?_, thm0 := ?_ }
  · show e.et ≤ ws'.length; rw [hlen]; exact hr.et_le
  · show ws'.length < 2 ^ 32; rw [hlen]; exact hr.ews_cap
  · show 0 < e.eb.toNat ∧ e.eb.toNat + 8 * ws'.length ≤ 2 ^ 64; rw [hlen]; exact hr.eb_geom
  · show e.off.length = B'.consts.size; rw [hsize]; exact hr.off_len
  · intro k c o hc ho
    show CRecOK ws' e.et o c
    rcases rowB k c hc with ⟨hk, hcc⟩ | ⟨hk, hc⟩
    · rw [hk, ho0] at ho; rw [hcc, ← Option.some.inj ho]; exact hcrec0
    · exact CRecOK.frame (hr.crec k c o hc ho) (htails k c o hc ho hk)
        (tileAgree_of_apart hr hk ho ho0 hw0 hout)
  · intro k c hc
    rcases rowB k c hc with ⟨hk, hcc⟩ | ⟨hk, hc⟩
    · rw [hcc, hn0, hk]; exact hr.own_decl k0 c20 hc0
    · exact hr.own_decl k c hc
  · intro h v k c hn hd hc
    rcases rowB k c hc with ⟨hk, hcc⟩ | ⟨hk, hc⟩
    · rw [hcc, hn0]; rw [hk] at hd; exact hr.name h v k0 c20 hn hd hc0
    · exact hr.name h v k c hn hd hc
  · intro k o ho
    show o + crecSize ws' o = (e.off[k + 1]?).getD e.et
    by_cases hk : k = k0
    · rw [hk, ho0] at ho; rw [hk, ← Option.some.inj ho, hsize0]; exact hr.tile k0 o0 ho0
    · obtain ⟨c, hc⟩ := rowV k o ho
      have ha := tileAgree_of_apart hr hk ho ho0 hw0 hout
      rw [crecSize_frame ha (htails k c o hc ho hk).1]; exact hr.tile k o ho
  · intro k c o hc ho
    show nw img.us c.cv.name = o
    rcases rowB k c hc with ⟨hk, hcc⟩ | ⟨hk, hc⟩
    · rw [hcc, hn0]; rw [hk] at ho; exact hr.own k0 c20 o hc0 ho
    · exact hr.own k c o hc ho
  · intro k c o hc ho hkd hc5
    show c5Of ws' o + tableWords (fld (ws'.getD (c5Of ws' o) 0) 32 32) ≤ e.et
    rcases rowB k c hc with ⟨hk, hcc⟩ | ⟨hk, hc⟩
    · rw [hk, ho0] at ho; rw [← Option.some.inj ho] at hkd hc5 ⊢; exact htin0 hkd hc5
    · have ha := tileAgree_of_apart hr hk ho ho0 hw0 hout
      have ht := htails k c o hc ho hk
      obtain ⟨ek, e5⟩ := kind_c5_frame ha ht.1
      rw [ek] at hkd; rw [e5] at hc5 ⊢
      have hta := table_agree (hr.crec k c o hc ho) ht ha hkd hc5
      rw [hta (c5Of e.ews o) (Nat.le_refl _) (by unfold tableWords; omega)]
      exact hr.tables_in k c o hc ho hkd hc5
  · show e.mws = mapAt { e with ews := ws' } e.n; rw [mapAt_ews]; exact hr.map
  · intro j hj; simp only [mapAt_ews]; exact hr.probe j hj
  · intro k c o hc ho
    show Laid.LaidOut ws' o c
    rcases rowB k c hc with ⟨hk, hcc⟩ | ⟨hk, hc⟩
    · rw [hk, ho0] at ho; rw [hcc, ← Option.some.inj ho]; exact hlaid0
    · have ha := tileAgree_of_apart hr hk ho ho0 hw0 hout
      have h6 := (htails k c o hc ho hk).1
      exact (hr.laid k c o hc ho).frame (hr.crec k c o hc ho)
        ⟨fun q h1 h2 => ha.1 q h1 (by omega), fun q h1 h2 => ha.1 q (by omega) h2,
          fun q h1 h2 => ha.2 q h1 h2⟩
  ·
    have hz := hr.w0
    show u32At ws' 0 0 = 0
    unfold u32At at hz ⊢
    rw [hw0 (0 + 0 / 2) (Nat.le_refl _) (by omega)]
    exact hz
  ·
    intro k o ho hkd
    by_cases hk : k = k0
    · rw [hk, ho0] at ho
      rw [← Option.some.inj ho] at hkd ⊢
      exact hthm0 hkd
    · obtain ⟨c, hc⟩ := rowV k o ho
      have ha := tileAgree_of_apart hr hk ho ho0 hw0 hout
      have ht := (htails k c o hc ho hk).1
      have hwo : ws'.getD o 0 = e.ews.getD o 0 := ha.1 o (Nat.le_refl _) (by omega)
      have hw2 : ws'.getD (o + 2 + 1 / 2) 0 = e.ews.getD (o + 2 + 1 / 2) 0 := ha.1 _ (by omega) (by omega)
      have hk3 : kindOf e.ews o = 3 := by unfold kindOf at hkd ⊢; rw [← hwo]; exact hkd
      have hz := hr.thm0 k o ho hk3
      show u32At ws' (o + 2) 1 = 0
      unfold u32At at hz ⊢
      rw [hw2]
      exact hz

theorem tables_of_write {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hr : EnvRep st V img e)
    {ws' : List (BitVec 64)} {k0 o0 : Nat} (ho0 : e.off[k0]? = some o0) (hw0 : WAgree e.ews ws' 0 1)
    (hout : ∀ q, q < o0 ∨ o0 + crecSize e.ews o0 ≤ q → ws'.getD q 0 = e.ews.getD q 0)
    (htails : ∀ k c o, V.base.consts[k]? = some c → e.off[k]? = some o → k ≠ k0 → TailsIn e.ews o c)
    {B' : EnvT} (hsize : B'.consts.size = V.base.consts.size)
    (hrow : ∀ k, k ≠ k0 → B'.consts[k]? = V.base.consts[k]?) (htb : B'.tables = V.base.tables)
    (htk0 : tableOfK ⟨B', V.ovl, V.wk⟩ ws' e.off k0 = tableOfK V e.ews e.off k0) :
    B'.tables.toList = (List.range B'.consts.size).filterMap (tableOfK ⟨B', V.ovl, V.wk⟩ ws' e.off) := by
  have hf : tableOfK ⟨B', V.ovl, V.wk⟩ ws' e.off = tableOfK V e.ews e.off := funext fun k => by
    by_cases hk : k = k0
    · subst hk; exact htk0
    · exact tableOfK_frame hr ho0 hw0 hout htails (V' := ⟨B', V.ovl, V.wk⟩) hrow hk
  rw [htb, hr.tables, hsize, hf]

end ConLecheX86.F2.Prove.Cap16.EnvFrame

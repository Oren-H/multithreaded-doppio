module

public import ConLecheX86.M1.Encode
public import ConLecheX86.M1.LinkIntern

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

theorem encodeS_spec {st st' : Store} {x : String} {h : Handle} (hwf : st.WF)
    (he : st.encodeS x = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeS h = some x :=
  internS_spec hwf he

theorem encodeN_spec {st st' : Store} {n : Name} {h : Handle} (hwf : st.WF)
    (he : st.encodeN n = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeN h = some n := by
  induction n generalizing st st' h with
  | anonymous => exact mkNAnon_spec hwf he
  | str p x ih =>
    rw [encodeN] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, ⟨hx, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := ih hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeS_spec w1 h2
    obtain ⟨w3, x3, d3⟩ := mkNStr_spec w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | num p k ih =>
    rw [encodeN] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hp, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := ih hwf h1
    obtain ⟨w2, x2, d2⟩ := mkNNum_spec w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩

theorem encodeL_spec {st st' : Store} {u : Level} {h : Handle} (hwf : st.WF)
    (he : st.encodeL u = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeL h = some u := by
  induction u generalizing st st' h with
  | zero => exact mkLZero_spec hwf he
  | succ u ih =>
    rw [encodeL] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hu, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := ih hwf h1
    obtain ⟨w2, x2, d2⟩ := mkLSucc_spec w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | max u v ihu ihv =>
    rw [encodeL] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hu, st1⟩, h1, ⟨hv, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := ihu hwf h1
    obtain ⟨w2, x2, d2⟩ := ihv w1 h2
    obtain ⟨w3, x3, d3⟩ := mkLMax_spec w2 (decodeL_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | imax u v ihu ihv =>
    rw [encodeL] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hu, st1⟩, h1, ⟨hv, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := ihu hwf h1
    obtain ⟨w2, x2, d2⟩ := ihv w1 h2
    obtain ⟨w3, x3, d3⟩ := mkLIMax_spec w2 (decodeL_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | param n =>
    rw [encodeL] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hn, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeN_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := mkLParam_spec w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩

theorem encodeLList_spec {st st' : Store} {us : List Level} {hs : List Handle} (hwf : st.WF)
    (he : st.encodeLList us = some (hs, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLList hs = some us := by
  induction us generalizing st st' hs with
  | nil =>
    simp only [encodeLList, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hwf, Ext.refl _, rfl⟩
  | cons u us ih =>
    rw [encodeLList] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨⟨hu, st1⟩, h1, ⟨hs', st2⟩, h2, rfl, rfl⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeL_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := ih w1 h2
    refine ⟨w2, x1.trans x2, ?_⟩
    simp only [decodeLList, decodeL_ext x2 d1, d2, opt2]

theorem encodeLs_spec {st st' : Store} {us : List Level} {h : Handle} (hwf : st.WF)
    (he : st.encodeLs us = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeLs h = some us := by
  rw [encodeLs] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨⟨hs, st1⟩, h1, h2⟩ := he
  obtain ⟨w1, x1, d1⟩ := encodeLList_spec hwf h1
  obtain ⟨w2, x2, d2⟩ := internLs_spec w1 d1 h2
  exact ⟨w2, x1.trans x2, d2⟩

theorem encodeE_spec {st st' : Store} {e : Expr} {h : Handle} (hctx : st.ctx = []) (hwf : st.WF)
    (he : st.encodeE e = some (h, st')) :
    st'.WF ∧ Ext st st' ∧ st'.decodeE h = some e := by
  induction e generalizing st st' h with
  | bvar i => exact mkBVar_spec hwf he
  | fvar idx ty ih =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ht, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := ih hctx hwf h1
    obtain ⟨w2, x2, d2⟩ := mkFVar_spec (x1.ctx.trans hctx) w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | sort u =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hu, st1⟩, h1, h2⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeL_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := mkSort_spec w1 d1 h2
    exact ⟨w2, x1.trans x2, d2⟩
  | const n us =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hn, st1⟩, h1, ⟨hu, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeN_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := encodeLs_spec w1 h2
    obtain ⟨w3, x3, d3⟩ := mkConst_spec w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | app f a ihf iha =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hf, st1⟩, h1, ⟨ha, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := ihf hctx hwf h1
    obtain ⟨w2, x2, d2⟩ := iha (x1.ctx.trans hctx) w1 h2
    obtain ⟨w3, x3, d3⟩ := mkApp_spec w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | lam t b iht ihb =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ht, st1⟩, h1, ⟨hb, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := iht hctx hwf h1
    obtain ⟨w2, x2, d2⟩ := ihb (x1.ctx.trans hctx) w1 h2
    obtain ⟨w3, x3, d3⟩ := mkLam_spec w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | forallE t b iht ihb =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ht, st1⟩, h1, ⟨hb, st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := iht hctx hwf h1
    obtain ⟨w2, x2, d2⟩ := ihb (x1.ctx.trans hctx) w1 h2
    obtain ⟨w3, x3, d3⟩ := mkForallE_spec w2 (decodeE_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩
  | letE t v b iht ihv ihb =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨ht, st1⟩, h1, ⟨hv, st2⟩, h2, ⟨hb, st3⟩, h3, h4⟩ := he
    obtain ⟨w1, x1, d1⟩ := iht hctx hwf h1
    obtain ⟨w2, x2, d2⟩ := ihv (x1.ctx.trans hctx) w1 h2
    obtain ⟨w3, x3, d3⟩ := ihb (x2.ctx.trans (x1.ctx.trans hctx)) w2 h3
    obtain ⟨w4, x4, d4⟩ :=
      mkLetE_spec w3 (decodeE_ext x3 (decodeE_ext x2 d1)) (decodeE_ext x3 d2) d3 h4
    exact ⟨w4, ((x1.trans x2).trans x3).trans x4, d4⟩
  | lit l =>
    cases l with
    | natVal v => exact mkNatLit_spec hwf he
    | strVal x =>
      rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨hx, st1⟩, h1, h2⟩ := he
      obtain ⟨w1, x1, d1⟩ := encodeS_spec hwf h1
      obtain ⟨w2, x2, d2⟩ := mkStrLit_spec w1 d1 h2
      exact ⟨w2, x1.trans x2, d2⟩
    | byteArrayVal b =>
      rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨hx, st1⟩, h1, h2⟩ := he
      obtain ⟨w1, x1, d1⟩ := internB_spec hwf h1
      obtain ⟨w2, x2, d2⟩ := mkByteLit_spec w1 d1 h2
      exact ⟨w2, x1.trans x2, d2⟩
  | proj s i e ih =>
    rw [encodeE] at he; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨hs, st1⟩, h1, ⟨he', st2⟩, h2, h3⟩ := he
    obtain ⟨w1, x1, d1⟩ := encodeN_spec hwf h1
    obtain ⟨w2, x2, d2⟩ := ih (x1.ctx.trans hctx) w1 h2
    obtain ⟨w3, x3, d3⟩ := mkProj_spec w2 (decodeN_ext x2 d1) d2 h3
    exact ⟨w3, (x1.trans x2).trans x3, d3⟩

end ConLecheX86.Link

import ConLecheX86.F2.Prove.Walk.AbsGoModel
import ConLecheX86.F2.Prove.Walk.AbsSelf
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo

variable {d k : Nat}

def AbsLow (d : Nat) (st : Store) (h : Handle) : Prop := ∀ E, (st.withCtx []).decodeE h = some E → E.fvarRange ≤ d ∧ E.fvarRange ≤ 2 ^ 29

theorem AbsLow.of_cut {st : Store} (hwf : st.WF) {h : Handle} (hc : absCut st d h = true) : AbsLow d st h := by
  intro E hE
  have := absCut_low hwf hE hc
  rwa [Expr.fvarB_eq] at this

theorem awrE_low {st st1 : Store} (hwf : st.WF) {h r : Handle} {c : Nat} (hd : (st.decodeE h).isSome) (hl : AbsLow d st h) (hrun : awrE d k h c st = some (r, st1)) : r = h ∧ st1 = st := by
  rw [awrE] at hrun
  split at hrun
  · cases hrun; exact ⟨rfl, rfl⟩
  · exact awr_self d k h c st hwf (some_plain hwf hd) (fun E hE => by rw [Expr.fvarB_eq]; exact hl E hE) r st1 hrun

section
variable {st : Store} {h : Handle}

private theorem low_view (hwf : st.WF) {v : NodeE} (hv : st.viewE? h = some v) (hl : AbsLow d st h) :
    ∃ E, (st.withCtx []).decodeE h = some E ∧ E.fvarRange ≤ d ∧ E.fvarRange ≤ 2 ^ 29 := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (some_plain hwf (decodeE_isSome_view hwf hv))
  exact ⟨E, hE, hl E hE⟩

theorem AbsLow.app (hwf : st.WF) {f a : Handle} (hv : st.viewE? h = some (.app f a)) (hl : AbsLow d st h) : AbsLow d st f ∧ AbsLow d st a := by
  obtain ⟨E, hE, hb⟩ := low_view hwf hv hl
  rw [decodeE_of_view (st := st.withCtx []) (wf_withCtx hwf []) hv] at hE
  cases hF : (st.withCtx []).decodeE f <;> cases hA : (st.withCtx []).decodeE a <;> simp only [hF, hA, opt2, reduceCtorEq, Option.some.injEq] at hE
  subst hE
  simp only [Expr.fvarRange] at hb
  refine ⟨fun X hX => ?_, fun X hX => ?_⟩
  · rw [hF] at hX; cases hX; lia
  · rw [hA] at hX; cases hX; lia

theorem AbsLow.bin (hwf : st.WF) {ty b : Handle} (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (hl : AbsLow d st h) : AbsLow d st ty ∧ AbsLow d st b := by
  rcases hv with hv | hv <;>
  · obtain ⟨E, hE, hb⟩ := low_view hwf hv hl
    rw [decodeE_of_view (st := st.withCtx []) (wf_withCtx hwf []) hv] at hE
    cases hF : (st.withCtx []).decodeE ty <;> cases hA : (st.withCtx []).decodeE b <;> simp only [hF, hA, opt2, reduceCtorEq, Option.some.injEq] at hE
    subst hE
    simp only [Expr.fvarRange] at hb
    refine ⟨fun X hX => ?_, fun X hX => ?_⟩
    · rw [hF] at hX; cases hX; lia
    · rw [hA] at hX; cases hX; lia

theorem AbsLow.letE (hwf : st.WF) {ty v b : Handle} (hv : st.viewE? h = some (.letE ty v b)) (hl : AbsLow d st h) : AbsLow d st ty ∧ AbsLow d st v ∧ AbsLow d st b := by
  obtain ⟨E, hE, hb⟩ := low_view hwf hv hl
  rw [decodeE_of_view (st := st.withCtx []) (wf_withCtx hwf []) hv] at hE
  cases hF : (st.withCtx []).decodeE ty <;> cases hA : (st.withCtx []).decodeE v <;> cases hB : (st.withCtx []).decodeE b <;>
    simp only [hF, hA, hB, opt3, reduceCtorEq, Option.some.injEq] at hE
  subst hE
  simp only [Expr.fvarRange] at hb
  refine ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · rw [hF] at hX; cases hX; lia
  · rw [hA] at hX; cases hX; lia
  · rw [hB] at hX; cases hX; lia

theorem AbsLow.proj (hwf : st.WF) {sn e : Handle} {i : Nat} (hv : st.viewE? h = some (.proj sn i e)) (hl : AbsLow d st h) : AbsLow d st e := by
  obtain ⟨E, hE, hb⟩ := low_view hwf hv hl
  rw [decodeE_of_view (st := st.withCtx []) (wf_withCtx hwf []) hv] at hE
  cases hN : (st.withCtx []).decodeN sn <;> cases hA : (st.withCtx []).decodeE e <;> simp only [hN, hA, opt2, reduceCtorEq, Option.some.injEq] at hE
  subst hE
  simp only [Expr.fvarRange] at hb
  intro X hX
  rw [hA] at hX; cases hX; lia

end

theorem awrE_again {st st1 stp : Store} (hwf : st.WF) {h r : Handle} {c : Nat} (hd : (st.decodeE h).isSome) (hrun : awrE d k h c st = some (r, st1)) (hx : Ext st1 stp) (hwt : stp.WF) :
    awrE d k h c stp = some (r, stp) := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  rw [awrE] at hrun ⊢
  split at hrun
  · rename_i hcut
    cases hrun
    rw [absCut_ext hwf hx hv hd d, ite_eq_left hcut]
  · rename_i hcut
    have hg := awr_grows d k h c st r st1 hwf hd hrun
    rw [absCut_ext hwf (hg.2.1.trans hx) hv hd d, ite_eq_right hcut]
    exact awr_rewalk d k h c st r st1 hwf hd hrun stp hx hwt

structure AbsLeft (d k : Nat) (h : Handle) (c : Nat) (st stp : Store) : Prop where
  wf : stp.WF
  ext : Ext st stp
  run : awr d k h c stp = awr d k h c st
  low : AbsLow d st h → stp = st

theorem AbsLeft.refl {h : Handle} {c : Nat} {st : Store} (hwf : st.WF) : AbsLeft d k h c st st := ⟨hwf, Ext.refl _, rfl, fun _ => rfl⟩

theorem AbsLeft.runE {h : Handle} {c : Nat} {st stp : Store} (hl : AbsLeft d k h c st stp) (hwf : st.WF) (hd : (st.decodeE h).isSome) : awrE d k h c stp = awrE d k h c st := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  by_cases hc : absCut st d h = true
  · rw [hl.low (AbsLow.of_cut hwf hc)]
  · rw [awrE, awrE, absCut_ext hwf hl.ext hv hd d, ite_eq_right hc, ite_eq_right hc, hl.run]

section
variable {st st1 st2 stp : Store} {h : Handle} {c : Nat}

theorem AbsLeft.app1 {f a : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.app f a)) (hl : AbsLeft d k f c st stp) : AbsLeft d k h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_, fun hlow => hl.low (hlow.app hwf hv).1⟩
  have e := hl.runE hwf (kids_app hwf hv).1
  conv => lhs; rw [awr]
  conv => rhs; rw [awr]
  simp only [hv, hl.ext.viewE? hv, e]

theorem AbsLeft.app2 {f a f' : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.app f a)) (h1 : awrE d k f c st = some (f', st1)) (hl : AbsLeft d k a c st1 stp) : AbsLeft d k h c st stp := by
  obtain ⟨kf, ka⟩ := kids_app hwf hv
  obtain ⟨hwf1, hx1, -⟩ := awrE_grows d k hwf kf h1
  have hx := hx1.trans hl.ext
  refine ⟨hl.wf, hx, ?_, fun hlow => ?_⟩
  · have e1 := awrE_again hwf kf h1 hl.ext hl.wf
    have e2 := hl.runE hwf1 (isSome_ext hx1 ka)
    conv => lhs; rw [awr]
    conv => rhs; rw [awr]
    simp only [hv, hx.viewE? hv, e1, h1, e2]
  · obtain ⟨l1, l2⟩ := hlow.app hwf hv
    obtain ⟨-, rfl⟩ := awrE_low hwf kf l1 h1
    exact hl.low l2

theorem AbsLeft.bin1 {ty b : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (hl : AbsLeft d k ty c st stp) : AbsLeft d k h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_, fun hlow => hl.low (hlow.bin hwf hv).1⟩
  rcases hv with hv | hv
  · have e := hl.runE hwf (kids_lam hwf hv).1
    conv => lhs; rw [awr]
    conv => rhs; rw [awr]
    simp only [hv, hl.ext.viewE? hv, e]
  · have e := hl.runE hwf (kids_forallE hwf hv).1
    conv => lhs; rw [awr]
    conv => rhs; rw [awr]
    simp only [hv, hl.ext.viewE? hv, e]

theorem AbsLeft.bin2 {ty b ty' : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b)) (h1 : awrE d k ty c st = some (ty', st1))
    (hl : AbsLeft d k b (c + 1) st1 stp) : AbsLeft d k h c st stp := by
  have hk : (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := hv.elim (kids_lam hwf) (kids_forallE hwf)
  obtain ⟨hwf1, hx1, -⟩ := awrE_grows d k hwf hk.1 h1
  have hx := hx1.trans hl.ext
  refine ⟨hl.wf, hx, ?_, fun hlow => ?_⟩
  · have e1 := awrE_again hwf hk.1 h1 hl.ext hl.wf
    have e2 := hl.runE hwf1 (isSome_ext hx1 hk.2)
    rcases hv with hv | hv <;>
    · conv => lhs; rw [awr]
      conv => rhs; rw [awr]
      simp only [hv, hx.viewE? hv, e1, h1, e2]
  · obtain ⟨l1, l2⟩ := hlow.bin hwf hv
    obtain ⟨-, rfl⟩ := awrE_low hwf hk.1 l1 h1
    exact hl.low l2

theorem AbsLeft.let1 {ty v b : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.letE ty v b)) (hl : AbsLeft d k ty c st stp) : AbsLeft d k h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_, fun hlow => hl.low (hlow.letE hwf hv).1⟩
  have e := hl.runE hwf (kids_letE hwf hv).1
  conv => lhs; rw [awr]
  conv => rhs; rw [awr]
  simp only [hv, hl.ext.viewE? hv, e]

theorem AbsLeft.let2 {ty v b ty' : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.letE ty v b)) (h1 : awrE d k ty c st = some (ty', st1)) (hl : AbsLeft d k v c st1 stp) :
    AbsLeft d k h c st stp := by
  obtain ⟨kt, kv, -⟩ := kids_letE hwf hv
  obtain ⟨hwf1, hx1, -⟩ := awrE_grows d k hwf kt h1
  have hx := hx1.trans hl.ext
  refine ⟨hl.wf, hx, ?_, fun hlow => ?_⟩
  · have e1 := awrE_again hwf kt h1 hl.ext hl.wf
    have e2 := hl.runE hwf1 (isSome_ext hx1 kv)
    conv => lhs; rw [awr]
    conv => rhs; rw [awr]
    simp only [hv, hx.viewE? hv, e1, h1, e2]
  · obtain ⟨l1, l2, -⟩ := hlow.letE hwf hv
    obtain ⟨-, rfl⟩ := awrE_low hwf kt l1 h1
    exact hl.low l2

theorem AbsLeft.let3 {ty v b ty' v' : Handle} (hwf : st.WF) (hv : st.viewE? h = some (.letE ty v b)) (h1 : awrE d k ty c st = some (ty', st1)) (h2 : awrE d k v c st1 = some (v', st2))
    (hl : AbsLeft d k b (c + 1) st2 stp) : AbsLeft d k h c st stp := by
  obtain ⟨kt, kv, kb⟩ := kids_letE hwf hv
  obtain ⟨hwf1, hx1, -⟩ := awrE_grows d k hwf kt h1
  have kv1 := isSome_ext hx1 kv
  obtain ⟨hwf2, hx2, -⟩ := awrE_grows d k hwf1 kv1 h2
  have hx := hx1.trans (hx2.trans hl.ext)
  refine ⟨hl.wf, hx, ?_, fun hlow => ?_⟩
  · have e1 := awrE_again hwf kt h1 (hx2.trans hl.ext) hl.wf
    have e2 := awrE_again hwf1 kv1 h2 hl.ext hl.wf
    have e3 := hl.runE hwf2 (isSome_ext (hx1.trans hx2) kb)
    conv => lhs; rw [awr]
    conv => rhs; rw [awr]
    simp only [hv, hx.viewE? hv, e1, h1, e2, h2, e3]
  · obtain ⟨l1, l2, l3⟩ := hlow.letE hwf hv
    obtain ⟨-, rfl⟩ := awrE_low hwf kt l1 h1
    obtain ⟨-, rfl⟩ := awrE_low hwf kv l2 h2
    exact hl.low l3

theorem AbsLeft.proj {sn e : Handle} {i : Nat} (hwf : st.WF) (hv : st.viewE? h = some (.proj sn i e)) (hl : AbsLeft d k e c st stp) : AbsLeft d k h c st stp := by
  refine ⟨hl.wf, hl.ext, ?_, fun hlow => hl.low (hlow.proj hwf hv)⟩
  have e1 := hl.runE hwf (kids_proj hwf hv).2
  conv => lhs; rw [awr]
  conv => rhs; rw [awr]
  simp only [hv, hl.ext.viewE? hv, e1]

end

end ConLecheX86.F2.Prove.Walk

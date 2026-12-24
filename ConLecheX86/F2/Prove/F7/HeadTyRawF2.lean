import ConLecheX86.F2.Models.HeadTyRawLink
import ConLecheX86.F2.Prove.F7.InstLrLink
import ConLecheX86.F2.Prove.F7.DomMatchLv.Sound

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.F2.Prove.F7.InstLr

namespace ConLecheX86.F2.Prove.F7.HeadTyRaw

variable {P env : Env} {fe : EnvV}

/-- The names and the levels of a constant of the table, at a state in which the constant's node stands. -/
theorem lists_of {σ : RState} (hs : KOKL P env fe σ) {h n us : Handle} {usL : List Handle} {c : CInfoH} {N : Name} {Us : List Level} {ci : ConstantInfo}
    (hh : σ.store.decodeE h = some (.const N Us)) (hP : P.find? N = some ci) (hv : σ.store.viewE? h = some (.const n us)) (hu : σ.store.viewLs? us = some usL)
    (hf : fe.base.findH σ.store n = some c) :
    NamesDec σ.store c.cv.lps ci.toConstantVal.levelParams ∧ σ.store.decodeLList usL = some Us := by
  obtain ⟨n', us', hv', -, -, hn, hus⟩ := decodeE_const_inv hh
  rw [hv] at hv'
  simp only [Option.some.injEq, NodeE.const.injEq] at hv'
  obtain ⟨rfl, rfl⟩ := hv'
  have h1 := hs.base.find n N hn
  obtain ⟨-, ci', hci⟩ := EnvOK.findH_dec hs.base hf
  rw [hf, Option.bind_some, hci, hP] at h1
  obtain rfl := Option.some.inj h1
  exact ⟨namesDec_of_decNs (M3c.rd_decCV (EnvGrow.decCI_cv hci)).2.1, levels_of hu hus⟩

/-- **`inst_lr`'s model is the walk that is asked for.** -/
theorem lrH_piece {S : Store} {h : Handle} {N : Name} {Us : List Level} {ci : ConstantInfo} (hS : S.decodeE h = some (.const N Us)) (hP : P.find? N = some ci) :
    LrPiece P env fe (lrH fe h) S ci.toConstantVal.levelParams Us := by
  intro s₀ t args T As hs hx ht ha r σ' hr
  have had : ArgsDec s₀.store args As.toArray := argsDec_of_decEs (hs := args.toList) (RML.mapM_of_map ha)
  obtain ⟨n, us, usL, c, st', h1, h2, h3, -, h4, h5⟩ := lrH_inv hr
  subst h5
  obtain ⟨hks, hus⟩ := lists_of hs (decodeE_ext hx hS) hP h1 h2 h3
  have R := ConLecheX86.F2.Prove.Walk.Lr.topF_says hs.wf had hks hus ht h4
  refine ⟨hs.grow R.wf R.grows, R.grows.ext, ?_⟩
  have h6 := R.dec
  have h7 := extract_all had
  rw [show (As.toArray).toList = As from rfl] at h7
  rw [← h7]; exact h6

def MtSays (st : Store) (ks us : List Handle) (dom : Handle) (args : Array Handle) (ta : Handle) : Prop :=
  (st.hasLP dom = false ∧ domMatchSl st dom args ta = true) ∨ DomMatchLv.domMatchLv st ks us args args.size args.size dom 0 ta = true

/-- **A match that only reads and answers `true` in these ways alone is the match that is asked for.** -/
theorem mtPiece_of {mt : Handle → Array Handle → Handle → RM Bool} {S : Store} {h : Handle} {N : Name} {Us : List Level} {ci : ConstantInfo}
    (hS : S.decodeE h = some (.const N Us)) (hP : P.find? N = some ci)
    (hmt : ∀ {t ta : Handle} {args : Array Handle} {s s' : RState} {b : Bool}, mt t args ta s = .ok (b, s') → s' = s ∧ (b = true →
      ∃ n us usL c, s.store.viewE? h = some (.const n us) ∧ s.store.viewLs? us = some usL ∧ fe.base.findH s.store n = some c ∧ MtSays s.store c.cv.lps usL t args ta)) :
    MtPiece P env fe mt S ci.toConstantVal.levelParams Us := by
  intro s₀ t ta args T As hs hx ht ha hcl b s' hr
  obtain ⟨rfl, hb⟩ := hmt hr
  refine ⟨rfl, fun hb1 => ?_⟩
  obtain ⟨n, us, usL, c, h1, h2, h3, hsay⟩ := hb hb1
  obtain ⟨hks, hus⟩ := lists_of hs (decodeE_ext hx hS) hP h1 h2 h3
  have had : ArgsDec s'.store args As.toArray := argsDec_of_decEs (hs := args.toList) (RML.mapM_of_map ha)
  rcases hsay with ⟨h4, h5⟩ | h4
  · rw [Expr.instantiateLevelParams_eq_self (by rw [← hasLP_spec hs.wf ht]; exact h4)]
    exact domMatchSl_sound hs.wf ht ha hcl h5
  · have h6 := DomMatchLv.domMatchLv_sound hs.wf hks hus had (Nat.le_refl _) (Nat.le_refl _) t 0 ta T (by decide) ht h4
    rw [h6]
    have h7 : As.length = args.size := by have := had.1; simpa using this.symm
    simp only [vsOf, Nat.sub_self, List.extract_toArray, List.extract_eq_drop_take, Nat.sub_zero, List.drop_zero, ← h7, List.take_length]

/-- **The mark 'asked once' changes nothing that is known.** -/
theorem markConstTy_runs {h : Handle} {s₀ : RState} (hs : KOKL P env fe s₀) : Runs P env fe s₀ (markConstTy h) (fun _ _ => True) := by
  intro r s' hr
  obtain ⟨-, rfl⟩ : r = () ∧ s' = { s₀ with constTy := s₀.constTy.put h 1 } := by
    have := Except.ok.inj hr; exact ⟨rfl, (Prod.mk.inj this).2.symm⟩
  exact ⟨{ toKOK := hs.toKOK.markConstTy h, lok := { hs.lok with } }, Store.Ext.refl _, trivial⟩

end ConLecheX86.F2.Prove.F7.HeadTyRaw

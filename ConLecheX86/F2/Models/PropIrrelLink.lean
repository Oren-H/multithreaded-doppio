module

public import ConLecheX86.M3c.Link.Certs
public import ConLecheX86.F2.Models.PropIrrel

@[expose] public section

namespace ConLecheX86.Link.M3c

open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link Std.WP
open scoped Lean.Order

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH} {s₀ : RState}

theorem propIrrelSH_spec (hk : KnotSpec P env fe eager k) {d : Nat} {a b : H} {A B : Expr}
    (hs : KOKL P env fe s₀) (ha : s₀.store.decodeE a = some A) (hb : s₀.store.decodeE b = some B)
    (hwa : Expr.WScoped d A) (hwb : Expr.WScoped d B) :
    Step P env fe s₀ (propIrrelSH k fe d a b) (fun x _ => propIrrel (R eager env) env d A B = .ok x) := by
  unfold propIrrelSH
  refine certs_bind (proofPWLH_step hs ha) fun pa s₁ hs₁ hx₁ hqa => ?_
  have hna : notPWO pa = notProofFast env.find? env.findTable? A := by rw [hqa, notPWO_proofPW]
  split
  · rename_i hn0
    exact certs_pure hs₁ (by simp only [propIrrel, ← hna, hn0, Bool.true_or, ite_true]; rfl)
  · rename_i hn0
    refine certs_bind (proofPWLH_step hs₁ (decodeE_ext hx₁ hb)) fun pb s₂ hs₂ hx₂ hqb => ?_
    have hnb : notPWO pb = notProofFast env.find? env.findTable? B := by rw [hqb, notPWO_proofPW]
    have hpa : isPWO pa = isProofFast env.find? env.findTable? A := by rw [hqa, isPWO_proofPW]
    have hpb : isPWO pb = isProofFast env.find? env.findTable? B := by rw [hqb, isPWO_proofPW]
    split
    · rename_i hn1
      exact certs_pure hs₂ (by simp only [propIrrel, ← hna, ← hnb, hn1, Bool.or_true, ite_true]; rfl)
    · rename_i hn1
      have hn : ¬ (notPWO pa || notPWO pb) = true := by simp [hn0, hn1]
      have ha₂ := decodeE_ext (hx₁.trans hx₂) ha
      have hb₂ := decodeE_ext hx₂ (decodeE_ext hx₁ hb)
      split
      · rename_i hp
        exact certs_pure hs₂ (by
          simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true, ite_true,
            ite_false]; rfl)
      · rename_i hp
        refine certs_bind (certs_inferIO hk hs₂ ha₂ hwa)
          fun ta s₅ hs₅ hx₅ ⟨TA, hta, hwta, hTA⟩ => ?_
        refine certs_bind (certs_inferIO hk hs₅ hta hwta) fun tta s₆ hs₆ hx₆ ⟨TTA, htta, hwtta, hTTA⟩ => ?_
        refine certs_bind (certs_whnf hk hs₆ htta hwtta)
          fun wtta s₇ hs₇ hx₇ ⟨WTTA, hwttad, hwwtta, hWTTA⟩ => ?_
        refine certs_bind_viewE fun v hv => ?_
        split
        · rename_i uT
          obtain ⟨UT, rfl, huT⟩ := certs_sort_view hs₇.wf hv hwttad
          refine certs_bind (certs_levelZero hs₇) fun z s₈ hs₈ hx₈ hz => ?_
          refine certs_bind (certs_isEquivLH hs₈ (decodeL_ext hx₈ huT) hz) fun o s₉ hs₉ hx₉ ho => ?_
          refine certs_bind (certs_liftFueled hs₉) fun okA s₁₀ hs₁₀ hx₁₀ hokA => ?_
          have hlA : Level.isEquiv UT .zero = okA := Option.some.inj (ho ▸ hokA)
          have hx₂₁₀ := hx₅.trans (hx₆.trans (hx₇.trans (hx₈.trans (hx₉.trans hx₁₀))))
          refine certs_bind (certs_inferIO hk hs₁₀ (decodeE_ext hx₂₁₀ hb₂) hwb)
            fun tb s₁₁ hs₁₁ hx₁₁ ⟨TB, htb, hwtb, hTB⟩ => ?_
          refine certs_bind (certs_inferIO hk hs₁₁ htb hwtb)
            fun ttb s₁₂ hs₁₂ hx₁₂ ⟨TTB, httb, hwttb, hTTB⟩ => ?_
          refine certs_bind (certs_whnf hk hs₁₂ httb hwttb)
            fun wttb s₁₃ hs₁₃ hx₁₃ ⟨WTTB, hwttbd, hwwttb, hWTTB⟩ => ?_
          refine certs_bind_viewE fun v' hv' => ?_
          split
          · rename_i vT
            obtain ⟨VT, rfl, hvT⟩ := certs_sort_view hs₁₃.wf hv' hwttbd
            refine certs_bind (certs_levelZero hs₁₃) fun z' s₁₄ hs₁₄ hx₁₄ hz' => ?_
            refine certs_bind (certs_isEquivLH hs₁₄ (decodeL_ext hx₁₄ hvT) hz')
              fun o' s₁₅ hs₁₅ hx₁₅ ho' => ?_
            refine certs_bind (certs_liftFueled hs₁₅) fun okB s₁₆ hs₁₆ hx₁₆ hokB => ?_
            have hlB : Level.isEquiv VT .zero = okB := Option.some.inj (ho' ▸ hokB)
            exact certs_pure hs₁₆ (by
              simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true,
                ite_false, hTA, hTTA, hWTTA, hTB, hTTB, hWTTB, certs_ok_bind, hlA, hlB]
              rfl)
          · rename_i hne
            have hns := certs_not_sort hv' hne hwttbd
            refine certs_pure hs₁₃ ?_
            simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true,
              ite_false, hTA, hTTA, hWTTA, hTB, hTTB, hWTTB, certs_ok_bind, hlA]
            first | rfl | (split <;> first | exact absurd rfl (hns _) | rfl)
        · rename_i hne
          have hns := certs_not_sort hv hne hwttad
          refine certs_pure hs₇ ?_
          simp only [propIrrel, ← hna, ← hnb, hn, ← hpa, ← hpb, hp, Bool.false_eq_true,
            ite_false, hTA, hTTA, hWTTA, certs_ok_bind]
          first | rfl | (split <;> first | exact absurd rfl (hns _) | rfl)

end ConLecheX86.Link.M3c

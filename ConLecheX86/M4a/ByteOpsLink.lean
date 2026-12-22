module

public import ConLecheX86.M4a.ByteOps
public import ConLecheX86.M4a.NatPinsLink
public import ConLeche.Verify.ByteOpFrag

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.NatPins ConLecheX86.Link.NatPins
open ConLecheX86.Model.ByteOps

/-- The guard of a byte array operation reads no name that the insertion of the operation changes. -/
theorem byteOpGuard_cons {env : Env} {ci : ConstantInfo} (hc : ci.name ∈ byteOpNames) :
    byteOpGuard ⟨ci :: env.consts, env.tables⟩ ci.name = byteOpGuard env ci.name := by
  refine ConLeche.Verify.byteOpGuard_congr hc fun n hn => ?_
  have hne : (ci.name == n) = false := by
    refine beq_false_of_ne fun h => ConLeche.Verify.self_not_mem_byteOpReads hc ?_
    rw [h]; rw [h] at hn; exact hn
  simp only [Env.find?, List.find?_cons, hne]

theorem byteOpArmH_link {C : CoreI} {KOK : C.CS → EnvV → Env → Prop} (A : ArmEnv C KOK)
    {s s' : C.CS} {V : EnvV} {env : Env} {ci : CInfoH} {c : Handle}
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint}
    (hk : KOK s V env) (hci : (C.store s).decCI ci = some (.defnInfo cv value hint))
    (hc : (C.store s).decodeN c = some cv.name) (hN : cv.name ∈ byteOpNames)
    (hvf : value.hasFvar = false)
    (hrun : byteOpArmH C V ci c s = .ok ((), s')) :
    KOK s' V env ∧ (C.store s).Ext (C.store s') ∧
      checkByteOp (pureOps .verified) env ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name = .ok () := by
  unfold byteOpArmH at hrun
  obtain ⟨N, s₀, h₀, h₁⟩ := wm_bind hrun
  obtain ⟨hcN, hs₀⟩ := nameOf_ok h₀
  rw [hc] at hcN
  cases hcN
  rw [hs₀] at h₁
  obtain ⟨g₁, s₁, h₂, h₃⟩ := wm_bind h₁
  rw [envTestH_eq (A.envOK hk)] at h₂
  simp only [Except.ok.injEq, Prod.mk.injEq] at h₂
  obtain ⟨hg, rfl⟩ := h₂
  cases g₁
  · rw [ite_bool_false] at h₃
    exact (wm_exit h₃).elim
  rw [ite_bool_true] at h₃
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hG, hT⟩ := hg
  have htag := decCI_tag hci
  cases ci <;> simp only [ciHTag, ciTag] at htag <;>
    first
      | exact absurd htag (by decide)
      | skip
  case defnInfo v' x' hh' =>
  obtain ⟨cv', e', heq, hcv, hx⟩ := decCI_defn hci
  simp only [ConstantInfo.defnInfo.injEq] at heq
  obtain ⟨rfl, rfl, -⟩ := heq
  obtain ⟨-, hlp, hty⟩ := decCV_parts hcv
  dsimp only at h₃
  rw [decNs_isEmpty hlp] at h₃
  cases hE : cv.levelParams.isEmpty
  · rw [hE, ite_bool_false] at h₃
    exact (wm_exit h₃).elim
  rw [hE, ite_bool_true] at h₃
  obtain ⟨b, s₂, h₄, h₅⟩ := wm_bind h₃
  obtain ⟨hs₂, hb⟩ := isExpr_spec A hk hty h₄
  cases b
  · rw [ite_bool_false] at h₅
    exact (wm_exit h₅).elim
  rw [ite_bool_true] at h₅
  obtain ⟨ps, s₃, h₆, h₇⟩ := wm_bind h₅
  obtain ⟨hs₃, hps⟩ := natEqsGo_spec A _ hs₂.1 (decodeN_ext hs₂.2 hc) (decodeE_ext hs₂.2 hx) h₆
  have hs₂₃ := hs₂.trans hs₃
  obtain ⟨b, s₄, h₈, h₉⟩ := wm_bind h₇
  have hsc : ∀ q ∈ (byteOpEquations 0 cv.name).map (fun eq =>
      (Expr.substConst0 cv.name value eq.1, Expr.substConst0 cv.name value eq.2)),
      Expr.WScoped 3 q.1 ∧ Expr.WScoped 3 q.2 := by
    intro q hq
    obtain ⟨eq, heq, rfl⟩ := List.mem_map.mp hq
    have hw := byteOpEquations_wscopedB hN eq heq
    exact ⟨Expr.WScoped.of_wscopedB (wscopedB_substConst0 hvf eq.1 hw.1),
      Expr.WScoped.of_wscopedB (wscopedB_substConst0 hvf eq.2 hw.2)⟩
  obtain ⟨hs₄, hcert⟩ := certifyEqsH_spec A ps _ hs₂₃.1 hps hsc h₈
  cases b
  · rw [ite_bool_false] at h₉
    exact (wm_exit h₉).elim
  rw [ite_bool_true] at h₉
  obtain ⟨-, rfl⟩ := wm_pure h₉
  have hs := hs₂₃.trans hs₄
  refine ⟨hs.1, hs.2, ?_⟩
  have hfind := find?_cons_self (.defnInfo cv value hint) env
  have hG2 := (byteOpGuard_cons (env := env) (ci := .defnInfo cv value hint) hN).trans hG
  simp only [ConstantInfo.name, ConstantInfo.toConstantVal] at hfind hG2
  have hS : byteOpStoredOk ⟨.defnInfo cv value hint :: env.consts, env.tables⟩ cv.name = true := by
    simp only [byteOpStoredOk, hfind, hE, byteOpTyPinned, ← hb, Bool.and_self]
  unfold checkByteOp
  rw [hG2, hS, hT, hfind]
  simp only [Bool.and_self, ↓reduceIte, hcert]
  rfl

end ConLecheX86.Link

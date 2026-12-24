-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M4a.CtorTele
public import ConLeche.Verify.Inductives.BlockInv
public import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.EnvWF
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.InferLemmas

public section

namespace ConLecheX86.Link.Kept

open ConLeche ConLecheX86.Model

/-- A checked former's type: one arrow for each parameter and index, then a sort. -/
private theorem former_tele {env : Env} {nP : Nat} {ms : MemberShape} {q : ConstantVal × Level} (h : checkBlockTele (pureOps .verified) env nP ms = .ok q) :
    checkConstantVal (pureOps .verified) env ms.cvT = .ok () ∧ ∃ bs s, ms.cvT.type.stripPis (nP + ms.nIdx) = some (bs, .sort s) := by
  unfold checkBlockTele at h
  obtain ⟨u, hu, h⟩ := exceptBind_ok h
  cases u
  obtain ⟨r, hr, -⟩ := exceptBind_ok h
  obtain ⟨-, bs, hb⟩ := checkSumTele_shape hr
  exact ⟨hu, bs, _, hb⟩

/-- Every member's former, of an accepted run of the formers' checks. -/
private theorem formers_tele {env envI : Env} {p p₁ : BlockShape} {isRec : Bool} (h : checkBlockInds (pureOps .verified) env p isRec = .ok (envI, p₁)) :
    ∀ ms ∈ p.members, checkConstantVal (pureOps .verified) env ms.cvT = .ok () ∧ ∃ bs s, ms.cvT.type.stripPis (p.nP + ms.nIdx) = some (bs, .sort s) := by
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hm, -, -, hq, hcvs, -⟩ := checkBlockInds_shape h
  intro ms hms
  rw [hm] at hms
  rcases List.mem_cons.mp hms with rfl | hms
  · exact former_tele hq
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hms
    obtain ⟨q, -, hq'⟩ := (checkBlockTeles_inv hcvs).2 i ms hi
    exact former_tele hq'

/-- The formers consed in order are found at their names, with their places' records. -/
private theorem consBlockInds_find (p₁ : BlockShape) (isRec : Bool) : ∀ (cvs : List ConstantVal) (i : Nat) (env : Env) (n : Name), n ∉ cvs.map (·.name) →
    (consBlockInds p₁ isRec cvs i env).find? n = env.find? n
  | [], _, _, _, _ => rfl
  | c :: cvs, i, env, n, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show (consBlockInds p₁ isRec cvs (i + 1) ⟨_ :: env.consts, env.tables⟩).find? n = _
    rw [consBlockInds_find p₁ isRec cvs (i + 1) _ n h.2, Env.find?_cons]
    exact ite_eq_right (fun he => h.1 he.symm)

private theorem consBlockInds_self (p₁ : BlockShape) (isRec : Bool) : ∀ (cvs : List ConstantVal) (i : Nat) (env : Env), (cvs.map (·.name)).Nodup →
    ∀ cv ∈ cvs, ∃ j, (consBlockInds p₁ isRec cvs i env).find? cv.name = some (.indInfo cv (blockCapsAt p₁ j isRec)) ∧ cvs[j - i]? = some cv ∧ i ≤ j
  | [], _, _, _, _, h => nomatch h
  | c :: cvs, i, env, hnd, cv, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨i, ?_, by rw [Nat.sub_self]; rfl, Nat.le_refl _⟩
      show (consBlockInds p₁ isRec cvs (i + 1) ⟨_ :: env.consts, env.tables⟩).find? _ = _
      rw [consBlockInds_find p₁ isRec cvs (i + 1) _ _ hnd.1]
      exact Env.find?_cons_self (.indInfo cv (blockCapsAt p₁ i isRec)) env
    · obtain ⟨j, h1, h2, h3⟩ := consBlockInds_self p₁ isRec cvs (i + 1) ⟨.indInfo c (blockCapsAt p₁ i isRec) :: env.consts, env.tables⟩ hnd.2 cv h
      refine ⟨j, h1, ?_, by omega⟩
      rw [show j - i = (j - (i + 1)) + 1 by omega]
      exact h2

/-- **What the environment of the block's formers finds under a member's name.** -/
theorem formers_find {env envI : Env} {p p₁ : BlockShape} {isRec : Bool} (h : checkBlockInds (pureOps .verified) env p isRec = .ok (envI, p₁))
    (hnm : ∀ m ∈ p.members, m.cvT.name = m.declared.name) (hnd : p.memberNames.Nodup) : ∀ m ∈ p.members, ∃ caps,
      envI.find? m.cvT.name = some (.indInfo m.declared caps) ∧ (caps.neverZero = true → (formerZ m.declared).isNever = true) := by
  intro m hm
  have hms := checkBlockInds_members h
  obtain ⟨ms0, rest, cvTa0, s0, cvs, -, -, he, -⟩ := checkBlockInds_shape h
  have hnd' : ((p.members.map (·.declared)).map (·.name)).Nodup := by
    have e : (p.members.map (·.declared)).map (·.name) = p.memberNames := by
      show _ = p.members.map (·.cvT.name)
      rw [List.map_map]
      exact List.map_congr_left fun x hx => (hnm x hx).symm
    rw [e]; exact hnd
  obtain ⟨j, h1, h2, -⟩ := consBlockInds_self p₁ isRec (p.members.map (·.declared)) 0 env hnd' m.declared (List.mem_map_of_mem hm)
  refine ⟨_, by rw [he, hnm m hm]; exact h1, fun hz => ?_⟩
  rw [blockCapsAt_neverZero, hms] at hz
  rw [Nat.sub_zero, List.getElem?_map] at h2
  obtain ⟨m', h3, h4⟩ := Option.map_eq_some_iff.mp h2
  rwa [List.getD_eq_getElem?_getD, h3, Option.getD_some, h4] at hz

/-- **An accepted constructor has the fact**, at every environment that finds its family's former as declared. -/
theorem ctorTeleAt_of_run {env env₀ envI envC env' : Env} {p p₁ : BlockShape} {isRec : Bool} {nP : Nat}
    (hI : checkBlockInds (pureOps .verified) env p isRec = .ok (envI, p₁)) (hat : ∀ m ∈ p.members, MemberAt env nP m)
    (hlps : ∀ m ∈ p.members, m.cvT.levelParams = p.lps) {sortsss : List (List (List Level))}
    (hC : BlockCtorsRun .verified env₀ envC p₁ p₁.members sortsss) {m : MemberShape} (hm : m ∈ p.members) {c : ConstantVal × Nat} (hc : c ∈ m.ctors)
    {caps : IndCaps} (hf : env'.find? m.cvT.name = some (.indInfo m.declared caps)) (hz : caps.neverZero = true → (formerZ m.declared).isNever = true) :
    CtorTeleAt env' c.1 (p.nP + c.2) m.cvT.name ∧ envC.find? c.1.name = none := by
  have hms := checkBlockInds_members hI
  obtain ⟨hcv, bs', s, hF⟩ := formers_tele hI m hm
  have hq : p₁.nP = p.nP ∧ p₁.lps = p.lps := by
    obtain ⟨_, _, _, _, _, -, hq, -⟩ := checkBlockInds_shape hI
    rw [hq]; exact ⟨rfl, rfl⟩
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (hms ▸ hm)
  obtain ⟨sortss, -, -, -, hall⟩ := hC.2 i m hi
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  obtain ⟨-, sorts, -, ⟨-, hccv⟩, ⟨cbs, es, hst, hes⟩, -⟩ := hall j c c hj hj
  rw [hq.1, hq.2] at hst
  refine ⟨⟨checkConstantVal_opName_false hcv, m.declared, caps, cbs, _, p.lps.map .param, hf, hst, Expr.getAppFn_mkAppN _ _, ?_, fun hn => ?_⟩,
    (checkConstantVal_inv hccv).1⟩
  · rw [List.length_map, ← (hat m hm).lps, hlps m hm]
  · have hd : m.cvT = m.declared := by
      rcases (hat m hm).how with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · have h1 := hz hn
        unfold formerDefHeaded at h
        unfold formerZ at h1
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at h1
        exact nomatch h1
    refine ⟨bs', s, ?_⟩
    rw [← hd, ← hF]
    congr 1
    rw [Expr.getAppArgs_mkAppN]
    simp [Expr.getAppArgs, structPsAt, hes]

end ConLecheX86.Link.Kept

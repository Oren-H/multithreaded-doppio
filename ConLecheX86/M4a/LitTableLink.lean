module

public import ConLecheX86.M4a.LitTable
public import ConLecheX86.M4a.NamesLink
public import ConLecheX86.M3b.ProjLemmas

@[expose] public section

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store

/-- `find?` through a successful `mapM` whose map keeps the predicate: not found stays not found. -/
theorem find?_mapM_none {α β : Type} {f : α → Option β} {p : α → Bool} {q : β → Bool}
    (hpq : ∀ a b, f a = some b → p a = q b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l.find? p = none → l'.find? q = none
  | [], l', h, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | x :: l, l', h, hf => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx, bind] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl, bind] at h
      | some bs =>
        simp only [hx, hl, bind, Option.bind_some, pure, Option.some.injEq] at h
        subst h
        have hq := hpq x b hx
        rw [List.find?_cons] at hf
        rw [List.find?_cons]
        cases hpx : p x with
        | true => rw [hpx] at hf; cases hf
        | false =>
          rw [hpx] at hf
          rw [← hq, hpx]
          exact find?_mapM_none hpq hl hf

/-- **`findProjV` misses where `Env.findProj?` does** (the `none` side of `findProjV_spec`). -/
theorem findProjV_none {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {T : Handle} {TN : Name} (hT : st.decodeN T = some TN) {i : Nat}
    (h : V.findProjV st T i = none) : env.findProj? TN i = none := by
  unfold EnvV.findProjV at h
  unfold Env.findProj?
  cases ht : V.findTableV st T with
  | some t =>
    rw [ht] at h
    obtain ⟨TT, hTT, hdec⟩ := ProjH.findTableV_spec hwf hV hT ht
    obtain ⟨-, -, -, -, hnf, -⟩ := ProjH.decPT_inv hdec
    rw [hTT]
    dsimp only at h ⊢
    split at h
    · cases h
    · rename_i hi; rw [if_neg (by rw [← hnf]; exact hi)]
  | none =>
    have hnone : env.findTable? TN = none := by
      unfold EnvV.findTableV at ht
      unfold Env.findTable?
      split at ht
      · rename_i hfv
        obtain ⟨cs, ts, os, -, hts, -, rfl⟩ := ProjH.envOKV_decode_parts hV
        have hfe := ProjH.findV_isSome hV hT hfv
        have hpq : ∀ (a : ProjTableH) (b : ProjTable), st.decPT a = some b →
            (a.structName == T) = (b.structName == TN) := fun a b hab =>
          (beq_decodeN hwf (ProjH.decPT_inv hab).1 hT).symm
        have hfe' : ((⟨os ++ cs.reverse, ts.reverse⟩ : Env).find? TN).isSome = true := hfe
        simp only [hfe', ↓reduceIte]
        exact find?_mapM_none hpq (ProjH.mapM_reverse_some hts) ht
      · rename_i hfv
        have hf : (env.find? TN).isSome = false := by
          rw [← findV_isSome_iff hV hT]; simpa using hfv
        simp [hf]
    rw [hnone]

/-- Two lists of the same length are empty together. -/
theorem isEmpty_of_length {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length) :
    l.isEmpty = l'.isEmpty := by
  cases l <;> cases l' <;> simp_all

/-- **`litTableOkH`'s link**: the table test at the environment of the view. -/
theorem litTableOkH_eq {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    (henv : EnvWF env) {T c : Handle} {TN cN : Name} (hT : st.decodeN T = some TN)
    (hc : st.decodeN c = some cN) (i m : Nat) :
    litTableOkH st V T i c m =
      (match env.findProj? TN i with
        | some e => e.ctor == cN && e.numParams == 0 && e.numFields == m && e.levelParams.isEmpty
        | none => false) := by
  unfold litTableOkH
  cases hf : V.findProjV st T i with
  | none => rw [findProjV_none hwf hV hT hf]
  | some e =>
    obtain ⟨E, hE, hD⟩ := ProjH.findProjV_spec hwf hV henv hT hf
    rw [hE]
    simp only
    rw [beq_decodeN hwf hD.ctor hc, hD.numParams, hD.numFields,
      isEmpty_of_length (ProjH.decNs_length hD.levelParams)]

/-- **`strTableOkH`'s link.** -/
theorem strTableOkH_eq {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    (henv : EnvWF env) : strTableOkH st V = strTableOk env :=
  litTableOkH_eq hwf hV henv (hV.wk .stringName) (hV.wk .stringOfByteArrayName) 1 2

/-- **`byteTableOkH`'s link.** -/
theorem byteTableOkH_eq {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    (henv : EnvWF env) : byteTableOkH st V = byteTableOk env :=
  litTableOkH_eq hwf hV henv (hV.wk .byteArrayName) (hV.wk .byteArrayMkName) 0 1

/-- The record at a name, for the shape tests. -/
theorem storedShapeH_find {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (hV : EnvOKV st V env)
    {n ty : Handle} {N : Name} {T : Expr} (hn : st.decodeN n = some N) (hty : st.decodeE ty = some T) :
    storedShapeH st V true n ty =
      (match env.find? N with
        | some (.defnInfo cv _ _) => cv.levelParams.isEmpty && cv.type == T
        | _ => false) ∧
    storedShapeH st V false n ty =
      (match env.find? N with
        | some ci => ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == T
        | none => false) := by
  have hf := hV.find n N hn
  unfold storedShapeH
  cases hc : V.findV st n with
  | none => rw [hc] at hf; rw [← hf]; exact ⟨rfl, rfl⟩
  | some c =>
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (findV_decCI_isSome hV hc)
    rw [hc] at hf
    simp only [Option.bind_some, hci] at hf
    rw [← hf]
    have hcv := ProjH.decCI_cv hci
    obtain ⟨-, hlps, htyp⟩ := ProjH.decCV_inv hcv
    have e1 : (c.cv.lps.isEmpty && c.cv.type == ty) =
        (ci.toConstantVal.levelParams.isEmpty && ci.toConstantVal.type == T) := by
      rw [isEmpty_of_length (ProjH.decNs_length hlps), beq_decodeE hwf htyp hty]
    cases c with
    | defnInfo cv v h =>
      obtain ⟨cvE, vE, rfl⟩ : ∃ a b, ci = .defnInfo a b h := by
        unfold Store.decCI at hci
        cases h1 : st.decCV cv <;> cases h2 : st.decodeE v <;> simp [h1, h2, bind, pure] at hci
        exact ⟨_, _, hci.symm⟩
      exact ⟨e1, e1⟩
    | _ =>
      have hnd : ∀ a b h, ci ≠ .defnInfo a b h := by
        rintro a b h rfl
        unfold Store.decCI at hci
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
          reduceCtorEq, and_false, exists_false] at hci
      refine ⟨?_, e1⟩
      cases ci with
      | defnInfo a b h => exact absurd rfl (hnd a b h)
      | _ => rfl

end ConLecheX86.Link

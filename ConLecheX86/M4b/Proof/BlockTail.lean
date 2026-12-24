-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
module
public import ConLecheX86.M4b.Proof.BlockInstall
public import ConLecheX86.M4b.Proof.RecCheck
public import ConLecheX86.M4b.Proof.GenRec
public import ConLecheX86.M4b.Proof.ResShape
public import ConLecheX86.M4b.Proof.StreamRecs
public import ConLecheX86.M4b.Proof.Install
public import ConLeche.Verify.Inductives.PositivityInv
public import ConLeche.Verify.Inductives.NestContInv
public import ConLeche.Verify.Inductives.BlockWF
public import ConLeche.Verify.Inductives.BlockInv
public import ConLeche.Verify.IndFrame
public import ConLecheX86.M4b.Proof.ClassRead
public import ConLecheX86.M4b.Proof.BlockShape
public import ConLecheX86.M4b.Proof.Positivity
public import ConLecheX86.M4b.Proof.PosWalks
public import ConLecheX86.M4b.Proof.StructInstall
public import ConLecheX86.M4b.Proof.StructParts
public import ConLeche.Verify.Cached.GenRecC
public import ConLecheX86.M4b.Proof.Frame
public import ConLecheX86.M4b.Proof.Compat
public import ConLecheX86.M4a.CtorTeleRun

@[expose] public section

namespace ConLecheX86.Link.Ind

set_option autoImplicit false
set_option linter.unusedSectionVars false

open ConLeche ConLeche.Verify ConLecheX86.Model ConLecheX86.Model.Ind

variable {σ : Type} [IndCtx σ] [IndLaw σ] {Pf : Env}

/-- con-ron `denoteEList_ext`: an expression-handle list's denotation survives an extension. -/
private theorem denoteEList_ext_bt' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (hs : List Handle) (xs : List Expr), denoteEList st hs = some xs → denoteEList st' hs = some xs
  | [], _, h => h
  | h :: hs, xs, hd => by
    simp only [denoteEList] at hd ⊢
    cases h1 : st.decodeE h with
    | none => rw [h1] at hd; exact nomatch hd
    | some x =>
      cases h2 : denoteEList st hs with
      | none => rw [h1, h2] at hd; exact nomatch hd
      | some ys =>
        rw [h1, h2] at hd
        rw [decodeE_ext hx h1, denoteEList_ext_bt' hx hs ys h2]
        exact hd

/-- con-ron `denoteCIList_mono`: a constant list's denotation survives an extension. -/
private theorem denoteCIList_mono_bt' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (cs : List CInfoH) (xs : List ConstantInfo), denoteCIList st cs = some xs →
      denoteCIList st' cs = some xs
  | [], _, h => h
  | c :: cs, xs, hd => by
    simp only [denoteCIList] at hd ⊢
    cases h1 : st.decCI c with
    | none => rw [h1] at hd; exact nomatch hd
    | some x =>
      cases h2 : denoteCIList st cs with
      | none => rw [h1, h2] at hd; exact nomatch hd
      | some ys =>
        rw [h1, h2] at hd
        rw [decCI_ext hx h1, denoteCIList_mono_bt' hx cs ys h2]
        exact hd

/-- con-ron `denoteNList_ext`: a name-handle list's denotation survives an extension. -/
private theorem denoteNList_ext_bt' {st st' : Store} (hx : Store.Ext st st') :
    ∀ (hs : List Handle) (xs : List Name), denoteNList st hs = some xs → denoteNList st' hs = some xs
  | [], _, h => h
  | h :: hs, xs, hd => by
    simp only [denoteNList] at hd ⊢
    cases h1 : st.decodeN h with
    | none => rw [h1] at hd; exact nomatch hd
    | some x =>
      cases h2 : denoteNList st hs with
      | none => rw [h1, h2] at hd; exact nomatch hd
      | some ys =>
        rw [h1, h2] at hd
        rw [decodeN_ext hx h1, denoteNList_ext_bt' hx hs ys h2]
        exact hd

/-- con-ron `denoteCV_name`. -/
private theorem denoteCV_name_bt' {st : Store} {c : CValH} {cP : ConstantVal}
    (h : Store.decCV st c = some cP) : st.decodeN c.name = some cP.name := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact ha

/-- con-ron `denoteCV_type`. -/
private theorem denoteCV_type_bt' {st : Store} {c : CValH} {cP : ConstantVal}
    (h : Store.decCV st c = some cP) : st.decodeE c.type = some cP.type := by
  simp only [Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
  exact hc

/-- con-ron `contains_handle_eq`: handle membership in a denoting list is name membership
(M1's `beq_decodeN`). -/
private theorem contains_handle_eq_bt' {st : Store} (hwf : st.WF) {n : Handle} {nm : ConLeche.Name}
    (hn : st.decodeN n = some nm) :
    ∀ {bs : List Handle} {bsP : List ConLeche.Name}, denoteNList st bs = some bsP →
      bs.contains n = bsP.contains nm
  | [], bsP, h => by
    simp only [denoteNList, Option.some.injEq] at h
    subst h; simp only [List.contains_nil]
  | a :: as, bsP, h => by
    simp only [denoteNList] at h
    cases h1 : st.decodeN a with
    | none => rw [h1] at h; exact nomatch h
    | some y =>
      cases h2 : denoteNList st as with
      | none => rw [h1, h2] at h; exact nomatch h
      | some ys =>
        rw [h1, h2] at h
        obtain rfl := (Option.some.inj h).symm
        simp only [List.contains_cons, contains_handle_eq_bt' hwf hn h2]
        rw [beq_decodeN hwf hn h1]

/-- con-ron `nameNodup_spec`: the model's handle test is con-leche's name test (M1's
`beq_decodeN`). -/
private theorem nameNodup_spec_bt' {st : Store} (hwf : st.WF) :
    ∀ (hs : List Handle) (ns : List ConLeche.Name), denoteNList st hs = some ns →
      Ind.nameNodup hs = ConLeche.Name.nodup ns
  | [], ns, h => by
    simp only [denoteNList, Option.some.injEq] at h
    subst h; simp only [Ind.nameNodup, ConLeche.Name.nodup]
  | a :: as, ns, h => by
    simp only [denoteNList] at h
    cases h1 : st.decodeN a with
    | none => rw [h1] at h; exact nomatch h
    | some y =>
      cases h2 : denoteNList st as with
      | none => rw [h1, h2] at h; exact nomatch h
      | some ys =>
        rw [h1, h2] at h
        obtain rfl := (Option.some.inj h).symm
        simp only [Ind.nameNodup, ConLeche.Name.nodup, contains_handle_eq_bt' hwf h1 h2,
          nameNodup_spec_bt' hwf as ys h2]

/-- con-ron `dCtors_names`: a denoted constructor list's names, denoted. -/
private theorem dCtors_names_bt' {st : Store} :
    ∀ {cs : List (CValH × Nat)} {csP : List (ConstantVal × Nat)}, dCtors st cs = some csP →
      denoteNList st (cs.map (·.1.name)) = some (csP.map (·.1.name))
  | [], csP, h => by
    simp only [dCtors, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [List.map_nil, denoteNList]
  | c :: cs, csP, h => by
    simp only [dCtors] at h
    obtain ⟨cP, csP', rfl, hc, hcs⟩ := mapM_option_cons_inv h
    simp only [dCtor, Option.map_eq_some_iff] at hc
    obtain ⟨v, hv, rfl⟩ := hc
    have ih := dCtors_names_bt' (st := st) (cs := cs) hcs
    simp only [List.map_cons, denoteNList, denoteCV_name_bt' hv, ih]

/-- con-ron `PStep.of_caches`, on the model: a store that grew (`Kept.Grows`) and stays well
formed, written back, is a pure step (`ISpec.grow`). -/
private theorem PStep.of_grows_bt' {s : σ} {st' : Store} (hok : StateOK s) (hwf' : st'.WF)
    (hg : Kept.Grows (IndCtx.store s) st') : PStep s (IndCtx.setStore s st') := by
  have e := (hI (σ := σ)).store_set s st'
  refine ⟨⟨?_, ?_⟩, ?_, fun P env V hk => (hI (σ := σ)).grow hk hg hwf'⟩
  · rw [e]; exact hwf'
  · rw [e]; exact hg.ext.ctx.trans hok.ctx
  · rw [e]; exact hg.ext

/-- `getStore`, as a run. -/
private theorem getStore_run_bt' {s s' : σ} {st : Store}
    (h : (getStore : AM σ Store) s = .ok (st, s')) : st = IndCtx.store s ∧ s' = s := by
  have he : ((IndCtx.store s, s) : Store × σ) = (st, s') := Except.ok.inj h
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

/-- `intern`, as a run. -/
private theorem intern_run_bt' {v : Node} {s s' : σ} {h : Handle}
    (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    ∃ st', (IndCtx.store s).intern v = some (h, st') ∧ s' = IndCtx.setStore s st' := by
  unfold intern at hrun
  obtain ⟨st, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := getStore_run_bt' h1
  cases hf : (IndCtx.store s₁).intern v with
  | none => rw [hf] at h2; exact absurd h2 (fun hc => AM.fail_ok hc)
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [hf] at h2
    obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
    have e3 := AM.modify_ok h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    exact ⟨st', rfl, e3⟩

/-- An `intern` of a node whose children decode is a pure step that leaves the node at the answer. -/
private theorem intern_pstep_bt' {v : Node} {s s' : σ} {h : Handle} (hok : StateOK s)
    (hk : (IndCtx.store s).KidsOK v) (hrun : (intern v : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s).intern v = some (h, IndCtx.store s') := by
  obtain ⟨st', hi, rfl⟩ := intern_run_bt' hrun
  have hg := Kept.intern_grows hok.wf hk hi
  obtain ⟨hwf', -, -, -⟩ := intern_spec hok.wf hk hi
  refine ⟨PStep.of_grows_bt' hok hwf' hg, ?_⟩
  rw [(hI (σ := σ)).store_set]; exact hi

/-- `internS`, as a pure step. -/
private theorem internS_run_bt' {s s' : σ} {x : String} {h : Handle} (hok : StateOK s)
    (hrun : (internS x : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeS (IndCtx.store s') h = some x := by
  obtain ⟨p, hi⟩ := intern_pstep_bt' (v := .s x) hok trivial hrun
  exact ⟨p, (internS_spec hok.wf hi).2.2⟩

/-- The anonymous name, interned. -/
private theorem internNAnon_run_bt' {s s' : σ} {h : Handle} (hok : StateOK s)
    (hrun : (internNNode NodeN.anonymous : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some .anonymous := by
  obtain ⟨p, hi⟩ := intern_pstep_bt' (v := .n .anonymous) hok trivial hrun
  exact ⟨p, (mkNAnon_spec hok.wf hi).2.2⟩

/-- A `str` name node, interned. -/
private theorem internNStr_run_bt' {s s' : σ} {p x h : Handle} {np : ConLeche.Name} {sx : String}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hx : Store.decodeS (IndCtx.store s) x = some sx)
    (hrun : (internNNode (.str p x) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (.str np sx) := by
  have hk : (IndCtx.store s).KidsOK (.n (.str p x)) := by
    simp only [Store.KidsOK, hp, hx, Option.isSome_some, and_self]
  obtain ⟨q, hi⟩ := intern_pstep_bt' hok hk hrun
  exact ⟨q, (mkNStr_spec hok.wf hp hx hi).2.2⟩

/-- A `num` name node, interned. -/
private theorem internNNum_run_bt' {s s' : σ} {p h : Handle} {k : Nat} {np : ConLeche.Name}
    (hok : StateOK s) (hp : Store.decodeN (IndCtx.store s) p = some np)
    (hrun : (internNNode (.num p k) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some (.num np k) := by
  have hk : (IndCtx.store s).KidsOK (.n (.num p k)) := by
    simp only [Store.KidsOK, hp, Option.isSome_some]
  obtain ⟨q, hi⟩ := intern_pstep_bt' hok hk hrun
  exact ⟨q, (mkNNum_spec hok.wf hp hi).2.2⟩

private theorem internName_run_bt' : ∀ (n : ConLeche.Name) {s s' : σ} {h : Handle}, StateOK s →
    (internName n : AM σ Handle) s = .ok (h, s') →
    PStep s s' ∧ Store.decodeN (IndCtx.store s') h = some n
  | .anonymous, s, s', h, hok, hrun => by
    simp only [internName] at hrun
    exact internNAnon_run_bt' hok hrun
  | .str pre x, s, s', h, hok, hrun => by
    simp only [internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_bt' pre hok h1
    obtain ⟨sh, s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨p2, hs⟩ := internS_run_bt' p1.ok h3
    obtain ⟨p3, hd⟩ := internNStr_run_bt' p2.ok (decodeN_ext p2.ext hp) hs h4
    exact ⟨(p1.trans p2).trans p3, hd⟩
  | .num pre k, s, s', h, hok, hrun => by
    simp only [internName] at hrun
    obtain ⟨p, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨p1, hp⟩ := internName_run_bt' pre hok h1
    obtain ⟨p2, hd⟩ := internNNum_run_bt' p1.ok hp h2
    exact ⟨p1.trans p2, hd⟩

/-- The model's views keep their base table through every push of the block's check. -/
private theorem EnvV.push_base_bt' (fe : EnvV) (ci : CInfoH) : (fe.push ci).base = fe.base := rfl

private theorem EnvV.popTemp_base_bt' (fe : EnvV) (n : Handle) (prev : Option CInfoH) :
    (fe.popTemp n prev).base = fe.base := rfl

private theorem EnvV.setFlags_eq_bt' (fe : EnvV) (a b : Bool) : fe.setFlags a b = fe := rfl

private theorem consSumCtors_base_bt' (nP : Nat) (T : Handle) :
    ∀ (cs : List (CValH × Nat)) (fe : EnvV), (Ind.consSumCtors nP T cs fe).base = fe.base
  | [], fe => by simp only [Ind.consSumCtors]
  | c :: cs, fe => by
    simp only [Ind.consSumCtors]
    rw [consSumCtors_base_bt' nP T cs]; rfl

private theorem consBlockCtors_base_bt' (nP : Nat) :
    ∀ (css : List (Handle × List (CValH × Nat))) (fe : EnvV),
      (Ind.consBlockCtors nP css fe).base = fe.base
  | [], fe => by simp only [Ind.consBlockCtors]
  | (T, cs) :: rest, fe => by
    simp only [Ind.consBlockCtors]
    rw [consBlockCtors_base_bt' nP rest, consSumCtors_base_bt']

private theorem consBlockRecsBareTemp_base_bt' (p : Ind.BlockShape) :
    ∀ (m : Nat) (out : List (CValH × Ind.TargetMajor × List Handle)) (fe : EnvV)
      (prevs : List (Handle × Option CInfoH)),
      (Ind.consBlockRecsBareTemp p m out fe prevs).1.base = fe.base
  | _, [], fe, prevs => by simp only [Ind.consBlockRecsBareTemp]
  | m, (cv, _, _) :: out, fe, prevs => by
    simp only [Ind.consBlockRecsBareTemp]
    rw [consBlockRecsBareTemp_base_bt' p (m + 1) out]; rfl

private theorem foldr_popTemp_base_bt' :
    ∀ (news : List (Handle × Option CInfoH)) (fe : EnvV),
      (news.foldr (fun (x : Handle × Option CInfoH) acc => acc.popTemp x.1 x.2) fe).base = fe.base
  | [], fe => by simp only [List.foldr_nil]
  | x :: xs, fe => by
    simp only [List.foldr_cons]
    rw [EnvV.popTemp_base_bt', foldr_popTemp_base_bt' xs]

/-- con-ron `IFEnvOK.pushStored`, on the model: a denoting constant pushed onto the overlay. -/
private theorem EnvOKV.pushOvl_bt' {st : Store} (hwf : st.WF) {V : EnvV} {env : Env} (h : EnvOKV st V env)
    {c : CInfoH} {cP : ConstantInfo} (hc : st.decCI c = some cP) :
    EnvOKV st (V.pushOvl c) ⟨cP :: env.consts, env.tables⟩ where
  decode := by
    have hd := h.decode
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd ⊢
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd
    refine ⟨envb, henvb, cP :: os, ?_, rfl⟩
    simp only [EnvV.pushOvl, List.mapM_cons, hc, hos, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
  find := by
    intro n N hN
    have hname := EnvGrow.decCI_name hc
    simp only [EnvV.findV, EnvV.pushOvl, List.find?_cons, Env.find?]
    by_cases hcn : c.cv.name = n
    · subst hcn
      have hNe : cP.name = N := by rw [hname] at hN; exact Option.some.inj hN
      simp only [beq_self_eq_true, Option.bind_some, hc, hNe]
    · have hb : (c.cv.name == n) = false := by simpa using hcn
      have hNe : (cP.name == N) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he; subst he
        exact hcn (decodeN_inj hwf hname hN)
      rw [hb, hNe]
      have hf := h.find n N hN
      simp only [EnvV.findV, Env.find?] at hf
      exact hf
  wk := h.wk

/-- `IFEnvOK` across a push of a denoting constant (con-ron `IFEnvOK.pushStored`). -/
private theorem IFEnvOK.push_bt' {s : σ} (hst : StateOK s) {env : Env} {fe : EnvV} (h : IFEnvOK env fe s)
    {c : CInfoH} {cP : ConstantInfo} (hc : (IndCtx.store s).decCI c = some cP) :
    IFEnvOK ⟨cP :: env.consts, env.tables⟩ (fe.push c) s := by
  obtain ⟨P, env₀, fe₀, hk, hb⟩ := h.kok
  exact ⟨EnvOKV.pushOvl_bt' hst.wf h.view hc, ⟨P, env₀, fe₀, hk, hb⟩⟩

/-- con-ron `TablesStored.cons`: consing a constant keeps every stored table's structure found. -/
private theorem TablesStored.cons_bt' {env : Env} (h : TablesStored env) (c : ConstantInfo) :
    TablesStored ⟨c :: env.consts, env.tables⟩ := by
  intro pt hpt
  have h1 := h pt hpt
  simp only [Env.find?, List.find?_cons] at h1 ⊢
  split
  · rfl
  · exact h1

/-- `TablesStored` off `EnvWF` (con-leche's `TableWF`'s first clause). -/
private theorem TablesStored.of_wf_bt' {env : Env} (h : EnvWF env) : TablesStored env :=
  fun pt hpt => (h.tables pt hpt).1

private theorem ovl_find_bind_bt' {st : Store} (hwf : st.WF) {n : Handle} {N : ConLeche.Name}
    (hN : st.decodeN n = some N) : ∀ {cs : List CInfoH} {os : List ConstantInfo},
    cs.mapM st.decCI = some os →
    (cs.find? (fun c => c.cv.name == n)).bind st.decCI = os.find? (·.name == N)
  | [], os, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rw [List.find?_nil, List.find?_nil]; rfl
  | c :: cs, os, h => by
    obtain ⟨ci, os', rfl, hc, hcs⟩ := mapM_option_cons_inv h
    have hb : (c.cv.name == n) = (ci.name == N) := (beq_decodeN hwf (EnvGrow.decCI_name hc) hN).symm
    simp only [List.find?_cons, hb]
    cases ci.name == N with
    | true => simp [hc]
    | false => exact ovl_find_bind_bt' hwf hN hcs

private theorem EnvOKV.of_base_bt' {st : Store} {V : EnvV} {P env : Env} (hwf : st.WF)
    (hb : EnvOK st V.base P) (hd : V.decode st = some env) (hwk : WkOK st V.wk) :
    EnvOKV st V env where
  decode := hd
  wk := hwk
  find := by
    intro n N hN
    have hd' := hd
    simp only [EnvV.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd'
    obtain ⟨envb, henvb, os, hos, rfl⟩ := hd'
    rw [hb.decode] at henvb
    cases henvb
    have hov := ovl_find_bind_bt' hwf hN hos
    unfold EnvV.findV
    simp only [Env.find?, List.find?_append]
    cases hf : V.ovl.find? (fun c => c.cv.name == n) with
    | some c =>
      rw [hf] at hov
      simp only at hov ⊢
      rw [← hov]
      have hsome := EnvGrow.mapM_some_isSome hos (List.mem_of_find?_eq_some hf)
      cases hci : st.decCI c with
      | none => rw [hci] at hsome; exact absurd hsome (by simp)
      | some ci => simp [hci]
    | none =>
      rw [hf] at hov
      simp only [Option.bind_none] at hov
      rw [← hov]
      have := hb.find n N hN
      simp only [Env.find?] at this
      simpa using this

/-- **`EnvOKV` along a store's growth**, given the core's invariant at the new state at a view of
the same table (the model's name words may move; the table's `EnvOK` pins its lookups). -/
private theorem EnvOKV.mono_kok_bt' {st : Store} {s' : σ} {fe : EnvV} {env : Env} (h : EnvOKV st fe env)
    (hok : StateOK s') (hx : Store.Ext st (IndCtx.store s'))
    {P env₀ : Env} {fe₀ : EnvV} (hk : KOK P env₀ fe₀ s') (hb : fe₀.base = fe.base) :
    EnvOKV (IndCtx.store s') fe env :=
  EnvOKV.of_base_bt' hok.wf (hb ▸ (hI (σ := σ)).base hk) (EnvV.decode_ext hx h.decode)
    (fun k => decodeN_ext hx (h.wk k))

/-- `EnvRel` along a store's growth, at the core's invariant at the new state (`EnvOKV.mono_kok_bt'`). -/
private theorem EnvRel.mono_kok_bt' {env : Env} {st : Store} {s' : σ} {fe : EnvV} (h : EnvRel Pf env fe st)
    (hok : StateOK s') (hx : Store.Ext st (IndCtx.store s'))
    {P env₀ : Env} {fe₀ : EnvV} (hk : KOK P env₀ fe₀ s') (hb : fe₀.base = fe.base) :
    EnvRel Pf env fe (IndCtx.store s') :=
  ⟨EnvOKV.mono_kok_bt' h.ienv hok hx hk hb, h.ext⟩

/-- `IFEnvOK` of an `EnvRel` at a state where the core's invariant holds at a view of the same table. -/
private theorem IFEnvOK.of_rel_bt' {env : Env} {s : σ} {fe : EnvV} (h : EnvRel Pf env fe (IndCtx.store s))
    {P env₀ : Env} {fe₀ : EnvV} (hk : KOK P env₀ fe₀ s) (hb : fe₀.base = fe.base) :
    IFEnvOK env fe s :=
  ⟨h.ienv, ⟨P, env₀, fe₀, hk, hb⟩⟩

/-- `IFEnvOK` along a pure step (its own invariant carries it). -/
private theorem IFEnvOK.mono_bt' {env : Env} {s s' : σ} {fe : EnvV} (h : IFEnvOK env fe s) (p : PStep s s') :
    IFEnvOK env fe s' := by
  obtain ⟨P, env₀, fe₀, hk, hb⟩ := h.kok
  have hk' := p.kok P env₀ fe₀ hk
  exact ⟨EnvOKV.mono_kok_bt' h.view p.ok p.ext hk' hb, ⟨P, env₀, fe₀, hk', hb⟩⟩

/-! ## `checkStructProjTable` keeps the store -/

/-- **The projection table's checks keep the store** (`Ind.checkStructProjTable`): the four
scoping walks over the bodies only read it (the constants' walk interns well-known names only,
already in the store by `EnvOKV.wk`), and the two gates are lookups. -/
private theorem checkStructProjTable_store_bt' {fe : EnvV} {env : Env} {t : ProjTableH} {tP : ProjTable}
    {s s' : σ} {u : Unit}
    (hok : StateOK s) (ht : Store.decPT (IndCtx.store s) t = some tP)
    (hV : EnvOKV (IndCtx.store s) fe env)
    (hrun : Ind.checkStructProjTable t fe s = .ok (u, s')) :
    IndCtx.store s' = IndCtx.store s :=
  (checkStructProjTable_run_store hok ht hV hrun).2.1

namespace BT

/-! ## The name-nodup guard -/

theorem name_nodup_iff : ∀ (ns : List ConLeche.Name), ConLeche.Name.nodup ns = true ↔ ns.Nodup
  | [] => by simp [ConLeche.Name.nodup]
  | n :: ns => by
    simp only [ConLeche.Name.nodup, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons,
      name_nodup_iff ns]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hm => ?_, h2⟩
      have : ns.contains n = true := List.contains_iff_mem.mpr hm
      rw [this] at h1; exact nomatch h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases hc : ns.contains n with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) h1

/-! ## The generated family, pushed in place and popped -/

theorem consBlockRecsTemp_ok {s : σ} (hst : StateOK s) :
    ∀ (L : List CInfoH) (LP : List ConstantInfo) (fe : EnvV) (env : Env)
      (prevs : List (Handle × Option CInfoH)),
      denoteCIList (IndCtx.store s) L = some LP → IFEnvOK env fe s → TblGate fe →
      TablesStored env →
      IFEnvOK ⟨LP.reverse ++ env.consts, env.tables⟩
        (Ind.consBlockRecsTemp L fe prevs).1 s
  | [], LP, fe, env, prevs, hL, hie, _, _ => by
    simp only [denoteCIList, Option.some.injEq] at hL
    subst hL
    exact hie
  | ci :: L, LP, fe, env, prevs, hL, hie, hg, hts => by
    simp only [denoteCIList] at hL
    cases hc : Store.decCI (IndCtx.store s) ci with
    | none => rw [hc] at hL; simp at hL
    | some c =>
    cases hr : denoteCIList (IndCtx.store s) L with
    | none => rw [hc, hr] at hL; simp at hL
    | some LP' =>
    rw [hc, hr] at hL
    obtain rfl := (Option.some.inj hL).symm
    simp only [Ind.consBlockRecsTemp]
    have h := consBlockRecsTemp_ok hst L LP' (fe.push ci) ⟨c :: env.consts, env.tables⟩
      (prevs ++ [(ci.name, none)]) hr
      (IFEnvOK.push_bt' hst hie hc) trivial (TablesStored.cons_bt' hts c)
    simpa [List.reverse_cons, List.append_assoc] using h

theorem consBlockRecsTemp_pop :
    ∀ (L : List CInfoH) (fe : EnvV) (prevs : List (Handle × Option CInfoH)),
      ∃ news, (Ind.consBlockRecsTemp L fe prevs).2 = prevs ++ news ∧
        GR.FEq (news.foldr (fun (x : Handle × Option CInfoH) acc =>
          acc.popTemp x.1 x.2) (Ind.consBlockRecsTemp L fe prevs).1) fe
  | [], fe, prevs => ⟨[], by simp [Ind.consBlockRecsTemp], GR.FEq.refl _⟩
  | ci :: L, fe, prevs => by
    simp only [Ind.consBlockRecsTemp]
    obtain ⟨news, hn, hf⟩ := consBlockRecsTemp_pop L (fe.push ci)
      (prevs ++ [(ci.name, none)])
    refine ⟨(ci.name, none) :: news, by rw [hn]; simp, ?_⟩
    simp only [List.foldr_cons]
    exact (hf.popTemp _ _).trans (GR.popTemp_push fe ci none)

theorem consBlockRecsBareTemp_ok {s : σ} (hst : StateOK s) (p : Ind.BlockShape)
    (pP : ConLeche.BlockShape) (hsh : dShape (IndCtx.store s) p = some pP) :
    ∀ (out : List (CValH × Ind.TargetMajor × List Handle))
      (outP : List (ConstantVal × ConLeche.TargetMajor × List Expr)) (m : Nat) (fe : EnvV)
      (env : Env) (prevs : List (Handle × Option CInfoH)),
      out.mapM (dRecOut (IndCtx.store s)) = some outP → IFEnvOK env fe s → TblGate fe →
      TablesStored env →
      IFEnvOK (consBlockRecsBare pP m (outP.map fun t => (t.1, t.2.1.nIdx)) env)
        (Ind.consBlockRecsBareTemp p m out fe prevs).1 s
  | [], outP, _, _, _, _, hout, hie, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hout
    subst hout
    exact hie
  | (cv, M, rhss) :: out, outP, m, fe, env, prevs, hout, hie, hg, hts => by
    obtain ⟨tP, outP', rfl, ht, hout'⟩ := mapM_option_cons_inv hout
    obtain ⟨hcv, -, -⟩ := RC.dRecOut_inv ht
    obtain ⟨hmI, hrP⟩ := RC.recAt_eq hsh m
    have hci : Store.decCI (IndCtx.store s)
        (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []) =
        some (.recInfo tP.1 (pP.majorIdxAt m) (pP.rulePrefixAt m) false []) := by
      simp only [Store.decCI, hcv, hmI, hrP, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some]
    simp only [Ind.consBlockRecsBareTemp, List.map_cons, consBlockRecsBare]
    exact consBlockRecsBareTemp_ok hst p pP hsh out outP' (m + 1) _ _ _ hout'
      (IFEnvOK.push_bt' hst hie hci) trivial (TablesStored.cons_bt' hts _)

theorem consBlockRecsBareTemp_pop (p : Ind.BlockShape) :
    ∀ (m : Nat) (out : List (CValH × Ind.TargetMajor × List Handle)) (fe : EnvV)
      (prevs : List (Handle × Option CInfoH)),
      ∃ news, (Ind.consBlockRecsBareTemp p m out fe prevs).2 = prevs ++ news ∧
        GR.FEq (news.foldr (fun (x : Handle × Option CInfoH) acc =>
          acc.popTemp x.1 x.2) (Ind.consBlockRecsBareTemp p m out fe prevs).1) fe
  | _, [], fe, prevs => ⟨[], by simp [Ind.consBlockRecsBareTemp], GR.FEq.refl _⟩
  | m, (cv, _, _) :: out, fe, prevs => by
    simp only [Ind.consBlockRecsBareTemp]
    obtain ⟨news, hn, hf⟩ := consBlockRecsBareTemp_pop p (m + 1) out
      (fe.push (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []))
      (prevs ++ [(cv.name, none)])
    refine ⟨(cv.name, none) :: news, by rw [hn]; simp, ?_⟩
    simp only [List.foldr_cons]
    exact (hf.popTemp _ _).trans
      (GR.popTemp_push fe (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m) false []) none)

theorem EnvRel.feq {env : Env} {a b : EnvV} {st : Store} (h : GR.FEq a b)
    (hb : EnvRel Pf env b st) (hfa : FlagsOK a) : EnvRel Pf env a st := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨ab, ao, aw⟩ := a
  obtain ⟨bb, bo, bw⟩ := b
  simp only at h1 h2 h3
  subst h1 h2 h3
  exact hb

/-! ## The pass's helpers -/

theorem blockNestCtx_params_scoped {pP : ConLeche.BlockShape}
    {find? : ConLeche.Name → Option ConstantInfo} {v : ConLeche.NestCtx × List Expr}
    (hT : ∀ cv ∈ pP.formers, Expr.WScoped 0 cv.type)
    (h : FOk (ConLeche.blockNestCtx (m := CheckM) pP find?) v) :
    ∀ x ∈ v.1.params, Expr.WScoped pP.nP x := by
  have hF := h
  obtain ⟨ctx, holes⟩ := v
  obtain ⟨cv0, fvs, rest, h0, hop, rfl, -⟩ := ConLeche.blockNestCtx_inv hF
  intro x hx
  have := (ConLeche.openPisAtFvars_WScoped pP.nP cv0.type 0 hop
    (hT cv0 (List.mem_of_mem_head? h0))).1 x hx
  simpa using this

theorem dState_ctorNfs {st : Store} {ns : Ind.NestState} {nsP : ConLeche.NestState}
    (h : dState st ns = some nsP) :
    ns.ctorNfs.toList.mapM (dCtorNf st) = some nsP.ctorNfs.toList := by
  simp only [dState, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, rfl⟩ := h
  simpa using h3

theorem nestOutKinds_denote {st : Store} :
    ∀ {outs : List (List (List Ind.NestFieldKind × Handle))}
      {outsP : List (List (List ConLeche.NestFieldKind × Expr))},
      dOutss st outs = some outsP →
      (Ind.nestOutKinds outs).map (·.map (·.map kindOf)) = ConLeche.nestOutKinds outsP
  | [], _, h => by
    simp only [dOutss, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [Ind.nestOutKinds, ConLeche.nestOutKinds, List.map_nil]
  | os :: oss, _, h => by
    simp only [dOutss] at h
    obtain ⟨osP, ossP, rfl, hos, hoss⟩ := mapM_option_cons_inv h
    have ih := nestOutKinds_denote (st := st) (outs := oss) hoss
    simp only [Ind.nestOutKinds, ConLeche.nestOutKinds, List.map_cons, List.map_map] at ih ⊢
    refine List.cons_eq_cons.mpr ⟨?_, ih⟩
    clear ih hoss h
    induction os generalizing osP with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hos
      subst hos; simp only [List.map_nil]
    | cons o os ih =>
      obtain ⟨oP, osP', rfl, ho, hos'⟩ := mapM_option_cons_inv hos
      simp only [dOut, Option.map_eq_some_iff] at ho
      obtain ⟨e, -, rfl⟩ := ho
      simp only [List.map_cons, Function.comp_apply, ih osP' hos']

theorem dShape_members {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    {ms : List Ind.MemberShape} {msP : List ConLeche.MemberShape}
    (hp : dShape st p = some pP) (hms : ms.mapM (dMember st) = some msP) :
    dShape st { p with members := ms } = some { pP with members := msP } := by
  obtain ⟨-, hrecs, hnP, hel, hrs, hl, hip⟩ := dShape_inv hp
  have hfl := dShape_flags hp
  obtain ⟨m, r, n, e, s, l, i, f⟩ := pP
  simp only at hrecs hnP hel hrs hl hip hfl
  simp only [dShape, hms, hrecs, hel, hrs, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, hnP, hl, hip, hfl]

end BT

open BT

/-! ## The pass's record, denoted -/

def dPass (st : Store) (env₁ : Env) (q : Ind.BlockPass) :
    Option (ConLeche.BlockPass Env) := do
  let p ← dShape st q.p
  let params ← denoteEList st q.params
  let rd ← dClassRead st q.rd
  let cls ← q.cls.mapM (dMajor st)
  let tbl ← q.tbl.mapM (dCtorNf st)
  pure ⟨env₁, p, q.kinds.map (·.map (·.map kindOf)), params, rd, cls, tbl.toArray⟩

theorem dPass_inv {st : Store} {env₁ : Env} {q : Ind.BlockPass}
    {qP : ConLeche.BlockPass Env} (h : dPass st env₁ q = some qP) :
    qP.env₁ = env₁ ∧ dShape st q.p = some qP.p ∧
      qP.kinds = q.kinds.map (·.map (·.map kindOf)) ∧
      denoteEList st q.params = some qP.params ∧
      dClassRead st q.rd = some qP.rd ∧ q.cls.mapM (dMajor st) = some qP.cls ∧
      q.tbl.mapM (dCtorNf st) = some qP.tbl.toList := by
  simp only [dPass, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, rfl⟩ := h
  exact ⟨rfl, h1, rfl, h2, h3, h4, by simpa using h5⟩

theorem dPass_mk {st : Store} {env₁ : Env} {q : Ind.BlockPass}
    {p : ConLeche.BlockShape} {params : List Expr} {rd : ConLeche.ClassRead}
    {cls : List ConLeche.TargetMajor} {tbl : List ConLeche.NestCtorNf}
    (h1 : dShape st q.p = some p) (h2 : denoteEList st q.params = some params)
    (h3 : dClassRead st q.rd = some rd) (h4 : q.cls.mapM (dMajor st) = some cls)
    (h5 : q.tbl.mapM (dCtorNf st) = some tbl) :
    dPass st env₁ q = some ⟨env₁, p, q.kinds.map (·.map (·.map kindOf)), params, rd, cls,
      tbl.toArray⟩ := by
  simp only [dPass, h1, h2, h3, h4, h5, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-! ## The projection tables -/

theorem dPass_ext {st st' : Store} {env₁ : Env} {q : Ind.BlockPass}
    {qP : ConLeche.BlockPass Env} (hx : Store.Ext st st') (h : dPass st env₁ q = some qP) :
    dPass st' env₁ q = some qP := by
  obtain ⟨he, hsh, hkd, hpa, hrd, hcl, htb⟩ := dPass_inv h
  rw [dPass_mk (dShape_ext hx _ _ hsh) (denoteEList_ext_bt' hx _ _ hpa) (dClassRead_ext hx _ _ hrd)
    (dMajor_ext.list hx _ _ hcl) (dCtorNf_ext.list hx _ _ htb)]
  obtain ⟨e, p, k, pa, rd, cl, tb⟩ := qP
  simp only at he hkd ⊢
  subst he hkd
  simp

theorem denoteProjTableList_ext {st st' : Store} (hx : Store.Ext st st') :
    ∀ {Q : List ProjTableH} {QP : List ProjTable},
      denoteProjTableList st Q = some QP →
      denoteProjTableList st' Q = some QP
  | [], _, h => h
  | t :: ts, QP, h => by
    simp only [denoteProjTableList] at h ⊢
    split at h
    · rename_i x xs hx1 hx2
      rw [decPT_ext hx hx1, denoteProjTableList_ext hx hx2]
      exact h
    · exact nomatch h

theorem checkBlockTables_spec (fe : EnvV) (env : Env) :
    ∀ (Q : List ProjTableH) (QP : List ProjTable) (s₀ s' : σ) (r : Unit),
      StateOK s₀ → IFEnvOKS env fe (IndCtx.store s₀) →
      denoteProjTableList (IndCtx.store s₀) Q = some QP →
      Ind.checkBlockTables fe Q s₀ = .ok (r, s') →
      PStep s₀ s' ∧ FOk (ConLeche.checkBlockTables (m := CheckM) env QP) ()
  | [], QP, s₀, s', r, hok, _, hQ, hrun => by
    simp only [denoteProjTableList, Option.some.injEq] at hQ
    subst hQ
    simp only [Ind.checkBlockTables] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, by simp only [ConLeche.checkBlockTables]; exact FOk.pure ()⟩
  | t :: ts, QP, s₀, s', r, hok, hie, hQ, hrun => by
    simp only [denoteProjTableList] at hQ
    split at hQ
    · rename_i tP tsP ht hts
      obtain rfl := (Option.some.inj hQ).symm
      simp only [Ind.checkBlockTables] at hrun
      simp only [ConLeche.checkBlockTables]
      obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
      have hst1 := checkStructProjTable_store_bt' hok ht hie k1
      obtain ⟨p1, hF1⟩ := checkStructProjTable_runF fe env t tP s₀ s₁ u hok
        ⟨ht, hie⟩ k1
      obtain ⟨p2, hF2⟩ := checkBlockTables_spec fe env ts tsP _ s' r p1.ok
        (by rw [hst1]; exact hie) (by rw [hst1]; exact hts) z1
      exact ⟨p1.trans p2, FOk.seq hF1 hF2⟩
    · exact nomatch hQ

/-! ## The checks after the pass -/

theorem dShape_setIsProp {st : Store} {p : Ind.BlockShape} {pP : ConLeche.BlockShape}
    (b : Bool) (h : dShape st p = some pP) :
    dShape st { p with isProp := b } = some { pP with isProp := b } := by
  simp only [dShape] at h ⊢
  cases h1 : p.members.mapM (dMember st) with
  | none => rw [h1] at h; exact nomatch h
  | some ms =>
  cases h2 : p.recs.mapM (dRec st) with
  | none => rw [h1, h2] at h; exact nomatch h
  | some rs =>
  cases h3 : Store.decodeN st p.elim with
  | none => rw [h1, h2, h3] at h; exact nomatch h
  | some el =>
  cases h4 : Store.decodeL st p.resSort with
  | none => rw [h1, h2, h3, h4] at h; exact nomatch h
  | some so =>
  rw [h1, h2, h3, h4] at h
  obtain rfl := (Option.some.inj h).symm
  rfl

theorem dMajor_noCtors {st : Store} {m : Ind.TargetMajor} {mP : ConLeche.TargetMajor}
    (h : dMajor st m = some mP) :
    dMajor st { m with ctors := [] } = some { mP with ctors := [] } := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩ := dMajor_inv h
  simp only [dMajor, h1, h2, h3, h8, h9, dCtors, List.mapM_nil, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, h4, h5, h7]

theorem ruleOutAll_denote {st : Store} :
    ∀ (out : List (CValH × Ind.TargetMajor × List Handle))
      (outP : List (ConstantVal × ConLeche.TargetMajor × List Expr)),
      out.mapM (dRecOut st) = some outP →
      (Ind.ruleOutAll out).mapM (dRecOut st) =
        some (outP.map fun g => (g.1, { g.2.1 with ctors := [] }, []))
  | [], outP, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp only [Ind.ruleOutAll, List.map_nil, List.mapM_nil, Option.pure_def]
  | g :: gs, outP, h => by
    obtain ⟨gP, gsP, rfl, hg, hgs⟩ := mapM_option_cons_inv h
    have ih := ruleOutAll_denote gs gsP hgs
    simp only [Ind.ruleOutAll, List.map_cons] at ih ⊢
    simp only [dRecOut] at hg
    cases h1 : Store.decCV st g.1 with
    | none => rw [h1] at hg; exact nomatch hg
    | some cv =>
    cases h2 : dMajor st g.2.1 with
    | none => rw [h1, h2] at hg; exact nomatch hg
    | some M =>
    cases h3 : denoteEList st g.2.2 with
    | none => rw [h1, h2, h3] at hg; exact nomatch hg
    | some rh =>
    rw [h1, h2, h3] at hg
    obtain rfl := (Option.some.inj hg).symm
    simp only [List.mapM_cons, dRecOut, h1, dMajor_noCtors h2, denoteEList, ih,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- The rule-less recursors consed onto an extension of the prefix, each fresh in the prefix, keep
the extension (`Kept.EnvExtT` across a cons of a fresh constant). -/
private theorem EnvExt.cons_bt' {P env : Env} (h : Kept.EnvExtT P env) {c : ConstantInfo}
    (hc : P.find? c.name = none) : Kept.EnvExtT P ⟨c :: env.consts, env.tables⟩ := by
  refine ⟨fun n ci hf => ?_, fun T hT => ?_, h.facts⟩
  · have h1 := h.find n ci hf
    rw [Env.find?_cons]
    split
    · next heq => rw [heq, hf] at hc; exact nomatch hc
    · exact h1
  · have hne : ¬ c.name = T := fun heq => by rw [heq] at hc; rw [hc] at hT; exact nomatch hT
    have hfT : Env.find? ⟨c :: env.consts, env.tables⟩ T = env.find? T := by
      rw [Env.find?_cons, if_neg hne]
    rw [← h.table T hT]
    unfold Env.findTable?
    rw [hfT]

private theorem envExt_consBlockRecsBare_bt' (pP : ConLeche.BlockShape) {P : Env} :
    ∀ (m : Nat) (L : List (ConstantVal × Nat)) (env : Env),
      Kept.EnvExtT P env → (∀ t ∈ L, P.find? t.1.name = none) →
      Kept.EnvExtT P (consBlockRecsBare pP m L env)
  | _, [], env, h, _ => by simp only [consBlockRecsBare]; exact h
  | m, (cv, k) :: rest, env, h, hf => by
    simp only [consBlockRecsBare]
    exact envExt_consBlockRecsBare_bt' pP (m + 1) rest _
      (EnvExt.cons_bt' h (c := .recInfo cv (pP.majorIdxAt m) (pP.rulePrefixAt m) false [])
        (hf (cv, k) List.mem_cons_self))
      (fun t ht => hf t (List.mem_cons_of_mem _ ht))

private theorem bumpN_step_bt' {s s' : σ} {n : Nat} {u : Unit} (h : StateOK s)
    (hr : (bumpLGenN n : AM σ Unit) s = .ok (u, s')) :
    s' = Nat.repeat IndCtx.bumpGen n s ∧ PStep s s' ∧ IndCtx.store s' = IndCtx.store s := by
  have e : s' = Nat.repeat IndCtx.bumpGen n s := AM.modify_ok hr
  subst e
  exact ⟨rfl, PStep.bumpN h _, store_bumpN _ _⟩

private theorem readOK_bump_bt' {P env : Env} {fe : EnvV} {s s' : σ} (h : ReadOK P env fe s)
    (q : PStep s s') (e : IndCtx.store s' = IndCtx.store s) : ReadOK P env fe s' :=
  ⟨q.ok, by rw [e]; exact h.ienv, h.ext, q.kok _ _ _ h.kok⟩

private theorem kok_bumpN_bt' {P env : Env} {V : EnvV} {s : σ} (hk : KOK P env V s) :
    ∀ (n : Nat), KOK P env V (Nat.repeat IndCtx.bumpGen n s)
  | 0 => hk
  | n + 1 => (hI (σ := σ)).bump (kok_bumpN_bt' hk n)

private theorem kok_move_bumpN_bt' {P env env' : Env} {V V' : EnvV} {s : σ} (n : Nat)
    (hk : KOK P env V s) (hx : Kept.EnvExtT P env) (hx' : Kept.EnvExtT P env') (hb : V'.base = V.base)
    (hv : EnvOKV (IndCtx.store s) V' env') (hr : PhaseEnv env') (h0 : n = 0 → KOK P env' V' s) :
    KOK P env' V' (Nat.repeat IndCtx.bumpGen n s) := by
  match n with
  | 0 => exact h0 rfl
  | m + 1 =>
    exact (hI (σ := σ)).kept (kok_bumpN_bt' hk m) hx hx' hb (by rw [store_bumpN]; exact hv) hr

private theorem foldl_ctorCount_le_bt' :
    ∀ (css : List (Handle × List (CValH × Nat))) (a : Nat),
      a ≤ css.foldl (fun n g => n + g.2.length) a
  | [], _ => Nat.le_refl _
  | (_, cs) :: rest, a => by
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_add_right a cs.length) (foldl_ctorCount_le_bt' rest _)

private theorem consBlockCtors_zero_bt' (nP : Nat) :
    ∀ (css : List (Handle × List (CValH × Nat))) (a : Nat) (fe : EnvV),
      css.foldl (fun n g => n + g.2.length) a = a → Ind.consBlockCtors nP css fe = fe
  | [], _, _, _ => rfl
  | (T, cs) :: rest, a, fe, h => by
    simp only [List.foldl_cons] at h
    have hge := foldl_ctorCount_le_bt' rest (a + cs.length)
    rw [h] at hge
    have hz : cs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz
    simp only [Ind.consBlockCtors, Ind.consSumCtors]
    exact consBlockCtors_zero_bt' nP rest a fe (by simpa using h)

private theorem consSumCtors_ovl_le_bt' (nP : Nat) (T : Handle) :
    ∀ (cs : List (CValH × Nat)) (fe : EnvV),
      fe.ovl.length ≤ (Ind.consSumCtors nP T cs fe).ovl.length
  | [], _ => Nat.le_refl _
  | c :: cs, fe => by
    simp only [Ind.consSumCtors]
    refine Nat.le_trans ?_ (consSumCtors_ovl_le_bt' nP T cs _)
    simp only [EnvV.push, EnvV.pushOvl, List.length_cons]
    omega

private theorem consBlockCtors_ovl_le_bt' (nP : Nat) :
    ∀ (css : List (Handle × List (CValH × Nat))) (fe : EnvV),
      fe.ovl.length ≤ (Ind.consBlockCtors nP css fe).ovl.length
  | [], _ => Nat.le_refl _
  | (T, cs) :: rest, fe => by
    simp only [Ind.consBlockCtors]
    exact Nat.le_trans (consSumCtors_ovl_le_bt' nP T cs fe)
      (consBlockCtors_ovl_le_bt' nP rest _)

private theorem consBlockRecsBareTemp_prevs_bt' (p : Ind.BlockShape) :
    ∀ (m : Nat) (out : List (CValH × Ind.TargetMajor × List Handle)) (fe : EnvV)
      (prevs : List (Handle × Option CInfoH)),
      (Ind.consBlockRecsBareTemp p m out fe prevs).2.length = prevs.length + out.length
  | _, [], _, prevs => by simp only [Ind.consBlockRecsBareTemp, List.length_nil, Nat.add_zero]
  | m, (cv, _, _) :: rest, fe, prevs => by
    simp only [Ind.consBlockRecsBareTemp]
    rw [consBlockRecsBareTemp_prevs_bt' p (m + 1) rest _ (prevs ++ [(cv.name, none)])]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem consBlockRecsBareTemp_nil_bt' {p : Ind.BlockShape} {m : Nat}
    {out : List (CValH × Ind.TargetMajor × List Handle)} {fe : EnvV}
    (h : (Ind.consBlockRecsBareTemp p m out fe []).2.length = 0) :
    Ind.consBlockRecsBareTemp p m out fe [] = (fe, []) := by
  rw [consBlockRecsBareTemp_prevs_bt' p m out fe []] at h
  have : out = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
  subst this
  rfl

private theorem envOKV_unique_bt' {st : Store} {V : EnvV} {e₁ e₂ : Env}
    (h₁ : EnvOKV st V e₁) (h₂ : EnvOKV st V e₂) : e₁ = e₂ :=
  Option.some.inj (h₁.decode.symm.trans h₂.decode)

/-- `checkBlockTail_of`, with the core's invariant at the end (at a view of the formers' table):
what the route's frame `IndOut` needs back. -/
private theorem checkBlockTail_of_bt' {env₁ : Env} {q : Ind.BlockPass} {qP : ConLeche.BlockPass Env}
    {block : List CInfoH} {blockP : List ConstantInfo} {s s' : σ} {fe' : EnvV}
    {Q : List ProjTableH} {QP : List ProjTable}
    (henv₁ : EnvWF env₁) (hck : CheckOK Pf env₁ q.env1 s)
    (hq : dPass (IndCtx.store s) env₁ q = some qP)
    (hb : denoteCIList (IndCtx.store s) block = some blockP)
    (hT : ∀ cv ∈ qP.p.formers, Expr.WScoped 0 cv.type)
    (henv₂ : EnvWF (ConLeche.consBlockCtors qP.p.nP qP.p.ctorGroups env₁))
    (hfrC : ∀ g ∈ qP.p.ctorGroups, ∀ c ∈ g.2, Pf.find? c.1.name = none)
    (hteC : ∀ g ∈ qP.p.ctorGroups, ∀ c ∈ g.2, CtorReady env₁ qP.p.nP g.1 c)
    (hMs : ∀ M ∈ qP.cls, ConLeche.Cached.ClassMajScoped qP.p.nP M ∧ M.pfvs.length ≤ 2 ^ 29)
    (hQ : denoteProjTableList (IndCtx.store s) Q = some QP)
    (hrun : Ind.checkBlockTail .verified block q Q s = .ok (fe', s')) :
    InstStep s s' ∧ FOk (ConLeche.checkBlockTail (pureOps .verified) blockP qP QP) () ∧
      (∃ (env₀ : Env) (fe₀ : EnvV), KOK Pf env₀ fe₀ s' ∧ Kept.EnvExtT Pf env₀ ∧
        fe₀.base = q.env1.base) ∧
      q.env1.ovl.length ≤ fe'.ovl.length ∧
      ∀ E : Env, (∀ n, ((ConLeche.consBlockCtors qP.p.nP qP.p.ctorGroups env₁).find? n).isSome = true →
          (E.find? n).isSome = true) → (∀ rc ∈ qP.p.recs, (E.find? rc.cvR.name).isSome = true) →
        ∀ rc ∈ qP.p.recs, resolves E rc.cvR.type = true ∧ ∀ r ∈ rc.rules, resolves E r.rhs = true := by
  obtain ⟨he, hsh, hkd, hpa, hrd, hcl, htb⟩ := dPass_inv hq
  obtain ⟨env₁', pP, kindsP, paramsP, rdP, clsP, tblP⟩ := qP
  simp only at he hsh hkd hpa hrd hcl htb hT henv₂ hteC hMs
  subst env₁' hkd
  obtain ⟨hms, hrecs, hnP, -, -, -, -⟩ := dShape_inv hsh
  have hzT : ∀ ms ∈ pP.members, Expr.WScoped 0 ms.cvT.type :=
    fun ms hms => hT ms.cvT (List.mem_map_of_mem hms)
  simp only [Ind.checkBlockTail] at hrun
  obtain ⟨u0, sF, h01, h02⟩ := AM.bind_ok hrun
  obtain ⟨cF, hFF⟩ : CoreStep Pf env₁ q.env1 s sF ∧
      FOk (ConLeche.ofExcept (m := CheckM) (ConLeche.blockFlagsCheck pP (ConLeche.blockIsRec pP) clsP
        fun n => (env₁.findTable? n).isSome)) () := by
    unfold Ind.checkBlockFlags at h01
    cases hf : q.p.flags with
    | none =>
      rw [hf] at h01
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h01
      refine ⟨CoreStep.refl hck, ?_⟩
      have hfP : pP.flags = none := by rw [← dShape_flags hsh, hf]
      simp only [ConLeche.blockFlagsCheck, hfP, ConLeche.ofExcept]
      exact FOk.pure ()
    | some fl =>
      rw [hf] at h01
      obtain ⟨b, sa, ka, za⟩ := AM.bind_ok h01
      obtain ⟨pa, hb⟩ := blockIsRec_spec q.p pP s sa b hck.state hsh ka
      simp only [RV] at hb
      subst hb
      have hie0 : IFEnvOK env₁ q.env1 s :=
        ⟨(hI (σ := σ)).view hck.kok, ⟨Pf, env₁, q.env1, hck.kok, rfl⟩⟩
      obtain ⟨pb, hF⟩ := blockFlagsCheck_run pa.ok pa (IFEnvOK.mono_bt' hie0 pa)
        (dShape_ext pa.ext _ _ hsh) (dMajor_ext.list pa.ext _ _ hcl) za
      refine ⟨(pa.trans pb).toCore hck, ?_⟩
      rw [hF]
      exact FOk.pure ()
  have xF := cF.ext
  obtain ⟨u00, sB, h03, h04⟩ := AM.bind_ok h02
  obtain ⟨cB, hFB⟩ : CoreStep Pf env₁ q.env1 sF sB ∧
      FOk (ConLeche.checkBlockBound (pureOps .verified) env₁ pP) () := by
    have hbp := BlockShape.boundedProp_spec hsh
    unfold Ind.checkBlockBound at h03
    unfold ConLeche.checkBlockBound
    rw [← hbp]
    cases hbq : q.p.boundedProp with
    | false =>
      rw [hbq] at h03
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h03
      exact ⟨CoreStep.refl cF.ok, FOk.pure ()⟩
    | true =>
      rw [hbq] at h03
      simp only [↓reduceIte] at h03 ⊢
      obtain ⟨cb, _, -, hFb⟩ := checkBlockCtors_specF_b q.env1 q.env1 henv₁
        { q.p with isProp := false } { pP with isProp := false } env₁ rfl q.p.members pP.members hzT
        sF sB u00 cF.ok
        ⟨dShape_setIsProp false (dShape_ext xF _ _ hsh), dMember_ext.list xF _ _ hms,
          (hI (σ := σ)).view cF.ok.kok⟩ h03
      exact ⟨cb, hFb⟩
  have xB := cF.ext.trans cB.ext
  have hck' : CheckOK Pf env₁ q.env1 sB := cB.ok
  obtain ⟨u1, s₁, h1, h2⟩ := AM.bind_ok h04
  obtain ⟨c1, _, -, hisF⟩ := checkBlockIdxSorts_specF q.env1 henv₁ q.p pP
    q.p.members pP.members hzT sB s₁ u1 hck' ⟨dShape_ext xB _ _ hsh, dMember_ext.list xB _ _ hms⟩ h1
  have x1 := xB.trans c1.ext
  have hcss : q.p.ctorGroups.mapM (dGroup (IndCtx.store s₁)) = some pP.ctorGroups :=
    ctorGroups_denote (dShape_ext x1 _ _ hsh)
  obtain ⟨env₂, hrel₂, he₂⟩ := (consBlockCtors_spec_x c1.ok.state.wf q.p.nP q.p.ctorGroups
    pP.ctorGroups q.env1 env₁ hcss (EnvRel.ofCheck c1.ok) hfrC).denote
  rw [hnP] at hrel₂ h2 he₂
  rw [← he₂] at henv₂
  have hb₂ : (Ind.consBlockCtors pP.nP q.p.ctorGroups q.env1).base = q.env1.base :=
    consBlockCtors_base_bt' _ _ _
  generalize hfe₂ : Ind.consBlockCtors pP.nP q.p.ctorGroups q.env1 = fe₂ at h2 hrel₂ hb₂
  obtain ⟨_, s₁b, kbg1, h2⟩ := AM.bind_ok h2
  obtain ⟨ebump1, qbg1, ebg1⟩ := bumpN_step_bt' c1.ok.state kbg1
  subst ebump1
  obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨c2, i2, hs2⟩ := ReadOK.flush
    (⟨qbg1.ok, by rw [ebg1]; exact hrel₂.ienv, hrel₂.ext,
      kok_move_bumpN_bt' _ c1.ok.kok c1.ok.ext hrel₂.ext hb₂ hrel₂.ienv (by first | (rw [he₂]; exact phaseEnv_consBlockCtors _ _ ((hI (σ := σ)).recs c1.ok.kok) hteC) | (rw [← he₂]; exact phaseEnv_consBlockCtors _ _ ((hI (σ := σ)).recs c1.ok.kok) hteC))
        (fun h0 => by
          have hid : Ind.consBlockCtors pP.nP q.p.ctorGroups q.env1 = q.env1 :=
            consBlockCtors_zero_bt' _ _ _ _ h0
          rw [hfe₂] at hid
          subst hid
          rw [envOKV_unique_bt' hrel₂.ienv ((hI (σ := σ)).view c1.ok.kok)]
          exact c1.ok.kok)⟩ :
      ReadOK Pf _ fe₂ _) h3
  have x2 : Store.Ext (IndCtx.store s) (IndCtx.store s₂) := by rw [hs2, ebg1]; exact x1
  obtain ⟨⟨fe₂b, out⟩, s₃, h5, h6⟩ := AM.bind_ok h4
  simp only [Ind.checkBlockRec] at h5
  obtain ⟨c3, outP, ⟨hout, hfresh, hfeq, -, hresT, hresR⟩, hGRF⟩ := genRecCheck_spec fe₂ henv₂ trivial
    q.p pP _ q.params paramsP q.tbl tblP.toList q.rd rdP q.cls clsP block blockP (fun M hM => (hMs M hM).1) (fun M hM => (hMs M hM).2) hT s₂ s₃
    (fe₂b, out) c2
    ⟨dShape_ext x2 _ _ hsh, denoteEList_ext_bt' x2 _ _ hpa, dCtorNf_ext.list x2 _ _ htb,
      dClassRead_ext x2 _ _ hrd, dMajor_ext.list x2 _ _ hcl, denoteCIList_mono_bt' x2 _ _ hb⟩ h5
  rw [blockNestedBit_eq (dShape_ext x2 _ _ hsh)] at hGRF
  have x3 := c3.ext
  have x03 : Store.Ext (IndCtx.store s) (IndCtx.store s₃) := x2.trans x3
  dsimp only at h6
  obtain ⟨uK, sK, hK1, hK2⟩ := AM.bind_ok h6
  obtain ⟨hsK, hKF⟩ := streamKCheck_run q.p.recs pP.recs out outP s₃ sK uK
    (dShape_ext x03 _ _ hsh) (dRec_ext.list x03 _ _ hrecs) hout hK1
  subst sK
  have henvG : EnvWF (consBlockRecsBare pP 0 (outP.map fun t => (t.1, t.2.1.nIdx)) env₂) := by
    have hFR := hGRF
    exact ConLeche.Cached.genRecCheck_bareWF henv₂ hFR
  have hextG : Kept.EnvExtT Pf (consBlockRecsBare pP 0 (outP.map fun t => (t.1, t.2.1.nIdx)) env₂) := by
    refine envExt_consBlockRecsBare_bt' pP 0 _ env₂ hrel₂.ext (fun t ht => ?_)
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    have h0 := hfresh t' ht'
    cases hP : Pf.find? t'.1.name with
    | none => rfl
    | some ci => rw [hrel₂.ext.find _ ci hP] at h0; exact nomatch h0
  have hbb : fe₂b.base = fe₂.base := hfeq.1
  have hrel₂b : EnvRel Pf env₂ fe₂b (IndCtx.store s₃) := EnvRel.feq hfeq (EnvRel.ofCheck c3.ok) trivial
  have hienvG : IFEnvOK (consBlockRecsBare pP 0 (outP.map fun t => (t.1, t.2.1.nIdx)) env₂)
      (Ind.consBlockRecsBareTemp q.p 0 out fe₂b []).1 s₃ :=
    consBlockRecsBareTemp_ok c3.ok.state q.p pP (dShape_ext x03 _ _ hsh) out outP 0 fe₂b env₂
      [] hout (IFEnvOK.of_rel_bt' hrel₂b c3.ok.kok hbb.symm) trivial (TablesStored.of_wf_bt' henv₂)
  obtain ⟨news, hn, hpop⟩ := consBlockRecsBareTemp_pop q.p 0 out fe₂b []
  rw [List.nil_append] at hn
  have hbB : (Ind.consBlockRecsBareTemp q.p 0 out fe₂b []).1.base = fe₂b.base :=
    consBlockRecsBareTemp_base_bt' _ _ _ _ _
  obtain ⟨_, s₃b, kbg2, hK2⟩ := AM.bind_ok hK2
  obtain ⟨ebump2, qbg2, ebg2⟩ := bumpN_step_bt' c3.ok.state kbg2
  subst ebump2
  obtain ⟨u5, s₅, h9, h10⟩ := AM.bind_ok hK2
  obtain ⟨c5, i5, hs5⟩ := ReadOK.flush
    (⟨qbg2.ok, by rw [ebg2]; exact hienvG.view, hextG,
      kok_move_bumpN_bt' _ c3.ok.kok c3.ok.ext hextG (by rw [hbB, hbb]) hienvG.view
        (phaseEnv_consBlockRecsBare pP _ 0 ((hI (σ := σ)).recs c3.ok.kok) (fun t ht => by
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
          exact ConLeche.Cached.genRecCheck_out_unreserved hGRF o ho) (fun t ht => by
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ht
          exact ((hI (σ := σ)).recs c3.ok.kok).tele.free (hfresh o ho)))
        (fun h0 => by
          have hid := consBlockRecsBareTemp_nil_bt' h0
          have hid1 : (Ind.consBlockRecsBareTemp q.p 0 out fe₂b []).1 = fe₂b := by rw [hid]
          have hbe : fe₂b = fe₂ := GR.FEq.eq_grB' hfeq
          have hv2 := hienvG.view
          rw [hid1, hbe] at hv2
          rw [hid1, hbe]
          rw [envOKV_unique_bt' hv2 ((hI (σ := σ)).view c3.ok.kok)]
          exact c3.ok.kok)⟩ :
      ReadOK Pf _ _ _) h9
  have x05 : Store.Ext (IndCtx.store s) (IndCtx.store s₅) := by rw [hs5, ebg2]; exact x03
  obtain ⟨u6, s₆, h11, h12⟩ := AM.bind_ok h10
  have hout5 : out.mapM (dRecOut (IndCtx.store s₅)) = some outP := by rw [hs5, ebg2]; exact hout
  have hnr := BlockShape.noRules_spec (dShape_ext x05 _ _ hsh)
  obtain ⟨hsub, hfnd⟩ := consBlockRecsBare_sub pP (outP.map fun t => (t.1, t.2.1.nIdx)) 0 env₂
  have hgenG : ∀ t ∈ outP, ∀ x ∈ t.2.2,
      resolves (consBlockRecsBare pP 0 (outP.map fun t => (t.1, t.2.1.nIdx)) env₂) x = true :=
    hresR _ (fun n hn => ConLeche.Cached.find?_isSome_of_sub hsub hn)
      (fun t ht => hfnd _ (List.mem_map_of_mem ht))
  obtain ⟨c6, hruleG, hFS⟩ : CoreStep Pf (consBlockRecsBare pP 0 (outP.map fun t => (t.1, t.2.1.nIdx)) env₂)
      _ s₅ s₆ ∧
      (∀ rc ∈ pP.recs, ∀ r ∈ rc.rules,
        resolves (consBlockRecsBare pP 0 (outP.map fun t => (t.1, t.2.1.nIdx)) env₂) r.rhs = true) ∧
      FOk (ConLeche.streamRecsCheck (pureOps .verified)
        (mkFEnv (consBlockRecsBare pP 0 (outP.map fun t => (t.1, t.2.1.nIdx)) env₂)) pP.recs
        (pP.ruleOut outP)) () := by
    unfold ConLeche.BlockShape.ruleOut
    rw [← hnr]
    split at h11
    · rename_i hc
      rw [ite_eq_left hc]
      obtain ⟨c6, _, hr6, hFS⟩ := streamRecsCheck_spec _ henvG q.p.recs pP.recs _ _
        (fun t ht x hx => by obtain ⟨g, -, rfl⟩ := List.mem_map.mp ht; exact nomatch hx) s₅ s₆ u6 c5
        ⟨dRec_ext.list x05 _ _ hrecs, ruleOutAll_denote _ _ hout5⟩ h11
      exact ⟨c6, hr6, hFS⟩
    · rename_i hc
      rw [ite_eq_right hc]
      obtain ⟨c6, _, hr6, hFS⟩ := streamRecsCheck_spec _ henvG q.p.recs pP.recs out outP hgenG s₅ s₆ u6 c5
        ⟨dRec_ext.list x05 _ _ hrecs, hout5⟩ h11
      exact ⟨c6, hr6, hFS⟩
  have x06 : Store.Ext (IndCtx.store s) (IndCtx.store s₆) := x05.trans c6.ext
  rw [hn] at h12
  generalize hfe₃ : (news.foldr (fun (x : Handle × Option CInfoH) acc =>
    acc.popTemp x.1 x.2) (Ind.consBlockRecsBareTemp q.p 0 out fe₂b []).1).setFlags fe₂b.natLit
      fe₂b.strLit = fe₃
  have hpop₃ : GR.FEq fe₃ fe₂b := by rw [← hfe₃]; exact hpop
  have hb₃ : fe₃.base = (Ind.consBlockRecsBareTemp q.p 0 out fe₂b []).1.base := by
    rw [← hfe₃, EnvV.setFlags_eq_bt', foldr_popTemp_base_bt']
  have hfe₃' : (List.foldr (fun x acc => match x with
      | (n, prev) => EnvV.popTemp acc n prev)
        (Ind.consBlockRecsBareTemp q.p 0 out fe₂b []).1 news).setFlags fe₂b.natLit fe₂b.strLit
      = fe₃ := hfe₃
  rw [hfe₃'] at h12
  have hrel₃ : EnvRel Pf env₂ fe₃ (IndCtx.store s₆) :=
    EnvRel.mono_kok_bt' (EnvRel.feq hpop₃ hrel₂b trivial) c6.ok.state
      (show Store.Ext (IndCtx.store s₃) (IndCtx.store s₆) by rw [← ebg2, ← hs5]; exact c6.ext)
      c6.ok.kok hb₃.symm
  obtain ⟨_, s₆b, kbg3, h12⟩ := AM.bind_ok h12
  obtain ⟨ebump3, qbg3, ebg3⟩ := bumpN_step_bt' c6.ok.state kbg3
  subst ebump3
  obtain ⟨u7, s₇, h13, h14⟩ := AM.bind_ok h12
  obtain ⟨c7, i7, hs7⟩ := ReadOK.flush
    (⟨qbg3.ok, by rw [ebg3]; exact hrel₃.ienv, hrel₃.ext,
      kok_move_bumpN_bt' _ c6.ok.kok hextG hrel₃.ext hb₃ hrel₃.ienv ((hI (σ := σ)).recs c3.ok.kok)
        (fun h0 => by
          have hne : news = [] := by
            cases hq : news with
            | nil => rfl
            | cons a b => rw [hq] at h0; simp at h0
          have hid := consBlockRecsBareTemp_nil_bt' (p := q.p) (m := 0) (out := out) (fe := fe₂b)
            (by rw [hn, hne]; rfl)
          have hid1 : (Ind.consBlockRecsBareTemp q.p 0 out fe₂b []).1 = fe₂b := by rw [hid]
          have hbe : fe₃ = fe₂b := GR.FEq.eq_grB' hpop₃
          have hv3 := hrel₃.ienv
          rw [hbe] at hv3
          have hk6 := c6.ok.kok
          rw [hid1] at hk6
          rw [hbe, envOKV_unique_bt' hv3 ((hI (σ := σ)).view hk6)]
          exact hk6)⟩ :
      ReadOK Pf env₂ fe₃ _) h13
  have x07 : Store.Ext (IndCtx.store s) (IndCtx.store s₇) := by rw [hs7, ebg3]; exact x06
  obtain ⟨u8, s₈, h15, h16⟩ := AM.bind_ok h14
  obtain ⟨p8, hFT⟩ := checkBlockTables_spec fe₃ env₂ Q QP s₇ s₈ u8
    c7.state ((hI (σ := σ)).view c7.kok) (denoteProjTableList_ext x07 hQ) h15
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h16
  refine ⟨(cF.toInst.trans (cB.toInst.trans ((c1.toInst.trans (qbg1.toInst.trans i2)).trans
    (c3.toInst.trans (qbg2.toInst.trans (i5.trans (c6.toInst.trans
      (qbg3.toInst.trans (i7.trans p8.toInst))))))))), ?_,
    ⟨env₂, _, p8.kok _ _ _ c7.kok, c7.ext, by rw [hb₃, hbB, hbb, ← hfe₂, consBlockCtors_base_bt']⟩,
    by rw [hpop₃.2.1, hfeq.2.1, ← hfe₂]; exact consBlockCtors_ovl_le_bt' _ _ _, ?_⟩
  rotate_left
  · intro E hE hR rc hrc
    rw [← he₂] at hE
    refine ⟨resolves_mono hE (hresT rc hrc), fun r hr => resolves_mono (fun n hn => ?_) (hruleG rc hrc r hr)⟩
    rcases GR.find?_consBlockRecsBare pP n 0 _ env₂ hn with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      obtain ⟨rc', hrc', hnm⟩ := genRecCheck_out_names hGRF t ht
      show (E.find? t.1.name).isSome = true
      rw [hnm]; exact hR rc' hrc'
    · exact hE n h
  unfold ConLeche.checkBlockTail
  subst he₂
  exact FOk.seq hFF (FOk.seq hFB
    (FOk.bind hisF (FOk.bind hGRF (FOk.seq hKF (FOk.seq hFS hFT)))))

theorem checkBlockTail_of {env₁ : Env} {q : Ind.BlockPass} {qP : ConLeche.BlockPass Env}
    {block : List CInfoH} {blockP : List ConstantInfo} {s s' : σ} {fe' : EnvV}
    {Q : List ProjTableH} {QP : List ProjTable}
    (henv₁ : EnvWF env₁) (hck : CheckOK Pf env₁ q.env1 s)
    (hrel : EnvRel Pf env₁ q.env1 (IndCtx.store s)) (hq : dPass (IndCtx.store s) env₁ q = some qP)
    (hb : denoteCIList (IndCtx.store s) block = some blockP)
    (hT : ∀ cv ∈ qP.p.formers, Expr.WScoped 0 cv.type)
    (henv₂ : EnvWF (ConLeche.consBlockCtors qP.p.nP qP.p.ctorGroups env₁))
    (hfrC : ∀ g ∈ qP.p.ctorGroups, ∀ c ∈ g.2, Pf.find? c.1.name = none)
    (hteC : ∀ g ∈ qP.p.ctorGroups, ∀ c ∈ g.2, CtorReady env₁ qP.p.nP g.1 c)
    (hMs : ∀ M ∈ qP.cls, ConLeche.Cached.ClassMajScoped qP.p.nP M ∧ M.pfvs.length ≤ 2 ^ 29)
    (hpl : qP.params.length = qP.p.nP)
    (hQ : denoteProjTableList (IndCtx.store s) Q = some QP)
    (hrun : Ind.checkBlockTail .verified block q Q s = .ok (fe', s')) :
    InstStep s s' ∧ FOk (ConLeche.checkBlockTail (pureOps .verified) blockP qP QP) () := by
  obtain ⟨h1, h2, -⟩ := checkBlockTail_of_bt' henv₁ hck hq hb hT henv₂ hfrC hteC hMs hQ hrun
  exact ⟨h1, h2⟩

/-! ## The pass -/

/-- The formers consed onto the overlay keep the view's table. -/
private theorem consBlockInds_base_bt' (p₁ : Ind.BlockShape) (isRec : Bool) :
    ∀ (L : List CValH) (i : Nat) (fe fe' : EnvV) (s s' : σ),
      Ind.consBlockInds p₁ isRec L i fe s = .ok (fe', s') → fe'.base = fe.base
  | [], i, fe, fe', s, s', h => by
    simp only [Ind.consBlockInds] at h
    obtain ⟨rfl, -⟩ := AM.pure_ok h
    rfl
  | cvTa :: rest, i, fe, fe', s, s', h => by
    simp only [Ind.consBlockInds] at h
    obtain ⟨caps, s₁, -, h2⟩ := AM.bind_ok h
    obtain ⟨_, s₁b, -, h2⟩ := AM.bind_ok h2
    rw [consBlockInds_base_bt' p₁ isRec rest (i + 1) _ fe' s₁b s' h2]
    rfl

/-- Stage 1's view keeps the table of the view it started at. -/
private theorem checkBlockInds_base_bt' {mode : CheckMode} {fe fe₁ : EnvV} {p p₁ : Ind.BlockShape}
    {isRec : Bool} {s s' : σ}
    (h : Ind.checkBlockInds mode fe p isRec s = .ok ((fe₁, p₁), s')) : fe₁.base = fe.base := by
  unfold Ind.checkBlockInds at h
  cases hm : p.members with
  | nil => simp only [hm] at h; exact absurd h (fun hc => AM.fail_ok hc)
  | cons ms₀ rest =>
    simp only [hm] at h
    obtain ⟨⟨cvTa₀, s₀⟩, t1, -, h2⟩ := AM.bind_ok h
    obtain ⟨cvs, t2, -, h3⟩ := AM.bind_ok h2
    obtain ⟨u, t3, -, h4⟩ := AM.bind_ok h3
    obtain ⟨p₁', t4, -, h5⟩ := AM.bind_ok h4
    obtain ⟨fe₁', t5, h6, h7⟩ := AM.bind_ok h5
    obtain ⟨he, -⟩ := AM.pure_ok h7
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact consBlockInds_base_bt' _ _ _ _ _ _ _ _ h6

/-- The pass's formers' view keeps the table of the view it started at. -/
private theorem checkBlockPass_base_bt' {mode : CheckMode} {fe : EnvV} {p₀ : Ind.BlockShape} {isRec : Bool}
    {s s' : σ} {q : Ind.BlockPass}
    (h : Ind.checkBlockPass mode fe p₀ isRec s = .ok (q, s')) : q.env1.base = fe.base := by
  simp only [Ind.checkBlockPass] at h
  obtain ⟨⟨fe₁, p₁⟩, s₁, h1, h2⟩ := AM.bind_ok h
  obtain ⟨u, s₂, -, h3⟩ := AM.bind_ok h2
  obtain ⟨u3, s₃, -, h4⟩ := AM.bind_ok h3
  obtain ⟨⟨ctx, holes⟩, s₄, -, h5⟩ := AM.bind_ok h4
  obtain ⟨⟨rd, ms⟩, s₅, -, h6⟩ := AM.bind_ok h5
  obtain ⟨⟨outs, pos⟩, s₆, -, h7⟩ := AM.bind_ok h6
  obtain ⟨seeds, s₇, -, h8⟩ := AM.bind_ok h7
  obtain ⟨ns, s₈, -, h9⟩ := AM.bind_ok h8
  obtain ⟨rfl, -⟩ := AM.pure_ok h9
  exact checkBlockInds_base_bt' h1

theorem checkBlockPass_of {env : Env} {fe : EnvV} {p₀ : Ind.BlockShape} {p₀P : ConLeche.BlockShape}
    {isRec : Bool} {s s' : σ} {q : Ind.BlockPass}
    (henv : EnvWF env) (hck : CheckOK Pf env fe s) (hrel : EnvRel Pf env fe (IndCtx.store s))
    (hp : dShape (IndCtx.store s) p₀ = some p₀P)
    (hdecl : ∀ ms ∈ p₀P.members, MemberDeclaredWF env ms)
    (hdn : ∀ ms ∈ p₀P.members, ms.declared.name = ms.cvT.name)
    (hrun : Ind.checkBlockPass .verified fe p₀ isRec s = .ok (q, s')) :
    ∃ env₁ qP, InstStep s s' ∧ CheckOK Pf env₁ q.env1 s' ∧
      EnvRel Pf env₁ q.env1 (IndCtx.store s') ∧ EnvWF env₁ ∧
      dPass (IndCtx.store s') env₁ q = some qP ∧ (∀ cv ∈ qP.p.formers, Expr.WScoped 0 cv.type) ∧
      EnvWF (ConLeche.consBlockCtors qP.p.nP qP.p.ctorGroups env₁) ∧
      (∀ g ∈ qP.p.ctorGroups, ∀ c ∈ g.2, Pf.find? c.1.name = none) ∧
      (∀ M ∈ qP.cls, ConLeche.Cached.ClassMajScoped qP.p.nP M ∧ M.pfvs.length ≤ 2 ^ 29) ∧
      qP.params.length = qP.p.nP ∧
      FOk (ConLeche.checkBlockPass (pureOps .verified) env p₀P isRec) qP ∧
      fe.ovl.length < q.env1.ovl.length ∧
      (∀ m ∈ p₀P.members, resolves env m.cvT.type = true) ∧
      (∀ m ∈ p₀P.members, ∀ c ∈ m.ctors, resolves env₁ c.1.type = true) ∧
      qP.p.members = p₀P.members ∧ qP.p.recs = p₀P.recs ∧
      ∀ n, (env₁.find? n).isSome = true → (env.find? n).isSome = true ∨ ∃ m ∈ p₀P.members, m.declared.name = n := by
  simp only [Ind.checkBlockPass] at hrun
  obtain ⟨⟨fe₁, p₁⟩, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨c1, ⟨env₁, p₁P⟩, ⟨hrel1, hsh1, hres1, hovl1⟩, hF1⟩ :=
    checkBlockInds_spec_x fe henv p₀ p₀P isRec hdn s s₁ _ hck ⟨hp, hrel⟩ h1
  dsimp only at h2 hrel1 hsh1 hF1 hovl1 hres1
  obtain ⟨env₁K, hrelK, hkokK⟩ :=
    checkBlockInds_kok_x fe henv p₀ p₀P isRec hdn s s₁ _ hck ⟨hp, hrel⟩ h1
  dsimp only at hrelK hkokK
  rw [envOKV_unique_bt' hrelK.ienv hrel1.ienv] at hkokK
  have hF1' := hF1
  obtain ⟨henv₁, hTf⟩ := direct_block_inds_wf henv hdecl hF1'
  have hfor : p₁P.formers = p₀P.formers := by
    show p₁P.members.map _ = p₀P.members.map _
    rw [checkBlockInds_members hF1']
  have hT : ∀ cv ∈ p₁P.formers, Expr.WScoped 0 cv.type := fun cv hcv =>
    Expr.WScoped.of_not_hasFvar (hTf cv (hfor ▸ hcv))
  have hzT : ∀ ms ∈ p₁P.members, Expr.WScoped 0 ms.cvT.type :=
    fun ms hms => hT ms.cvT (List.mem_map_of_mem hms)
  obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨c2, i2, hs2⟩ := ReadOK.flush
    (⟨c1.ok.state, hrel1.ienv, hrel1.ext, hkokK⟩ : ReadOK Pf env₁ fe₁ s₁) h3
  have x2 : Store.Ext (IndCtx.store s₁) (IndCtx.store s₂) := by rw [hs2]; exact Store.Ext.refl _
  obtain ⟨hms1, -⟩ := dShape_inv hsh1
  obtain ⟨u3, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨c3, _, hres3, hF3⟩ :=
    checkBlockCtors_specF_b fe₁ fe₁ henv₁ p₁ p₁P env₁ rfl p₁.members p₁P.members hzT s₂ s₃ u3 c2
      ⟨dShape_ext x2 _ _ hsh1, dMember_ext.list x2 _ _ hms1, (hI (σ := σ)).view c2.kok⟩ h5
  have x3 := c3.ext
  obtain ⟨⟨ctx, holes⟩, s₄, h7, h8⟩ := AM.bind_ok h6
  obtain ⟨c4, ⟨ctxP, holesP⟩, ⟨hctx, hholes, hctxOk, hhw, hpar, hlen, hnh, hnP, hlow⟩, hF4⟩ :=
    blockNestCtx_spec fe₁ henv₁ p₁ p₁P hT s₃ s₄ _ c3.ok (dShape_ext (x2.trans x3) _ _ hsh1) h7
  dsimp only at h8 hctx hholes hctxOk hhw hpar hlen hnh hnP hlow hF4
  have h29 : ctxP.nP ≤ 2 ^ 29 := by unfold ConLeche.NestCtx.hiAt at hlow; omega
  have hparN := blockNestCtx_params_scoped hT hF4
  dsimp only at hparN
  have x4 := c4.ext
  have x14 : Store.Ext (IndCtx.store s₁) (IndCtx.store s₄) := x2.trans (x3.trans x4)
  obtain ⟨namesP, lpsP, paramsP, sortP, _, hctxEq, -, -, hparams, -, -, _⟩ := dCtx_inv hctx
  obtain ⟨⟨rd, ms⟩, s₅, h9, h10⟩ := AM.bind_ok h8
  obtain ⟨c5, ⟨rdP, msP⟩, ⟨hrd, hmsP, hMsc⟩, hF5⟩ :=
    checkBlockClasses_spec fe₁ henv₁ p₁ p₁P ctx.params ctxP.params (hnP ▸ h29) (by rw [hlen, hnP])
      hparN s₄ s₅ _ c4.ok
      ⟨dShape_ext x14 _ _ hsh1, by rw [hctxEq]; exact hparams⟩ h9
  dsimp only at h10 hrd hmsP hMsc hF5
  have x5 := c5.ext
  have x15 : Store.Ext (IndCtx.store s₁) (IndCtx.store s₅) := x14.trans x5
  obtain ⟨⟨outs, pos⟩, s₆, h11, h12⟩ := AM.bind_ok h10
  obtain ⟨c6, ⟨outsP, posP⟩, ⟨houts, hpos⟩, hF6⟩ :=
    checkBlockPositivity_spec fe₁ henv₁ p₁ p₁P hT (checkBlockCtors_types hF3) s₅ s₆ _ c5.ok
      (dShape_ext x15 _ _ hsh1) h11
  dsimp only at h12 houts hpos hF6
  have x6 := c6.ext
  obtain ⟨seeds, s₇, h13, h14⟩ := AM.bind_ok h12
  obtain ⟨p7, hseeds⟩ := classSeeds_spec env₁.find? ctx ctxP h29 holes holesP ms msP s₆ s₇ seeds
    c6.ok.state
    ⟨dCtx_ext _ (x5.trans x6) _ _ hctx, denoteEList_ext_bt' (x5.trans x6) _ _ hholes,
      dMajor_ext.list x6 _ _ hmsP⟩ h13
  have c7 := p7.toCore c6.ok
  obtain ⟨ns, s₈, h15, h16⟩ := AM.bind_ok h14
  obtain ⟨c8, nsP, hns, hF8⟩ := nestSeeds_spec (env := env₁) (fe := fe₁) henv₁
    hctxOk hlow seeds (ConLeche.classSeeds ctxP holesP msP) pos posP
    (fun k hk x hx => by
      obtain ⟨M, hM, hMn, rfl⟩ := ConLeche.Cached.mem_classSeeds hk
      exact (ConLeche.nestSeedOf_ds hnh hlen (fun y hy => ConLeche.Expr.fvarB_le (by
        rw [hnP]; exact (((hMsc M hM).2.1 hMn).2 y hy).2)) x hx).2 (fun y hy => (hhw y hy).1) hpar)
    s₇ s₈ ns c7.ok
    ⟨dCtx_ext _ (x5.trans (x6.trans c7.ext)) _ _ hctx, hseeds, dState_ext c7.ext _ _ hpos⟩
    h15
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h16
  have x8 := c8.ext
  have x7 := c7.ext
  have x58 : Store.Ext (IndCtx.store s₅) (IndCtx.store s') := x6.trans (x7.trans x8)
  have x18 : Store.Ext (IndCtx.store s₁) (IndCtx.store s') := x15.trans x58
  have hFP : FOk (ConLeche.checkBlockPass (pureOps .verified) env p₀P isRec)
      ⟨env₁, p₁P, ConLeche.nestOutKinds outsP, ctxP.params, rdP, msP, nsP.ctorNfs⟩ := by
    unfold ConLeche.checkBlockPass
    exact FOk.bind hF1 (FOk.seq hF3 (FOk.bind hF4 (FOk.bind hF5 (FOk.bind hF6
      (FOk.bind hF8 (FOk.pure _))))))
  have hF3' := hF3
  obtain ⟨_, hF3r⟩ := ConLeche.checkBlockCtors_inv hF3'
  have hfrC : ∀ g ∈ p₁P.ctorGroups, ∀ c ∈ g.2, Pf.find? c.1.name = none := by
    intro g hg c hc
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
    have h0 := ConLeche.checkBlockCtors_fresh hF3r ms.ctors (List.mem_map_of_mem hms) c hc
    cases hP : Pf.find? c.1.name with
    | none => rfl
    | some ci => rw [hrel1.ext.find _ ci hP] at h0; exact nomatch h0
  refine ⟨env₁, _, (c1.toInst.trans i2).trans (c3.toInst.trans (c4.toInst.trans
      (c5.toInst.trans (c6.toInst.trans (c7.toInst.trans c8.toInst))))), c8.ok,
    EnvRel.ofCheck c8.ok, henv₁, ?_, hT,
    direct_block_ctors_wf henv₁ hF3r, hfrC, fun M hM => ⟨hMsc M hM, by rw [(hMsc M hM).2.2, ← hnP]; exact h29⟩, by rw [hlen, hnP], hFP,
    by
      obtain ⟨ovs, hvs, hpos, -⟩ := hovl1
      show fe.ovl.length < fe₁.ovl.length
      rw [hvs, List.length_append]
      omega, hres1, by rw [← checkBlockInds_members hF1']; exact hres3, checkBlockInds_members hF1', ?_, ?_⟩
  rotate_left
  · obtain ⟨_, _, _, _, _, -, hq, -⟩ := ConLeche.checkBlockInds_shape hF1'
    show p₁P.recs = p₀P.recs
    rw [hq]; rfl
  · intro n hn
    obtain ⟨_, _, _, _, _, -, -, he, -⟩ := ConLeche.checkBlockInds_shape hF1'
    rw [he] at hn
    rcases consBlockInds_names_of hn with h | ⟨cv, hcv, h⟩
    · exact .inl h
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hcv
      exact .inr ⟨m, hm, h⟩
  have hkinds := nestOutKinds_denote houts
  rw [← hkinds]
  exact dPass_mk (dShape_ext x18 _ _ hsh1)
    (denoteEList_ext_bt' (x5.trans x58) _ _ (by rw [hctxEq]; exact hparams))
    (dClassRead_ext x58 _ _ hrd) (dMajor_ext.list x58 _ _ hmsP) (dState_ctorNfs hns)

/-! ## The members at their telescopes -/

theorem declinedAtDefinition_run {s s' : σ} {r : List Handle} (hok : StateOK s)
    (hrun : Ind.declinedAtDefinition s = .ok (r, s')) :
    PStep s s' ∧ denoteNList (IndCtx.store s') r = some ConLeche.declinedAtDefinition := by
  simp only [Ind.declinedAtDefinition, Ind.pinStringOfByteArray, Ind.pinListNil, Ind.pinListCons,
    Ind.pinBool, Ind.pinByteArrayMk, Ind.pinArrayMk, Ind.pinUInt8OfNat] at hrun
  obtain ⟨a1, s1, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨p1, h1⟩ := internName_run_bt' _ hok k1
  obtain ⟨a2, s2, k2, z2⟩ := AM.bind_ok z1
  obtain ⟨p2, h2⟩ := internName_run_bt' _ p1.ok k2
  obtain ⟨a3, s3, k3, z3⟩ := AM.bind_ok z2
  obtain ⟨p3, h3⟩ := internName_run_bt' _ p2.ok k3
  obtain ⟨a4, s4, k4, z4⟩ := AM.bind_ok z3
  obtain ⟨p4, h4⟩ := internName_run_bt' _ p3.ok k4
  obtain ⟨a5, s5, k5, z5⟩ := AM.bind_ok z4
  obtain ⟨p5, h5⟩ := internName_run_bt' _ p4.ok k5
  obtain ⟨a6, s6, k6, z6⟩ := AM.bind_ok z5
  obtain ⟨p6, h6⟩ := internName_run_bt' _ p5.ok k6
  obtain ⟨a7, s7, k7, z7⟩ := AM.bind_ok z6
  obtain ⟨p7, h7⟩ := internName_run_bt' _ p6.ok k7
  obtain ⟨rfl, rfl⟩ := AM.pure_ok z7
  have q6 := p6.trans p7
  have q5 := p5.trans q6
  have q4 := p4.trans q5
  have q3 := p3.trans q4
  have q2 := p2.trans q3
  refine ⟨p1.trans q2, ?_⟩
  simp only [denoteNList, decodeN_ext q2.ext h1, decodeN_ext q3.ext h2, decodeN_ext q4.ext h3,
    decodeN_ext q5.ext h4, decodeN_ext q6.ext h5, decodeN_ext p7.ext h6, h7, ConLeche.declinedAtDefinition]

theorem reduceMember_spec {env : Env} (fe : EnvV) (henv : EnvWF env) (nP : Nat) (m : Ind.MemberShape) (mP : ConLeche.MemberShape) :
    CSpecF σ Pf env fe (fun st => dMember st m = some mP)
      (Ind.reduceMember .verified fe m nP) (fun st r v => dMember st r = some v ∧
        (resolves env v.cvT.type = true → resolves env mP.cvT.type = true))
      (ConLeche.reduceMember (pureOps .verified) env mP nP) := by
  intro s₀ s' r hok hm hrun
  obtain ⟨hcvT, hnI, hcs, hdecl⟩ := dMember_inv hm
  simp only [Ind.reduceMember] at hrun
  obtain ⟨b, s₁, k1, z1⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := formerDefHeaded_run hok hcvT k1
  unfold ConLeche.reduceMember
  cases hdh : ConLeche.formerDefHeaded mP.cvT with
  | false =>
    rw [hdh] at z1
    simp only [Bool.false_eq_true, ↓reduceIte] at z1 ⊢
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z1
    exact ⟨CoreStep.refl hok, mP, ⟨hm, id⟩, FOk.pure _⟩
  | true =>
    rw [hdh] at z1
    simp only [↓reduceIte] at z1 ⊢
    obtain ⟨ds, s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨p2, hds⟩ := declinedAtDefinition_run hok.state k2
    have c2 := p2.toCore hok
    have hcvT2 := decCV_ext p2.ext hcvT
    have hcont : ds.contains m.cvT.name =
        ConLeche.declinedAtDefinition.contains mP.cvT.name :=
      contains_handle_eq_bt' p2.ok.wf (denoteCV_name_bt' hcvT2) hds
    rw [hcont] at z2
    cases hdc : ConLeche.declinedAtDefinition.contains mP.cvT.name with
    | true =>
      rw [hdc] at z2
      simp only [↓reduceIte] at z2
      exact absurd z2 (fun hc => AM.fail_ok hc)
    | false =>
    rw [hdc] at z2
    simp only [Bool.false_eq_true, ↓reduceIte] at z2 ⊢
    obtain ⟨u3, s₃, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨k3o, x3, hF3, hres3⟩ := (hI (σ := σ)).ccv henv c2.ok.kok hcvT2 k3
    have c3 : CoreStep Pf env fe s₂ s₃ := ⟨⟨⟨(hI (σ := σ)).wf k3o, (hI (σ := σ)).ctx k3o⟩, k3o, c2.ok.ext⟩, x3⟩
    have hws : Expr.WScoped 0 mP.cvT.type :=
      Expr.WScoped.of_not_hasFvar (ConLeche.checkConstantVal_typeWF hF3).1
    obtain ⟨cvR, s₄, k4, z4⟩ := AM.bind_ok z3
    rw [hnI] at k4
    have x03 := p2.ext.trans c3.ext
    obtain ⟨c4, cvRP, hcvR, hF4⟩ := reducedFormer_specF henv m.cvT mP.cvT _ hws s₃ s₄ cvR
      c3.ok (decCV_ext x03 hcvT) k4
    have hwR : Expr.WScoped 0 cvRP.type := by
      exact Expr.WScoped.of_not_hasFvar (ConLeche.reducedFormer_hasFvar
        (fun _ _ _ hw he => ConLeche.whnf_WScoped henv hw he) hF4
        (ConLeche.checkConstantVal_typeWF hF3).1)
    obtain ⟨d5, s₅, k5, z5⟩ := AM.bind_ok z4
    obtain ⟨k5o, x5, hF5⟩ := (hI (σ := σ)).defeq henv c4.ok.kok
      (denoteCV_type_bt' (decCV_ext (x03.trans c4.ext) hcvT)) (denoteCV_type_bt' hcvR) hws hwR k5
    have c5 : CoreStep Pf env fe s₄ s₅ := ⟨⟨⟨(hI (σ := σ)).wf k5o, (hI (σ := σ)).ctx k5o⟩, k5o, c4.ok.ext⟩, x5⟩
    obtain ⟨hd5, z6⟩ := AM.dunless_ok AM.Never.fail_any z5
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z6
    have x := (x03.trans c4.ext).trans c5.ext
    refine ⟨((c2.trans c3).trans c4).trans c5, { mP with cvT := cvRP }, ⟨?_, fun _ => hres3⟩, ?_⟩
    · simp only [dMember, decCV_ext c5.ext hcvR, hnI, dCtors_ext x _ _ hcs,
        decCV_ext x hdecl, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · refine FOk.seq hF3 (FOk.bind hF4 (FOk.bind hF5 ?_))
      · rw [ite_eq_left hd5]
        exact FOk.seq (FOk.pure ()) (FOk.pure _)

theorem reduceMembers_spec {env : Env} (fe : EnvV) (henv : EnvWF env) (nP : Nat) :
    ∀ (ms : List Ind.MemberShape) (msP : List ConLeche.MemberShape),
    CSpecF σ Pf env fe (fun st => ms.mapM (dMember st) = some msP)
      (Ind.reduceMembers .verified fe nP ms) (fun st r v => r.mapM (dMember st) = some v ∧
        ((∀ m ∈ v, resolves env m.cvT.type = true) → ∀ m ∈ msP, resolves env m.cvT.type = true))
      (ConLeche.reduceMembers (pureOps .verified) env nP msP)
  | [], msP, s₀, s', r, hok, hms, hrun => by
    obtain rfl := mapM_option_nil_inv hms
    simp only [Ind.reduceMembers] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨CoreStep.refl hok, [], ⟨rfl, id⟩, by simp only [ConLeche.reduceMembers]; exact FOk.pure _⟩
  | m :: ms, msP, s₀, s', r, hok, hms, hrun => by
    obtain ⟨mP, msP', rfl, hm, hms'⟩ := mapM_option_cons_inv hms
    simp only [Ind.reduceMembers] at hrun
    obtain ⟨u, s₁, k1, z1⟩ := AM.bind_ok hrun
    obtain ⟨c1, i1, hs1⟩ := ReadOK.flush hok.toR k1
    have c1' : CoreStep Pf env fe s₀ s₁ := ⟨c1, by rw [hs1]; exact Store.Ext.refl _⟩
    obtain ⟨m', s₂, k2, z2⟩ := AM.bind_ok z1
    obtain ⟨c2, mP', ⟨hm', hr2⟩, hF2⟩ := reduceMember_spec fe henv nP m mP s₁ s₂ m' c1
      (by rw [hs1]; exact hm) k2
    obtain ⟨rest, s₃, k3, z3⟩ := AM.bind_ok z2
    obtain ⟨c3, restP, ⟨hrest, hr3⟩, hF3⟩ := reduceMembers_spec fe henv nP ms msP' s₂ s₃ rest c2.ok
      (dMember_ext.list (show Store.Ext (IndCtx.store s₀) (IndCtx.store s₂) by
        rw [← hs1]; exact c2.ext) _ _ hms') k3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok z3
    refine ⟨(c1'.trans c2).trans c3, mP' :: restP, ⟨?_, fun h => ?_⟩, ?_⟩
    · simp only [List.mapM_cons, dMember_ext c3.ext _ _ hm', hrest, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
      exact List.forall_mem_cons.mpr ⟨hr2 h1, hr3 h2⟩
    · simp only [ConLeche.reduceMembers]
      exact FOk.bind hF2 (FOk.bind hF3 (FOk.pure _))

/-! ## The uniform route's entry -/

theorem checkBlockDelta_bridge {fe : EnvV} {s s' : σ} {block : List CInfoH}
    {b : List ConstantInfo} {p₀ : Ind.BlockShape} {p₀P : ConLeche.BlockShape}
    {cs : List CInfoH} {Q : List ProjTableH}
    (hok : CheckOK Pf Pf fe s) (henv : EnvWF Pf) (hrel : EnvRel Pf Pf fe (IndCtx.store s))
    (hb : denoteCIList (IndCtx.store s) block = some b) (hp : dShape (IndCtx.store s) p₀ = some p₀P)
    (hd : ∀ ms ∈ p₀P.members, ms.declared = ms.cvT) (hlps : ∀ ms ∈ p₀P.members, ms.cvT.levelParams = p₀P.lps)
    (hrun : Ind.checkBlockDelta .verified fe block p₀ s = .ok ((cs, Q), s')) :
    IndOut Pf fe s s' (∃ QP, FOk (ConLeche.checkBlock (pureOps .verified) Pf b p₀P)
        (Pf.pushDelta (ConLeche.blockConstants p₀P) QP) ∧
      denoteCIList (IndCtx.store s') cs = some (ConLeche.blockConstants p₀P) ∧
      denoteProjTableList (IndCtx.store s') Q = some QP ∧
      (∀ m ∈ p₀P.members, resolves (Pf.pushDelta (ConLeche.blockConstants p₀P) QP) m.declared.type = true ∧
        ∀ c ∈ m.ctors, resolves (Pf.pushDelta (ConLeche.blockConstants p₀P) QP) c.1.type = true) ∧
      ∀ rc ∈ p₀P.recs, resolves (Pf.pushDelta (ConLeche.blockConstants p₀P) QP) rc.cvR.type = true ∧
        ∀ r ∈ rc.rules, resolves (Pf.pushDelta (ConLeche.blockConstants p₀P) QP) r.rhs = true) := by
  simp only [Ind.checkBlockDelta] at hrun
  have hnC := nameNodup_spec_bt' hok.state.wf _ _ (dCtors_names_bt' (BlockShape.allCtors_spec hp))
  have hnM := nameNodup_spec_bt' hok.state.wf _ _ (BlockShape.memberNames_spec hp)
  by_cases hc : (!Ind.nameNodup (p₀.allCtors.map (·.1.name)) ||
      !Ind.nameNodup p₀.memberNames) = true
  · rw [ite_eq_left hc] at hrun; exact absurd hrun (fun h => AM.fail_ok h)
  rw [ite_eq_right hc] at hrun
  have hnd : (p₀P.allCtors.map (·.1.name)).Nodup ∧ p₀P.memberNames.Nodup := by
    rw [hnC, hnM] at hc
    refine ⟨(name_nodup_iff _).1 ?_, (name_nodup_iff _).1 ?_⟩ <;> revert hc <;>
      cases ConLeche.Name.nodup (p₀P.allCtors.map (·.1.name)) <;>
      cases ConLeche.Name.nodup p₀P.memberNames <;> simp
  obtain ⟨bt, s₀₁, kb1, zb1⟩ := AM.bind_ok hrun
  obtain ⟨p01, hbt⟩ := internName_run_bt' _ hok.state kb1
  obtain ⟨bf, s₀₂, kb2, zb2⟩ := AM.bind_ok zb1
  obtain ⟨p02, hbf⟩ := internName_run_bt' _ p01.ok kb2
  have p0 := p01.trans p02
  have x00 := p0.ext
  have hp0 := dShape_ext x00 _ _ hp
  have hct := contains_handle_eq_bt' p02.ok.wf (decodeN_ext p02.ext hbt)
    (BlockShape.memberNames_spec hp0)
  have hcf := contains_handle_eq_bt' p02.ok.wf hbf (BlockShape.memberNames_spec hp0)
  by_cases hbc : (p₀.memberNames.contains bt || p₀.memberNames.contains bf) = true
  · rw [ite_eq_left hbc] at zb2; exact absurd zb2 (fun h => AM.fail_ok h)
  rw [ite_eq_right hbc] at zb2
  have hbool : ConLeche.boolTrueName ∉ p₀P.memberNames ∧
      ConLeche.boolFalseName ∉ p₀P.memberNames := by
    rw [hct, hcf] at hbc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ConLeche.boolTrueName,
      ConLeche.boolFalseName, ConLeche.boolName] at hbc
    simp only [ConLeche.boolTrueName, ConLeche.boolFalseName, ConLeche.boolName]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hm := List.contains_iff_mem.mpr h
      rw [hbc.1] at hm; exact nomatch hm
    · have hm := List.contains_iff_mem.mpr h
      rw [hbc.2] at hm; exact nomatch hm
  have c0 := p0.toCore hok
  obtain ⟨hms₀, -⟩ := dShape_inv hp0
  obtain ⟨ms, s₁, h1, h2⟩ := AM.bind_ok zb2
  obtain ⟨c1, msP, ⟨hms, hresM⟩, hF1⟩ := reduceMembers_spec (env := Pf) fe henv p₀.nP p₀.members
    p₀P.members s₀₂ s₁ ms c0.ok hms₀ h1
  have hnP₀ := (dShape_inv hp).2.2.1
  rw [hnP₀] at hF1
  have hF1' := hF1
  obtain ⟨hAt, hdcl, hname, -, hctr⟩ := ConLeche.reduceMembers_inv hd hF1'
  obtain ⟨u, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨c2, i2, -⟩ := ReadOK.flush c1.ok.toR h3
  have x02 : Store.Ext (IndCtx.store s) (IndCtx.store s₂) := (x00.trans c1.ext).trans i2.ext
  obtain ⟨isRec, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨p3, hisRec⟩ := blockIsRec_spec p₀ p₀P s₂ s₃ isRec c2.state (dShape_ext x02 _ _ hp) h5
  simp only [RV] at hisRec
  subst hisRec
  have c3 := p3.toCore c2
  have x03 := x02.trans p3.ext
  obtain ⟨q, s₄, h7, h8⟩ := AM.bind_ok h6
  have hbq := checkBlockPass_base_bt' h7
  obtain ⟨env₁, qP, i4, c4, -, henv₁, hq, hT, henv₂, hfrC, hMs, -, hFP, hovlq, hresF, hresC, hqm, hqr, hnm₁⟩ :=
    checkBlockPass_of (p₀P := { p₀P with members := msP }) henv c3.ok
      (EnvRel.ofCheck c3.ok) (dShape_members (dShape_ext x03 _ _ hp)
        (dMember_ext.list (i2.ext.trans p3.ext) _ _ hms))
      (fun m hm => (hAt m hm).declaredWF) (fun m hm => (hAt m hm).name.symm) h7
  have hteC : ∀ g ∈ qP.p.ctorGroups, ∀ c ∈ g.2, CtorReady env₁ qP.p.nP g.1 c := by
    obtain ⟨_, _, _, _, _, _, hInd, hCt, -⟩ := ConLeche.checkBlockPass_inv hFP
    have he := (dPass_inv hq).1
    first | rw [he] at hInd hCt | rw [← he] at hInd hCt
    intro g hg c hc
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    rw [hqm] at hm
    have hnm : ({ p₀P with members := msP } : ConLeche.BlockShape).memberNames = p₀P.memberNames := hname
    obtain ⟨caps, hf, hz⟩ := Kept.formers_find hInd (fun x hx => (hAt x hx).name) (by rw [hnm]; exact hnd.2) m hm
    have hl : ∀ x ∈ msP, x.cvT.levelParams = p₀P.lps := by
      intro x hx
      have h1 : x.declared ∈ p₀P.members.map (·.declared) := by rw [← hdcl]; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h1
      rw [(hAt x hx).lps, ← hxy, hd y hy]
      exact hlps y hy
    have hl' : ({ p₀P with members := msP } : ConLeche.BlockShape).lps = p₀P.lps := by
      cases hmp : msP with
      | nil => rw [hmp] at hm; exact nomatch hm
      | cons x xs => exact hl x (hmp ▸ List.mem_cons_self)
    have hnq : qP.p.nP = p₀P.nP := by
      obtain ⟨_, _, _, _, _, -, hq0, -⟩ := ConLeche.checkBlockInds_shape hInd
      rw [hq0]; rfl
    obtain ⟨h1, h2⟩ := Kept.ctorTeleAt_of_run hInd hAt (fun x hx => (hl x hx).trans hl'.symm) hCt hm hc hf hz
    exact ⟨by rw [hnq]; exact h1, (fun cv caps' h3 => by rw [h2] at h3; exact nomatch h3), ((hI (σ := σ)).recs c4.kok).tele.free h2⟩
  have x04 := x03.trans i4.ext
  obtain ⟨oQ, s₄₁, h81, h82⟩ := AM.bind_ok h8
  obtain ⟨p41, hQ⟩ := blockTables_run p₀.projMembers p₀P.projMembers i4.state
    (dShape_ext x04 _ _ hp)
    (BlockShape.projMembers_spec (dShape_ext x04 _ _ hp)) h81
  obtain ⟨Q', s₄₂, h83, h84⟩ := AM.bind_ok h82
  obtain ⟨rfl, rfl⟩ := unwrapOr_ok h83
  obtain ⟨QP, hQP, hQd, -⟩ := hQ
  have c41 := p41.toCore c4
  have x041 := x04.trans p41.ext
  obtain ⟨u₅, s₅, h9, h10⟩ := AM.bind_ok h84
  obtain ⟨i5, hFT, ⟨env₀, fe₀, hk5, hex5, hb5⟩, hovl5, hresR⟩ := checkBlockTail_of_bt' henv₁ c41.ok
    (dPass_ext p41.ext hq) (denoteCIList_mono_bt' x041 _ _ hb) hT henv₂ hfrC hteC hMs hQd h9
  have x05 := x041.trans i5.ext
  have hbase : fe.base = fe₀.base := (hb5.trans hbq).symm
  obtain ⟨_, s₅b, kbg5, h10⟩ := AM.bind_ok h10
  obtain ⟨ebump5, qbg5, ebg5⟩ := bumpN_step_bt' i5.state kbg5
  have hk5' : KOK Pf Pf fe s₅b := by
    rw [ebump5]
    exact kok_move_bumpN_bt' _ hk5 hex5 hok.ext hbase
      (EnvOKV.mono_kok_bt' hrel.ienv i5.state x05 hk5 hbase.symm) ((hI (σ := σ)).recs hok.kok)
      (fun h0 => absurd h0 (by
        rw [if_pos (Nat.lt_of_lt_of_le hovlq hovl5)]
        exact Nat.one_ne_zero))
  have x05b : Store.Ext (IndCtx.store s) (IndCtx.store s₅b) := by rw [ebg5]; exact x05
  obtain ⟨L, s₆, h11, h12⟩ := AM.bind_ok h10
  obtain ⟨p6, hL⟩ := blockConstants_run qbg5.ok (dShape_ext x05b _ _ hp) h11
  obtain ⟨hcs, rfl⟩ := AM.pure_ok h12
  simp only [Prod.mk.injEq] at hcs
  obtain ⟨rfl, rfl⟩ := hcs
  have hi := ((c0.toInst.trans c1.toInst).trans (i2.trans (p3.toInst.trans i4))).trans
    ((p41.toInst.trans i5).trans (qbg5.toInst.trans p6.toInst))
  obtain ⟨eP, eF, eC, eR⟩ := pushDelta_block_find (P := Pf) (p := p₀P) (Q := QP)
  dsimp only at hresF hresC hqm hqr hnm₁
  have hdm : ∀ m ∈ msP, ∃ m' ∈ p₀P.members, m'.declared = m.declared := fun m hm => by
    have h := List.mem_map_of_mem (f := (·.declared)) hm
    rw [hdcl] at h
    exact List.mem_map.mp h
  have hcm : ∀ m ∈ msP, ∃ m' ∈ p₀P.members, m'.ctors = m.ctors := fun m hm => by
    have h := List.mem_map_of_mem (f := (·.ctors)) hm
    rw [hctr] at h
    exact List.mem_map.mp h
  have hcm' : ∀ m ∈ p₀P.members, ∃ m' ∈ msP, m'.ctors = m.ctors := fun m hm => by
    have h := List.mem_map_of_mem (f := (·.ctors)) hm
    rw [← hctr] at h
    exact List.mem_map.mp h
  have e₁ : ∀ n, (env₁.find? n).isSome = true →
      ((Pf.pushDelta (ConLeche.blockConstants p₀P) QP).find? n).isSome = true := fun n hn => by
    rcases hnm₁ n hn with h | ⟨m, hm, rfl⟩
    · exact eP n h
    · obtain ⟨m', hm', he⟩ := hdm m hm
      rw [← he]; exact eF m' hm'
  have e₂ : ∀ n, ((ConLeche.consBlockCtors qP.p.nP qP.p.ctorGroups env₁).find? n).isSome = true →
      ((Pf.pushDelta (ConLeche.blockConstants p₀P) QP).find? n).isSome = true := fun n hn => by
    rcases consBlockCtors_names_of hn with h | ⟨g, hg, c, hc, rfl⟩
    · exact e₁ n h
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
      rw [hqm] at hm
      obtain ⟨m', hm', he⟩ := hcm m hm
      exact eC m' hm' c (he ▸ hc)
  refine ⟨hi.state, hi.ext, p6.kok Pf Pf fe hk5', ⟨QP, ?_, hL,
    denoteProjTableList_ext (i5.ext.trans (qbg5.ext.trans p6.ext)) hQd,
    fun m hm => ⟨by rw [hd m hm]; exact resolves_mono eP (hresM hresF m hm), fun c hc => ?_⟩, ?_⟩⟩
  rotate_left
  · obtain ⟨m', hm', he⟩ := hcm' m hm
    exact resolves_mono e₁ (hresC m' hm' c (he ▸ hc))
  · rw [hqr] at hresR
    exact hresR _ e₂ eR
  unfold ConLeche.checkBlock
  rw [ite_eq_left hnd, ite_eq_left hbool, hQP]
  dsimp only
  exact FOk.bind hF1 (FOk.bind hFP (FOk.bind FOk.unwrapOr (FOk.seq hFT (FOk.pure _))))

theorem checkBlock_bridge {fe fe' : EnvV} {s s' : σ} {block : List CInfoH}
    {b : List ConstantInfo} {p₀ : Ind.BlockShape} {p₀P : ConLeche.BlockShape}
    (hok : CheckOK Pf Pf fe s) (henv : EnvWF Pf) (hrel : EnvRel Pf Pf fe (IndCtx.store s))
    (hb : denoteCIList (IndCtx.store s) block = some b) (hp : dShape (IndCtx.store s) p₀ = some p₀P)
    (hd : ∀ ms ∈ p₀P.members, ms.declared = ms.cvT) (hlps : ∀ ms ∈ p₀P.members, ms.cvT.levelParams = p₀P.lps)
    (hrun : Ind.checkBlock .verified fe block p₀ s = .ok (fe', s')) :
    IndOut Pf fe s s' (∃ env', FOk (ConLeche.checkBlock (pureOps .verified) Pf b p₀P) env' ∧
      ∃ Q, env' = Pf.pushDelta (ConLeche.blockConstants p₀P) Q) := by
  simp only [Ind.checkBlock] at hrun
  obtain ⟨⟨cs, Q⟩, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨-, rfl⟩ := AM.pure_ok h2
  obtain ⟨st, ex, kk, ⟨QP, hF, -⟩⟩ := checkBlockDelta_bridge hok henv hrel hb hp hd hlps h1
  exact ⟨st, ex, kk, ⟨_, hF, QP, rfl⟩⟩

end ConLecheX86.Link.Ind

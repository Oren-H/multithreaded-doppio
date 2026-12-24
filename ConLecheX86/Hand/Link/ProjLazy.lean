-- Holds text of con-leche (https://github.com/leanprover/con-leche; Apache License 2.0: LICENSES/con-leche-LICENSE), changed.
module

public import ConLecheX86.M3a.WhnfCoreLink
public import ConLecheX86.M3c.Link.Whnf
public import ConLecheX86.Hand.Model.ProjLazy
public import ConLecheX86.Hand.Link.ProjOneDelta
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Shift
import ConLeche.Verify.InstLevels

@[expose] public section

namespace ConLecheX86.Hand.Link.ProjLazy

open ConLeche ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Link Std.WP
open ConLecheX86.Hand.Model.ProjLazy ConLecheX86.Hand.Link.ProjOneDelta

variable {P env : Env} {fe : EnvV} {eager : Bool} {k : KnotH}

/-! ## 1. Pure helpers -/

/-- The fourteen names of `reduceNat`'s binary arm are the names of the fourteen operations. -/
theorem natBin_exists {C : Name} (hb : NatBinName C) : ∃ op : Cached.NatBinOp, C = op.name := by
  unfold NatBinName at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨.add, h⟩
  · exact ⟨.sub, h⟩
  · exact ⟨.mul, h⟩
  · exact ⟨.pow, h⟩
  · exact ⟨.beq, h⟩
  · exact ⟨.ble, h⟩
  · exact ⟨.div, h⟩
  · exact ⟨.mod, h⟩
  · exact ⟨.gcd, h⟩
  · exact ⟨.land, h⟩
  · exact ⟨.lor, h⟩
  · exact ⟨.xor, h⟩
  · exact ⟨.shiftLeft, h⟩
  · exact ⟨.shiftRight, h⟩

theorem ofName_isSome {C : Name} (hb : NatBinName C) : (Cached.NatBinOp.ofName? C).isSome = true := by
  obtain ⟨op, rfl⟩ := natBin_exists hb
  rw [ConLecheX86.Link.M3c.WhnfL.ofName_name]; rfl

/-- The operation names on handles are the names on names. -/
theorem opNameH_of {s : RState} (hs : KOKL P env fe s) {c : Handle} {C : Name} (hC : s.store.decodeN c = some C)
    (h : BinOpName C ∨ C = byteArraySizeName) : opNameH fe c = true := by
  have hI : ∀ k : WkN, M3c.wkIs fe c k = (C == k.name) := fun k => nameIs_iff hs.wf hs.view.wk hC k
  unfold opNameH
  rw [Link.M3c.WhnfL.natBinOpOfH_eq hs.toKOK hC, hI, hI]
  rcases h with (h | h) | h
  · rw [ofName_isSome h]; rfl
  · rw [show (C == WkN.byteArrayGetAsNatName.name) = true from by rw [h]; exact beq_self_eq_true _, Bool.or_true]
  · rw [show (C == WkN.byteArraySizeName.name) = true from by rw [h]; exact beq_self_eq_true _, Bool.or_true,
      Bool.true_or]

/-- `peelLams` keeps the scope. -/
theorem peelLams_WScoped {d : Nat} : ∀ {n : Nat} {T B : Expr}, Expr.WScoped d T → peelLams n T = some B →
    Expr.WScoped d B
  | 0, T, B, hw, h => by
    simp only [peelLams, Option.some.injEq] at h; subst h; exact hw
  | n + 1, T, B, hw, h => by
    cases T with
    | lam ty body =>
      simp only [peelLams] at h
      have hw' : Expr.WScoped d ty ∧ Expr.WScoped d body := by simpa [Expr.WScoped] using hw
      exact peelLams_WScoped hw'.2 h
    | _ => simp [peelLams] at h

/-- **The pure step at a one-delta instance** (full mode): the continuation is the substituted field. -/
theorem stepW_proj_oneDelta {d i : Nat} {SN : Name} {c : Name} {us : List Level} {as : List Expr}
    {cv : ConstantVal} {val : Expr} {hint : ReducibilityHint} {b : Expr} {K : Name} {us' : List Level}
    {bs : List Expr} {m : Expr}
    (hc : env.find? c = some (.defnInfo cv val hint)) (hlv : us.length = cv.levelParams.length)
    (hpeel : peelLams as.length (val.instantiateLevelParams cv.levelParams us) = some b)
    (hb : b = Expr.mkAppN (.const K us') bs)
    (hK : ∃ cvC nP nF T, env.find? K = some (.ctorInfo cvC nP nF T))
    (hn1 : as.length = 1 → us = [] → ¬ UnOpName c)
    (hn2 : as.length = 2 → us = [] → ¬ BinOpName c)
    (hk1 : bs.length = 1 → us' = [] → ¬ UnOpName K)
    (hk2 : bs.length = 2 → us' = [] → ¬ BinOpName K)
    (hrp : reduceProjCore .verified env SN i b = some m) :
    whnfCoreStepW .verified (pureFns .verified eager env) env false d
        (.proj SN i (Expr.mkAppN (.const c us) as)) = .ok (.cont (m.instantiateList as.reverse)) := by
  have hs := whnf_oneDelta (mode := .verified) (eager := eager) (d := d) hc hlv hpeel hb hK hn1 hn2 hk1 hk2
  have hr := reduceProjCore_oneDelta (mode := .verified) (sn := SN) (i := i)
    as.reverse hb hrp
  have hs' : (if false = true then whnfCore .verified eager env d (Expr.mkAppN (.const c us) as) true
      else whnf .verified eager env d (Expr.mkAppN (.const c us) as)) = .ok (b.instantiateList as.reverse) := by
    simp only [Bool.false_eq_true, ↓reduceIte]; exact hs
  rw [stepW_proj hs' hr]

/-! ## 2. The mark and the put -/

theorem getU_xPut_seen (s : RState) (pe : Handle) (e : Bool) (sl : Slot) (key : Handle) :
    (s.xPut pe fun x => { x with seen := 1 }).getU e sl key = s.getU e sl key := by
  have hb : ∀ p : XRec → Option Handle, (∀ x, p { x with seen := 1 } = p x) → p { seen := 1 } = none →
      ((s.xPut pe fun x => { x with seen := 1 }).xrec[key]?).bind p = (s.xrec[key]?).bind p := by
    intro p hp h0
    unfold RState.xPut
    split
    · rename_i x hx
      simp only [Std.HashMap.getElem?_insert]
      split
      · rename_i hk
        rw [← eq_of_beq hk, hx]
        simpa using hp x
      · rfl
    · rename_i hx
      split
      · simp only [Std.HashMap.getElem?_insert]
        split
        · rename_i hk
          rw [← eq_of_beq hk, hx]
          simpa using h0
        · rfl
      · rfl
  cases e <;> cases sl <;> simp only [RState.getU, RState.xPut_t1, RState.xPut_t2] <;>
    first | exact hb _ (fun _ => rfl) rfl | exact ConLecheX86.Link.RState.xGet_eq s pe key (fun _ => rfl) rfl

/-- `getU_xPut_seen` as an equation of the slot's read functions (the form `RState.memos` holds them in). -/
theorem getU_xPut_seen_fun (s : RState) (pe : Handle) (e : Bool) (sl : Slot) :
    (s.xPut pe fun x => { x with seen := 1 }).getU e sl = s.getU e sl :=
  funext (getU_xPut_seen s pe e sl)

/-- The mark's write keeps the binary memo's reads (`getB` reads the PAIR only). -/
theorem getB_xPut_seen (s : RState) (pe : Handle) (e : Bool) :
    (s.xPut pe fun x => { x with seen := 1 }).getB e = s.getB e := by
  rw [RState.xPut_eq]
  rfl

/-- The mark's write keeps both memo sets. -/
theorem memos_xPut_seen (s : RState) (pe : Handle) (e : Bool) :
    (s.xPut pe fun x => { x with seen := 1 }).memos e = s.memos e := by
  have hW : (s.xPut pe fun x => { x with seen := 1 }).getW = s.getW := RState.getW_xPut s pe fun _ => rfl
  have hP : (s.xPut pe fun x => { x with seen := 1 }).wayAt = s.wayAt := by rw [RState.xPut_eq]; rfl
  have h2 : (s.xPut pe fun x => { x with seen := 1 }).pair2 = s.pair2 := by rw [RState.xPut_eq]
  simp only [RState.memos, getU_xPut_seen_fun, getB_xPut_seen, hW, hP, h2]

/-- **The mark keeps `KOK`**: it changes only `xrec`, and both memo sets are the old ones. -/
theorem KOK.xPut_seen {s : RState} (h : KOK P env fe s) (pe : Handle) :
    KOK P env fe (s.xPut pe fun x => { x with seen := 1 }) :=
  KOK.tables h (ConLecheX86.Link.RState.xPut_tables ..)
    (by rw [RState.plain, memos_xPut_seen, ← RState.plain]; exact h.plain)
    (by rw [RState.eagerM, memos_xPut_seen, ← RState.eagerM]; exact h.eagerM)

/-- **The mark keeps `KOKL`.** -/
theorem KOKL.xPut_seen {s : RState} (h : KOKL P env fe s) (pe : Handle) :
    KOKL P env fe (s.xPut pe fun x => { x with seen := 1 }) :=
  h.frame (KOK.xPut_seen h.toKOK pe) (by rw [RState.xPut_eq]) (by rw [RState.xPut_eq])
    (by rw [RState.xPut_store]; exact Store.Ext.refl _) (by rw [RState.xPut_eq]; rfl)

/-- **`kr_x_seen`'s model keeps the invariant and the store.** -/
theorem xSeenH_runs {s₀ : RState} (hs : KOKL P env fe s₀) (pe : Handle) :
    RunsA P env fe s₀ (xSeenH pe) (fun _ _ => True) := by
  intro r s' hr
  rw [xSeenH_run] at hr
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hr)
  unfold seenPut
  split
  · exact ⟨KOKL.xPut_seen hs pe, by rw [RState.xPut_store]; exact Store.Ext.refl _, trivial⟩
  · exact ⟨hs, Store.Ext.refl _, trivial⟩

/-- The `whnf` slot's pure entry point is con-leche's `whnf`. -/
theorem slotOp_whnf (eager : Bool) (env : Env) : Slot.op eager env .whnf = whnf .verified eager env := rfl

/-- **A backed put keeps the invariant** (`kr_x_put` at the key `key`, the refresh then the policy). -/
theorem putUM_runsA {s₀ : RState} (hs : KOKL P env fe s₀) (henv : EnvWF env) {sl : Slot} {key v : Handle} {a b : Expr}
    (ha : s₀.store.decodeE key = some a) (hb : s₀.store.decodeE v = some b) {d₀ : Nat} (hw : Expr.WScoped d₀ a)
    (hop : ∀ d, Expr.wscopedB d a = true → sl.op eager env d a = .ok b) (hc : SlotCount P env eager s₀.store sl a := by exact .of_ne (by decide)) :
    RunsA P env fe s₀ (putUM fe eager sl key v) (fun _ _ => True) := by
  intro r s' hr
  rw [putUM_run] at hr
  cases hf : s₀.freshFor fe key with
  | none => simp only [hf] at hr; cases hr
  | some s₂ =>
    simp only [hf, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    obtain ⟨hs₂, -, -, hx₂, -⟩ := hs.freshFor ha hf
    refine ⟨hs₂.putU henv (decodeE_ext hx₂ ha) (decodeE_ext hx₂ hb) hw hop (hc.ext hx₂), ?_, trivial⟩
    rw [RState.store_putU]
    exact hx₂

/-! ## 3. The reads of `proj_lazy` -/

/-- The answer of `proj_lazy`: a field decodes to the full-mode pure step's continuation at the projection. -/
def PLAns (eager : Bool) (env : Env) (d : Nat) (SN : Name) (i : Nat) (PE : Expr) (st : Store)
    (o : Option Handle) : Prop :=
  ∀ f, o = some f → ∃ M, st.decodeE f = some M ∧ Expr.WScoped d M ∧
    whnfCoreStepW .verified (pureFns .verified eager env) env false d (.proj SN i PE) = .ok (.cont M)

theorem PLAns.none' {s : RState} (hs : KOKL P env fe s) {d i : Nat} {SN : Name} {PE : Expr} :
    RunsA P env fe s (pure none : RM (Option Handle)) (PLAns eager env d SN i PE) :=
  RunsA.pure' hs (fun _ hf => nomatch hf)

/-- The memo probe reads the state only. -/
theorem probeU_state {sl : Slot} {key : Handle} {s s' : RState} {o : Option Handle}
    (h : probeU fe eager sl key s = .ok (o, s')) : s' = s := by
  simp only [probeU, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    Except.pure, Except.bind] at h
  cases hq : ((s.memos eager).get sl).get? key with
  | some r =>
    rw [hq] at h
    exact (congrArg Prod.snd (Except.ok.inj h)).symm
  | none =>
    rw [hq] at h
    cases hb : fe.ovl.isEmpty with
    | false =>
      simp only [hb, Bool.not_false, ite_true] at h
      exact (congrArg Prod.snd (Except.ok.inj h)).symm
    | true =>
      simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false] at h
      exact (congrArg Prod.snd (Except.ok.inj h)).symm

/-- `peelLamsH` reads the store only; a body it answers decodes to `peelLams` of the decode. -/
theorem peelLamsH_run : ∀ (n : Nat) {s s' : RState} {t : Handle} {T : Expr} {o : Option Handle},
    s.store.decodeE t = some T → peelLamsH n t s = .ok (o, s') →
    s' = s ∧ ∀ b, o = some b → ∃ B, s.store.decodeE b = some B ∧ peelLams n T = some B
  | 0, s, s', t, T, o, ht, h => by
    simp only [peelLamsH] at h
    obtain ⟨rfl, rfl⟩ := RM.pureA_ok.mp h
    exact ⟨rfl, fun b hb => ⟨T, by cases hb; exact ht, rfl⟩⟩
  | n + 1, s, s', t, T, o, ht, h => by
    simp only [peelLamsH] at h
    obtain ⟨v, s₁, h1, h2⟩ := RM.bindA_ok.mp h
    obtain ⟨hv, rfl⟩ := Red.view_ok.mp h1
    cases v
    case lam ty body =>
      obtain ⟨TT, B, rfl, -, hB⟩ := decodeE_lam_of_view hv ht
      have := peelLamsH_run n hB h2
      simpa only [peelLams] using this
    all_goals
      obtain ⟨rfl, rfl⟩ := RM.pureA_ok.mp h2
      exact ⟨rfl, fun b hb => nomatch hb⟩

/-! ### The levels, put into the wanted part -/

/-- Putting levels in keeps the scope. -/
theorem WScoped_instLP (ks : List Name) (us : List Level) : ∀ {e : Expr} {d : Nat}, Expr.WScoped d e →
    Expr.WScoped d (e.instantiateLevelParams ks us) := by
  intro e
  induction e <;> intro d h <;> simp_all [Expr.WScoped, Expr.instantiateLevelParams]

/-- `e` at the levels, unless it is there already (`kv`: the constant cache's answer at the constant). -/
def lvE (kv : Option Handle) (ks : List Name) (us : List Level) (e : Expr) : Expr :=
  match kv with
  | some _ => e
  | none => e.instantiateLevelParams ks us

/-- **`const_inst_at`'s model**: the term at the constant's levels. -/
theorem constInstH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {h e : Handle} {C : Name} {US : List Level} {cv : ConstantVal}
    {val E : Expr} {hint : ReducibilityHint} (hh : s₀.store.decodeE h = some (.const C US))
    (hf : env.find? C = some (.defnInfo cv val hint)) (he : s₀.store.decodeE e = some E) :
    RunsA P env fe s₀ (constInstH fe h e) (fun st r => st.decodeE r = some (E.instantiateLevelParams cv.levelParams US)) := by
  unfold constInstH
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  cases v
  case const c us =>
    obtain ⟨C', US', hCeq, hC, hUS⟩ := decodeE_const_of_view hv hh
    simp only [Expr.const.injEq] at hCeq
    obtain ⟨rfl, rfl⟩ := hCeq
    dsimp only
    refine RunsA.bind_read (fun a s₁ h => (Red.findC_ok.mp h).2) ?_
    intro o ho
    have hfv := Link.M3c.rd_findV hs.view hC
    rw [← (Red.findC_ok.mp ho).1] at hfv
    cases o with
    | none => exact RunsA.throw'
    | some ci =>
      obtain ⟨CI, hCI, hfind⟩ := hfv
      rw [hf] at hfind
      obtain rfl := Option.some.inj hfind
      have hdc := Link.M3c.rd_decCI hCI
      cases ci with
      | defnInfo cvh x hint' =>
        obtain ⟨cv', val', hcv, hx, heq⟩ := hdc
        simp only [ConstantInfo.defnInfo.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        exact triple_iff_run.mp (Link.M3c.instLevelParamsH_spec hs (Link.M3c.rd_decCV hcv).2.1 hUS he)
      | _ => obtain ⟨_, h1⟩ := hdc; revert h1; simp
  all_goals exact RunsA.throw'

/-- A computation that leaves the constant cache as it is. -/
def CvSame {α : Type} (m : RM α) : Prop := ∀ s s' a, m s = .ok (a, s') → s'.constVal = s.constVal

theorem CvSame.bind {α β : Type} {m : RM α} {f : α → RM β} (h1 : CvSame m) (h2 : ∀ a, CvSame (f a)) : CvSame (m >>= f) := by
  intro s s' b h
  obtain ⟨a, s₁, ha, hb⟩ := RM.bindA_ok.mp h
  exact (h2 a s₁ s' b hb).trans (h1 s s₁ a ha)

theorem CvSame.read {α : Type} {m : RM α} (h : ∀ s s' a, m s = .ok (a, s') → s' = s) : CvSame m :=
  fun s s' a ha => by rw [h s s' a ha]

theorem CvSame.pure {α : Type} (a : α) : CvSame (pure a : RM α) :=
  CvSame.read fun _ _ _ h => (RM.pureA_ok.mp h).2.symm ▸ rfl

theorem CvSame.mkE (v : NodeE) : CvSame (Red.mkE v) := by
  intro s s' a h
  obtain ⟨st', -, rfl⟩ := Link.M3c.rd_runW_ok.mp h
  rfl

theorem CvSame.projCertH (c : Handle) (args : List Handle) : CvSame (projCertH fe c args) := by
  unfold ConLecheX86.Model.projCertH
  refine CvSame.bind (CvSame.read fun _ _ _ h => (Red.findC_ok.mp h).2) fun o => ?_
  split
  · exact CvSame.bind (CvSame.read fun _ _ _ h => (Prod.mk.inj (Except.ok.inj h)).2.symm) fun _ => CvSame.pure _
  · exact CvSame.pure _

/-- `reduceProjCoreH` on a term that is no literal of bytes leaves the constant cache: it reads, and makes at most a node. -/
theorem reduceProjCoreH_constVal {sn b : Handle} {i : Nat} {s s' : RState} {o : Option Handle} {v : NodeE}
    (hv : s.store.viewE? b = some v) (hb : ∀ w, v ≠ .strLit w) (h : reduceProjCoreH fe sn i b s = .ok (o, s')) :
    s'.constVal = s.constVal := by
  unfold reduceProjCoreH at h
  obtain ⟨v', s₁, h1, h2⟩ := RM.bindA_ok.mp h
  obtain ⟨hv', rfl⟩ := Red.view_ok.mp h1
  rw [hv] at hv'
  obtain rfl := Option.some.inj hv'
  refine (?_ : CvSame _) _ _ _ h2
  split
  · exact absurd rfl (hb _)
  refine CvSame.bind (CvSame.read fun _ _ _ h => (Red.findProj_ok.mp h).2) fun oe => ?_
  split
  · refine CvSame.bind (CvSame.read fun _ _ _ h => (Red.appFn_ok.mp h).2) fun hd => ?_
    refine CvSame.bind (CvSame.read fun _ _ _ h => (Red.view_ok.mp h).2) fun vh => ?_
    split
    · refine CvSame.bind (CvSame.read fun _ _ _ h => (Red.appArgs_ok.mp h).2) fun args => ?_
      refine CvSame.bind (CvSame.read fun _ _ _ h => (Red.lsLen_ok.mp h).2) fun nus => ?_
      split
      · have hj : ∀ c' arg : Handle, CvSame (projCertH fe c' args >>= fun c =>
            if c = true then pure (some arg) else (pure none : RM (Option Handle))) := fun c' arg => by
          refine CvSame.bind (CvSame.projCertH _ _) fun c => ?_
          split <;> exact CvSame.pure _
        dsimp only
        split
        · exact CvSame.bind (CvSame.pure _) fun arg => hj _ arg
        · exact CvSame.bind (CvSame.mkE _) fun arg => hj _ arg
      · exact CvSame.pure _
    · exact CvSame.pure _
  · exact CvSame.pure _

/-- `kr_x_seen`'s model leaves the constant cache. -/
theorem xSeenH_constVal {pe : Handle} {s s' : RState} {a : Nat} (h : xSeenH pe s = .ok (a, s')) :
    s'.constVal = s.constVal := by
  rw [xSeenH_run] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  unfold seenPut
  split
  · rw [RState.xPut_eq]
  · rfl

theorem probeConstVal_run (k : Handle) (s : RState) : probeConstVal k s = .ok (s.constVal.get? k, s) := rfl

theorem askSeenH_ok {pe : Handle} {s s' : RState} {a : Nat} (h : askSeenH pe s = .ok (a, s')) :
    ∃ s₁ n, xSeenH pe s = .ok (a, s₁) ∧ s' = s₁.cnt n := by
  unfold askSeenH at h
  obtain ⟨s0, s2, h0, h'⟩ := RM.bindA_ok.mp h
  cases h0
  obtain ⟨b, s₁, h1, h2⟩ := RM.bindA_ok.mp h'
  split at h2
  · cases h2; exact ⟨_, _, h1, rfl⟩
  · cases h2; exact ⟨_, _, h1, (cnt_self _).symm⟩

theorem askSeenH_runs {s₀ : RState} (hs : KOKL P env fe s₀) (pe : Handle) : RunsA P env fe s₀ (askSeenH pe) (fun _ _ => True) := by
  intro a s' h
  obtain ⟨s₁, n, h1, rfl⟩ := askSeenH_ok h
  obtain ⟨g1, g2, -⟩ := xSeenH_runs hs pe a s₁ h1
  exact ⟨g1.hm _ rfl rfl, g2, trivial⟩

theorem askSeenH_constVal {pe : Handle} {s s' : RState} {a : Nat} (h : askSeenH pe s = .ok (a, s')) : s'.constVal = s.constVal := by
  obtain ⟨s₁, n, h1, rfl⟩ := askSeenH_ok h
  exact (show (s₁.cnt n).constVal = s₁.constVal from rfl).trans (xSeenH_constVal h1)

/-- **The part at the constant's levels** (`atLevelsH`). -/
theorem atLevelsH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {h f : Handle} {C : Name} {US : List Level} {cv : ConstantVal}
    {val F : Expr} {hint : ReducibilityHint} (hh : s₀.store.decodeE h = some (.const C US))
    (hf : env.find? C = some (.defnInfo cv val hint)) (hF : s₀.store.decodeE f = some F) :
    RunsA P env fe s₀ (atLevelsH fe h f)
      (fun st r => st.decodeE r = some (lvE (s₀.constVal.get? h) cv.levelParams US F)) := by
  unfold atLevelsH
  refine RunsA.bind_read (fun a s₁ h => (Prod.mk.inj (Except.ok.inj h)).2.symm) ?_
  intro o ho
  rw [probeConstVal_run] at ho
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj ho)
  cases hk : s₀.constVal.get? h with
  | some v => exact RunsA.pure' hs hF
  | none => exact RunsA.asks (constInstH_runs hs.asked hh hf hF)

/-- **The body and the field at the constant's levels** (`partsAtH`): the field where the mark's answer is 0, the body otherwise. -/
theorem partsAtH_runs {s₀ : RState} (hs : KOKL P env fe s₀) {h b f : Handle} {C : Name} {US : List Level} {cv : ConstantVal}
    {val B F : Expr} {hint : ReducibilityHint} {na a : Nat} (hh : s₀.store.decodeE h = some (.const C US))
    (hf : env.find? C = some (.defnInfo cv val hint)) (hlv : US.length = cv.levelParams.length)
    (hB : s₀.store.decodeE b = some B) (hF : s₀.store.decodeE f = some F)
    (hpl : peelLams na (val.instantiateLevelParams cv.levelParams US) =
      some (lvE (s₀.constVal.get? h) cv.levelParams US B)) :
    RunsA P env fe s₀ (partsAtH fe h na a b f) (fun st r => ∀ b' f', r = some (b', f') →
      (a = 0 → st.decodeE f' = some (lvE (s₀.constVal.get? h) cv.levelParams US F)) ∧
      (a ≠ 0 → st.decodeE b' = some (lvE (s₀.constVal.get? h) cv.levelParams US B))) := by
  unfold partsAtH
  refine RunsA.bind_read (fun a s₁ h => (Prod.mk.inj (Except.ok.inj h)).2.symm) ?_
  intro o ho
  rw [probeConstVal_run] at ho
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj ho)
  cases hk : s₀.constVal.get? h with
  | some v =>
    refine RunsA.pure' hs ?_
    intro b' f' he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact ⟨fun _ => hF, fun _ => hB⟩
  | none =>
    rw [hk] at hpl
    dsimp only
    split
    · rename_i ha
      refine RunsA.bind (RunsA.asks (constInstH_runs hs.asked hh hf hF)) ?_
      intro f₁ s₁ _ hs₁ hx₁ hf₁
      refine RunsA.pure' hs₁ ?_
      intro b' f' he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨fun _ => hf₁, fun h => absurd ha h⟩
    · rename_i ha
      have hcvr : RunsA P env fe s₀ (asks (M3c.constValH fe h)) (fun st r => ∃ cv val hint,
          env.find? C = some (.defnInfo cv val hint) ∧
            st.decodeE r = some (val.instantiateLevelParams cv.levelParams US)) :=
        RunsA.asks <| triple_iff_run.mp (constValAtFH_step Link.M3c.rd_constValMiss s₀.asked h C US hs.asked hh fun _ _ _ hf' => by
          rw [hf] at hf'; cases hf'; exact hlv)
      refine RunsA.bind hcvr ?_
      intro v s₁ _ hs₁ hx₁ ⟨cv', val', hint', hf', hvd⟩
      rw [hf] at hf'
      simp only [Option.some.injEq, ConstantInfo.defnInfo.injEq] at hf'
      obtain ⟨rfl, rfl, rfl⟩ := hf'
      refine RunsA.bind_read (fun a s₂ h => (peelLamsH_run _ hvd h).1) ?_
      intro ob hob
      have hp := (peelLamsH_run _ hvd hob).2
      cases ob with
      | none => exact RunsA.pure' hs₁ (fun _ _ he => nomatch he)
      | some b₁ =>
        obtain ⟨B₁, hB₁, hpB₁⟩ := hp b₁ rfl
        rw [hpl] at hpB₁
        obtain rfl := Option.some.inj hpB₁
        refine RunsA.pure' hs₁ ?_
        intro b' f' he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        exact ⟨fun h => absurd h ha, fun _ => hB₁⟩

/-- The facts of the leveled body: a constant spine of the same head name and argument count, with levels only where the body has. -/
theorem lvE_spine (kv : Option Handle) (ks : List Name) (us : List Level) (K : Name) (us' : List Level) (bs : List Expr) :
    ∃ vs xs, lvE kv ks us (Expr.mkAppN (.const K us') bs) = Expr.mkAppN (.const K vs) xs ∧ xs.length = bs.length ∧
      (vs = [] → us' = []) := by
  cases kv with
  | some _ => exact ⟨us', bs, rfl, rfl, id⟩
  | none =>
    refine ⟨us'.map (Level.subst ks us), bs.map (·.instantiateLevelParams ks us), ?_, List.length_map .., List.map_eq_nil_iff.mp⟩
    show (Expr.mkAppN (.const K us') bs).instantiateLevelParams ks us = _
    rw [ConLeche.instantiateLevelParams_mkAppN, Expr.instantiateLevelParams]

theorem lvE_proj {kv : Option Handle} {ks : List Name} {us : List Level} {SN : Name} {i : Nat} {b : Expr} {K : Name}
    {us' : List Level} {bs : List Expr} {m : Expr} (hb : b = Expr.mkAppN (.const K us') bs)
    (hrp : reduceProjCore .verified env SN i b = some m) :
    reduceProjCore .verified env SN i (lvE kv ks us b) = some (lvE kv ks us m) := by
  cases kv with
  | some _ => exact hrp
  | none => exact reduceProjCore_instLP ks us hb hrp

theorem lvE_peel {kv : Option Handle} {ks : List Name} {us : List Level} {n : Nat} {t b : Expr} (h : peelLams n t = some b) :
    peelLams n (lvE kv ks us t) = some (lvE kv ks us b) := by
  cases kv with
  | some _ => exact h
  | none => exact peelLams_instLP ks us h

/-- **`proj_lazy` from the head**: with `h` the head of `pe` and `na` its argument count, a field answered decodes
to the full-mode pure step's continuation at `.proj SN i PE`. -/
theorem projLazyAtH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d i na : Nat}
    {sn pe h : Handle} {SN : Name} {PE : Expr} (hs : KOKL P env fe s₀)
    (hsn : s₀.store.decodeN sn = some SN) (hpe : s₀.store.decodeE pe = some PE) (hw : Expr.WScoped d PE)
    (hh : s₀.store.decodeE h = some PE.getAppFn) (hna : na = PE.getAppArgs.length) :
    RunsA P env fe s₀ (projLazyAtH fe eager sn i pe h na) (PLAns eager env d SN i PE) := by
  unfold projLazyAtH
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  cases v
  case const c us =>
    obtain ⟨C, US, hCeq, hC, hUS⟩ := decodeE_const_of_view hv hh
    have hPE : PE = Expr.mkAppN (.const C US) PE.getAppArgs := by
      rw [← hCeq]; exact (Expr.mkAppN_getApp PE).symm
    dsimp only
    refine RunsA.bind_read (fun a s₁ h => (Link.M3c.rd_levelsNilQH_ok.mp h).2) ?_
    intro l1 hl1
    have hl1' : l1 = US.isEmpty := by
      rw [(Link.M3c.rd_levelsNilQH_ok.mp hl1).1, Link.M3c.rd_levelsNil hUS]
    split
    · exact PLAns.none' hs
    rename_i hT2
    refine RunsA.bind_read (fun a s₁ h => (Link.M3c.rd_levelsNilQH_ok.mp h).2) ?_
    intro l2 hl2
    have hl2' : l2 = US.isEmpty := by
      rw [(Link.M3c.rd_levelsNilQH_ok.mp hl2).1, Link.M3c.rd_levelsNil hUS]
    split
    · exact PLAns.none' hs
    rename_i hT1
    have hn1 : PE.getAppArgs.length = 1 → US = [] → ¬ UnOpName C := by
      intro h1 hU hCs
      refine hT1 ⟨by lia, by rw [hl2', hU]; rfl, ?_⟩
      have hI : ∀ k : WkN, M3c.wkIs fe c k = (C == k.name) := fun k => nameIs_iff hs.wf hs.view.wk hC k
      rw [hI, hI]
      rcases hCs with h | h
      · exact .inl (by rw [h]; exact beq_self_eq_true _)
      · exact .inr (by rw [h]; exact beq_self_eq_true _)
    have hn2 : PE.getAppArgs.length = 2 → US = [] → ¬ BinOpName C := by
      intro h1 hU hb
      exact hT2 ⟨by lia, by rw [hl1', hU]; rfl, opNameH_of hs hC (.inl hb)⟩
    refine RunsA.bind_read (fun a s₁ h => (Red.findC_ok.mp h).2) ?_
    intro o ho
    have hfv := Link.M3c.rd_findV hs.view hC
    rw [← (Red.findC_ok.mp ho).1] at hfv
    cases o with
    | none => exact PLAns.none' hs
    | some ci =>
      obtain ⟨CI, hCI, hfind⟩ := hfv
      have hdc := Link.M3c.rd_decCI hCI
      cases ci
      case defnInfo cvh x hint =>
        obtain ⟨cv, val, hcv, hx, rfl⟩ := hdc
        dsimp only
        refine RunsA.bind_read (fun a s₁ h => (Red.lsLen_ok.mp h).2) ?_
        intro nus hnus
        have hnus' : nus = US.length := lsLen_of_decodeLs hUS (Red.lsLen_ok.mp hnus).1
        have hlps : cv.levelParams.length = cvh.lps.length :=
          Link.M3c.rd_mapM_length (Link.M3c.rd_decCV hcv).2.1
        split
        · rename_i hlen
          have hlv : US.length = cv.levelParams.length := by lia
          · have hh' : s₀.store.decodeE h = some (.const C US) := by rw [hh, hCeq]
            refine RunsA.bind_read (fun a s₁ h => (Prod.mk.inj (Except.ok.inj h)).2.symm) ?_
            intro kv hkv
            rw [probeConstVal_run] at hkv
            replace hkv := (Prod.mk.inj (Except.ok.inj hkv)).1
            obtain ⟨T, hT, hTl⟩ : ∃ T, s₀.store.decodeE (kv.getD x) = some T ∧
                lvE kv cv.levelParams US T = val.instantiateLevelParams cv.levelParams US := by
              cases kv with
              | none => exact ⟨val, hx, rfl⟩
              | some v =>
                obtain ⟨n', us', cv', val', hint', hk', -, hf', hi, -⟩ := hs.constVal h v hkv
                rw [hh'] at hk'
                simp only [Option.some.injEq, Expr.const.injEq] at hk'
                obtain ⟨rfl, rfl⟩ := hk'
                rw [hfind] at hf'
                simp only [Option.some.injEq, ConstantInfo.defnInfo.injEq] at hf'
                obtain ⟨rfl, rfl, rfl⟩ := hf'
                exact ⟨_, hi, rfl⟩
            refine RunsA.bind_read (fun a s₂ h => (peelLamsH_run _ hT h).1) ?_
            intro ob hob
            have hpl := (peelLamsH_run _ hT hob).2
            cases ob with
            | none => exact PLAns.none' hs
            | some b =>
              obtain ⟨B, hB, hpB⟩ := hpl b rfl
              have hTf : T.hasFvar = false := by
                have h := (unfoldDefinition_value_wf henv hfind US).1
                rw [← hTl] at h
                cases kv with
                | some _ => exact h
                | none => rwa [lvE, ConLeche.Expr.hasFvar_instantiateLevelParams] at h
              have hwB : Expr.WScoped d B := peelLams_WScoped (Expr.WScoped.of_not_hasFvar hTf) hpB
              dsimp only
              refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
              intro vb hvb
              split
              · exact PLAns.none' hs
              rename_i hnl
              refine RunsA.bind (reduceProjCoreH_runs henv hs hsn hB hwB) ?_
              intro of s₂ hr₂ hs₂ hx₂ ⟨O, hO, hrel⟩
              have hcv₂ : s₂.constVal.get? h = kv := by
                rw [reduceProjCoreH_constVal (Red.view_ok.mp hvb).1 (fun w hw => hnl w hw) hr₂, hkv]
              cases of with
              | none => exact PLAns.none' hs₂
              | some f0 =>
                cases O with
                | none => exact absurd hrel id
                | some m =>
                  replace hO := Except.ok.inj hO
                  obtain ⟨hm, hwm⟩ := hrel
                  dsimp only
                  refine RunsA.bind_read (fun a s h => (Red.appFn_ok.mp h).2) ?_
                  intro hb' hhb
                  have hHB := appFnS_decode (decodeE_ext hx₂ hB) (Red.appFn_ok.mp hhb).1
                  refine RunsA.bind_read (fun a s h => (Red.view_ok.mp h).2) ?_
                  intro vk hvkr
                  have hvk := (Red.view_ok.mp hvkr).1
                  cases vk
                  case const kk us' =>
                    obtain ⟨K, US', hKeq, hK, hUS'⟩ := decodeE_const_of_view hvk hHB
                    dsimp only
                    split
                    · exact PLAns.none' hs₂
                    rename_i hT3
                    have hBeq : B = Expr.mkAppN (.const K US') B.getAppArgs := by
                      rw [← hKeq]; exact (Expr.mkAppN_getApp B).symm
                    have hO' : reduceProjCore .verified env SN i
                        (Expr.mkAppN (.const K US') B.getAppArgs) = some m := by
                      rw [← hBeq]; exact hO
                    have hctor := reduceProjCore_ctor hO'
                    obtain ⟨vs, xs, hBL, hxl, hvs⟩ := lvE_spine kv cv.levelParams US K US' B.getAppArgs
                    rw [← hBeq] at hBL
                    have hOL := lvE_proj (kv := kv) (ks := cv.levelParams) (us := US) hBeq hO
                    have hwmL : Expr.WScoped d (lvE kv cv.levelParams US m) := by
                      cases kv with
                      | some _ => exact hwm
                      | none => exact WScoped_instLP _ _ hwm
                    have hwBL : Expr.WScoped d (lvE kv cv.levelParams US B) := by
                      cases kv with
                      | some _ => exact hwB
                      | none => exact WScoped_instLP _ _ hwB
                    have hk1 : xs.length = 1 → vs = [] → ¬ UnOpName K := by
                      intro _ _ hKs
                      rcases hKs with h | h
                      · refine hT3 (Or.inl ?_)
                        have hI : M3c.wkIs fe kk .natSuccName = (K == natSuccName) :=
                          nameIs_iff hs₂.wf hs₂.view.wk hK .natSuccName
                        rw [hI, h]; exact beq_self_eq_true _
                      · exact hT3 (Or.inr (opNameH_of hs₂ hK (.inr h)))
                    have hk2 : xs.length = 2 → vs = [] → ¬ BinOpName K := by
                      intro _ _ hb
                      exact hT3 (Or.inr (opNameH_of hs₂ hK (.inl hb)))
                    have hpBL : peelLams na (val.instantiateLevelParams cv.levelParams US) =
                        some (lvE kv cv.levelParams US B) := by
                      rw [← hTl]; exact lvE_peel hpB
                    have hpB' : peelLams PE.getAppArgs.length (val.instantiateLevelParams cv.levelParams US) =
                        some (lvE kv cv.levelParams US B) := by
                      rw [← hna]; exact hpBL
                    have hstep := stepW_proj_oneDelta (eager := eager) (d := d) (i := i) (SN := SN) hfind hlv hpB'
                      hBL hctor hn1 hn2 hk1 hk2 hOL
                    rw [← hPE] at hstep
                    have hwas : ∀ v ∈ PE.getAppArgs.reverse, Expr.WScoped d v :=
                      fun v hv => Expr.WScoped.getAppArgs hw v (List.mem_reverse.mp hv)
                    split
                    ·
                      rename_i h0
                      refine RunsA.bind (atLevelsH_runs hs₂ (decodeE_ext hx₂ hh') hfind hm) ?_
                      intro f₁ s₃ _ hs₃ hx₃ hf₁
                      rw [hcv₂] at hf₁
                      refine RunsA.pure' hs₃ ?_
                      intro f hf
                      cases hf
                      have hnil : PE.getAppArgs = [] := List.eq_nil_of_length_eq_zero (by lia)
                      refine ⟨_, hf₁, hwmL, ?_⟩
                      rw [hstep, hnil, List.reverse_nil, Expr.instantiateList_nil]
                    ·
                      refine RunsA.bind (askSeenH_runs hs₂ pe) ?_
                      intro a s₃ hr₃ hs₃ hx₃ _
                      have hcv₃ : s₃.constVal.get? h = kv := by rw [askSeenH_constVal hr₃, hcv₂]
                      split
                      · exact PLAns.none' hs₃
                      have hx₀₃ := hx₂.trans hx₃
                      refine RunsA.bind (partsAtH_runs (na := na) (a := a) hs₃ (decodeE_ext hx₀₃ hh') hfind hlv
                        (decodeE_ext hx₀₃ hB) (decodeE_ext hx₃ hm) (by rw [hcv₃]; exact hpBL)) ?_
                      intro op s₄ _ hs₄ hx₄ hparts
                      rw [hcv₃] at hparts
                      cases op with
                      | none => exact PLAns.none' hs₄
                      | some p =>
                      obtain ⟨b', f'⟩ := p
                      obtain ⟨hpf, hpb⟩ := hparts b' f' rfl
                      dsimp only
                      have hx₀₄ := hx₀₃.trans hx₄
                      refine RunsA.bind (Red.appArgsArr_runs hs₄ (decodeE_ext hx₀₄ hpe)) ?_
                      intro args s₅ _ hs₅ hx₅ ⟨As, hAs, hAsL⟩
                      have hsz : na = As.size := by rw [hna, ← hAsL, Array.length_toList]
                      have hext : (As.extract 0 na).toList = PE.getAppArgs := by
                        rw [hsz, Array.extract_size]; exact hAsL
                      split
                      ·
                        rename_i ha0
                        refine RunsA.bind (askRangeH_runs hs₅ (decodeE_ext hx₅ (hpf ha0)) hAs) ?_
                        intro r s₆ _ hs₆ hx₆ hr
                        refine RunsA.pure' hs₆ ?_
                        intro f hf
                        cases hf
                        rw [hext] at hr
                        exact ⟨_, hr, Expr.WScoped.instantiateList hwas 0 hwmL, hstep⟩
                      ·
                        rename_i ha0
                        have hwh : ∀ d', whnf .verified eager env d' PE =
                            .ok ((lvE kv cv.levelParams US B).instantiateList PE.getAppArgs.reverse) := by
                          intro d'
                          have h1 := whnf_oneDelta (mode := .verified) (eager := eager) (d := d') hfind hlv hpB'
                            hBL hctor hn1 hn2 hk1 hk2
                          rw [← hPE] at h1
                          exact h1
                        refine RunsA.bind (askRangeH_runs hs₅ (decodeE_ext hx₅ (hpb ha0)) hAs) ?_
                        intro e' s₆ _ hs₆ hx₆ he'
                        rw [hext] at he'
                        have hx₀₆ := hx₀₄.trans (hx₅.trans hx₆)
                        have hct : SlotCount P env eager s₆.store .whnf PE := fun _ he => by
                          have h1 := whnfLoop_oneDelta (mode := .verified) (eager := false) (d := d) 0 hfind hlv hpB'
                            hBL hctor hn1 hn2 hk1 hk2
                          rw [← hPE] at h1
                          exact Counted.of_run henv hw h1 (by rw [RoundBudget.ownRounds_eq]; decide)
                        refine RunsA.bind (putUM_runsA hs₆ henv (decodeE_ext hx₀₆ hpe) he' hw
                          (fun d' _ => by rw [slotOp_whnf]; exact hwh d') hct) ?_
                        intro u s₇ _ hs₇ hx₇ _
                        have hwe : Expr.WScoped d ((lvE kv cv.levelParams US B).instantiateList PE.getAppArgs.reverse) :=
                          Expr.WScoped.instantiateList hwas 0 hwBL
                        refine RunsA.mono (reduceProjCoreH_runs henv hs₇ (decodeN_ext (hx₀₆.trans hx₇) hsn)
                          (decodeE_ext hx₇ he') hwe) ?_
                        intro st o _ ⟨O, hO₂, hrel₂⟩ f hf
                        cases hf
                        cases O with
                        | none => exact absurd hrel₂ id
                        | some m₂ =>
                          obtain ⟨hm₂, hwm₂⟩ := hrel₂
                          have hs' : (if false = true then whnfCore .verified eager env d PE true
                              else whnf .verified eager env d PE) =
                                .ok ((lvE kv cv.levelParams US B).instantiateList PE.getAppArgs.reverse) := by
                            simp only [Bool.false_eq_true, ↓reduceIte]
                            exact hwh d
                          exact ⟨m₂, hm₂, hwm₂, by rw [stepW_proj hs' (Except.ok.inj hO₂)]⟩
                  all_goals exact PLAns.none' hs₂
        · exact PLAns.none' hs
      all_goals exact PLAns.none' hs
  all_goals exact PLAns.none' hs

theorem projLazyH_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k) {s₀ : RState} {d i : Nat}
    {sn pe : Handle} {SN : Name} {PE : Expr} (hs : KOKL P env fe s₀)
    (hsn : s₀.store.decodeN sn = some SN) (hpe : s₀.store.decodeE pe = some PE) (hw : Expr.WScoped d PE) :
    RunsA P env fe s₀ (projLazyH fe eager sn i pe) (PLAns eager env d SN i PE) := by
  unfold projLazyH
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  cases v
  case app f a =>
    dsimp only
    refine RunsA.bind_read (fun a s₁ h => probeU_state h) ?_
    intro po _
    cases po with
    | some _ => exact PLAns.none' hs
    | none =>
      dsimp only
      refine RunsA.bind_read (fun a s₁ h => (Red.numArgs_ok.mp h).2) ?_
      intro na hna
      have hna' := numArgsS_decode hpe (Red.numArgs_ok.mp hna).1
      refine RunsA.bind_read (fun a s₁ h => (Red.appFn_ok.mp h).2) ?_
      intro hd hhd
      have hH := appFnS_decode hpe (Red.appFn_ok.mp hhd).1
      exact projLazyAtH_runs henv hk hs hsn hpe hw hH (by lia)
  case const c us =>
    dsimp only
    refine RunsA.bind_read (fun a s₁ h => probeU_state h) ?_
    intro po _
    cases po with
    | some _ => exact PLAns.none' hs
    | none =>
      dsimp only
      obtain ⟨C, US, rfl, -, -⟩ := decodeE_const_of_view hv hpe
      exact projLazyAtH_runs henv hk hs hsn hpe hw (by simpa [Expr.getAppFn] using hpe)
        (by simp [Expr.getAppArgs])
  all_goals exact PLAns.none' hs

/-! ## 3. The step, the loop and the body -/

theorem whnfCoreStepP_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hι : IotaOK P env fe eager k) (cheap : Bool) {s₀ : RState} {d : Nat} {h e : Handle} {E : Expr}
    (hs : KOKL P env fe s₀) (he : s₀.store.decodeE e = some E)
    (hh : s₀.store.decodeE h = some E.getAppFn) (hw : Expr.WScoped d E) :
    RunsA P env fe s₀ (whnfCoreStepP fe eager k d cheap h e)
      (StepAns d (whnfCoreStepW .verified (pureFns .verified eager env) env cheap d E)) := by
  unfold whnfCoreStepP
  refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
  intro v hvr
  have hv := (Red.view_ok.mp hvr).1
  have hval : easyN v = true →
      RunsA P env fe s₀ (pure (WhnfStepH.done e))
        (StepAns d (whnfCoreStepW .verified (pureFns .verified eager env) env cheap d E)) := by
    intro heasy
    exact RunsA.pure' hs ⟨.done E, stepW_of_val (val_of_easy hv heasy he) d cheap, he, hw⟩
  cases v with
  | sort u => exact hval rfl
  | fvar idx ty => exact hval rfl
  | forallE t b => exact hval rfl
  | lam t b => exact hval rfl
  | const n us => exact hval rfl
  | natLit x => exact hval rfl
  | strLit x => exact hval rfl
  | bvar i => exact RunsA.throw'
  | app f a =>
    obtain ⟨F, A, rfl, hF, hA⟩ := decodeE_app_of_view hv he
    refine RunsA.bind_read (fun a s₁ h => by obtain ⟨_, _, _, h'⟩ := Red.isStuckHead_ok.mp h; exact h') ?_
    intro b hbr
    obtain ⟨vh, hvh, rfl, -⟩ := Red.isStuckHead_ok.mp hbr
    have hwH : Expr.WScoped d (Expr.app F A).getAppFn := Expr.WScoped.getAppFn hw
    split
    ·
      rename_i hsb
      have hst := isStuckHeadC_of_view hvh hsb hh
      refine RunsA.mono (whnfStuckH_runs hι hs he hh hst hw) ?_
      intro st r _ ⟨R, hR, hrel⟩
      refine ⟨R, ?_, hrel⟩
      rw [stepW_app (whnfCore_of_stuckHead hst d cheap)]
      exact hR
    · refine RunsA.bind (Red.appArgsArr_runs hs he) ?_
      intro args s₁ _ hs₁ hx₁ ⟨As, hAs, hAsL⟩
      refine RunsA.bind (triple_iff_run.mp
        (hk.whnfCore cheap s₁ d h _ hs₁ (decodeE_ext hx₁ hh) hwH)) ?_
      intro w s₂ _ hs₂ hx₂ ⟨V, hV, hwV, hop⟩
      have hwAs : ∀ x ∈ As.toList, Expr.WScoped d x := by
        rw [hAsL]; exact Expr.WScoped.getAppArgs hw
      refine RunsA.mono (whnfAppH_runs hι _ rfl (Nat.zero_le _) hs₂ hV hwV (hAs.ext hx₂) hwAs) ?_
      intro st r _ ⟨R, hR, hrel⟩
      refine ⟨R, ?_, hrel⟩
      rw [stepW_app hop, ← hAsL]
      simpa using hR
  | proj sn i pe =>
    obtain ⟨SN, PE, rfl, hSN, hPE⟩ := decodeE_proj_of_view hv he
    have hwPE : Expr.WScoped d PE := by simpa [Expr.WScoped] using hw
    have hcont : ∀ (s₁ : RState), KOKL P env fe s₁ → s₀.store.Ext s₁.store → ∀ (scr : RM Handle),
        RunsA P env fe s₁ scr (EAns d (if cheap then whnfCore .verified eager env d PE true
          else whnf .verified eager env d PE)) →
        RunsA P env fe s₁ (scr >>= fun c => reduceProjCoreH fe sn i c >>= fun o =>
            match o with
            | some m' => pure (WhnfStepH.cont m')
            | none => pure (WhnfStepH.done e))
          (StepAns d (whnfCoreStepW .verified (pureFns .verified eager env) env cheap d
            (.proj SN i PE))) := by
      intro s₁' hs₁' hx₀ scr hscr
      refine RunsA.bind hscr ?_
      intro c s₁ _ hs₁ hx₁ ⟨C, hC, hwC, hopC⟩
      refine RunsA.bind (reduceProjCoreH_runs henv hs₁ (decodeN_ext (hx₀.trans hx₁) hSN) hC hwC) ?_
      intro o s₂ _ hs₂ hx₂ ⟨O, hO, hrel⟩
      have hstep := stepW_proj hopC (Except.ok.inj hO)
      cases o with
      | some m' =>
        cases O with
        | none => exact absurd hrel id
        | some M =>
          exact RunsA.pure' hs₂ ⟨.cont M, by rw [hstep], hrel⟩
      | none =>
        cases O with
        | some _ => exact absurd hrel id
        | none =>
          exact RunsA.pure' hs₂ ⟨.done (.proj SN i PE), by rw [hstep],
            decodeE_ext (hx₀.trans (hx₁.trans hx₂)) he, hw⟩
    cases cheap
    ·
      refine RunsA.bind (Q := PLAns eager env d SN i PE) (projLazyH_runs henv hk hs hSN hPE hwPE) ?_
      intro o s₁ _ hs₁ hx₁ hpl
      cases o with
      | some f =>
        obtain ⟨M, hM, hwM, hst⟩ := hpl f rfl
        exact RunsA.pure' hs₁ ⟨.cont M, hst, hM, hwM⟩
      | none =>
        exact hcont s₁ hs₁ hx₁ _ (triple_iff_run.mp (hk.whnf s₁ d pe PE hs₁ (decodeE_ext hx₁ hPE) hwPE))
    ·
      refine RunsA.bind (Q := fun _ o => o = (none : Option Handle)) (RunsA.pure' hs rfl) ?_
      intro o s₁ _ hs₁ hx₁ ho
      subst ho
      exact hcont s₁ hs₁ hx₁ _
        (triple_iff_run.mp (hk.whnfCore true s₁ d pe PE hs₁ (decodeE_ext hx₁ hPE) hwPE))
  | letE t x b =>
    obtain ⟨T, V, B, rfl, hT, hV, hB⟩ := decodeE_letE_of_view hv he
    have hw' : Expr.WScoped d T ∧ Expr.WScoped d V ∧ Expr.WScoped d B := by
      simpa [Expr.WScoped] using hw
    refine RunsA.bind (RunsA.asks (Red.inst1_runs hs.asked hB hV)) ?_
    intro e' s₁ _ hs₁ _ hd'
    exact RunsA.pure' hs₁ ⟨.cont (B.instantiate1 V), rfl, hd',
      Expr.WScoped.instantiate1_gen hw'.2.1 0 hw'.2.2⟩

/-- **The loop** (con-leche `whnfCoreLoopI`), by induction on its budget: a successful run answers the
pure `whnfCore` of the term, and every key it stored is backed. -/
theorem whnfCoreLoopP_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hι : IotaOK P env fe eager k) (cheap : Bool) (d : Nat) :
    ∀ (n : Nat) (s₀ : RState) (pend : List Handle) (e : Handle) (E : Expr),
      KOKL P env fe s₀ → s₀.store.decodeE e = some E → Expr.WScoped d E →
      PendH eager env cheap d s₀.store pend E →
      RunsA P env fe s₀ (whnfCoreLoopP fe eager k d cheap n pend e)
        (SimE (fun d e => whnfCore .verified eager env d e cheap) d E) := by
  intro n
  induction n with
  | zero =>
    intro s₀ pend e E _ _ _ _
    unfold whnfCoreLoopP
    exact RunsA.throw'
  | succ n ih =>
    intro s₀ pend e E hs he hw hp
    unfold whnfCoreLoopP
    refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
    intro v hvr
    have hv := (Red.view_ok.mp hvr).1
    split
    ·
      rename_i heasy
      have hval := val_of_easy hv heasy he
      have hE := whnfCore_of_val (eager := eager) (env := env) hval d cheap
      refine RunsA.bind (storeChainFH_runs henv hs he hp hE) ?_
      intro _ s₁ _ hs₁ hx₁ _
      refine RunsA.pure' hs₁ ?_
      exact ⟨E, decodeE_ext hx₁ he, hw, hE⟩
    · refine RunsA.bind_read (fun a s₁ h => (Red.appFn_ok.mp h).2) ?_
      intro h hhr
      have hh := appFnS_decode he (Red.appFn_ok.mp hhr).1
      refine RunsA.bind_read (fun a s₁ h => (Red.view_ok.mp h).2) ?_
      intro hv' _
      refine RunsA.bind_read (fun a s₁ h => (lookup_run h).1) ?_
      intro o hor
      have hlk := (lookup_run hor).2
      cases o with
      | some r =>
        obtain ⟨hcf, hl⟩ := hlk r rfl
        subst hcf
        obtain ⟨a, b, ha, hb, hop⟩ : UEntryOKV env ((Slot.whnfCore).op eager env) s₀.store e r := by
          rcases hl with hl | hT
          · obtain ⟨a, b, ha, hb, -, hop⟩ := (hs.memos eager).slotAt .whnfCore e r hl
            exact ⟨a, b, ha, hb, hop⟩
          · exact hs.lok.getL rfl hT
        rw [he] at ha; cases ha
        have hrun : whnfCore .verified eager env d E false = .ok b := hop d hw.to_wscopedB
        refine RunsA.bind (storeChainFH_runs henv hs hb hp hrun) ?_
        intro _ s₁ _ hs₁ hx₁ _
        refine RunsA.pure' hs₁ ?_
        exact ⟨b, decodeE_ext hx₁ hb, whnfCore_WScoped henv hrun hw, hrun⟩
      | none =>
        refine RunsA.bind (whnfCoreStepP_runs henv hk hι cheap hs he hh hw) ?_
        intro st s₁ _ hs₁ hx₁ ⟨R, hR, hrel⟩
        have he₁ := decodeE_ext hx₁ he
        cases st with
        | done r =>
          cases R with
          | cont _ => exact absurd hrel id
          | done x =>
            obtain ⟨hr, hwx⟩ := hrel
            have hE : whnfCore .verified eager env d E cheap = .ok x := whnfCore_of_stepW_done hR
            refine RunsA.bind (storeChainFH_runs henv hs₁ hr
              ((hp.ext hx₁).pushKey _ he₁ hw) hE) ?_
            intro _ s₂ _ hs₂ hx₂ _
            refine RunsA.pure' hs₂ ?_
            exact ⟨x, decodeE_ext hx₂ hr, hwx, hE⟩
        | cont e' =>
          cases R with
          | done _ => exact absurd hrel id
          | cont x =>
            obtain ⟨hr, hwx⟩ := hrel
            refine RunsA.mono (ih s₁ _ e' x hs₁ hr hwx (((hp.ext hx₁).pushKey _ he₁ hw).cont hR)) ?_
            intro st' r' _ ⟨v', hv', hwv', hop'⟩
            exact ⟨v', hv', hwv', whnfCore_of_stepW_cont hR hop'⟩

theorem whnfCoreBodyP_runs (henv : EnvWF env) (hk : KnotSpec P env fe eager k)
    (hι : IotaOK P env fe eager k) (c : Bool) :
    BodyRunsA P env fe (whnfCoreBodyP fe eager k c) (fun d e => whnfCore .verified eager env d e c) :=
  fun s₀ d i e hs hd hw =>
    whnfCoreLoopP_runs henv hk hι c d _ s₀ [] i e hs hd hw PendH.nil

/-- **L-RED of the `whnfCore` body, from the ι step's hypothesis**. -/
theorem whnfCoreBodyP_spec_of (henv : EnvWF env)
    (hι : ∀ eager k, KnotSpec P env fe eager k → IotaOK P env fe eager k) :
    ∀ eager k, KnotSpec P env fe eager k → ∀ c,
      BodySpec P env fe (whnfCoreBodyP fe eager k c)
        (fun d e => whnfCore .verified eager env d e c) :=
  fun eager k hk c => bodySpec_of_runsA (whnfCoreBodyP_runs henv hk (hι eager k hk) c)

/-- **L-RED of the `whnfCore` body** (the `whnfCore` field of `BodiesOK P env fe B` for
`B.whnfCore = whnfCoreBodyP fe`). Proved from `whnfCoreBodyP_spec_of` and `iotaOK_of_sim`. -/
theorem whnfCoreBodyP_spec (P env : Env) (fe : EnvV) (henv : EnvWF env) :
    ∀ eager k, KnotSpec P env fe eager k → ∀ c,
      BodySpec P env fe (whnfCoreBodyP fe eager k c)
        (fun d e => whnfCore .verified eager env d e c) :=
  whnfCoreBodyP_spec_of henv (fun _ _ hk => iotaOK_of_sim henv hk)

end ConLecheX86.Hand.Link.ProjLazy

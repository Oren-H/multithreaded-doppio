import ConLecheX86.M3c.Defeq
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link

namespace ConLecheX86.F2.Prove.F7.StructEtaFull
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.StructEtaFull

/-! ## The spine readers and the environment under a growing store -/

theorem appFnS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {h r : Handle}, Red.appFnS st h = some r → Red.appFnS st' h = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro r hr
    rw [Red.appFnS] at hr ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hx.viewE? hv]; rw [hv] at hr
      cases v with
      | app f a =>
        simp only at hr ⊢
        split at hr
        · rename_i hf; rw [if_pos hf]; exact ih f hf hr
        · cases hr
      | _ => exact hr

theorem numArgsS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {h n r : Nat}, Red.numArgsS st h n = some r → Red.numArgsS st' h n = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro n r hr
    rw [Red.numArgsS] at hr ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hx.viewE? hv]; rw [hv] at hr
      cases v with
      | app f a =>
        simp only at hr ⊢
        split at hr
        · rename_i hf; rw [if_pos hf]; exact ih f hf hr
        · cases hr
      | _ => exact hr

theorem appArgsAccS_ext {st st' : Store} (hx : st.Ext st') :
    ∀ {h : Handle} {acc r : List Handle}, Red.appArgsAccS st h acc = some r → Red.appArgsAccS st' h acc = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc r hr
    rw [Red.appArgsAccS] at hr ⊢
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hx.viewE? hv]; rw [hv] at hr
      cases v with
      | app f a =>
        simp only at hr ⊢
        split at hr
        · rename_i hf; rw [if_pos hf]; exact ih f hf hr
        · cases hr
      | _ => exact hr

/-- The spine's arguments and its count agree (`appArgsAccS` pushes one per `app`, `numArgsS` counts one). -/
theorem appArgs_length {st : Store} :
    ∀ {h : Handle} {acc r : List Handle} {n m : Nat}, Red.appArgsAccS st h acc = some r →
      Red.numArgsS st h n = some m → r.length + n = m + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro acc r n m hr hm
    rw [Red.appArgsAccS] at hr
    rw [Red.numArgsS] at hm
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr hm
      cases v with
      | app f a =>
        simp only at hr hm
        split at hr
        · rename_i hf
          rw [if_pos hf] at hm
          have := ih f hf hr hm
          simp only [List.length_cons] at this
          omega
        · cases hr
      | _ =>
        simp only [Option.some.injEq] at hr hm
        subst hr hm; omega

theorem findV_decl {st st' : Store} (hd : st'.decl = st.decl) (fe : EnvV) (n : Handle) :
    fe.findV st' n = fe.findV st n := by
  simp only [EnvV.findV, EnvT.findH, Store.declOf, hd]

/-! ## The parts of the certificate -/

variable {e : Bool} {k : KnotH} {fe : EnvV}

/-- From the level check on (`structEtaCertWithH`'s last lines). -/
noncomputable def back (e : Bool) (k : KnotH) (fe : EnvV) (d b T us us' : Nat) (tbl : ProjTableH) (aargs targs : List Handle) :
    RM Bool := do
  if ← liftFueledH (← isEquivLsHF2 us us') then do
    if ← defEqListH fe e k d (aargs.take tbl.numParams) targs then do
      let projs ← M3c.projNodesHF2 T b (List.range tbl.numFields)
      defEqListH fe e k d (aargs.drop tbl.numParams) projs
    else pure false
  else pure false

/-- The part of `structEtaCertWithH` that reads `wtb` (after `a`'s reads). -/
noncomputable def W (e : Bool) (k : KnotH) (fe : EnvV) (d b c : Nat) (cvc : CValH) (us : Nat) (aargs : List Handle) (wtb : Nat) :
    RM Bool := do
  match ← headViewH wtb with
  | .const T us' => do
    match ← findC fe T with
    | some (.indInfo cvT caps) => do
      match ← findTableC fe T with
      | some tbl => do
        let targs ← Red.appArgs wtb
        let nus' ← lsLen us'
        if caps.eta = true ∧ tbl.ctor = c ∧
            targs.length = tbl.numParams ∧
            nus' = cvT.lps.length ∧
            cvc.lps = cvT.lps then
          back e k fe d b T us us' tbl aargs targs
        else pure false
      | none => pure false
    | _ => pure false
  | _ => pure false

theorem s_notconst {d a b h : Nat} {v : NodeE} {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some v) (hnc : ∀ c us, v ≠ .const c us) :
    structEtaFullHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaFullHF2 etaCtorShapeH headViewH Red.appFn Red.readS
  cases v with
  | const c us => exact absurd rfl (hnc c us)
  | _ => rm_simp [hfn, viewE, hv]

theorem s_notctor {d a b h c us : Nat} {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us))
    (hnf : ∀ cv np nf T, fe.findV σ.store c ≠ some (.ctorInfo cv np nf T)) :
    structEtaFullHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaFullHF2 etaCtorShapeH headViewH Red.appFn Red.readS
  cases hf : fe.findV σ.store c with
  | none => rm_simp [hfn, viewE, hv, findC, hf]
  | some ciF2 =>
    cases ciF2 with
    | ctorInfo cv np nf T => exact absurd hf (hnf cv np nf T)
    | _ => rm_simp [hfn, viewE, hv, findC, hf]

theorem s_ne {d a b h c us na np nf T : Nat} {cv : CValH} {σ : RState} (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cv np nf T))
    (hn : Red.numArgsS σ.store a 0 = some na) (hne : na ≠ np + nf) :
    structEtaFullHF2 e k fe d a b σ = .ok (false, σ) := by
  unfold structEtaFullHF2 etaCtorShapeH headViewH Red.appFn Red.numArgs Red.readS
  rm_simp [hfn, viewE, hv, findC, hf, hn, hne]

/-- **The shape holds**: after the two knot calls (`σ → σ1 → σ2`, the store grown, the declarations kept) the
certificate's re-reads of `a` give the first reading's values; what is left is `W` at `σ2`. -/
theorem s_go {d a b h c us na np nf T0 tb wtb : Nat} {cvc : CValH} {aargs : List Handle} {σ σ1 σ2 : RState}
    (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cvc np nf T0))
    (hn : Red.numArgsS σ.store a 0 = some na) (heq : na = np + nf)
    (h1 : k.inferIO d b σ = .ok (tb, σ1)) (h2 : k.whnf d tb σ1 = .ok (wtb, σ2))
    (hx : σ.store.Ext σ2.store) (hd : σ2.store.decl = σ.store.decl)
    (ha : Red.appArgsAccS σ.store a [] = some aargs) :
    structEtaFullHF2 e k fe d a b σ = W e k fe d b c cvc us aargs wtb σ2 := by
  have hlen : aargs.length = np + nf := by
    have := appArgs_length ha hn; simp at this; omega
  have hfn2 := appFnS_ext hx hfn
  have hv2 := hx.viewE? hv
  have hf2 : fe.findV σ2.store c = some (.ctorInfo cvc np nf T0) := by rw [findV_decl hd]; exact hf
  have ha2 := appArgsAccS_ext hx ha
  unfold W back structEtaFullHF2 etaCtorShapeH structEtaCertWithHF2 headViewH Red.appFn Red.numArgs Red.appArgs Red.readS
  rm_simp [hfn, viewE, hv, findC, hf, hn, heq, h1, h2, hfn2, hv2, hf2, ha2, hlen]
  rfl

theorem s_go_f {d a b h c us na np nf T0 tb wtb : Nat} {cvc : CValH} {aargs : List Handle} {σ σ1 σ2 : RState}
    (hfn : Red.appFnS σ.store a = some h)
    (hv : σ.store.viewE? h = some (.const c us)) (hf : fe.findV σ.store c = some (.ctorInfo cvc np nf T0))
    (hn : Red.numArgsS σ.store a 0 = some na) (heq : na = np + nf)
    (h1 : k.inferIO d b σ = .ok (tb, σ1)) (h2 : k.whnf d tb σ1 = .ok (wtb, σ2))
    (hx : σ.store.Ext σ2.store) (hfs : fe.findV σ2.store c = fe.findV σ.store c)
    (ha : Red.appArgsAccS σ.store a [] = some aargs) :
    structEtaFullHF2 e k fe d a b σ = W e k fe d b c cvc us aargs wtb σ2 := by
  have hlen : aargs.length = np + nf := by
    have := appArgs_length ha hn; simp at this; omega
  have hfn2 := appFnS_ext hx hfn
  have hv2 := hx.viewE? hv
  have hf2 : fe.findV σ2.store c = some (.ctorInfo cvc np nf T0) := by rw [hfs]; exact hf
  have ha2 := appArgsAccS_ext hx ha
  unfold W back structEtaFullHF2 etaCtorShapeH structEtaCertWithHF2 headViewH Red.appFn Red.numArgs Red.appArgs Red.readS
  rm_simp [hfn, viewE, hv, findC, hf, hn, heq, h1, h2, hfn2, hv2, hf2, ha2, hlen]
  rfl

/-! ## `W`: the reads of `wtb` -/

theorem w_notconst {d b c us wtb h : Nat} {cvc : CValH} {aargs : List Handle} {v : NodeE} {σ : RState}
    (hfn : Red.appFnS σ.store wtb = some h) (hv : σ.store.viewE? h = some v) (hnc : ∀ T us', v ≠ .const T us') :
    W e k fe d b c cvc us aargs wtb σ = .ok (false, σ) := by
  unfold W headViewH Red.appFn Red.readS
  cases v with
  | const T us' => exact absurd rfl (hnc T us')
  | _ => rm_simp [hfn, viewE, hv]

theorem w_notable {d b c us wtb h T us' : Nat} {cvc : CValH} {aargs : List Handle} {σ : RState}
    (hfn : Red.appFnS σ.store wtb = some h) (hv : σ.store.viewE? h = some (.const T us'))
    (ht : fe.findTableV σ.store T = none) :
    W e k fe d b c cvc us aargs wtb σ = .ok (false, σ) := by
  unfold W headViewH Red.appFn Red.readS
  cases hT : fe.findV σ.store T with
  | none => rm_simp [hfn, viewE, hv, findC, hT]
  | some ciF2 => cases ciF2 <;> rm_simp [hfn, viewE, hv, findC, hT, findTableC, ht]

theorem w_gate {d b c us wtb h T us' nus' : Nat} {cvc cvT : CValH} {caps : IndCapsH} {tbl : ProjTableH}
    {aargs targs : List Handle} {σ : RState}
    (hfn : Red.appFnS σ.store wtb = some h) (hv : σ.store.viewE? h = some (.const T us'))
    (hT : fe.findV σ.store T = some (.indInfo cvT caps)) (ht : fe.findTableV σ.store T = some tbl)
    (hta : Red.appArgsAccS σ.store wtb [] = some targs) (hls : σ.store.lsLen? us' = some nus')
    (hg : ¬ (caps.eta = true ∧ tbl.ctor = c ∧ targs.length = tbl.numParams ∧ nus' = cvT.lps.length ∧
      cvc.lps = cvT.lps)) :
    W e k fe d b c cvc us aargs wtb σ = .ok (false, σ) := by
  unfold W headViewH Red.appFn Red.appArgs Red.readS lsLen
  rm_simp [hfn, viewE, hv, findC, hT, findTableC, ht, hta, hls, hg]

theorem w_go {d b c us wtb h T us' nus' : Nat} {cvc cvT : CValH} {caps : IndCapsH} {tbl : ProjTableH}
    {aargs targs : List Handle} {σ : RState}
    (hfn : Red.appFnS σ.store wtb = some h) (hv : σ.store.viewE? h = some (.const T us'))
    (hT : fe.findV σ.store T = some (.indInfo cvT caps)) (ht : fe.findTableV σ.store T = some tbl)
    (hta : Red.appArgsAccS σ.store wtb [] = some targs) (hls : σ.store.lsLen? us' = some nus')
    (hg : caps.eta = true ∧ tbl.ctor = c ∧ targs.length = tbl.numParams ∧ nus' = cvT.lps.length ∧
      cvc.lps = cvT.lps) :
    W e k fe d b c cvc us aargs wtb σ = back e k fe d b T us us' tbl aargs targs σ := by
  unfold W headViewH Red.appFn Red.appArgs Red.readS lsLen
  rm_simp [hfn, viewE, hv, findC, hT, findTableC, ht, hta, hls, hg]

/-! ## `back`: the level check, the two list comparisons, the projections -/

theorem b_lvl_false {d b T us us' : Nat} {tbl : ProjTableH} {aargs targs : List Handle} {σ σ3 : RState}
    (hq : isEquivLsHF2 us us' σ = .ok (some false, σ3)) :
    back e k fe d b T us us' tbl aargs targs σ = .ok (false, σ3) := by
  unfold back liftFueledH; rm_simp [hq]

/-! ## The list comparison the text computes, and the projection loop's step -/

/-- `defEqListH` is the walk of the common prefix, then the length test (the text's `defeq_list` on
`min` of the lengths, answer `r && (lengths equal)`). -/
theorem defEqList_split (d : Nat) :
    ∀ (xs ys : List Handle), defEqListH fe e k d xs ys =
      (do let r ← defEqListH fe e k d (xs.take (min xs.length ys.length)) (ys.take (min xs.length ys.length))
          pure (r && (xs.length == ys.length)))
  | [], [] => by simp [defEqListH]
  | [], y :: ys => by simp [defEqListH]
  | x :: xs, [] => by simp [defEqListH]
  | x :: xs, y :: ys => by
    have ih := defEqList_split d xs ys
    simp only [List.length_cons, Nat.add_min_add_right, List.take_succ_cons, defEqListH, ih, bind_assoc]
    congr 1; funext c
    cases c <;> simp

/-- The run form of `defEqList_split`: the prefix walk's answer and state give the whole one's. -/
theorem defEqList_run {d m : Nat} {xs ys : List Handle} {r : Bool} {σ σ' : RState}
    (hm : m = min xs.length ys.length)
    (h : defEqListH fe e k d (xs.take m) (ys.take m) σ = .ok (r, σ')) :
    defEqListH fe e k d xs ys σ = .ok (r && (xs.length == ys.length), σ') := by
  subst hm; rw [defEqList_split d xs ys]; rm_simp [h]

theorem projNodes_append (T b : Nat) :
    ∀ (l1 l2 : List Nat), M3c.projNodesHF2 T b (l1 ++ l2) =
      (do let r1 ← M3c.projNodesHF2 T b l1; let r2 ← M3c.projNodesHF2 T b l2; pure (r1 ++ r2))
  | [], l2 => by simp [M3c.projNodesHF2]
  | i :: l1, l2 => by
    simp only [List.cons_append, M3c.projNodesHF2, projNodes_append T b l1 l2, bind_assoc, pure_bind,
      List.cons_append]

/-- The projection loop's step: `range (j+1)` is `range j` then `mkProjH T j b`. -/
theorem projNodes_snoc {T b j : Nat} {ps : List Handle} {p : Handle} {σ σ' σ'' : RState}
    (h1 : M3c.projNodesHF2 T b (List.range j) σ = .ok (ps, σ')) (h2 : mkProjHF2 T j b σ' = .ok (p, σ'')) :
    M3c.projNodesHF2 T b (List.range (j + 1)) σ = .ok (ps ++ [p], σ'') := by
  rw [List.range_succ, projNodes_append]
  simp only [M3c.projNodesHF2]
  rm_simp [h1, h2]

theorem projNodes_zero {T b : Nat} {σ : RState} : M3c.projNodesHF2 T b (List.range 0) σ = .ok ([], σ) := by
  simp only [List.range_zero, M3c.projNodesHF2]; rfl

end ConLecheX86.F2.Prove.F7.StructEtaFull

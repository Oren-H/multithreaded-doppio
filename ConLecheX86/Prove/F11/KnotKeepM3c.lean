import ConLecheX86.Prove.F11.EnvKeepRead
import ConLecheX86.M3c.Whnf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot

namespace ConLecheX86.Prove.F11.KnotKeepM3c

/-! ## The two shapes -/

/-- **The reader shape**: `get`, then `pure` or `throw`. -/
theorem kStateSame_getMatch {α : Type} (f : Store → Option α) :
    KStateSame (do match f (← get).store with
                   | some a => pure a
                   | none => throw .exhausted : RM α) := by
  intro s s' a h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hf : f s.store with
  | none => simp only [hf] at h2; exact (gen_throw_ok h2).elim
  | some x => simp only [hf] at h2; exact (gen_pure_ok h2).2

/-- **The writer shape**: `get`, then the store replaced, or `throw`. -/
theorem kDeclKeep_getSet {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ st a st', f st = some (a, st') → DeclFlags st st') :
    KDeclKeep (do let s ← get
                  match f s.store with
                  | some (a, st') => do set { s with store := st' }; pure a
                  | none => throw .exhausted : RM α) := by
  intro s s' a h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hx : f s.store with
  | none => simp only [hx] at h2; exact (gen_throw_ok h2).elim
  | some p =>
    obtain ⟨b, st'⟩ := p
    simp only [hx] at h2
    obtain ⟨u, s₂, h3, h4⟩ := gen_bind_ok h2
    have he : (((), { s with store := st' }) : Unit × RState) = (u, s₂) := Except.ok.inj h3
    have h2' : { s with store := st' } = s₂ := congrArg Prod.snd he
    rw [(gen_pure_ok h4).2, ← h2']
    exact hf s.store b st' hx

/-- Every interner is `Store.intern` of one node, so one fact serves them all. -/
theorem intern_keeps (v : Node) :
    ∀ (st : Store) (h : Handle) (st' : Store), st.intern v = some (h, st') → DeclFlags st st' :=
  fun _ _ _ hi => intern_flags hi

/-! ## M3a's `Red` layer -/

theorem kStateSame_readS {α : Type} (f : Store → Option α) : KStateSame (Red.readS f) := by
  unfold Red.readS; exact kStateSame_getMatch f

theorem kDeclKeep_runW {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ st a st', f st = some (a, st') → DeclFlags st st') : KDeclKeep (Red.runW f) := by
  unfold Red.runW; exact kDeclKeep_getSet hf

theorem kStateSame_Red_view (h : Handle) : KStateSame (Red.view h) := by
  unfold Red.view; exact kStateSame_readS _

theorem kDeclKeep_Red_mkE (v : NodeE) : KDeclKeep (Red.mkE v) := by
  unfold Red.mkE; exact kDeclKeep_runW (fun st a st' hi => intern_keeps (.e v) st a st' hi)

theorem kDeclKeep_Red_mkApp (f a : Handle) : KDeclKeep (Red.mkApp f a) := by
  unfold Red.mkApp; exact kDeclKeep_Red_mkE _

theorem kDeclKeep_Red_mkLs (us : List Handle) : KDeclKeep (Red.mkLs us) := by
  unfold Red.mkLs; exact kDeclKeep_runW (fun st a st' hi => intern_keeps (.ls us) st a st' hi)

theorem kDeclKeep_Red_lsNil : KDeclKeep Red.lsNil := by
  unfold Red.lsNil; exact kDeclKeep_Red_mkLs _

theorem kStateSame_Red_lsLen (h : Handle) : KStateSame (Red.lsLen h) := by
  unfold Red.lsLen; exact kStateSame_readS _

theorem kStateSame_Red_lsView (h : Handle) : KStateSame (Red.lsView h) := by
  unfold Red.lsView; exact kStateSame_readS _

theorem kStateSame_Red_appFn (h : Handle) : KStateSame (Red.appFn h) := by
  unfold Red.appFn; exact kStateSame_readS _

theorem kStateSame_Red_appArgs (h : Handle) : KStateSame (Red.appArgs h) := by
  unfold Red.appArgs; exact kStateSame_readS _

theorem kStateSame_Red_numArgs (h : Handle) : KStateSame (Red.numArgs h) := by
  unfold Red.numArgs; exact kStateSame_readS _

theorem kStateSame_Red_findC (fe : EnvV) (n : Handle) : KStateSame (Red.findC fe n) := by
  intro s s' a h
  unfold Red.findC at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_Red_findProj (fe : EnvV) (sn : Handle) (i : Nat) :
    KStateSame (Red.findProj fe sn i) := by
  intro s s' a h
  unfold Red.findProj at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

/-- `Red.mkAppN` is the only recursion of the layer: one intern per argument. -/
theorem kDeclKeep_Red_mkAppN : ∀ (f : Handle) (args : List Handle), KDeclKeep (Red.mkAppN f args)
  | f, [] => kDeclKeep_pure _
  | f, a :: as => by
    unfold Red.mkAppN
    exact kDeclKeep_bind (kDeclKeep_Red_mkApp f a) (fun f' => kDeclKeep_Red_mkAppN f' as)

/-! ## M3b's twin and the M3c interface -/

theorem kDeclKeep_liftW {α : Type} {f : Store → Option (α × Store)}
    (hf : ∀ st a st', f st = some (a, st') → DeclFlags st st') : KDeclKeep (liftW f) := by
  unfold liftW; exact kDeclKeep_getSet hf

theorem kStateSame_viewE (h : H) : KStateSame (viewE h) := by
  intro s s' a hr
  unfold viewE at hr
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok hr
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hv : s.store.viewE? h with
  | none => simp only [hv] at h2; exact (gen_throw_ok h2).elim
  | some v => simp only [hv] at h2; exact (gen_pure_ok h2).2

/-- M3b's own length and empty-list, the ones `reduceNatH` and
`unfoldDefinitionH` call. -/
theorem kStateSame_lsLen (h : H) : KStateSame (lsLen h) := by
  intro s s' a hr
  unfold lsLen at hr
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok hr
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hv : s.store.lsLen? h with
  | none => simp only [hv] at h2; exact (gen_throw_ok h2).elim
  | some n => simp only [hv] at h2; exact (gen_pure_ok h2).2

theorem kDeclKeep_lsNil : KDeclKeep lsNil := by
  unfold lsNil; exact kDeclKeep_liftW (fun st a st' hi => intern_keeps (.ls []) st a st' hi)

theorem kDeclKeep_mkE (v : NodeE) : KDeclKeep (mkE v) := by
  unfold mkE; exact kDeclKeep_liftW (fun st a st' hi => intern_keeps (.e v) st a st' hi)

theorem kDeclKeep_mkL (v : NodeL) : KDeclKeep (mkL v) := by
  unfold mkL; exact kDeclKeep_liftW (fun st a st' hi => intern_keeps (.l v) st a st' hi)

theorem kDeclKeep_internH (v : Node) : KDeclKeep (internH v) := by
  unfold internH; exact kDeclKeep_liftW (fun st a st' hi => intern_keeps v st a st' hi)

theorem kDeclKeep_mkAppH (f a : H) : KDeclKeep (mkAppH f a) := by
  unfold mkAppH; exact kDeclKeep_mkE _

theorem kDeclKeep_mkConstH (n us : H) : KDeclKeep (mkConstH n us) := by
  unfold mkConstH; exact kDeclKeep_mkE _

theorem kDeclKeep_mkNatLitH (n : Nat) : KDeclKeep (mkNatLitH n) := by
  unfold mkNatLitH; exact kDeclKeep_mkE _

theorem kDeclKeep_mkConstWk (fe : EnvV) (w : WkN) (us : H) : KDeclKeep (mkConstWk fe w us) := by
  unfold mkConstWk; exact kDeclKeep_mkConstH _ _

theorem kDeclKeep_levelZeroH : KDeclKeep levelZeroH := by
  unfold levelZeroH; exact kDeclKeep_mkL _

theorem kStateSame_maxNatSizeH : KStateSame maxNatSizeH := by
  intro s s' a h
  unfold maxNatSizeH at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_levelsNilQH (us : H) : KStateSame (levelsNilQH us) := by
  intro s s' a h
  unfold levelsNilQH at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_natLitV (fe : EnvV) : KStateSame (natLitV fe) := by
  intro s s' a h
  unfold natLitV at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_failE {α : Type} (e : ConLeche.CheckError) : KStateSame (failE (α := α) e) := by
  unfold failE; exact kStateSame_throw _

theorem kDeclKeep_failE {α : Type} (e : ConLeche.CheckError) : KDeclKeep (failE (α := α) e) :=
  kDeclKeep_of_stateSame (kStateSame_failE e)

/-! ## The M3c `whnf` body -/

theorem kDeclKeep_rawNatLitH (fe : EnvV) (e : H) : KDeclKeep (rawNatLitH? fe e) := by
  unfold rawNatLitH?
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
    split
    · split
      · exact kDeclKeep_bind (kDeclKeep_mkNatLitH 0) (fun _ => kDeclKeep_pure _)
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kStateSame_isLitH (e : H) : KStateSame (isLitH e) := by
  unfold isLitH
  refine kStateSame_bind (kStateSame_viewE e) (fun v => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_pure _
  · exact kStateSame_pure _

/-- The miss path of the stored-value cache, with the level-parameter walk's fact as its hypothesis. -/
theorem kDeclKeep_constValMissH (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (c : H) :
    KDeclKeep (constValMissH fe c) := by
  unfold constValMissH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE c)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun o => ?_)
    split
    · exact hinst _ _ _
    · exact kDeclKeep_throw _
  · exact kDeclKeep_throw _

theorem kDeclKeep_constValH (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (c : H) :
    KDeclKeep (constValH fe c) := by
  unfold constValH
  exact kDeclKeep_constValAtFH (compute := constValMissH fe) fe
    (fun k => kDeclKeep_constValMissH fe hinst k) c

theorem kDeclKeep_unfoldDefinitionH (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (e : H) :
    KDeclKeep (unfoldDefinitionH fe e) := by
  unfold unfoldDefinitionH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_lsLen _)) (fun n => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_constValH fe hinst hd) (fun v' => ?_)
        refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
        exact kDeclKeep_bind (kDeclKeep_Red_mkAppN v' args) (fun _ => kDeclKeep_pure _)
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

/-- The literals' constants are looked up by their handles: a read. -/
theorem kStateSame_Red_strLitH (fe : EnvV) : KStateSame (Red.strLitH fe) := by
  unfold Red.strLitH
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

theorem kStateSame_Red_byteLitH (fe : EnvV) : KStateSame (Red.byteLitH fe) := by
  unfold Red.byteLitH
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

/-- `Red.bytesOf`: a read. -/
theorem kStateSame_Red_bytesOf (sh : Handle) : KStateSame (Red.bytesOf sh) :=
  kStateSame_readS _

theorem kStateSame_rawByteLitH (e : H) : KStateSame (rawByteLitH? e) := by
  unfold rawByteLitH?
  refine kStateSame_bind (kStateSame_viewE e) (fun v => ?_)
  split
  · split
    · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

theorem kStateSame_rawNatIdxH (fe : EnvV) (e : H) : KStateSame (rawNatIdxH? fe e) := by
  unfold rawNatIdxH?
  refine kStateSame_bind (kStateSame_viewE e) (fun v => ?_)
  split
  · exact kStateSame_pure _
  · refine kStateSame_bind (kStateSame_levelsNilQH _) (fun b => ?_)
    split
    · split
      · exact kStateSame_pure _
      · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

/-- `reduceByteH`: the byte array arms of `reduceNat`. -/
theorem kDeclKeep_reduceByteH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (e : H) :
    KDeclKeep (reduceByteH K fe depth e) := by
  unfold reduceByteH
  repeat' (first
    | with_reducible exact kDeclKeep_pure _
    | with_reducible exact hK.whnf _ _
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_viewE _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_rawByteLitH _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_rawNatIdxH _ _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_Red_byteLitH _)
    | with_reducible exact kDeclKeep_of_stateSame (kStateSame_Red_bytesOf _)
    | with_reducible exact kDeclKeep_mkNatLitH _
    | with_reducible refine kDeclKeep_bind ?_ (fun _ => ?_)
    | split)

theorem kDeclKeep_reduceNatH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (e : H) :
    KDeclKeep (reduceNatH K fe depth e) := by
  unfold reduceNatH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun v1 => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
      split
      · exact kDeclKeep_pure _
      · split
        · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_natLitV fe)) (fun _ => ?_)
          split
          · refine kDeclKeep_bind (hK.whnf depth _) (fun w => ?_)
            refine kDeclKeep_bind (kDeclKeep_rawNatLitH fe w) (fun o => ?_)
            split
            · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
              split
              · exact kDeclKeep_failE _
              · exact kDeclKeep_bind (kDeclKeep_mkNatLitH _) (fun _ => kDeclKeep_pure _)
            · exact kDeclKeep_pure _
          · exact kDeclKeep_pure _
        · exact kDeclKeep_reduceByteH hK fe depth e
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE _)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
        split
        · exact kDeclKeep_pure _
        · split
          · refine kDeclKeep_bind (hK.whnf depth _) (fun w1 => ?_)
            refine kDeclKeep_bind (kDeclKeep_rawNatLitH fe w1) (fun o1 => ?_)
            split
            · refine kDeclKeep_bind (hK.whnf depth _) (fun w2 => ?_)
              refine kDeclKeep_bind (kDeclKeep_rawNatLitH fe w2) (fun o2 => ?_)
              split
              · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
                split
                · exact kDeclKeep_failE _
                · split
                  · split
                    · exact kDeclKeep_failE _
                    · exact kDeclKeep_bind (kDeclKeep_mkNatLitH _) (fun _ => kDeclKeep_pure _)
                  · refine kDeclKeep_bind kDeclKeep_lsNil (fun u => ?_)
                    exact kDeclKeep_bind (kDeclKeep_mkConstWk fe _ u) (fun _ => kDeclKeep_pure _)
              · exact kDeclKeep_pure _
            · exact kDeclKeep_pure _
          · exact kDeclKeep_reduceByteH hK fe depth e
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_whnfLoopH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (depth : Nat) :
    ∀ (n : Nat) (e : H), KDeclKeep (whnfLoopH K fe depth n e)
  | 0, _ => by unfold whnfLoopH; exact kDeclKeep_throw _
  | n + 1, e => by
    unfold whnfLoopH
    refine kDeclKeep_bind (hK.whnfCore false depth e) (fun e1 => ?_)
    refine kDeclKeep_bind (kDeclKeep_reduceNatH hK fe depth e1) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_isLitH _)) (fun b => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_whnfLoopH hK fe hinst depth n _
    · refine kDeclKeep_bind (kDeclKeep_unfoldDefinitionH fe hinst e1) (fun o2 => ?_)
      split
      · exact kDeclKeep_whnfLoopH hK fe hinst depth n _
      · exact kDeclKeep_pure _

/-- **The M3c `whnf` body declares nothing**, given the knot one level down. -/
theorem kDeclKeep_whnfBodyH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (eager : Bool)
    (depth : Nat) (e : H) : KDeclKeep (whnfBodyH fe eager K depth e) := by
  unfold whnfBodyH
  exact kDeclKeep_whnfLoopH hK fe hinst depth _ e

theorem instRevEnter_of {u : MemoPolicy} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGo u args n k c d s = some (r, s') → DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instRevEnter u args n k c d s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [instRevEnter] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

/-- A binder's body: through `enter` below the saturation, as it is from there on. -/
theorem instRevBody_of {u : MemoPolicy} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGo u args n k c d s = some (r, s') → DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS}
    (he : (if d < satLbr then instRevEnter u args n k c (d + 1) s else some (c, s)) = some (r, s')) :
    DeclFlags s.st s'.st := by
  split at he
  · exact instRevEnter_of hgo he
  · wclose he

theorem instRevGo_decl (u : MemoPolicy) (args : Array Handle) (n : Nat) :
    ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGo u args n k h d s = some (r, s') → DeclFlags s.st s'.st := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  intro d s r s' hg
  rw [instRevGo] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ihk _ (by assumption) _ _ _ _ _, ws_intern,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instRevEnter_of (ihh _ (by assumption)), instRevBody_of (ihh _ (by assumption)), ws_intern]
        all_goals wclose hk)]
  all_goals wclose hg

theorem instRevRangeW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {s n d : Nat} (hg : instRevRangeW u st e args s n d = some (r, st')) : DeclFlags st st' := by
  unfold instRevRangeW at hg
  by_cases h1 : min n args.size - s = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hg; wclose hg
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hg
    by_cases h2 : lbrCut st e d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hg; wclose hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hg
      by_cases h3 : d < satLbr
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg
        cases hgo : instRevGo u args (min n args.size) (min n args.size - s) e d { st := st } with
        | none => rw [hgo] at hg; exact nomatch hg
        | some p =>
          obtain ⟨r1, w1⟩ := p
          rw [hgo] at hg
          have hd := instRevGo_decl u args (min n args.size) (min n args.size - s) e d
            { st := st } r1 w1 hgo
          wclose hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg; exact nomatch hg

theorem instRevW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {d : Nat} (hg : instRevW u st e args d = some (r, st')) : DeclFlags st st' := by
  unfold instRevW at hg
  exact instRevRangeW_decl hg

theorem abs1Enter_of {u : MemoPolicy} {d : Nat} {c : Handle}
    (hgo : ∀ (k : Nat) (s : WS) (r : Handle) (s' : WS),
      abs1Go u d c k s = some (r, s') → DeclFlags s.st s'.st)
    {k : Nat} {s : WS} {r : Handle} {s' : WS} (he : abs1Enter u d c k s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [abs1Enter] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

theorem abs1Go_decl (u : MemoPolicy) (d : Nat) :
    ∀ (h k : Nat) (s : WS) (r : Handle) (s' : WS),
      abs1Go u d h k s = some (r, s') → DeclFlags s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro k s r s' hg
  rw [abs1Go] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ws_intern,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [abs1Enter_of (ih _ (by assumption)), ws_intern]
        all_goals wclose hk)]
  all_goals wclose hg

theorem abs1W_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {d k : Nat}
    (hg : abs1W u st e d k = some (r, st')) : DeclFlags st st' := by
  unfold abs1W at hg
  repeat' split at hg
  all_goals fwd [abs1Go_decl u d _ _ _ _ _]
  all_goals wclose hg

/-! ### The three in the monad -/

theorem kDeclKeep_Red_inst1 (e v : Handle) (d : Nat) : KDeclKeep (Red.inst1 e v d) := by
  unfold Red.inst1; exact kDeclKeep_runW (fun _ _ _ hg => inst1W_decl hg)

theorem kDeclKeep_Red_instRevRange (e : Handle) (vs : Array Handle) (s n d : Nat) :
    KDeclKeep (Red.instRevRange e vs s n d) := by
  unfold Red.instRevRange; exact kDeclKeep_runW (fun _ _ _ hg => instRevRangeW_decl hg)

theorem kDeclKeep_Red_instRev (e : Handle) (vs : Array Handle) (d : Nat) :
    KDeclKeep (Red.instRev e vs d) := by
  unfold Red.instRev; exact kDeclKeep_runW (fun _ _ _ hg => instRevW_decl hg)

theorem kDeclKeep_abs1H (e : H) (d : Nat) : KDeclKeep (abs1H e d) := by
  unfold abs1H; exact kDeclKeep_runW (fun _ _ _ hg => abs1W_decl hg)

end ConLecheX86.Prove.F11.KnotKeepM3c

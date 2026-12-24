import ConLecheX86.Prove.F11.ExtKeep.M3c
import ConLecheX86.M3b.Infer

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open ConLecheX86.Prove.F11.ExtKeep.M3c

namespace ConLecheX86.Prove.F11.ExtKeep.Infer

theorem absRangeEnter_of {u : MemoPolicy} {d k : Nat} {x : Handle}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS),
      absRangeGo u d k x c s = some (r, s') → ExtTop s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS} (he : absRangeEnter u d k x c s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [absRangeEnter] at he
  split at he
  · wcloseX he
  · exact hgo _ _ _ _ he

theorem absRangeGo_decl (u : MemoPolicy) (d k : Nat) :
    ∀ (h c : Nat) (s : WS) (r : Handle) (s' : WS),
      absRangeGo u d k h c s = some (r, s') → ExtTop s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro c s r s' hg
  rw [absRangeGo] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ws_internX,
      ws_withMemoX (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [absRangeEnter_of (ih _ (by assumption)), ws_internX]
        all_goals wcloseX hk)]
  all_goals wcloseX hg

theorem absRangeW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {d k c : Nat}
    (hg : absRangeW u st e d k c = some (r, st')) : ExtTop st st' := by
  unfold absRangeW at hg
  by_cases h1 : k = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hg; wcloseX hg
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hg
    by_cases h2 : absCut st d e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hg; wcloseX hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hg
      by_cases h3 : c < absLim ∧ d < 2 ^ 28 ∧ k < 2 ^ 28
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg
        cases hgo : absRangeGo u d k e c { st := st } with
        | none => rw [hgo] at hg; exact nomatch hg
        | some p =>
          obtain ⟨r1, w1⟩ := p
          rw [hgo] at hg
          have hd := absRangeGo_decl u d k e c { st := st } r1 w1 hgo
          wcloseX hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg; exact nomatch hg

theorem kExtKeep_instListH (e : Handle) (vs : List Handle) (d : Nat) :
    KExtKeep (instListH e vs d) := by
  unfold instListH
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_runW (fun _ _ _ hg => instListW_ext hg)

theorem kStateSame_levelOf (h : H) : KStateSame (levelOf h) := by
  intro s s' a hr
  unfold levelOf at hr
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok hr
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  cases hv : s.store.decodeL h with
  | none => simp only [hv] at h2; exact (gen_throw_ok h2).elim
  | some u => simp only [hv] at h2; exact (gen_pure_ok h2).2

theorem kStateSame_findC (fe : EnvV) (n : H) : KStateSame (findC fe n) := by
  intro s s' a h
  unfold findC at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_findTableC (fe : EnvV) (T : H) : KStateSame (findTableC fe T) := by
  intro s s' a h
  unfold findTableC at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_findProjC (fe : EnvV) (T : H) (i : Nat) : KStateSame (findProjC fe T i) := by
  intro s s' a h
  unfold findProjC at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_natLitH (fe : EnvV) : KStateSame fe.natLitH := by
  intro s s' a h
  unfold EnvV.natLitH at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_strLitH (fe : EnvV) : KStateSame fe.strLitH := by
  intro s s' a h
  unfold EnvV.strLitH at h
  obtain ⟨s₀, s₁, h1, h2⟩ := gen_bind_ok h
  obtain ⟨ha, hs⟩ := kGet_ok h1
  rw [ha, hs] at h2
  exact (gen_pure_ok h2).2

theorem kStateSame_byteLitH (fe : EnvV) : KStateSame fe.byteLitH := by
  unfold EnvV.byteLitH
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

theorem kStateSame_strTableH (fe : EnvV) : KStateSame fe.strTableH := by
  unfold EnvV.strTableH
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

theorem kStateSame_byteTableH (fe : EnvV) : KStateSame fe.byteTableH := by
  unfold EnvV.byteTableH
  exact kStateSame_bind kStateSame_get (fun _ => kStateSame_pure _)

theorem kStateSame_nameByteArray (fe : EnvV) : KStateSame (nameByteArray fe) := by
  unfold nameByteArray; exact kStateSame_pure _

theorem kStateSame_nameNat (fe : EnvV) : KStateSame (nameNat fe) := by
  unfold nameNat; exact kStateSame_pure _

theorem kStateSame_nameString (fe : EnvV) : KStateSame (nameString fe) := by
  unfold nameString; exact kStateSame_pure _

theorem kStateSame_nameSorryAx (fe : EnvV) : KStateSame (nameSorryAx fe) := by
  unfold nameSorryAx; exact kStateSame_pure _

theorem kStateSame_nameEagerReduce (fe : EnvV) : KStateSame (nameEagerReduce fe) := by
  unfold nameEagerReduce; exact kStateSame_pure _

theorem kStateSame_isEagerReduceH (fe : EnvV) (a : H) : KStateSame (isEagerReduceH fe a) := by
  unfold isEagerReduceH
  refine kStateSame_bind (kStateSame_viewE a) (fun v => ?_)
  split
  · refine kStateSame_bind (kStateSame_viewE _) (fun v1 => ?_)
    split
    · refine kStateSame_bind (kStateSame_viewE _) (fun v2 => ?_)
      split
      · exact kStateSame_bind (kStateSame_nameEagerReduce fe) (fun _ => kStateSame_pure _)
      · exact kStateSame_pure _
    · exact kStateSame_pure _
  · exact kStateSame_pure _

theorem kExtKeep_defeqArgH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat)
    (a ta ty : H) : KExtKeep (defeqArgH K fe depth a ta ty) := by
  unfold defeqArgH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_isEagerReduceH fe a)) (fun b => ?_)
  split
  · exact hK.defeqE depth ta ty
  · exact hK.defeq depth ta ty

theorem kExtKeep_ensureSortH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) (e : H) :
    KExtKeep (ensureSortH K depth e) := by
  unfold ensureSortH
  refine kExtKeep_bind (hK.whnf depth e) (fun w => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_failE _

theorem kStateSame_unknownConstErrorH (fe : EnvV) (n : H) :
    KStateSame (unknownConstErrorH fe n) := by
  unfold unknownConstErrorH
  refine kStateSame_bind (kStateSame_nameSorryAx fe) (fun sa => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_pure _

/-! ## The application spine (`inferSpineH`, `inferSpineIOH`) -/

/-! ## The binder telescopes (`inferLamsH`, `inferPisH`) -/

theorem kExtKeep_guard {α : Type} {c : Prop} [Decidable c] {e : ConLeche.CheckError}
    {k : Unit → RM α} (hk : ∀ u, KExtKeep (k u)) :
    KExtKeep (if c then k () else (failE (α := Unit) e >>= k)) := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact hk ()
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact kExtKeep_bind (kExtKeep_failE _) hk

/-! ## The projection guard -/

theorem kStateSame_hasLooseBVarBH (i : Nat) (e : H) : KStateSame (hasLooseBVarBH i e) := by
  unfold hasLooseBVarBH; exact kStateSame_readS _

theorem kStateSame_hasLooseBVarInH (d w : Nat) (e : H) : KStateSame (hasLooseBVarInH d w e) := by
  unfold hasLooseBVarInH
  split
  · exact kStateSame_pure _
  · exact kStateSame_readS _

theorem kExtKeep_guardFewH {α : Type} : KExtKeep (guardFewH : RM α) := by unfold guardFewH; exact kExtKeep_failE _

theorem kExtKeep_projGuardFastH : ∀ (k j : Nat) (e : H), KExtKeep (projGuardFastH k j e)
  | 0, j, e => by
    unfold projGuardFastH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasLooseBVarInH 0 j e)) (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  | k + 1, j, e => by
    unfold projGuardFastH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasLooseBVarInH 0 j _)) (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_projGuardFastH k (j + 1) _
    · exact kExtKeep_pure _

theorem kStateSame_formerResSortH (ty : Handle) : KStateSame (formerResSortH ty) := by
  unfold formerResSortH
  refine kStateSame_bind (kStateSame_readS _) (fun r => ?_)
  refine kStateSame_bind (kStateSame_Red_view r) (fun v => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_pure _

theorem kExtKeep_formerSortLoopH {K : KnotH} (hK : KnotKeepsX K) :
    ∀ (d n : Nat) (e : Handle), KExtKeep (formerSortLoopH K d n e)
  | d, 0, e => by
    unfold formerSortLoopH
    refine kExtKeep_bind (hK.whnf d e) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  | d, n + 1, e => by
    unfold formerSortLoopH
    refine kExtKeep_bind (hK.whnf d e) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · refine kExtKeep_withOpen (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun b' => ?_)
      exact kExtKeep_formerSortLoopH hK (d + 1) n b'
    · exact kExtKeep_pure _

theorem kExtKeep_checkGuardRowsH {K : KnotH} (hK : KnotKeepsX K) (guardSort : ConLeche.Level) (d : Nat) :
    ∀ (rows : List H), KExtKeep (checkGuardRowsH K guardSort d rows) := by
  intro rows
  induction rows with
  | nil => rw [checkGuardRowsH]; exact kExtKeep_pure _
  | cons dom rest ih =>
    rw [checkGuardRowsH]
    refine kExtKeep_bind (hK.inferIO d dom) (fun t => ?_)
    refine kExtKeep_bind (hK.whnf d t) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelOf _)) (fun uL => ?_)
      by_cases hb : ConLeche.Level.zeroWhereZero guardSort uL = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        exact ih
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
        exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih)
    · exact kExtKeep_failE _

theorem kStateSame_projMissErrorH (fe : EnvV) (hasTable : Bool) (T sn : H) (i nArgs : Nat) :
    KStateSame (projMissErrorH fe hasTable T sn i nArgs) := by
  unfold projMissErrorH
  split
  · exact kStateSame_pure _
  · refine kStateSame_bind ?_ (fun isl => ?_)
    · repeat' first
        | exact kStateSame_pure _
        | refine kStateSame_bind (kStateSame_findC fe _) (fun _ => ?_)
        | split
    · split
      · exact kStateSame_pure _
      · exact kStateSame_pure _

/-! ## The two bodies -/

theorem kStateSame_getAppFnH (e : Handle) : KStateSame (getAppFnH e) := by
  unfold getAppFnH; exact kStateSame_Red_appFn e

theorem kStateSame_getAppArgsH (e : Handle) : KStateSame (getAppArgsH e) := by
  unfold getAppArgsH; exact kStateSame_Red_appArgs e

theorem knotKeepsX_ioView {K : KnotH} (hK : KnotKeepsX K) : KnotKeepsX K.ioView where
  whnfCore := hK.whnfCore
  whnf := hK.whnf
  infer := hK.inferIO
  inferIO := hK.inferIO
  defeq := hK.defeq
  defeqE := hK.defeqE

/-! ## The two `BodiesKeepX` fields -/

end ConLecheX86.Prove.F11.ExtKeep.Infer

import ConLecheX86.Prove.F11.KnotKeepM3c
import ConLecheX86.M3b.Infer

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c

namespace ConLecheX86.Prove.F11.KnotKeepInfer

theorem absRangeEnter_of {u : MemoPolicy} {d k : Nat} {x : Handle}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS),
      absRangeGo u d k x c s = some (r, s') → DeclFlags s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS} (he : absRangeEnter u d k x c s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [absRangeEnter] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

theorem absRangeGo_decl (u : MemoPolicy) (d k : Nat) :
    ∀ (h c : Nat) (s : WS) (r : Handle) (s' : WS),
      absRangeGo u d k h c s = some (r, s') → DeclFlags s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro c s r s' hg
  rw [absRangeGo] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ws_intern,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [absRangeEnter_of (ih _ (by assumption)), ws_intern]
        all_goals wclose hk)]
  all_goals wclose hg

theorem absRangeW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {d k c : Nat}
    (hg : absRangeW u st e d k c = some (r, st')) : DeclFlags st st' := by
  unfold absRangeW at hg
  by_cases h1 : k = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hg; wclose hg
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hg
    by_cases h2 : absCut st d e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hg; wclose hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hg
      by_cases h3 : c < absLim
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg
        cases hgo : absRangeGo u d k e c { st := st } with
        | none => rw [hgo] at hg; exact nomatch hg
        | some p =>
          obtain ⟨r1, w1⟩ := p
          rw [hgo] at hg
          have hd := absRangeGo_decl u d k e c { st := st } r1 w1 hgo
          wclose hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg; exact nomatch hg

theorem kDeclKeep_inst1H (e v : Handle) (d : Nat) : KDeclKeep (inst1H e v d) := by
  unfold inst1H; exact kDeclKeep_Red_inst1 _ _ _

theorem kDeclKeep_instListRevH (e : Handle) (vs : Array Handle) (d : Nat) :
    KDeclKeep (instListRevH e vs d) := by
  unfold instListRevH; exact kDeclKeep_Red_instRev _ _ _

theorem kDeclKeep_instRevRangeH (e : Handle) (vs : Array Handle) (s n d : Nat) :
    KDeclKeep (instRevRangeH e vs s n d) := by
  unfold instRevRangeH; exact kDeclKeep_Red_instRevRange _ _ _ _ _

theorem kDeclKeep_instListH (e : Handle) (vs : List Handle) (d : Nat) :
    KDeclKeep (instListH e vs d) := by
  unfold instListH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_runW (fun _ _ _ hg => instListW_decl hg)

theorem kDeclKeep_abstract1H (e : Handle) (d k : Nat) : KDeclKeep (abstract1H e d k) := by
  unfold abstract1H; exact kDeclKeep_runW (fun _ _ _ hg => abs1W_decl hg)

theorem kDeclKeep_abstractRangeH (e : Handle) (d k c : Nat) :
    KDeclKeep (abstractRangeH e d k c) := by
  unfold abstractRangeH; exact kDeclKeep_runW (fun _ _ _ hg => absRangeW_decl hg)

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

theorem kDeclKeep_defeqArgH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat)
    (a ta ty : H) : KDeclKeep (defeqArgH K fe depth a ta ty) := by
  unfold defeqArgH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_isEagerReduceH fe a)) (fun b => ?_)
  split
  · exact hK.defeqE depth ta ty
  · exact hK.defeq depth ta ty

theorem kDeclKeep_ensureSortH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) (e : H) :
    KDeclKeep (ensureSortH K depth e) := by
  unfold ensureSortH
  refine kDeclKeep_bind (hK.whnf depth e) (fun w => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_failE _

theorem kStateSame_unknownConstErrorH (fe : EnvV) (n : H) :
    KStateSame (unknownConstErrorH fe n) := by
  unfold unknownConstErrorH
  refine kStateSame_bind (kStateSame_nameSorryAx fe) (fun sa => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_pure _

theorem kDeclKeep_constTyOfH (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (n us : H) :
    KDeclKeep (constTyOfH fe n us) := by
  unfold constTyOfH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_findC fe n)) (fun o => ?_)
  split
  · exact hinst _ _ _
  · exact kDeclKeep_failE _

/-! ## The application spine (`inferSpineH`, `inferSpineIOH`) -/

theorem kDeclKeep_inferSpineH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), KDeclKeep (inferSpineH K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineH]; exact kDeclKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineH]
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun dom' => ?_)
      refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
      refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
      by_cases hb : b = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        exact ih _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
        exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kDeclKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kDeclKeep_bind (kDeclKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih _ _)
      · exact kDeclKeep_failE _

theorem kDeclKeep_inferSpineIOH {K : KnotH} (hK : KnotKeeps K) (depth : Nat) :
    ∀ (ty : H) (acc : Array H) (as : List H), KDeclKeep (inferSpineIOH K depth ty acc as)
  | _, _, [] => by unfold inferSpineIOH; exact kDeclKeep_instListRevH _ _ _
  | ty, acc, a :: rest => by
    unfold inferSpineIOH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · exact kDeclKeep_inferSpineIOH hK depth _ _ rest
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kDeclKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · exact kDeclKeep_inferSpineIOH hK depth _ _ rest
      · exact kDeclKeep_failE _

/-! ## The binder telescopes (`inferLamsH`, `inferPisH`) -/

theorem kDeclKeep_inferLamsOutH (d : Nat) :
    ∀ (stk : List H) (j : Nat) (cur : H), KDeclKeep (inferLamsOutH d stk j cur)
  | [], _, _ => by unfold inferLamsOutH; exact kDeclKeep_pure _
  | _ :: rest, j, _ => by
    unfold inferLamsOutH
    refine kDeclKeep_bind (kDeclKeep_abstractRangeH _ _ _ _) (fun tyAbs => ?_)
    refine kDeclKeep_bind (kDeclKeep_mkE _) (fun node => ?_)
    exact kDeclKeep_inferLamsOutH d rest (j - 1) node

theorem kDeclKeep_inferPisOutH :
    ∀ (us : List H) (v : H), KDeclKeep (inferPisOutH us v)
  | [], _ => by unfold inferPisOutH; exact kDeclKeep_pure _
  | _ :: rest, _ => by
    unfold inferPisOutH
    refine kDeclKeep_bind (kDeclKeep_mkL _) (fun v' => ?_)
    exact kDeclKeep_inferPisOutH rest v'

theorem kDeclKeep_inferLamsLeafH {K : KnotH} (hK : KnotKeeps K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KDeclKeep (inferLamsLeafH K d t n fvs stk) := by
  unfold inferLamsLeafH
  refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kDeclKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kDeclKeep_bind (kDeclKeep_abstractRangeH _ _ _ _) (fun cur => ?_)
  exact kDeclKeep_inferLamsOutH d stk (n - 1) cur

theorem kDeclKeep_inferLamsH {K : KnotH} (hK : KnotKeeps K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KDeclKeep (inferLamsH K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    unfold inferLamsH; exact kDeclKeep_inferLamsLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    unfold inferLamsH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kDeclKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kDeclKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
        exact kDeclKeep_inferLamsH hK d fuel _ _ _ _
      · exact kDeclKeep_failE _
    · exact kDeclKeep_inferLamsLeafH hK d t n fvs stk

theorem kDeclKeep_inferPisLeafH {K : KnotH} (hK : KnotKeeps K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KDeclKeep (inferPisLeafH K d t n fvs stk) := by
  unfold inferPisLeafH
  refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kDeclKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kDeclKeep_bind (hK.whnf (d + n) bt) (fun wbt => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wbt)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_inferPisOutH stk _) (fun iv => ?_)
    exact kDeclKeep_mkE _
  · exact kDeclKeep_failE _

theorem kDeclKeep_inferPisH {K : KnotH} (hK : KnotKeeps K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KDeclKeep (inferPisH K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    unfold inferPisH; exact kDeclKeep_inferPisLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    unfold inferPisH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kDeclKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kDeclKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
        exact kDeclKeep_inferPisH hK d fuel _ _ _ _
      · exact kDeclKeep_failE _
    · exact kDeclKeep_inferPisLeafH hK d t n fvs stk

theorem kDeclKeep_guard {α : Type} {c : Prop} [Decidable c] {e : ConLeche.CheckError}
    {k : Unit → RM α} (hk : ∀ u, KDeclKeep (k u)) :
    KDeclKeep (if c then k () else (failE (α := Unit) e >>= k)) := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact hk ()
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    exact kDeclKeep_bind (kDeclKeep_failE _) hk

/-! ## The projection guard -/

theorem kStateSame_hasLooseBVarBH (i : Nat) (e : H) : KStateSame (hasLooseBVarBH i e) := by
  unfold hasLooseBVarBH; exact kStateSame_readS _

theorem kStateSame_hasLooseBVarInH (d w : Nat) (e : H) : KStateSame (hasLooseBVarInH d w e) := by
  unfold hasLooseBVarInH
  split
  · exact kStateSame_pure _
  · exact kStateSame_readS _

theorem kDeclKeep_openPisRawGoH :
    ∀ (acc : List H) (n : Nat) (e : H) (i : Nat), KDeclKeep (openPisRawGoH acc n e i)
  | _, 0, _, _ => by unfold openPisRawGoH; exact kDeclKeep_pure _
  | acc, n + 1, e, i => by
    unfold openPisRawGoH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_instListH _ _ _) (fun t => ?_)
      refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
      refine kDeclKeep_bind (kDeclKeep_openPisRawGoH (fv :: acc) n _ (i + 1)) (fun o => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _

theorem kDeclKeep_projGuardFastH : ∀ (k j : Nat) (e : H), KDeclKeep (projGuardFastH k j e)
  | 0, j, e => by
    unfold projGuardFastH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasLooseBVarInH 0 j e)) (fun b => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  | k + 1, j, e => by
    unfold projGuardFastH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasLooseBVarInH 0 j _)) (fun b => ?_)
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_projGuardFastH k (j + 1) _
    · exact kDeclKeep_pure _

theorem kDeclKeep_projGuardRowsGoH :
    ∀ (k d : Nat) (e : H), KDeclKeep (projGuardRowsGoH k d e)
  | 0, _, e => by
    unfold projGuardRowsGoH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  | k + 1, d, e => by
    unfold projGuardRowsGoH
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_hasLooseBVarBH 0 _)) (fun b => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
        refine kDeclKeep_bind (kDeclKeep_inst1H _ _ _) (fun b' => ?_)
        refine kDeclKeep_bind (kDeclKeep_projGuardRowsGoH k (d + 1) b') (fun o => ?_)
        split
        · exact kDeclKeep_pure _
        · exact kDeclKeep_pure _
      · exact kDeclKeep_projGuardRowsGoH k (d + 1) _
    · exact kDeclKeep_pure _

theorem kDeclKeep_projGuardRowsH (nP idx : Nat) (cty : H) :
    KDeclKeep (projGuardRowsH nP idx cty) := by
  unfold projGuardRowsH
  refine kDeclKeep_bind (kDeclKeep_openPisRawGoH [] nP cty 0) (fun o => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_projGuardFastH idx 0 _) (fun o2 => ?_)
    split
    · exact kDeclKeep_bind (kDeclKeep_instListH _ _ _) (fun _ => kDeclKeep_pure _)
    · refine kDeclKeep_bind (kDeclKeep_instListH _ _ _) (fun r' => ?_)
      exact kDeclKeep_projGuardRowsGoH idx nP r'
  · exact kDeclKeep_pure _

theorem kStateSame_formerResSortH (ty : Handle) : KStateSame (formerResSortH ty) := by
  unfold formerResSortH
  refine kStateSame_bind (kStateSame_readS _) (fun r => ?_)
  refine kStateSame_bind (kStateSame_Red_view r) (fun v => ?_)
  split
  · exact kStateSame_pure _
  · exact kStateSame_pure _

theorem kDeclKeep_formerSortLoopH {K : KnotH} (hK : KnotKeeps K) :
    ∀ (d n : Nat) (e : Handle), KDeclKeep (formerSortLoopH K d n e)
  | d, 0, e => by
    unfold formerSortLoopH
    refine kDeclKeep_bind (hK.whnf d e) (fun w => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  | d, n + 1, e => by
    unfold formerSortLoopH
    refine kDeclKeep_bind (hK.whnf d e) (fun w => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_Red_mkE _) (fun fv => ?_)
      refine kDeclKeep_bind (kDeclKeep_Red_inst1 _ _ _) (fun b' => ?_)
      exact kDeclKeep_formerSortLoopH hK (d + 1) n b'
    · exact kDeclKeep_pure _

theorem kDeclKeep_projGuardSortH {K : KnotH} (hK : KnotKeeps K)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (cvT : CValH) (caps : IndCapsH)
    (us : H) : KDeclKeep (projGuardSortH K cvT caps us) := by
  unfold projGuardSortH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_formerResSortH _)) (fun o => ?_)
  split
  · exact kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelOf _)) (fun _ => kDeclKeep_pure _)
  · refine kDeclKeep_bind (hinst _ _ _) (fun ty => ?_)
    refine kDeclKeep_bind (kDeclKeep_formerSortLoopH hK 0 _ ty) (fun o2 => ?_)
    split
    · exact kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelOf _))
        (fun _ => kDeclKeep_pure _)
    · exact kDeclKeep_failE _

theorem kDeclKeep_checkGuardRowsH {K : KnotH} (hK : KnotKeeps K) (guardSort : ConLeche.Level) :
    ∀ (rows : List (Nat × H)), KDeclKeep (checkGuardRowsH K guardSort rows) := by
  intro rows
  induction rows with
  | nil => rw [checkGuardRowsH]; exact kDeclKeep_pure _
  | cons p rest ih =>
    obtain ⟨d, dom⟩ := p
    rw [checkGuardRowsH]
    refine kDeclKeep_bind (hK.inferIO d dom) (fun t => ?_)
    refine kDeclKeep_bind (hK.whnf d t) (fun w => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE w)) (fun v => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelOf _)) (fun uL => ?_)
      by_cases hb : ConLeche.Level.zeroWhereZero guardSort uL = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        exact ih
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
        exact kDeclKeep_bind (kDeclKeep_failE _) (fun _ => ih)
    · exact kDeclKeep_failE _

theorem kDeclKeep_checkProjRowsH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (entry : ProjEntryH) (us : H)
    (guardSort : ConLeche.Level) : KDeclKeep (checkProjRowsH K fe entry us guardSort) := by
  unfold checkProjRowsH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_findC fe entry.ctor)) (fun o => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_constTyOfH fe hinst _ _) (fun cty => ?_)
    refine kDeclKeep_bind (kDeclKeep_projGuardRowsH _ _ cty) (fun o2 => ?_)
    split
    · exact kDeclKeep_checkGuardRowsH hK guardSort _
    · exact kDeclKeep_failE _
  · exact kDeclKeep_failE _

theorem kDeclKeep_checkProjGuardH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (entry : ProjEntryH) (us : H) :
    KDeclKeep (checkProjGuardH K fe entry us) := by
  unfold checkProjGuardH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_findC fe entry.structName)) (fun o => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_projGuardSortH hK hinst _ _ us) (fun b => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_checkProjRowsH hK fe hinst entry us _
  · exact kDeclKeep_failE _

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

theorem kDeclKeep_projTypeAtH (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v))
    (entry : ProjEntryH) (us : H) (targs : List H) (pe : H) :
    KDeclKeep (projTypeAtH entry us targs pe) := by
  unfold projTypeAtH
  exact kDeclKeep_bind (hinst _ _ _) (fun _ => kDeclKeep_instListRevH _ _ _)

/-! ## The two bodies -/

theorem kStateSame_getAppFnH (e : Handle) : KStateSame (getAppFnH e) := by
  unfold getAppFnH; exact kStateSame_Red_appFn e

theorem kStateSame_getAppArgsH (e : Handle) : KStateSame (getAppArgsH e) := by
  unfold getAppArgsH; exact kStateSame_Red_appArgs e

theorem kDeclKeep_inferProjH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (depth : Nat) (sn : H) (i : Nat)
    (pe : H) : KDeclKeep (inferProjH K fe depth sn i pe) := by
  unfold inferProjH
  refine kDeclKeep_bind (hK.infer depth pe) (fun tpe => ?_)
  refine kDeclKeep_bind (hK.whnf depth tpe) (fun te => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppFnH te)) (fun hh => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE hh)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_findProjC fe _ i)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppArgsH te)) (fun targs => ?_)
      refine kDeclKeep_guard (fun _ => ?_)
      refine kDeclKeep_guard (fun _ => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_lsLen _)) (fun usl => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_checkProjGuardH hK fe hinst _ _) (fun _ => ?_)
        exact kDeclKeep_projTypeAtH hinst _ _ _ _
      · exact kDeclKeep_failE _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppArgsH te)) (fun targs => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_findTableC fe _)) (fun tb => ?_)
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_projMissErrorH fe _ _ sn i _))
        (fun err => ?_)
      exact kDeclKeep_failE _
  · exact kDeclKeep_failE _

/-- `litTypeH`: the type of a literal over bytes. -/
theorem kDeclKeep_litTypeH (fe : EnvV) (w : Nat) : KDeclKeep (litTypeH fe w) := by
  unfold litTypeH
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_strLitH fe)) (fun _ => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_strTableH fe)) (fun _ => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_nameString fe)) (fun _ => ?_)
        exact kDeclKeep_bind kDeclKeep_lsNil (fun _ => kDeclKeep_mkE _)
      · exact kDeclKeep_failE _
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_byteLitH fe)) (fun _ => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_byteTableH fe)) (fun _ => ?_)
      split
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_nameByteArray fe)) (fun _ => ?_)
        exact kDeclKeep_bind kDeclKeep_lsNil (fun _ => kDeclKeep_mkE _)
      · exact kDeclKeep_failE _
    · exact kDeclKeep_failE _

/-- **The M3b `infer` body declares nothing**, given the knot one level down. -/
theorem kDeclKeep_inferBodyH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (depth : Nat) (e : H) :
    KDeclKeep (inferBodyH K fe depth e) := by
  unfold inferBodyH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kDeclKeep_bind (kDeclKeep_mkL _) (fun _ => kDeclKeep_mkE _)
  · split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_unknownConstErrorH fe _))
        (fun err => ?_)
      exact kDeclKeep_failE _
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_lsLen _)) (fun usl => ?_)
      refine kDeclKeep_guard (fun _ => ?_)
      exact kDeclKeep_constTyAtFH fe (fun _ => kDeclKeep_constTyOfH fe hinst _ _) e
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_natLitH fe)) (fun b => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_get_pure _)) (fun m => ?_)
      split
      · exact kDeclKeep_failE _
      · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_nameNat fe)) (fun ni => ?_)
        refine kDeclKeep_bind kDeclKeep_lsNil (fun nil => ?_)
        exact kDeclKeep_mkE _
    · exact kDeclKeep_failE _
  · exact kDeclKeep_litTypeH fe _
  · refine kDeclKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kDeclKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
      exact kDeclKeep_inferPisH hK depth _ _ _ _ _
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kDeclKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
      exact kDeclKeep_inferLamsH hK depth _ _ _ _ _
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kDeclKeep_bind (hK.infer depth hd) (fun tf => ?_)
    exact kDeclKeep_inferSpineH hK fe depth _ _ _
  · exact kDeclKeep_inferProjH hK fe hinst depth _ _ _
  · refine kDeclKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kDeclKeep_bind (kDeclKeep_ensureSortH hK depth tty) (fun _ => ?_)
    refine kDeclKeep_bind (hK.infer depth _) (fun tv => ?_)
    refine kDeclKeep_bind (hK.defeq depth tv _) (fun b => ?_)
    refine kDeclKeep_guard (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_inst1H _ _ _) (fun ob => ?_)
    exact hK.infer depth ob
  · exact kDeclKeep_failE _

theorem knotKeeps_ioView {K : KnotH} (hK : KnotKeeps K) : KnotKeeps K.ioView where
  whnfCore := hK.whnfCore
  whnf := hK.whnf
  infer := hK.inferIO
  inferIO := hK.inferIO
  defeq := hK.defeq
  defeqE := hK.defeqE

/-- **The M3b `inferIO` body declares nothing**, given the knot one level down. -/
theorem kDeclKeep_inferBodyIOH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (depth : Nat) (e : H) :
    KDeclKeep (inferBodyIOH K fe depth e) := by
  unfold inferBodyIOH
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kDeclKeep_bind (hK.inferIO depth hd) (fun tf => ?_)
    exact kDeclKeep_inferSpineIOH hK depth _ _ _
  · refine kDeclKeep_bind (hK.inferIO depth _) (fun tty => ?_)
    refine kDeclKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
      refine kDeclKeep_bind (kDeclKeep_inst1H _ _ _) (fun ob => ?_)
      refine kDeclKeep_bind (hK.inferIO (depth + 1) ob) (fun bt => ?_)
      refine kDeclKeep_bind (kDeclKeep_ensureSortH hK (depth + 1) bt) (fun v3 => ?_)
      exact kDeclKeep_bind (kDeclKeep_mkL _) (fun _ => kDeclKeep_mkE _)
    · exact kDeclKeep_failE _
  · refine kDeclKeep_bind (kDeclKeep_mkE _) (fun fv => ?_)
    refine kDeclKeep_bind (kDeclKeep_inst1H _ _ _) (fun ob => ?_)
    refine kDeclKeep_bind (hK.inferIO (depth + 1) ob) (fun bt => ?_)
    refine kDeclKeep_bind (kDeclKeep_abstract1H _ _ _) (fun bAbs => ?_)
    exact kDeclKeep_mkE _
  · refine kDeclKeep_bind (kDeclKeep_inst1H _ _ _) (fun ob => ?_)
    exact hK.inferIO depth ob
  · exact kDeclKeep_inferBodyH (knotKeeps_ioView hK) fe hinst depth e

/-! ## The two `BodiesKeep` fields -/

/-- `Bodies.infer` of M3b (`inferB`). -/
theorem kDeclKeep_inferB (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeeps K) (d : Nat) (e : H) : KDeclKeep (inferB fe eager K d e) := by
  unfold inferB; exact kDeclKeep_inferBodyH hK fe hinst d e

/-- `Bodies.inferIO` of M3b (`inferIOB`). -/
theorem kDeclKeep_inferIOB (fe : EnvV)
    (hinst : ∀ ks us v, KDeclKeep (instLevelParamsH ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeeps K) (d : Nat) (e : H) : KDeclKeep (inferIOB fe eager K d e) := by
  unfold inferIOB; exact kDeclKeep_inferBodyIOH hK fe hinst d e

end ConLecheX86.Prove.F11.KnotKeepInfer

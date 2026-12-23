import ConLecheX86.Prove.F11.BelowKeep.M3c
import ConLecheX86.M3b.Infer

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.BelowKeep ConLecheX86.Prove.F11.BelowKeep.Knot
open ConLecheX86.Prove.F11.BelowKeep.M3c

namespace ConLecheX86.Prove.F11.BelowKeep.Infer

theorem absRangeEnter_of {u : MemoPolicy} {d k : Nat} {x : Handle}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS),
      absRangeGo u d k x c s = some (r, s') → ExtTop s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS} (he : absRangeEnter u d k x c s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [absRangeEnter] at he
  split at he
  · wcloseB he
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
        all_goals wcloseB hk)]
  all_goals wcloseB hg

theorem absRangeW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {d k c : Nat}
    (hg : absRangeW u st e d k c = some (r, st')) : ExtTop st st' := by
  unfold absRangeW at hg
  by_cases h1 : k = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hg; wcloseB hg
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hg
    by_cases h2 : absCut st d e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hg; wcloseB hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hg
      by_cases h3 : c < absLim
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg
        cases hgo : absRangeGo u d k e c { st := st } with
        | none => rw [hgo] at hg; exact nomatch hg
        | some p =>
          obtain ⟨r1, w1⟩ := p
          rw [hgo] at hg
          have hd := absRangeGo_decl u d k e c { st := st } r1 w1 hgo
          wcloseB hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg; exact nomatch hg

theorem kExtKeep_inst1H (e v : Handle) (d : Nat) : KExtKeep (inst1H e v d) := by
  unfold inst1H; exact kExtKeep_Red_inst1 _ _ _

theorem kExtKeep_instListRevH (e : Handle) (vs : Array Handle) (d : Nat) :
    KExtKeep (instListRevH e vs d) := by
  unfold instListRevH; exact kExtKeep_Red_instRev _ _ _

theorem kExtKeep_instRevRangeH (e : Handle) (vs : Array Handle) (s n d : Nat) :
    KExtKeep (instRevRangeH e vs s n d) := by
  unfold instRevRangeH; exact kExtKeep_Red_instRevRange _ _ _ _ _

theorem kExtKeep_instListH (e : Handle) (vs : List Handle) (d : Nat) :
    KExtKeep (instListH e vs d) := by
  unfold instListH
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_runW (fun _ _ _ hg => instListW_ext hg)

theorem kExtKeep_abstract1H (e : Handle) (d k : Nat) : KExtKeep (abstract1H e d k) := by
  unfold abstract1H; exact kExtKeep_runW (fun _ _ _ hg => abs1W_decl hg)

theorem kExtKeep_abstractRangeH (e : Handle) (d k c : Nat) :
    KExtKeep (abstractRangeH e d k c) := by
  unfold abstractRangeH; exact kExtKeep_runW (fun _ _ _ hg => absRangeW_decl hg)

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

theorem kExtKeep_constTyOfH (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (n us : H) :
    KExtKeep (constTyOfH fe n us) := by
  unfold constTyOfH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe n)) (fun o => ?_)
  split
  · exact hinst _ _ _
  · exact kExtKeep_failE _

/-! ## The application spine (`inferSpineH`, `inferSpineIOH`) -/

theorem kExtKeep_inferSpineH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineH K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineH]; exact kExtKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineH]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun dom' => ?_)
      refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
      refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta dom') (fun b => ?_)
      by_cases hb : b = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        exact ih _ _
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
        exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kExtKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (hK.infer depth a) (fun ta => ?_)
        refine kExtKeep_bind (kExtKeep_defeqArgH hK fe depth a ta _) (fun b => ?_)
        by_cases hb : b = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
          exact ih _ _
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
          exact kExtKeep_bind (kExtKeep_failE _) (fun _ => ih _ _)
      · exact kExtKeep_failE _

theorem kExtKeep_inferSpineIOH {K : KnotH} (hK : KnotKeepsX K) (depth : Nat) :
    ∀ (ty : H) (acc : Array H) (as : List H), KExtKeep (inferSpineIOH K depth ty acc as)
  | _, _, [] => by unfold inferSpineIOH; exact kExtKeep_instListRevH _ _ _
  | ty, acc, a :: rest => by
    unfold inferSpineIOH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE ty)) (fun v => ?_)
    split
    · exact kExtKeep_inferSpineIOH hK depth _ _ rest
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ty' => ?_)
      refine kExtKeep_bind (hK.whnf depth ty') (fun w => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE w)) (fun v2 => ?_)
      split
      · exact kExtKeep_inferSpineIOH hK depth _ _ rest
      · exact kExtKeep_failE _

/-! ## The binder telescopes (`inferLamsH`, `inferPisH`) -/

theorem kExtKeep_inferLamsOutH (d : Nat) :
    ∀ (stk : List H) (j : Nat) (cur : H), KExtKeep (inferLamsOutH d stk j cur)
  | [], _, _ => by unfold inferLamsOutH; exact kExtKeep_pure _
  | _ :: rest, j, _ => by
    unfold inferLamsOutH
    refine kExtKeep_bind (kExtKeep_abstractRangeH _ _ _ _) (fun tyAbs => ?_)
    refine kExtKeep_bind (kExtKeep_mkE _) (fun node => ?_)
    exact kExtKeep_inferLamsOutH d rest (j - 1) node

theorem kExtKeep_inferPisOutH :
    ∀ (us : List H) (v : H), KExtKeep (inferPisOutH us v)
  | [], _ => by unfold inferPisOutH; exact kExtKeep_pure _
  | _ :: rest, _ => by
    unfold inferPisOutH
    refine kExtKeep_bind (kExtKeep_mkL _) (fun v' => ?_)
    exact kExtKeep_inferPisOutH rest v'

theorem kExtKeep_inferLamsLeafH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KExtKeep (inferLamsLeafH K d t n fvs stk) := by
  unfold inferLamsLeafH
  refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kExtKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kExtKeep_bind (kExtKeep_abstractRangeH _ _ _ _) (fun cur => ?_)
  exact kExtKeep_inferLamsOutH d stk (n - 1) cur

theorem kExtKeep_inferLamsH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KExtKeep (inferLamsH K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    unfold inferLamsH; exact kExtKeep_inferLamsLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    unfold inferLamsH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kExtKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kExtKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
        exact kExtKeep_inferLamsH hK d fuel _ _ _ _
      · exact kExtKeep_failE _
    · exact kExtKeep_inferLamsLeafH hK d t n fvs stk

theorem kExtKeep_inferPisLeafH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KExtKeep (inferPisLeafH K d t n fvs stk) := by
  unfold inferPisLeafH
  refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kExtKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kExtKeep_bind (hK.whnf (d + n) bt) (fun wbt => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wbt)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_inferPisOutH stk _) (fun iv => ?_)
    exact kExtKeep_mkE _
  · exact kExtKeep_failE _

theorem kExtKeep_inferPisH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KExtKeep (inferPisH K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    unfold inferPisH; exact kExtKeep_inferPisLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    unfold inferPisH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE t)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun tyo => ?_)
      refine kExtKeep_bind (hK.infer (d + n) tyo) (fun tty => ?_)
      refine kExtKeep_bind (hK.whnf (d + n) tty) (fun wtty => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
        exact kExtKeep_inferPisH hK d fuel _ _ _ _
      · exact kExtKeep_failE _
    · exact kExtKeep_inferPisLeafH hK d t n fvs stk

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

theorem kExtKeep_openPisRawGoH :
    ∀ (acc : List H) (n : Nat) (e : H) (i : Nat), KExtKeep (openPisRawGoH acc n e i)
  | _, 0, _, _ => by unfold openPisRawGoH; exact kExtKeep_pure _
  | acc, n + 1, e, i => by
    unfold openPisRawGoH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListH _ _ _) (fun t => ?_)
      refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_openPisRawGoH (fv :: acc) n _ (i + 1)) (fun o => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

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

theorem kExtKeep_projGuardRowsGoH :
    ∀ (k d : Nat) (e : H), KExtKeep (projGuardRowsGoH k d e)
  | 0, _, e => by
    unfold projGuardRowsGoH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  | k + 1, d, e => by
    unfold projGuardRowsGoH
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_hasLooseBVarBH 0 _)) (fun b => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
        refine kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun b' => ?_)
        refine kExtKeep_bind (kExtKeep_projGuardRowsGoH k (d + 1) b') (fun o => ?_)
        split
        · exact kExtKeep_pure _
        · exact kExtKeep_pure _
      · exact kExtKeep_projGuardRowsGoH k (d + 1) _
    · exact kExtKeep_pure _

theorem kExtKeep_projGuardRowsH (nP idx : Nat) (cty : H) :
    KExtKeep (projGuardRowsH nP idx cty) := by
  unfold projGuardRowsH
  refine kExtKeep_bind (kExtKeep_openPisRawGoH [] nP cty 0) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_projGuardFastH idx 0 _) (fun o2 => ?_)
    split
    · exact kExtKeep_bind (kExtKeep_instListH _ _ _) (fun _ => kExtKeep_pure _)
    · refine kExtKeep_bind (kExtKeep_instListH _ _ _) (fun r' => ?_)
      exact kExtKeep_projGuardRowsGoH idx nP r'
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
    · refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun b' => ?_)
      exact kExtKeep_formerSortLoopH hK (d + 1) n b'
    · exact kExtKeep_pure _

theorem kExtKeep_projGuardSortH {K : KnotH} (hK : KnotKeepsX K)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (cvT : CValH) (caps : IndCapsH)
    (us : H) : KExtKeep (projGuardSortH K cvT caps us) := by
  unfold projGuardSortH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_formerResSortH _)) (fun o => ?_)
  split
  · exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelOf _)) (fun _ => kExtKeep_pure _)
  · refine kExtKeep_bind (hinst _ _ _) (fun ty => ?_)
    refine kExtKeep_bind (kExtKeep_formerSortLoopH hK 0 _ ty) (fun o2 => ?_)
    split
    · exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelOf _))
        (fun _ => kExtKeep_pure _)
    · exact kExtKeep_failE _

theorem kExtKeep_checkGuardRowsH {K : KnotH} (hK : KnotKeepsX K) (guardSort : ConLeche.Level) :
    ∀ (rows : List (Nat × H)), KExtKeep (checkGuardRowsH K guardSort rows) := by
  intro rows
  induction rows with
  | nil => rw [checkGuardRowsH]; exact kExtKeep_pure _
  | cons p rest ih =>
    obtain ⟨d, dom⟩ := p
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

theorem kExtKeep_checkProjRowsH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (entry : ProjEntryH) (us : H)
    (guardSort : ConLeche.Level) : KExtKeep (checkProjRowsH K fe entry us guardSort) := by
  unfold checkProjRowsH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe entry.ctor)) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_constTyOfH fe hinst _ _) (fun cty => ?_)
    refine kExtKeep_bind (kExtKeep_projGuardRowsH _ _ cty) (fun o2 => ?_)
    split
    · exact kExtKeep_checkGuardRowsH hK guardSort _
    · exact kExtKeep_failE _
  · exact kExtKeep_failE _

theorem kExtKeep_checkProjGuardH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (entry : ProjEntryH) (us : H) :
    KExtKeep (checkProjGuardH K fe entry us) := by
  unfold checkProjGuardH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe entry.structName)) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_projGuardSortH hK hinst _ _ us) (fun b => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_checkProjRowsH hK fe hinst entry us _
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

theorem kExtKeep_projTypeAtH (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v))
    (entry : ProjEntryH) (us : H) (targs : List H) (pe : H) :
    KExtKeep (projTypeAtH entry us targs pe) := by
  unfold projTypeAtH
  exact kExtKeep_bind (hinst _ _ _) (fun _ => kExtKeep_instListRevH _ _ _)

/-! ## The two bodies -/

theorem kStateSame_getAppFnH (e : Handle) : KStateSame (getAppFnH e) := by
  unfold getAppFnH; exact kStateSame_Red_appFn e

theorem kStateSame_getAppArgsH (e : Handle) : KStateSame (getAppArgsH e) := by
  unfold getAppArgsH; exact kStateSame_Red_appArgs e

theorem kExtKeep_inferProjH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (depth : Nat) (sn : H) (i : Nat)
    (pe : H) : KExtKeep (inferProjH K fe depth sn i pe) := by
  unfold inferProjH
  refine kExtKeep_bind (hK.infer depth pe) (fun tpe => ?_)
  refine kExtKeep_bind (hK.whnf depth tpe) (fun te => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppFnH te)) (fun hh => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE hh)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findProjC fe _ i)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH te)) (fun targs => ?_)
      refine kExtKeep_guard (fun _ => ?_)
      refine kExtKeep_guard (fun _ => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_lsLen _)) (fun usl => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_checkProjGuardH hK fe hinst _ _) (fun _ => ?_)
        exact kExtKeep_projTypeAtH hinst _ _ _ _
      · exact kExtKeep_failE _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH te)) (fun targs => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findTableC fe _)) (fun tb => ?_)
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_projMissErrorH fe _ _ sn i _))
        (fun err => ?_)
      exact kExtKeep_failE _
  · exact kExtKeep_failE _

/-- `litTypeH`: the type of a literal over bytes. -/
theorem kExtKeep_litTypeH (fe : EnvV) (w : Nat) : KExtKeep (litTypeH fe w) := by
  unfold litTypeH
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_strLitH fe)) (fun _ => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_strTableH fe)) (fun _ => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_nameString fe)) (fun _ => ?_)
        exact kExtKeep_bind kExtKeep_lsNil (fun _ => kExtKeep_mkE _)
      · exact kExtKeep_failE _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_byteLitH fe)) (fun _ => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_byteTableH fe)) (fun _ => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_nameByteArray fe)) (fun _ => ?_)
        exact kExtKeep_bind kExtKeep_lsNil (fun _ => kExtKeep_mkE _)
      · exact kExtKeep_failE _
    · exact kExtKeep_failE _

/-- **The M3b `infer` body declares nothing**, given the knot one level down. -/
theorem kExtKeep_inferBodyH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (depth : Nat) (e : H) :
    KExtKeep (inferBodyH K fe depth e) := by
  unfold inferBodyH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kExtKeep_bind (kExtKeep_mkL _) (fun _ => kExtKeep_mkE _)
  · split
    · exact kExtKeep_pure _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_unknownConstErrorH fe _))
        (fun err => ?_)
      exact kExtKeep_failE _
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_lsLen _)) (fun usl => ?_)
      refine kExtKeep_guard (fun _ => ?_)
      exact kExtKeep_constTyAtFH fe (fun _ => kExtKeep_constTyOfH fe hinst _ _) e
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_natLitH fe)) (fun b => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_get_pure _)) (fun m => ?_)
      split
      · exact kExtKeep_failE _
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_nameNat fe)) (fun ni => ?_)
        refine kExtKeep_bind kExtKeep_lsNil (fun nil => ?_)
        exact kExtKeep_mkE _
    · exact kExtKeep_failE _
  · exact kExtKeep_litTypeH fe _
  · refine kExtKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
      exact kExtKeep_inferPisH hK depth _ _ _ _ _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
      exact kExtKeep_inferLamsH hK depth _ _ _ _ _
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kExtKeep_bind (hK.infer depth hd) (fun tf => ?_)
    exact kExtKeep_inferSpineH hK fe depth _ _ _
  · exact kExtKeep_inferProjH hK fe hinst depth _ _ _
  · refine kExtKeep_bind (hK.infer depth _) (fun tty => ?_)
    refine kExtKeep_bind (kExtKeep_ensureSortH hK depth tty) (fun _ => ?_)
    refine kExtKeep_bind (hK.infer depth _) (fun tv => ?_)
    refine kExtKeep_bind (hK.defeq depth tv _) (fun b => ?_)
    refine kExtKeep_guard (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => ?_)
    exact hK.infer depth ob
  · exact kExtKeep_failE _

theorem knotKeepsX_ioView {K : KnotH} (hK : KnotKeepsX K) : KnotKeepsX K.ioView where
  whnfCore := hK.whnfCore
  whnf := hK.whnf
  infer := hK.inferIO
  inferIO := hK.inferIO
  defeq := hK.defeq
  defeqE := hK.defeqE

/-- **The M3b `inferIO` body declares nothing**, given the knot one level down. -/
theorem kExtKeep_inferBodyIOH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (depth : Nat) (e : H) :
    KExtKeep (inferBodyIOH K fe depth e) := by
  unfold inferBodyIOH
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppFnH e)) (fun hd => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_getAppArgsH e)) (fun args => ?_)
    refine kExtKeep_bind (hK.inferIO depth hd) (fun tf => ?_)
    exact kExtKeep_inferSpineIOH hK depth _ _ _
  · refine kExtKeep_bind (hK.inferIO depth _) (fun tty => ?_)
    refine kExtKeep_bind (hK.whnf depth tty) (fun wtty => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE wtty)) (fun v2 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => ?_)
      refine kExtKeep_bind (hK.inferIO (depth + 1) ob) (fun bt => ?_)
      refine kExtKeep_bind (kExtKeep_ensureSortH hK (depth + 1) bt) (fun v3 => ?_)
      exact kExtKeep_bind (kExtKeep_mkL _) (fun _ => kExtKeep_mkE _)
    · exact kExtKeep_failE _
  · refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
    refine kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => ?_)
    refine kExtKeep_bind (hK.inferIO (depth + 1) ob) (fun bt => ?_)
    refine kExtKeep_bind (kExtKeep_abstract1H _ _ _) (fun bAbs => ?_)
    exact kExtKeep_mkE _
  · refine kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => ?_)
    exact hK.inferIO depth ob
  · exact kExtKeep_inferBodyH (knotKeepsX_ioView hK) fe hinst depth e

/-! ## The two `BodiesKeepX` fields -/

/-- `Bodies.infer` of M3b (`inferB`). -/
theorem kExtKeep_inferB (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeepsX K) (d : Nat) (e : H) : KExtKeep (inferB fe eager K d e) := by
  unfold inferB; exact kExtKeep_inferBodyH hK fe hinst d e

/-- `Bodies.inferIO` of M3b (`inferIOB`). -/
theorem kExtKeep_inferIOB (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsH ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeepsX K) (d : Nat) (e : H) : KExtKeep (inferIOB fe eager K d e) := by
  unfold inferIOB; exact kExtKeep_inferBodyIOH hK fe hinst d e

end ConLecheX86.Prove.F11.BelowKeep.Infer

import ConLecheX86.Prove.F11.ExtKeep.Infer
import ConLecheX86.Prove.F11.ExtKeep.M3c
import ConLecheX86.F2.Prove.F11.ExtKeep.M3c
import ConLecheX86.M3b.Infer
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3c

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Infer
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

theorem absRangeEnter_of {u : MemoPolicy} {d k : Nat} {x : Handle}
    (hgo : ∀ (c : Nat) (s : WS) (r : Handle) (s' : WS),
      absRangeGoF2 u d k x c s = some (r, s') → ExtTop s.st s'.st)
    {c : Nat} {s : WS} {r : Handle} {s' : WS} (he : absRangeEnterF2 u d k x c s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [absRangeEnterF2] at he
  split at he
  · wcloseX he
  · exact hgo _ _ _ _ he

theorem absRangeGo_decl (u : MemoPolicy) (d k : Nat) :
    ∀ (h c : Nat) (s : WS) (r : Handle) (s' : WS),
      absRangeGoF2 u d k h c s = some (r, s') → ExtTop s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro c s r s' hg
  rw [absRangeGoF2] at hg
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
    (hg : absRangeWF2 u st e d k c = some (r, st')) : ExtTop st st' := by
  unfold absRangeWF2 at hg
  by_cases h1 : k = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hg; wcloseX hg
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hg
    by_cases h2 : absCut st d e
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hg; wcloseX hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hg
      by_cases h3 : c < absLim
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg
        cases hgo : absRangeGoF2 u d k e c { st := st } with
        | none => rw [hgo] at hg; exact nomatch hg
        | some p =>
          obtain ⟨r1, w1⟩ := p
          rw [hgo] at hg
          have hd := absRangeGo_decl u d k e c { st := st } r1 w1 hgo
          wcloseX hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg; exact nomatch hg

theorem kExtKeep_inst1H (e v : Handle) (d : Nat) : KExtKeep (inst1HF2 e v d) := by
  unfold inst1HF2; exact kExtKeep_Red_inst1 _ _ _

theorem kExtKeep_instListRevH (e : Handle) (vs : Array Handle) (d : Nat) :
    KExtKeep (instListRevHF2 e vs d) := by
  unfold instListRevHF2; exact kExtKeep_Red_instRev _ _ _

theorem kExtKeep_instListH (e : Handle) (vs : List Handle) (d : Nat) :
    KExtKeep (instListHF2 e vs d) := by
  unfold instListHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_runW (fun _ _ _ hg => instListW_ext hg)

theorem kExtKeep_abstract1H (e : Handle) (d k : Nat) : KExtKeep (abstract1HF2 e d k) := by
  unfold abstract1HF2; exact kExtKeep_runW (fun _ _ _ hg => abs1W_decl hg)

theorem kExtKeep_abstractRangeH (e : Handle) (d k c : Nat) :
    KExtKeep (abstractRangeHF2 e d k c) := by
  unfold abstractRangeHF2; exact kExtKeep_runW (fun _ _ _ hg => absRangeW_decl hg)

theorem kExtKeep_constTyOfH (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (n us : H) :
    KExtKeep (constTyOfHF2 fe n us) := by
  unfold constTyOfHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe n)) (fun o => ?_)
  split
  · exact hinst _ _ _
  · exact kExtKeep_failE _

/-! ## The application spine (`inferSpineH`, `inferSpineIOH`) -/

theorem kExtKeep_inferSpineH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat)
    (as : List H) : ∀ (ty : H) (acc : Array H), KExtKeep (inferSpineHF2 K fe depth ty acc as) := by
  induction as with
  | nil => intro ty acc; rw [inferSpineHF2]; exact kExtKeep_instListRevH _ _ _
  | cons a rest ih =>
    intro ty acc
    rw [inferSpineHF2]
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
    ∀ (ty : H) (acc : Array H) (as : List H), KExtKeep (inferSpineIOHF2 K depth ty acc as)
  | _, _, [] => by rw [inferSpineIOHF2]; exact kExtKeep_instListRevH _ _ _
  | ty, acc, a :: rest => by
    rw [inferSpineIOHF2]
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
    ∀ (stk : List H) (j : Nat) (cur : H), KExtKeep (inferLamsOutHF2 d stk j cur)
  | [], _, _ => by rw [inferLamsOutHF2]; exact kExtKeep_pure _
  | _ :: rest, j, _ => by
    rw [inferLamsOutHF2]
    refine kExtKeep_bind (kExtKeep_abstractRangeH _ _ _ _) (fun tyAbs => ?_)
    refine kExtKeep_bind (M3c.kExtKeep_mkE _) (fun node => ?_)
    exact kExtKeep_inferLamsOutH d rest (j - 1) node

theorem kExtKeep_inferPisOutH :
    ∀ (us : List H) (v : H), KExtKeep (inferPisOutHF2 us v)
  | [], _ => by rw [inferPisOutHF2]; exact kExtKeep_pure _
  | _ :: rest, _ => by
    rw [inferPisOutHF2]
    refine kExtKeep_bind (kExtKeep_mkL _) (fun v' => ?_)
    exact kExtKeep_inferPisOutH rest v'

theorem kExtKeep_inferLamsLeafH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) (t : H) (n : Nat)
    (fvs : Array H) (stk : List H) : KExtKeep (inferLamsLeafHF2 K d t n fvs stk) := by
  unfold inferLamsLeafHF2
  refine kExtKeep_bind (kExtKeep_instListRevH _ _ _) (fun ob => ?_)
  refine kExtKeep_bind (hK.infer (d + n) ob) (fun bt => ?_)
  refine kExtKeep_bind (kExtKeep_abstractRangeH _ _ _ _) (fun cur => ?_)
  exact kExtKeep_inferLamsOutH d stk (n - 1) cur

theorem kExtKeep_inferLamsH {K : KnotH} (hK : KnotKeepsX K) (d : Nat) :
    ∀ (fuel : Nat) (t : H) (n : Nat) (fvs : Array H) (stk : List H),
      KExtKeep (inferLamsHF2 K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferLamsHF2]; exact kExtKeep_inferLamsLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferLamsHF2]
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
    (fvs : Array H) (stk : List H) : KExtKeep (inferPisLeafHF2 K d t n fvs stk) := by
  unfold inferPisLeafHF2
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
      KExtKeep (inferPisHF2 K d fuel t n fvs stk)
  | 0, t, n, fvs, stk => by
    rw [inferPisHF2]; exact kExtKeep_inferPisLeafH hK d t n fvs stk
  | fuel + 1, t, n, fvs, stk => by
    rw [inferPisHF2]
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

/-! ## The projection guard -/

theorem kExtKeep_openPisRawGoH :
    ∀ (acc : List H) (n : Nat) (e : H) (i : Nat), KExtKeep (openPisRawGoHF2 acc n e i)
  | _, 0, _, _ => by rw [openPisRawGoHF2]; exact kExtKeep_pure _
  | acc, n + 1, e, i => by
    rw [openPisRawGoHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_instListH _ _ _) (fun t => ?_)
      refine kExtKeep_bind (kExtKeep_mkE _) (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_openPisRawGoH (fv :: acc) n _ (i + 1)) (fun o => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _

theorem kExtKeep_projGuardRowsGoH :
    ∀ (k d : Nat) (e : H), KExtKeep (projGuardRowsGoHF2 k d e)
  | 0, _, e => by
    rw [projGuardRowsGoHF2]
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  | k + 1, d, e => by
    rw [projGuardRowsGoHF2]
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
    KExtKeep (projGuardRowsHF2 nP idx cty) := by
  unfold projGuardRowsHF2
  refine kExtKeep_bind (kExtKeep_openPisRawGoH [] nP cty 0) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_projGuardFastH idx 0 _) (fun o2 => ?_)
    split
    · exact kExtKeep_bind (kExtKeep_instListH _ _ _) (fun _ => kExtKeep_pure _)
    · refine kExtKeep_bind (kExtKeep_instListH _ _ _) (fun r' => ?_)
      exact kExtKeep_projGuardRowsGoH idx nP r'
  · exact kExtKeep_pure _

theorem kExtKeep_formerSortLoopH {K : KnotH} (hK : KnotKeepsX K) :
    ∀ (d n : Nat) (e : Handle), KExtKeep (formerSortLoopHF2 K d n e)
  | d, 0, e => by
    rw [formerSortLoopHF2]
    refine kExtKeep_bind (hK.whnf d e) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  | d, n + 1, e => by
    rw [formerSortLoopHF2]
    refine kExtKeep_bind (hK.whnf d e) (fun w => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_view w)) (fun v => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_Red_mkE _) (fun fv => ?_)
      refine kExtKeep_bind (kExtKeep_Red_inst1 _ _ _) (fun b' => ?_)
      exact kExtKeep_formerSortLoopH hK (d + 1) n b'
    · exact kExtKeep_pure _

theorem kExtKeep_projGuardSortH {K : KnotH} (hK : KnotKeepsX K)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (cvT : CValH) (caps : IndCapsH)
    (us : H) : KExtKeep (projGuardSortHF2 K cvT caps us) := by
  unfold projGuardSortHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_formerResSortH _)) (fun o => ?_)
  split
  · exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelOf _)) (fun _ => kExtKeep_pure _)
  · refine kExtKeep_bind (hinst _ _ _) (fun ty => ?_)
    refine kExtKeep_bind (kExtKeep_formerSortLoopH hK 0 _ ty) (fun o2 => ?_)
    split
    · exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelOf _))
        (fun _ => kExtKeep_pure _)
    · exact kExtKeep_failE _

theorem kExtKeep_checkProjRowsH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (entry : ProjEntryH) (us : H)
    (guardSort : ConLeche.Level) : KExtKeep (checkProjRowsHF2 K fe entry us guardSort) := by
  unfold checkProjRowsHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe entry.ctor)) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_constTyOfH fe hinst _ _) (fun cty => ?_)
    refine kExtKeep_bind (kExtKeep_projGuardRowsH _ _ cty) (fun o2 => ?_)
    split
    · exact kExtKeep_checkGuardRowsH hK guardSort _
    · exact kExtKeep_failE _
  · exact kExtKeep_failE _

theorem kExtKeep_checkProjGuardH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (entry : ProjEntryH) (us : H) :
    KExtKeep (checkProjGuardHF2 K fe entry us) := by
  unfold checkProjGuardHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_findC fe entry.structName)) (fun o => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_projGuardSortH hK hinst _ _ us) (fun b => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_checkProjRowsH hK fe hinst entry us _
  · exact kExtKeep_failE _

theorem kExtKeep_projTypeAtH (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v))
    (entry : ProjEntryH) (us : H) (targs : List H) (pe : H) :
    KExtKeep (projTypeAtHF2 entry us targs pe) := by
  unfold projTypeAtHF2
  exact kExtKeep_bind (hinst _ _ _) (fun _ => kExtKeep_instListRevH _ _ _)

/-! ## The two bodies -/

theorem kExtKeep_inferProjH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (depth : Nat) (sn : H) (i : Nat)
    (pe : H) : KExtKeep (inferProjHF2 K fe depth sn i pe) := by
  unfold inferProjHF2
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
theorem kExtKeep_litTypeH (fe : EnvV) (w : Nat) : KExtKeep (litTypeHF2 fe w) := by
  unfold litTypeHF2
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
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    KExtKeep (inferBodyHF2 K fe depth e) := by
  unfold inferBodyHF2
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

/-- **The M3b `inferIO` body declares nothing**, given the knot one level down. -/
theorem kExtKeep_inferBodyIOH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (depth : Nat) (e : H) :
    KExtKeep (inferBodyIOHF2 K fe depth e) := by
  unfold inferBodyIOHF2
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
    exact M3c.kExtKeep_mkE _
  · refine kExtKeep_bind (kExtKeep_inst1H _ _ _) (fun ob => ?_)
    exact hK.inferIO depth ob
  · exact kExtKeep_inferBodyH (knotKeepsX_ioView hK) fe hinst depth e

/-! ## The two `BodiesKeepX` fields -/

/-- `Bodies.inferIO` of M3b (`inferIOB`). -/
theorem kExtKeep_inferIOB (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (eager : Bool) {K : KnotH}
    (hK : KnotKeepsX K) (d : Nat) (e : H) : KExtKeep (inferIOBF2 fe eager K d e) := by
  unfold inferIOBF2; exact kExtKeep_inferBodyIOH hK fe hinst d e

end ConLecheX86.F2.Prove.F11.ExtKeep.Infer

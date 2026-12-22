import ConLecheX86.Prove.F11.ExtKeep.M3c
import ConLecheX86.Prove.F11.ExtKeep.Base
import ConLecheX86.F2.Prove.F11.ExtKeep.Base
import ConLecheX86.M3c.Whnf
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
import ConLecheX86.F2.Model2.Spine
import ConLecheX86.F2.Store.InternC2Core

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep

namespace ConLecheX86.F2.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

/-! ## The two shapes -/

theorem intern_keeps (v : Node) :
    ∀ (st : Store) (h : Handle) (st' : Store), st.intern2 v = some (h, st') → ExtTop st st' :=
  fun _ _ _ hi => intern_extTop hi

/-! ## M3a's `Red` layer -/

theorem kExtKeep_Red_mkE (v : NodeE) : KExtKeep (Red.mkEF2 v) := by
  unfold Red.mkEF2; exact kExtKeep_runW (fun st a st' hi => intern_keeps (.e v) st a st' hi)

theorem kExtKeep_Red_mkEMk (v : NodeE) : KExtKeep (Red.mkEMkF2 v) := by
  unfold Red.mkEMkF2; exact kExtKeep_runW (fun st a st' hi => intern_extTopC2 (v := .e v) hi)

theorem kExtKeep_Red_mkApp (f a : Handle) : KExtKeep (Red.mkAppF2 f a) := by
  unfold Red.mkAppF2; exact kExtKeep_Red_mkE _

theorem kExtKeep_Red_mkLs (us : List Handle) : KExtKeep (Red.mkLsF2 us) := by
  unfold Red.mkLsF2; exact kExtKeep_runW (fun st a st' hi => intern_keeps (.ls us) st a st' hi)

theorem kExtKeep_Red_lsNil : KExtKeep Red.lsNilF2 := by
  unfold Red.lsNilF2; exact kExtKeep_Red_mkLs _

/-- `Red.mkAppN` is the only recursion of the layer: one intern per argument. -/
theorem kExtKeep_Red_mkAppN : ∀ (f : Handle) (args : List Handle), KExtKeep (Red.mkAppNF2 f args)
  | f, [] => kExtKeep_pure _
  | f, a :: as => by
    unfold Red.mkAppNF2
    exact kExtKeep_bind (kExtKeep_Red_mkApp f a) (fun f' => kExtKeep_Red_mkAppN f' as)

/-! ## M3b's twin and the M3c interface -/

theorem kExtKeep_lsNil : KExtKeep lsNilF2 := by
  unfold lsNilF2; exact kExtKeep_liftW (fun st a st' hi => intern_keeps (.ls []) st a st' hi)

theorem kExtKeep_mkE (v : NodeE) : KExtKeep (mkEF2 v) := by
  unfold mkEF2; exact kExtKeep_liftW (fun st a st' hi => intern_keeps (.e v) st a st' hi)

theorem kExtKeep_mkL (v : NodeL) : KExtKeep (mkLF2 v) := by
  unfold mkLF2; exact kExtKeep_liftW (fun st a st' hi => intern_keeps (.l v) st a st' hi)

theorem kExtKeep_mkAppH (f a : H) : KExtKeep (mkAppHF2 f a) := by
  unfold mkAppHF2; exact kExtKeep_mkE _

theorem kExtKeep_mkConstH (n us : H) : KExtKeep (mkConstHF2 n us) := by
  unfold mkConstHF2; exact kExtKeep_mkE _

theorem kExtKeep_mkNatLitH (n : Nat) : KExtKeep (mkNatLitHF2 n) := by
  unfold mkNatLitHF2; exact kExtKeep_mkE _

theorem kExtKeep_mkEMk (v : NodeE) : KExtKeep (ConLecheX86.Model.mkEMkF2 v) := by
  unfold ConLecheX86.Model.mkEMkF2
  exact kExtKeep_liftW (fun st a st' hi => intern_extTopC2 (v := .e v) hi)

/-- `mkNatLitHMk` (`mkNatLitH` through the maker alias; new: no record counterpart) extends the store. At H2 the
literal makers of `reduceNatHMkF2` and `natPredH?MkF2` are this one. -/
theorem kExtKeep_mkNatLitHMk (n : Nat) : KExtKeep (mkNatLitHMkF2 n) := by
  unfold mkNatLitHMkF2; exact kExtKeep_mkEMk _

theorem kExtKeep_mkConstWk (fe : EnvV) (w : WkN) (us : H) : KExtKeep (mkConstWkF2 fe w us) := by
  unfold mkConstWkF2; exact kExtKeep_mkConstH _ _

theorem kExtKeep_levelZeroH : KExtKeep levelZeroHF2 := by
  unfold levelZeroHF2; exact kExtKeep_mkL _

/-! ## The M3c `whnf` body -/

theorem kExtKeep_rawNatLitH (fe : EnvV) (e : H) : KExtKeep (rawNatLitH?F2 fe e) := by
  unfold rawNatLitH?F2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
    split
    · split
      · exact kExtKeep_bind (kExtKeep_mkNatLitH 0) (fun _ => kExtKeep_pure _)
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- The miss path of the stored-value cache, with the level-parameter walk's fact as its hypothesis. -/
theorem kExtKeep_constValMissH (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (c : H) :
    KExtKeep (constValMissHF2 fe c) := by
  unfold constValMissHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE c)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun o => ?_)
    split
    · exact hinst _ _ _
    · exact kExtKeep_throw _
  · exact kExtKeep_throw _

theorem kExtKeep_constValH (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (c : H) :
    KExtKeep (constValHF2 fe c) := by
  unfold constValHF2
  exact kExtKeep_constValAtFH (compute := constValMissHF2 fe) fe
    (fun k => kExtKeep_constValMissH fe hinst k) c

theorem kExtKeep_unfoldDefinitionH (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (e : H) :
    KExtKeep (unfoldDefinitionHF2 fe e) := by
  unfold unfoldDefinitionHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appFn e)) (fun hd => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE hd)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_findC fe _)) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_lsLen _)) (fun n => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_constValH fe hinst hd) (fun v' => ?_)
        refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs e)) (fun args => ?_)
        exact kExtKeep_bind (kExtKeep_Red_mkAppN v' args) (fun _ => kExtKeep_pure _)
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

/-- `reduceByteH`: the byte array arms of `reduceNat`. -/
theorem kExtKeep_reduceByteH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (e : H) :
    KExtKeep (reduceByteHF2 K fe depth e) := by
  unfold reduceByteHF2
  repeat' (first
    | with_reducible exact kExtKeep_pure _
    | with_reducible exact hK.whnf _ _
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_viewE _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_levelsNilQH _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_rawByteLitH _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_rawNatIdxH _ _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_Red_byteLitH _)
    | with_reducible exact kExtKeep_of_stateSame (kStateSame_Red_bytesOf _)
    | with_reducible exact kExtKeep_mkNatLitH _
    | with_reducible refine kExtKeep_bind ?_ (fun _ => ?_)
    | split)

theorem kExtKeep_reduceNatH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (e : H) :
    KExtKeep (reduceNatHMkF2 K fe depth e) := by
  unfold reduceNatHMkF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE e)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v1 => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · split
        · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_natLitV fe)) (fun _ => ?_)
          split
          · refine kExtKeep_bind (hK.whnf depth _) (fun w => ?_)
            refine kExtKeep_bind (kExtKeep_rawNatLitH fe w) (fun o => ?_)
            split
            · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
              split
              · exact kExtKeep_failE _
              · exact kExtKeep_bind (kExtKeep_mkNatLitHMk _) (fun _ => kExtKeep_pure _)
            · exact kExtKeep_pure _
          · exact kExtKeep_pure _
        · exact kExtKeep_reduceByteH hK fe depth e
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE _)) (fun v2 => ?_)
      split
      · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun b => ?_)
        split
        · exact kExtKeep_pure _
        · split
          · refine kExtKeep_bind (hK.whnf depth _) (fun w1 => ?_)
            refine kExtKeep_bind (kExtKeep_rawNatLitH fe w1) (fun o1 => ?_)
            split
            · refine kExtKeep_bind (hK.whnf depth _) (fun w2 => ?_)
              refine kExtKeep_bind (kExtKeep_rawNatLitH fe w2) (fun o2 => ?_)
              split
              · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
                split
                · exact kExtKeep_failE _
                · split
                  ·
                    dsimp only
                    repeat' (first
                      | exact kExtKeep_pure _
                      | exact kExtKeep_failE _
                      | exact kExtKeep_mkNatLitH _
                      | exact kExtKeep_mkNatLitHMk _
                      | (refine kExtKeep_bind ?_ (fun _ => ?_))
                      | split)
                  · refine kExtKeep_bind kExtKeep_lsNil (fun u => ?_)
                    exact kExtKeep_bind (kExtKeep_mkConstWk fe _ u) (fun _ => kExtKeep_pure _)
              · exact kExtKeep_pure _
            · exact kExtKeep_pure _
          · exact kExtKeep_reduceByteH hK fe depth e
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_whnfLoopH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (depth : Nat) :
    ∀ (n : Nat) (e : H), KExtKeep (whnfLoopHF2 K fe depth n e)
  | 0, _ => by rw [whnfLoopHF2.eq_1]; exact kExtKeep_throw _
  | n + 1, e => by
    rw [whnfLoopHF2.eq_2]
    refine kExtKeep_bind (hK.whnfCore false depth e) (fun e1 => ?_)
    refine kExtKeep_bind (kExtKeep_reduceNatH hK fe depth e1) (fun o => ?_)
    split
    · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_isLitH _)) (fun b => ?_)
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_whnfLoopH hK fe hinst depth n _
    · refine kExtKeep_bind (kExtKeep_unfoldDefinitionH fe hinst e1) (fun o2 => ?_)
      split
      · exact kExtKeep_whnfLoopH hK fe hinst depth n _
      · exact kExtKeep_pure _

/-- **The M3c `whnf` body declares nothing**, given the knot one level down. -/
theorem kExtKeep_whnfBodyH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV)
    (hinst : ∀ ks us v, KExtKeep (instLevelParamsHF2 ks us v)) (eager : Bool)
    (depth : Nat) (e : H) : KExtKeep (whnfBodyHF2 fe eager K depth e) := by
  unfold whnfBodyHF2
  exact kExtKeep_whnfLoopH hK fe hinst depth _ e

theorem instRevEnter_of {u : MemoPolicy} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGoF2 u args n k c d s = some (r, s') → ExtTop s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instRevEnterF2 u args n k c d s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [instRevEnterF2] at he
  split at he
  · wcloseX he
  · exact hgo _ _ _ _ he

theorem instRevGo_decl (u : MemoPolicy) (args : Array Handle) (n : Nat) :
    ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGoF2 u args n k h d s = some (r, s') → ExtTop s.st s'.st := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  intro d s r s' hg
  rw [instRevGoF2] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ihk _ (by assumption) _ _ _ _ _, ws_internX,
      ws_withMemoX (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instRevEnter_of (ihh _ (by assumption)), ws_internX]
        all_goals wcloseX hk)]
  all_goals wcloseX hg

theorem instRevRangeW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {s n d : Nat} (hg : instRevRangeWF2 u st e args s n d = some (r, st')) : ExtTop st st' := by
  unfold instRevRangeWF2 at hg
  by_cases h1 : min n args.size - s = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hg; wcloseX hg
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hg
    by_cases h2 : lbrCut st e d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hg; wcloseX hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hg
      by_cases h3 : d < satLbr
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg
        cases hgo : instRevGoF2 u args (min n args.size) (min n args.size - s) e d { st := st } with
        | none => rw [hgo] at hg; exact nomatch hg
        | some p =>
          obtain ⟨r1, w1⟩ := p
          rw [hgo] at hg
          have hd := instRevGo_decl u args (min n args.size) (min n args.size - s) e d
            { st := st } r1 w1 hgo
          wcloseX hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg; exact nomatch hg

theorem instRevW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {d : Nat} (hg : instRevWF2 u st e args d = some (r, st')) : ExtTop st st' := by
  unfold instRevWF2 at hg
  exact instRevRangeW_decl hg

theorem abs1Enter_of {u : MemoPolicy} {d : Nat} {c : Handle}
    (hgo : ∀ (k : Nat) (s : WS) (r : Handle) (s' : WS),
      abs1GoF2 u d c k s = some (r, s') → ExtTop s.st s'.st)
    {k : Nat} {s : WS} {r : Handle} {s' : WS} (he : abs1EnterF2 u d c k s = some (r, s')) :
    ExtTop s.st s'.st := by
  rw [abs1EnterF2] at he
  split at he
  · wcloseX he
  · exact hgo _ _ _ _ he

theorem abs1Go_decl (u : MemoPolicy) (d : Nat) :
    ∀ (h k : Nat) (s : WS) (r : Handle) (s' : WS),
      abs1GoF2 u d h k s = some (r, s') → ExtTop s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro k s r s' hg
  rw [abs1GoF2] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ws_internX,
      ws_withMemoX (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [abs1Enter_of (ih _ (by assumption)), ws_internX]
        all_goals wcloseX hk)]
  all_goals wcloseX hg

theorem abs1W_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {d k : Nat}
    (hg : abs1WF2 u st e d k = some (r, st')) : ExtTop st st' := by
  unfold abs1WF2 at hg
  repeat' split at hg
  all_goals fwd [abs1Go_decl u d _ _ _ _ _]
  all_goals wcloseX hg

/-! ### The three in the monad -/

theorem kExtKeep_Red_inst1 (e v : Handle) (d : Nat) : KExtKeep (Red.inst1F2 e v d) := by
  unfold Red.inst1F2; exact kExtKeep_runW (fun _ _ _ hg => inst1W_ext hg)

theorem kExtKeep_Red_instRevRange (e : Handle) (vs : Array Handle) (s n d : Nat) :
    KExtKeep (Red.instRevRangeF2 e vs s n d) := by
  unfold Red.instRevRangeF2; exact kExtKeep_runW (fun _ _ _ hg => instRevRangeW_decl hg)

theorem kExtKeep_Red_instRev (e : Handle) (vs : Array Handle) (d : Nat) :
    KExtKeep (Red.instRevF2 e vs d) := by
  unfold Red.instRevF2; exact kExtKeep_runW (fun _ _ _ hg => instRevW_decl hg)

theorem kExtKeep_abs1H (e : H) (d : Nat) : KExtKeep (abs1HF2 e d) := by
  unfold abs1HF2; exact kExtKeep_runW (fun _ _ _ hg => abs1W_decl hg)

end ConLecheX86.F2.Prove.F11.ExtKeep.M3c

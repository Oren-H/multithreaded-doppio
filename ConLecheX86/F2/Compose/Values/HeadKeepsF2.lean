import ConLecheX86.F2.Compose.Values.MovedKeepsF2
import ConLecheX86.F2.Compose.Values.UnfoldLimKeepsF2
import ConLecheX86.Hand.F2.Prove.F11.KnotKeepProjOne
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Compose.Values.HeadTyRawKeepsF2

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.KnotKeepM3c
open ConLecheX86.Prove.F11.KnotKeepInfer
open ConLecheX86.Prove.F11.KnotKeepM3a
open ConLecheX86.Prove.F11.KnotKeepM3aShared
open ConLecheX86.Prove.F11.KnotKeepPropPW
open ConLecheX86.Prove.F11.KnotKeepIota
open ConLecheX86.Prove.F11.KnotKeepWhnfCore
open ConLecheX86.Prove.F11.KnotKeepDefeq

namespace ConLecheX86.F2.Compose.Values.HeadKeepsF2

open ConLecheX86.F2.Compose.Values.KeepsU5 (FnsKeep RawKeep bodiesKeep_m3BodiesU5F2)

open ConLecheX86.Link.Head ConLecheX86.Model.WhnfCoreH ConLecheX86.Hand.Model.ProjLazy

/-! ## Reads -/

theorem kDeclKeep_linkT (fe : EnvV) (n : H) : KDeclKeep (linkT fe n) := by
  unfold linkT; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

/-- The room given back and taken again: the word `hm` alone. -/
theorem kDeclKeep_giveM : KDeclKeep giveM := kDeclKeep_modify (fun _ => rfl)
theorem kDeclKeep_takeM : KDeclKeep takeM := kDeclKeep_modify (fun _ => rfl)
theorem kDeclKeep_giveAM : KDeclKeep giveAM := kDeclKeep_modify (fun _ => rfl)
theorem kDeclKeep_takeAM : KDeclKeep takeAM := kDeclKeep_modify (fun _ => rfl)

theorem kDeclKeep_keptVal (c : H) : KDeclKeep (keptVal c) := by
  unfold keptVal; exact kDeclKeep_of_stateSame (kStateSame_probeConstVal _)

theorem kDeclKeep_view (t : H) : KDeclKeep (Red.view t) := kDeclKeep_of_stateSame (kStateSame_Red_view t)

theorem kDeclKeep_appFn (t : H) : KDeclKeep (Red.appFn t) := kDeclKeep_of_stateSame (kStateSame_Red_appFn t)

theorem kDeclKeep_lsLen (us : H) : KDeclKeep (Red.lsLen us) := kDeclKeep_of_stateSame (kStateSame_Red_lsLen us)

/-! ## The steps, an arm each -/

section Steps

variable {P : WmP}

theorem kDeclKeep_rEnter (s : MS) : KDeclKeep (rEnter s) := by
  unfold rEnter
  exact kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))

theorem kDeclKeep_rLconv (hC : FnsKeep P.C) (s : MS) : KDeclKeep (rLconv P s) := by
  unfold rLconv
  exact kDeclKeep_bind (hC.lv _ _) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_rApp (hC : FnsKeep P.C) (s : MS) (f x : H) : KDeclKeep (rApp P s f x) := by
  unfold rApp
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_bind (hC.inst _ _ _) (fun _ => kDeclKeep_pure _))

theorem kDeclKeep_rLapp (hC : FnsKeep P.C) (s : MS) (f x : H) : KDeclKeep (rLapp P s f x) := by
  unfold rLapp
  refine kDeclKeep_ite (kDeclKeep_rLconv hC s) ?_
  have hw : ∀ L : H, KDeclKeep (if s.A.room then
      (pure (Lab.ldisp, { s with A := (s.A.newRec x s.e L).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }) : RM Next) else rLconv P s) :=
    fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_rLconv hC s)
  refine kDeclKeep_bind (kDeclKeep_hasLPM _) (fun _ => ?_)
  refine kDeclKeep_ite (hw _) ?_
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · exact kDeclKeep_pure _
  · exact hw _

theorem kDeclKeep_rBvar (s : MS) (j : Nat) : KDeclKeep (rBvar s j) := by
  unfold rBvar; dsimp only; repeat' split
  all_goals exact kDeclKeep_pure _

/-- An operation on two numbers: the binary arm of `reduceNatH`. -/
theorem kDeclKeep_natTwoH {K : KnotH} (hK : KnotKeeps K) (fe : EnvV) (depth : Nat) (c a b : H) : KDeclKeep (natTwoHF2 K fe depth c a b) := by
  unfold natTwoHF2
  refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_viewE c)) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    split
    · refine kDeclKeep_bind (hK.whnf _ _) (fun w₁ => ?_)
      refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_rawNatLitHF2 fe w₁) (fun o₁ => ?_)
      split
      · refine kDeclKeep_bind (hK.whnf _ _) (fun w₂ => ?_)
        refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_rawNatLitHF2 fe w₂) (fun o₂ => ?_)
        split
        · refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
          split
          · exact kDeclKeep_failE _
          · split
            · dsimp only
              split
              · exact kDeclKeep_failE _
              · exact kDeclKeep_bind (kDeclKeep_ite (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_mkNatLitHF2 _) (ConLecheX86.Prove.F11.KnotKeepDefeqMk.kDeclKeep_mkNatLitHMkF2 _)) (fun _ => kDeclKeep_pure _)
            · refine kDeclKeep_bind ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_lsNilF2 (fun u => ?_)
              exact kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_mkConstWkF2 fe _ u) (fun _ => kDeclKeep_pure _)
        · exact kDeclKeep_pure _
      · exact kDeclKeep_pure _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_pure _

theorem kDeclKeep_rKept (s : MS) (v : H) : KDeclKeep (rKept s v) := by
  unfold rKept
  exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)

/-- The question for the states met before writes its table alone. -/
theorem kDeclKeep_rAsk (s : MS) (v : H) : KDeclKeep (rAsk P s v) := fun _ _ _ h => by
  obtain ⟨_, rfl, _⟩ := rAsk_ok h
  rfl

theorem kDeclKeep_rCval (s : MS) (n : H) : KDeclKeep (rCval P s n) := by
  unfold rCval
  refine kDeclKeep_bind (kDeclKeep_keptVal _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun _ => ?_)
    refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
    exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_rAsk _ _) (kDeclKeep_rKept _ _))

theorem kDeclKeep_rNat (hC : FnsKeep P.C) (hK : KnotKeeps P.k) (s : MS) (q : Nat) : KDeclKeep (rNatF2 P s q) := by
  unfold rNatF2
  refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) ?_)))
  refine kDeclKeep_bind (hC.force _ _) (fun x => ?_)
  refine kDeclKeep_bind (hC.force _ _) (fun y => ?_)
  refine kDeclKeep_bind kDeclKeep_giveM (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_natTwoH hK _ _ _ _ _) (fun o => ?_)
  refine kDeclKeep_bind kDeclKeep_takeM (fun _ => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_isLitH _)) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))

theorem kDeclKeep_rConst (hC : FnsKeep P.C) (hK : KnotKeeps P.k) (s : MS) (n : H) : KDeclKeep (rConstF2 P s n) := by
  unfold rConstF2
  exact kDeclKeep_ite (kDeclKeep_rCval s n) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_rNat hC hK s _))

theorem kDeclKeep_rDefnV (s : MS) (v : H) : KDeclKeep (rDefnV s v) := by
  unfold rDefnV
  exact kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))

theorem kDeclKeep_rDefnX (hC : FnsKeep P.C) (s : MS) (x : H) : KDeclKeep (rDefnXF2 P s x) := by
  unfold rDefnXF2; dsimp only
  have hc : KDeclKeep (asks (constValHF2 P.fe s.t) >>= fun v => rDefnV s v) :=
    kDeclKeep_bind (kDeclKeep_asks (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_constValHF2 P.fe ConLecheX86.Prove.F11.KnotKeepPropPW.kDeclKeep_instLevelParamsHF2 s.t)) (fun _ => kDeclKeep_rDefnV s _)
  refine kDeclKeep_bind (kDeclKeep_hasLPM _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  exact kDeclKeep_ite (kDeclKeep_bind (hC.askRaw _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) hc)) hc

theorem kDeclKeep_rDefn (hC : FnsKeep P.C) (s : MS) (us : H) (cv : CValH) (x : H) : KDeclKeep (rDefnF2 P s us cv x) := by
  unfold rDefnF2
  refine kDeclKeep_bind (kDeclKeep_lsLen _) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) ?_)
  refine kDeclKeep_bind (kDeclKeep_keptVal _) (fun o => ?_)
  split
  · exact kDeclKeep_rDefnV _ _
  · exact kDeclKeep_rDefnX hC _ _

theorem kDeclKeep_rLim (hC : FnsKeep P.C) (s : MS) : KDeclKeep (rLimF2 P s) := by
  unfold rLimF2
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) ?_))
    refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun o => ?_)
    split
    · refine kDeclKeep_ite (kDeclKeep_pure _) ?_
      refine kDeclKeep_bind (kDeclKeep_lsLen _) (fun _ => ?_)
      refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) ?_)
      refine kDeclKeep_bind (kDeclKeep_keptVal _) (fun o => ?_)
      split
      · exact kDeclKeep_rDefnV _ _
      · exact kDeclKeep_rDefnX hC _ _
    · exact kDeclKeep_pure _
  · exact kDeclKeep_throw _

theorem kDeclKeep_putFields : ∀ (n : Nat) (A : Area) (i : Nat) (m : H), KDeclKeep (putFields A i m n)
  | 0, _, _, _ => by unfold putFields; exact kDeclKeep_pure _
  | n + 1, A, i, m => by
    unfold putFields
    refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
    split
    · exact kDeclKeep_putFields n _ _ _
    · exact kDeclKeep_throw _

theorem kDeclKeep_forceAll (hC : FnsKeep P.C) : ∀ (n : Nat) (A : Area) (i : Nat), KDeclKeep (forceAll P A i n)
  | 0, _, _ => by unfold forceAll; exact kDeclKeep_pure _
  | n + 1, A, i => by
    unfold forceAll
    exact kDeclKeep_bind (hC.force _ _) (fun _ => kDeclKeep_bind (kDeclKeep_forceAll hC n _ _) (fun _ => kDeclKeep_pure _))

theorem kDeclKeep_rFire (s : MS) (m p : Nat) (body major : H) (nf : Nat) : KDeclKeep (rFire s m p body major nf) := by
  unfold rFire
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_bind (kDeclKeep_putFields _ _ _ _) (fun _ => kDeclKeep_pure _))

theorem kDeclKeep_rRecOld (hC : FnsKeep P.C) (s : MS) (c us : H) (ci : CInfoH) (m : Nat) : KDeclKeep (rRecOld P s c us ci m) := by
  unfold rRecOld
  refine kDeclKeep_bind (kDeclKeep_forceAll hC _ _ _) (fun _ => ?_)
  refine kDeclKeep_bind (hC.iotaRec _ _ _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_rEnter _)

/-- The places of the recursors' steps met again. -/
theorem kDeclKeep_putHot (i : Nat) (w : BitVec 64) : KDeclKeep (putHot i w) := kDeclKeep_modify (fun _ => rfl)

theorem kDeclKeep_putHotV (i v : Nat) : KDeclKeep (putHotV i v) := kDeclKeep_modify (fun _ => rfl)

theorem kDeclKeep_wantGet (eager : Bool) (fe : EnvV) (a : H) : KDeclKeep (wantGetH eager fe a) := by
  unfold wantGetH; exact kDeclKeep_of_stateSame (kStateSame_get_pure _)

theorem kDeclKeep_rChain (c : Nat) (s : MS) : KDeclKeep (rChain P c s) := kDeclKeep_of_stateSame fun _ _ _ h => rChain_read h

theorem kDeclKeep_rHotHit (s : MS) (m : Nat) (p : H) : KDeclKeep (rHotHit P s m p) := by
  unfold rHotHit
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
  refine kDeclKeep_bind (kDeclKeep_wantGet _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_rChain _ _) fun _ => kDeclKeep_pure _) (kDeclKeep_pure _))

theorem kDeclKeep_rHotMake (hC : FnsKeep P.C) (s : MS) (m i : Nat) : KDeclKeep (rHotMake P s m i) := by
  unfold rHotMake
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_putHotV _ _) ?_)))
  refine kDeclKeep_bind (hC.apps _ _) (fun p => ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => kDeclKeep_ite (kDeclKeep_putHotV _ _) ?_)
  refine kDeclKeep_bind (hC.head _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_putHotV _ _
  · exact kDeclKeep_bind (kDeclKeep_putHotV _ _) (fun _ => hC.keepHead _ _)

theorem kDeclKeep_rHot (hC : FnsKeep P.C) (s : MS) (mI : Nat) : KDeclKeep (rHot P s mI) := by
  unfold rHot
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  dsimp only
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_ite (kDeclKeep_pure _) ?_
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    refine kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_putHot _ _) (fun _ => kDeclKeep_pure _)) ?_
    refine kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_putHotV _ _) (fun _ => kDeclKeep_pure _)) ?_
    exact kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_rHotMake hC _ _ _) (fun _ => kDeclKeep_pure _)) (kDeclKeep_rHotHit _ _ _)
  · exact kDeclKeep_pure _

theorem kDeclKeep_rRecY (hC : FnsKeep P.C) (s : MS) (c us : H) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    KDeclKeep (rRecY P s c us cv mI rP isK rules) := by
  unfold rRecY
  refine kDeclKeep_bind (hC.force _ _) (fun q => ?_)
  refine kDeclKeep_bind (hC.iota _ _ _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_rRecOld hC _ _ _ _ _
  · exact kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_rRecOld hC _ _ _ _ _) (kDeclKeep_rFire _ _ _ _ _ _))

theorem kDeclKeep_rRec (hC : FnsKeep P.C) (s : MS) (c us : H) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    KDeclKeep (rRec P s c us cv mI rP isK rules) := by
  unfold rRec
  refine kDeclKeep_bind (kDeclKeep_lsLen _) (fun _ => ?_)
  refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) ?_)
  refine kDeclKeep_bind (kDeclKeep_rHot hC _ _) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_rRecY hC _ _ _ _ _ _ _ _

theorem kDeclKeep_rClink (hC : FnsKeep P.C) (s : MS) : KDeclKeep (rClinkF2 P s) := by
  unfold rClinkF2
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_rDefn hC _ _ _ _
    · exact kDeclKeep_pure _
    · exact kDeclKeep_ite (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))
    · exact kDeclKeep_pure _
  · exact kDeclKeep_throw _

theorem kDeclKeep_rRecr (hC : FnsKeep P.C) (s : MS) : KDeclKeep (rRecr P s) := by
  unfold rRecr
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun o => ?_)
    split
    · exact kDeclKeep_rRec hC _ _ _ _ _ _ _ _
    · exact kDeclKeep_throw _
  · exact kDeclKeep_throw _

theorem kDeclKeep_lamStep (next : Lab) (s : MS) {no full : MS → RM Next} (h1 : ∀ s, KDeclKeep (no s)) (h2 : ∀ s, KDeclKeep (full s)) :
    KDeclKeep (lamStep next s no full) := by
  unfold lamStep
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  refine kDeclKeep_ite (h1 _) ?_
  refine kDeclKeep_bind (kDeclKeep_peelTo _ _ _) (fun q => ?_)
  exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (h2 _) (kDeclKeep_pure _))

theorem kDeclKeep_rLam (s : MS) : KDeclKeep (rLam s) := by
  unfold rLam
  exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_lamStep _ _ (fun _ => kDeclKeep_pure _) (fun _ => kDeclKeep_pure _)))

theorem kDeclKeep_rLlam (hC : FnsKeep P.C) (s : MS) : KDeclKeep (rLlam P s) := by
  unfold rLlam
  exact kDeclKeep_ite (kDeclKeep_rLconv hC s) (kDeclKeep_ite (kDeclKeep_rLconv hC s)
    (kDeclKeep_lamStep _ _ (fun s => kDeclKeep_rLconv hC s) (fun _ => kDeclKeep_bind (hC.lv _ _) (fun _ => kDeclKeep_pure _))))

theorem kDeclKeep_rLet (s : MS) (v b : H) : KDeclKeep (rLet s v b) := by
  unfold rLet
  exact kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_pure _)))

theorem kDeclKeep_rLlet (hC : FnsKeep P.C) (s : MS) (v b : H) : KDeclKeep (rLlet P s v b) := by
  unfold rLlet
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => ?_)
  exact kDeclKeep_ite (kDeclKeep_rLconv hC s) (kDeclKeep_bind (kDeclKeep_hasLPM _) (fun _ => kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_pure _)))

theorem kDeclKeep_ctorField (fe : EnvV) (S : H) (i : Nat) (c us : H) (n : Nat) : KDeclKeep (ctorField fe S i c us n) := by
  unfold ctorField
  refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun o₁ => ?_)
  refine kDeclKeep_bind (kDeclKeep_linkC _ _) (fun o₂ => ?_)
  refine kDeclKeep_bind (kDeclKeep_linkT _ _) (fun o₃ => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_lsLen _) (fun _ => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)
  · exact kDeclKeep_pure _

end Steps

/-- A relation between the first and the last state of every successful run is an admissible statement. -/
theorem admissible_keeps {α : Type} (R : RState → RState → Prop) : Lean.Order.admissible (fun m : RM α => Keeps R m) := by
  have h := RM.admissible_run (α := α) (fun σ _ σ' => R σ σ')
  have he : (fun f : RM α => ∀ σ v σ', f σ = .ok (v, σ') → R σ σ') = fun m : RM α => Keeps R m :=
    funext fun _ => propext ⟨fun h σ σ' v => h σ v σ', fun h σ v σ' => h σ σ' v⟩
  rwa [he] at h

theorem admissible_keeps1 {α A : Type} (R : RState → RState → Prop) : Lean.Order.admissible (fun f : A → RM α => ∀ a, Keeps R (f a)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (m : RM α) => Keeps R m) (fun _ => admissible_keeps R)

theorem admissible_keeps2 {α A B : Type} (R : RState → RState → Prop) :
    Lean.Order.admissible (fun f : A → B → RM α => ∀ a b, Keeps R (f a b)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → RM α) => ∀ b, Keeps R (g b)) (fun _ => admissible_keeps1 R)

theorem admissible_keeps3 {α A B D : Type} (R : RState → RState → Prop) :
    Lean.Order.admissible (fun f : A → B → D → RM α => ∀ a b d, Keeps R (f a b d)) :=
  Lean.Order.admissible_pi_apply (P := fun _ (g : B → D → RM α) => ∀ b d, Keeps R (g b d)) (fun _ => admissible_keeps2 R)

theorem kDeclKeep_followVar {P : WmP} (hC : FnsKeep P.C) (s₀ : H) (e₀ : Nat) : ∀ (A : Area) (x : H) (e : Nat), KDeclKeep (followVar P A s₀ e₀ x e) := by
  refine followVar.fixpoint_induct P s₀ e₀ (fun f => ∀ (A : Area) (x : H) (e : Nat), KDeclKeep (f A x e)) (admissible_keeps3 _) ?_
  intro f ih A x e
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite ?_ (ih _ _ _)))
    exact kDeclKeep_bind (hC.lv _ _) (fun _ => ih _ _ _)
  · exact kDeclKeep_pure _

/-! ## Projections, constructors, frames -/

section Frames

variable (Lm : Lim2) {P : WmP}

theorem kDeclKeep_rPkAns (s : MS) (v : H) : KDeclKeep (rPkAns s v) := by
  unfold rPkAns
  exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_rEnter _))

theorem kDeclKeep_rOpenRest (hC : FnsKeep P.C) (s : MS) (S : H) (i : Nat) (y : H) (e : Nat) : KDeclKeep (rOpenRest P s S i y e) := by
  unfold rOpenRest
  dsimp only
  have hb : KDeclKeep (P.C.inst s.A s.t s.e >>= fun p => (pure (Lab.pk, { s with A := p.2, t := p.1 }) : RM Next)) :=
    kDeclKeep_bind (hC.inst _ _ _) (fun _ => kDeclKeep_pure _)
  refine kDeclKeep_bind (kDeclKeep_appFn _) (fun _ => ?_)
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun args => ?_)
    refine kDeclKeep_bind (kDeclKeep_ctorField _ _ _ _ _ _) (fun o => ?_)
    split
    · refine kDeclKeep_ite (kDeclKeep_pure _) ?_
      split
      · exact kDeclKeep_pure _
      · exact kDeclKeep_throw _
    · exact hb
  · exact hb

theorem kDeclKeep_rProjOpen (hC : FnsKeep P.C) (s : MS) (S : H) (i : Nat) (x : H) : KDeclKeep (rProjOpenF2 P s S i x) := by
  unfold rProjOpenF2
  refine kDeclKeep_bind (kDeclKeep_followVar hC _ _ _ _ _) (fun q => ?_)
  dsimp only
  split
  · refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepDefeq.kDeclKeep_mkProjHF2 _ _ _) (fun t => ?_)
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)) (fun o => ?_)
    split
    · exact kDeclKeep_rPkAns _ _
    · exact kDeclKeep_rOpenRest hC _ _ _ _ _
  · exact kDeclKeep_rOpenRest hC _ _ _ _ _

theorem kDeclKeep_pkHead (x : H) : KDeclKeep (pkHead x) := by
  unfold pkHead
  refine kDeclKeep_bind (kDeclKeep_appFn _) (fun h => ?_)
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_bind (kDeclKeep_keptVal _) (fun _ => kDeclKeep_pure _)
  · exact kDeclKeep_pure _

theorem kDeclKeep_rPk (hC : FnsKeep P.C) (hK : KnotKeeps P.k) (s : MS) : KDeclKeep (rPk P s) := by
  unfold rPk
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)) (fun o => ?_)
    split
    · exact kDeclKeep_rPkAns _ _
    · have ho : KDeclKeep (P.k.whnfCore false P.d s.t >>= fun v => rPkAns s v) := kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => kDeclKeep_rPkAns _ _)
      refine kDeclKeep_bind (kDeclKeep_pkHead _) (fun _ => ?_)
      refine kDeclKeep_ite ?_ ho
      exact kDeclKeep_bind (hC.seenBy _ _) (fun _ => kDeclKeep_ite ho (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)))
  · exact kDeclKeep_throw _

theorem kDeclKeep_frameK (s : MS) : KDeclKeep (frameK s) := by
  unfold frameK
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · exact kDeclKeep_pure _
  · exact kDeclKeep_throw _

theorem kDeclKeep_rFrBuilt (hK : KnotKeeps P.k) (s : MS) (v : H) : KDeclKeep (rFrBuiltF2 Lm P s v) := by
  unfold rFrBuiltF2
  refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun r => ?_)
  exact kDeclKeep_bind (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kDeclKeep_putUMF2 _ _ _ _ _ _) (fun _ => kDeclKeep_rEnter _)

theorem kDeclKeep_rFrField (hC : FnsKeep P.C) (hK : KnotKeeps P.k) (s : MS) (j : Nat) : KDeclKeep (rFrFieldF2 Lm P s j) := by
  unfold rFrFieldF2
  refine kDeclKeep_ite (kDeclKeep_rFrBuilt Lm hK _ _) (kDeclKeep_ite (kDeclKeep_rFrBuilt Lm hK _ _) ?_)
  refine kDeclKeep_bind (kDeclKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  exact kDeclKeep_ite (kDeclKeep_bind (hC.force _ _) (fun _ => kDeclKeep_rFrBuilt Lm hK _ _)) (kDeclKeep_pure _)

theorem kDeclKeep_rCtor (hC : FnsKeep P.C) (hK : KnotKeeps P.k) (s : MS) : KDeclKeep (rCtorF2 Lm P s) := by
  unfold rCtorF2
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  split
  · refine kDeclKeep_bind (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_bind (kDeclKeep_frameK _) (fun _ => kDeclKeep_pure _))) (fun q => ?_)
    refine kDeclKeep_bind (kDeclKeep_ctorField _ _ _ _ _ _) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_ite (kDeclKeep_bind (hC.force _ _) (fun _ => kDeclKeep_pure _)) (kDeclKeep_rFrField Lm hC hK _ _)
  · exact kDeclKeep_throw _

theorem kDeclKeep_rFrRes (s : MS) (r : Option H) : KDeclKeep (rFrResF2 Lm P s r) := by
  unfold rFrResF2
  dsimp only
  split
  · exact kDeclKeep_rEnter _
  · exact kDeclKeep_bind (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kDeclKeep_putUMF2 _ _ _ _ _ _) (fun _ => kDeclKeep_pure _)

theorem kDeclKeep_rFrStop (s : MS) : KDeclKeep (rFrStopF2 Lm P s) := by
  unfold rFrStopF2
  refine kDeclKeep_bind (kDeclKeep_frameK _) (fun q => ?_)
  refine kDeclKeep_bind (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kDeclKeep_putUMF2 _ _ _ _ _ _) (fun _ => ?_)
  exact kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3a.kDeclKeep_reduceProjCoreHF2 _ _ _ _) (fun _ => kDeclKeep_rFrRes Lm _ _)

/-! ## The ends, and one step -/

theorem kDeclKeep_rGive (hC : FnsKeep P.C) (s : MS) : KDeclKeep (rGiveF2 P s) := by
  unfold rGiveF2
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  exact kDeclKeep_bind (hC.force _ _) (fun _ => kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_Red_mkAppF2 _ _) (fun _ => kDeclKeep_pure _))

theorem kDeclKeep_rOld (hK : KnotKeeps P.k) (s : MS) : KDeclKeep (rOldF2 P s) := by
  unfold rOldF2
  refine kDeclKeep_ite (kDeclKeep_throw _) ?_
  refine kDeclKeep_bind kDeclKeep_giveM (fun _ => ?_)
  refine kDeclKeep_bind (hK.whnfCore _ _ _) (fun e₁ => ?_)
  refine kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3cMk.kDeclKeep_reduceNatHMkF2 hK _ _ _) (fun o => ?_)
  split
  · exact kDeclKeep_bind kDeclKeep_takeM fun _ => kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_isLitH _)) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))
  · refine kDeclKeep_bind (kDeclKeep_asks (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_unfoldDefinitionHF2 _ ConLecheX86.Prove.F11.KnotKeepPropPW.kDeclKeep_instLevelParamsHF2 _)) (fun o => ?_)
    split
    · exact kDeclKeep_bind kDeclKeep_takeM fun _ => kDeclKeep_pure _
    · exact kDeclKeep_bind kDeclKeep_takeM fun _ => kDeclKeep_pure _

/-- **One step of the machine.** -/
theorem kDeclKeep_wmStep (hC : FnsKeep P.C) (hK : KnotKeeps P.k) (l : Lab) (s : MS) : KDeclKeep (wmStepF2 Lm P l s) := by
  unfold wmStepF2
  cases l with
  | round => exact kDeclKeep_ite (kDeclKeep_throw _) (kDeclKeep_pure _)
  | disp =>
    refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
    split
    · exact kDeclKeep_rApp hC _ _ _
    · exact kDeclKeep_rConst hC hK _ _
    · exact kDeclKeep_rLam _
    · refine kDeclKeep_ite (kDeclKeep_pure _) ?_
      exact kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_rProjOpen hC _ _ _ _))
    · exact kDeclKeep_rBvar _ _
    · exact kDeclKeep_rLet _ _ _
    · exact kDeclKeep_pure _
  | ldisp =>
    refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
    split
    · exact kDeclKeep_rLapp hC _ _ _
    · exact kDeclKeep_rLlam hC _
    · exact kDeclKeep_rBvar _ _
    · exact kDeclKeep_rLlet hC _ _ _
    · exact kDeclKeep_rLconv hC _
  | clink => exact kDeclKeep_rClink hC _
  | lim => exact kDeclKeep_rLim hC _
  | recr => exact kDeclKeep_rRecr hC _
  | ctor => exact kDeclKeep_rCtor Lm hC hK _
  | pk => exact kDeclKeep_rPk hC hK _
  | halt => exact kDeclKeep_bind (hC.inst _ _ _) (fun _ => kDeclKeep_pure _)
  | stopT =>
    refine kDeclKeep_bind (kDeclKeep_rGive hC _) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _)
  | hand => exact kDeclKeep_bind (hC.inst _ _ _) (fun _ => kDeclKeep_pure _)
  | handT =>
    refine kDeclKeep_bind (kDeclKeep_rGive hC _) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · exact kDeclKeep_ite (kDeclKeep_bind kDeclKeep_giveAM fun _ => kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => kDeclKeep_bind kDeclKeep_takeAM fun _ => kDeclKeep_pure _)) (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))
  | old => exact kDeclKeep_rOld hK _
  | again => exact kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_pure _))
  | frStop => exact kDeclKeep_rFrStop Lm _
  | frHand => exact kDeclKeep_throw _
  | ret _ => exact kDeclKeep_throw _

end Frames

/-! ## The runs -/

theorem kDeclKeep_wmLoop_wmProjH (Lm : Lim2) :
    (∀ P : WmP, FnsKeep P.C → KnotKeeps P.k → ∀ (l : Lab) (s : MS), KDeclKeep (wmLoopF2 Lm P l s)) ∧
    (∀ P : WmP, FnsKeep P.C → KnotKeeps P.k → ∀ (pe S : H) (i : Nat), KDeclKeep (wmProjHF2 Lm P pe S i)) := by
  delta wmLoopF2 wmProjHF2 wmLoop.mutualF2
  refine Lean.Order.fix_induct _ (fun x : (WmP → Lab → MS → RM (H × Bool)) ×' (WmP → H → H → Nat → RM (Option H)) =>
    (∀ P : WmP, FnsKeep P.C → KnotKeeps P.k → ∀ (l : Lab) (s : MS), KDeclKeep (x.1 P l s)) ∧
    (∀ P : WmP, FnsKeep P.C → KnotKeeps P.k → ∀ (pe S : H) (i : Nat), KDeclKeep (x.2 P pe S i))) ?_ ?_
  · refine Lean.Order.admissible_and _ _
      (Lean.Order.admissible_pprod_fst (fun f : WmP → Lab → MS → RM (H × Bool) =>
        ∀ P : WmP, FnsKeep P.C → KnotKeeps P.k → ∀ (l : Lab) (s : MS), KDeclKeep (f P l s)) ?_)
      (Lean.Order.admissible_pprod_snd (fun g : WmP → H → H → Nat → RM (Option H) =>
        ∀ P : WmP, FnsKeep P.C → KnotKeeps P.k → ∀ (pe S : H) (i : Nat), KDeclKeep (g P pe S i)) ?_)
    · exact Lean.Order.admissible_pi_apply (P := fun (P : WmP) (f : Lab → MS → RM (H × Bool)) => FnsKeep P.C → KnotKeeps P.k → ∀ (l : Lab) (s : MS), KDeclKeep (f l s))
        (fun P => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ => admissible_keeps2 _)))
    · exact Lean.Order.admissible_pi_apply (P := fun (P : WmP) (g : H → H → Nat → RM (Option H)) => FnsKeep P.C → KnotKeeps P.k → ∀ (pe S : H) (i : Nat), KDeclKeep (g pe S i))
        (fun P => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ => admissible_keeps3 _)))
  · rintro ⟨f, g⟩ ⟨hf, hg⟩
    dsimp only at hf hg
    refine ⟨fun P hC hK l s => ?_, fun P hC hK pe S i => ?_⟩
    · have hs : ∀ l : Lab, KDeclKeep (wmStepF2 Lm P l s >>= fun q => f P q.1 q.2) :=
        fun l => kDeclKeep_bind (kDeclKeep_wmStep Lm hC hK l s) (fun q => hf P hC hK q.1 q.2)
      cases l with
      | ret b => exact kDeclKeep_pure _
      | frHand =>
        refine kDeclKeep_bind (kDeclKeep_frameK _) (fun q => ?_)
        refine kDeclKeep_bind (hg P hC hK _ _ _) (fun r => ?_)
        exact kDeclKeep_bind (kDeclKeep_rFrRes Lm _ _) (fun q => hf P hC hK q.1 q.2)
      | _ => exact hs _
    · have old : KDeclKeep (P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w) :=
        kDeclKeep_bind (hK.whnf _ _) (fun _ => ConLecheX86.Prove.F11.KnotKeepM3a.kDeclKeep_reduceProjCoreHF2 _ _ _ _)
      have go : KDeclKeep (do
          if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
          if !(← P.C.enter) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
          let (v, b) ← f { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
          P.C.leave
          if b then pure (some v) else do
            putUMF2 Lm P.fe P.eager .whnf pe v
            reduceProjCoreHF2 P.fe S i v) := by
        refine kDeclKeep_bind (hC.seenBy _ _) (fun _ => kDeclKeep_ite old ?_)
        refine kDeclKeep_bind hC.enter (fun _ => kDeclKeep_ite old ?_)
        refine kDeclKeep_bind (hf { P with want := true, sn := S, i := i } hC hK _ _) (fun q => ?_)
        refine kDeclKeep_bind hC.leave (fun _ => ?_)
        exact kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_bind (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kDeclKeep_putUMF2 _ _ _ _ _ _) (fun _ => ConLecheX86.Prove.F11.KnotKeepM3a.kDeclKeep_reduceProjCoreHF2 _ _ _ _))
      have hd : ∀ h : H, KDeclKeep (do
          match ← Red.view h with
          | .const .. =>
            if (← keptVal h).isSome then (do
              if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
              if !(← P.C.enter) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
              let (v, b) ← f { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
              P.C.leave
              if b then pure (some v) else do
                putUMF2 Lm P.fe P.eager .whnf pe v
                reduceProjCoreHF2 P.fe S i v) else
            match ← projLazyOHF2 Lm P.C.lr P.fe P.eager S i pe with
            | some v => pure (some v)
            | none => (do
              if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
              if !(← P.C.enter) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
              let (v, b) ← f { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
              P.C.leave
              if b then pure (some v) else do
                putUMF2 Lm P.fe P.eager .whnf pe v
                reduceProjCoreHF2 P.fe S i v)
          | _ => (do
            if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
            if !(← P.C.enter) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
            let (v, b) ← f { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
            P.C.leave
            if b then pure (some v) else do
              putUMF2 Lm P.fe P.eager .whnf pe v
              reduceProjCoreHF2 P.fe S i v)) := by
        intro h
        refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
        split
        · refine kDeclKeep_bind (kDeclKeep_keptVal _) (fun _ => kDeclKeep_ite go ?_)
          refine kDeclKeep_bind (ConLecheX86.Hand.F2.Prove.F11.KnotKeepProjOne.kDeclKeep_projLazyOH _ hC.lr _ _ _ _ _) (fun o => ?_)
          split
          · exact kDeclKeep_pure _
          · exact go
        · exact go
      dsimp only
      refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun o => ?_)
      split
      · exact ConLecheX86.Prove.F11.KnotKeepM3a.kDeclKeep_reduceProjCoreHF2 _ _ _ _
      · refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite old ?_)
        refine kDeclKeep_bind (kDeclKeep_appFn _) (fun h => ?_)
        refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
        cases v with
        | proj _ _ _ => exact go
        | const _ _ => exact hd h
        | app _ _ => exact hd h
        | _ => exact old

section Runs

variable (Lm : Lim2) {P : WmP} (hC : FnsKeep P.C) (hK : KnotKeeps P.k)
include hC hK

/-- **The run from a label on.** -/
theorem kDeclKeep_wmLoop (l : Lab) (s : MS) : KDeclKeep (wmLoopF2 Lm P l s) := (kDeclKeep_wmLoop_wmProjH Lm).1 P hC hK l s

/-- **`wm_proj`.** -/
theorem kDeclKeep_wmProjH (pe S : H) (i : Nat) : KDeclKeep (wmProjHF2 Lm P pe S i) := (kDeclKeep_wmLoop_wmProjH Lm).2 P hC hK pe S i

theorem kDeclKeep_wmRunG (A : Area) (t : H) : KDeclKeep (wmRunGF2 Lm P A t) := by
  unfold wmRunGF2
  refine kDeclKeep_bind hC.enter (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
  exact kDeclKeep_bind (kDeclKeep_wmLoop Lm hC hK _ _) (fun _ => kDeclKeep_bind hC.leave (fun _ => kDeclKeep_pure _))

/-- **`wm_run`.** -/
theorem kDeclKeep_wmRunH (t : H) : KDeclKeep (wmRunHF2 Lm P t) := by
  unfold wmRunHF2; exact kDeclKeep_wmRunG Lm hC hK _ _

theorem kDeclKeep_wmCoreG (A : Area) (b L : H) (args : List H) (i : Nat) : KDeclKeep (wmCoreGF2 Lm P A b L args i) := by
  unfold wmCoreGF2
  refine kDeclKeep_ite (kDeclKeep_pure _) ?_
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
  refine kDeclKeep_bind hC.enter (fun _ => kDeclKeep_ite (kDeclKeep_pure _) ?_)
  exact kDeclKeep_bind (kDeclKeep_wmLoop Lm hC hK _ _) (fun _ => kDeclKeep_bind hC.leave (fun _ => kDeclKeep_pure _))

/-- **`wm_core`.** -/
theorem kDeclKeep_wmCoreH (b L : H) (args : List H) (i : Nat) : KDeclKeep (wmCoreHF2 Lm P b L args i) := by
  unfold wmCoreHF2; exact kDeclKeep_wmCoreG Lm hC hK _ _ _ _ _

end Runs

/-! ## The bodies -/

section Bodies

variable (Lm : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) {K : KnotH} (hC : FnsKeep (C fe eager K)) (hK : KnotKeeps K)
include hC hK

/-- **`whnf`'s body.** -/
theorem kDeclKeep_whnfBodyW (d : Nat) (e : H) : KDeclKeep (whnfBodyWF2 Lm C fe eager K d e) := by
  unfold whnfBodyWF2
  have hl : ∀ n, KDeclKeep (whnfLoopFHF2 K fe d n e) := fun n => ConLecheX86.F2.Compose.Values.KeepsU5.kDeclKeep_whnfLoopFHF2 hK fe d n e
  refine kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite ?_ (hl _))
  refine kDeclKeep_bind (kDeclKeep_wmRunH Lm (P := wmPm C fe eager K d) hC hK e) (fun o => ?_)
  split
  · exact kDeclKeep_pure _
  · exact hl _

theorem kDeclKeep_whnfCoreStepW (d : Nat) (cheap : Bool) (h e : H) : KDeclKeep (whnfCoreStepWF2 Lm C fe eager K d cheap h e) := by
  unfold whnfCoreStepWF2
  refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
  cases v with
  | app _ _ =>
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_isStuckHead _)) (fun _ => ?_)
    refine kDeclKeep_ite (ConLecheX86.Prove.F11.KnotKeepWhnfCore.kDeclKeep_whnfStuckHF2 hK _ _ _ _ _) ?_
    refine kDeclKeep_bind (kDeclKeep_of_stateSame (kStateSame_Red_appArgsArr _)) (fun _ => ?_)
    exact kDeclKeep_bind (hK.whnfCore _ _ _) (fun _ => ConLecheX86.Prove.F11.KnotKeepWhnfCore.kDeclKeep_whnfAppHF2 hK _ _ _ _ _ _ _)
  | proj sn i pe =>
    refine kDeclKeep_bind (kDeclKeep_ite (kDeclKeep_pure _) (kDeclKeep_wmProjH Lm (P := wmPm C fe eager K d) hC hK _ _ _)) (fun o => ?_)
    split
    · exact kDeclKeep_pure _
    · have hc : ∀ c : H, KDeclKeep (reduceProjCoreHF2 fe sn i c >>= fun o => match o with
          | some m' => (pure (.cont m') : RM WhnfStepH)
          | none => pure (.done e)) :=
        fun c => kDeclKeep_bind (ConLecheX86.Prove.F11.KnotKeepM3a.kDeclKeep_reduceProjCoreHF2 _ _ _ _) (fun o => by split <;> exact kDeclKeep_pure _)
      exact kDeclKeep_ite (kDeclKeep_bind (hK.whnfCore _ _ _) hc) (kDeclKeep_bind (hK.whnf _ _) hc)
  | letE _ _ _ => exact kDeclKeep_bind (kDeclKeep_asks (ConLecheX86.Prove.F11.KnotKeepM3c.kDeclKeep_Red_inst1F2 _ _ _)) (fun _ => kDeclKeep_pure _)
  | bvar _ => exact kDeclKeep_throw _
  | _ => exact kDeclKeep_pure _

/-- The head machine for the rest of a cheap question. -/
theorem kDeclKeep_coreAgainH (d : Nat) (e : H) : KDeclKeep (coreAgainHF2 Lm C fe eager K d e) := by
  unfold coreAgainHF2
  exact kDeclKeep_bind (kDeclKeep_lbrM _) (fun _ => kDeclKeep_ite (kDeclKeep_wmCoreH Lm (P := wmPt C fe eager K d) hC hK _ _ _ _) (kDeclKeep_pure _))

theorem kDeclKeep_whnfCoreLoopW (d : Nat) (cheap : Bool) : ∀ (n r : Nat) (pend : List H) (e : H), KDeclKeep (whnfCoreLoopWF2 Lm C fe eager K d cheap n r pend e) := by
  intro n
  induction n with
  | zero => intro r pend e; exact kDeclKeep_throw _
  | succ n ih =>
    intro rl pend e
    show KDeclKeep (do
      let v ← Red.view e
      if easyN v then
        storeChainFHF2 Lm fe eager cheap pend [] e
        pure e
      else
        let h ← Red.appFn e
        let hv ← Red.view h
        let key := keyN hv v
        match ← (if key && !cheap then whnfCoreLookupH fe eager false e else pure none) with
        | some r =>
          storeChainFHF2 Lm fe eager cheap pend [] r
          pure r
        | none =>
          match ← whnfCoreStepWF2 Lm C fe eager K d cheap h e with
          | .done r =>
            let st := !cheap && storesDone key v e r
            storeChainFHF2 Lm fe eager cheap (pushKey st e pend) [] r
            pure r
          | .cont e' =>
            let st := !cheap && key
            if cheap && key then
              if rl = 1 then
                match ← coreAgainHF2 Lm C fe eager K d e' with
                | some a => pure a
                | none => whnfCoreLoopWF2 Lm C fe eager K d cheap n 4 (pushKey st e pend) e'
              else whnfCoreLoopWF2 Lm C fe eager K d cheap n (rl - 1) (pushKey st e pend) e'
            else whnfCoreLoopWF2 Lm C fe eager K d cheap n rl (pushKey st e pend) e')
    refine kDeclKeep_bind (kDeclKeep_view _) (fun v => ?_)
    refine kDeclKeep_ite (kDeclKeep_bind (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kDeclKeep_storeChainFHF2 _ _ _ _ _ _ _) (fun _ => kDeclKeep_pure _)) ?_
    refine kDeclKeep_bind (kDeclKeep_appFn _) (fun h => ?_)
    refine kDeclKeep_bind (kDeclKeep_view _) (fun hv => ?_)
    refine kDeclKeep_bind (kDeclKeep_ite (kDeclKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)) (kDeclKeep_pure _)) (fun o => ?_)
    split
    · exact kDeclKeep_bind (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kDeclKeep_storeChainFHF2 _ _ _ _ _ _ _) (fun _ => kDeclKeep_pure _)
    · refine kDeclKeep_bind (kDeclKeep_whnfCoreStepW Lm C fe eager hC hK _ _ _ _) (fun r => ?_)
      split
      · exact kDeclKeep_bind (ConLecheX86.Prove.F11.EnvKeepRead.Knot.kDeclKeep_storeChainFHF2 _ _ _ _ _ _ _) (fun _ => kDeclKeep_pure _)
      · refine kDeclKeep_ite (kDeclKeep_ite (kDeclKeep_bind (kDeclKeep_coreAgainH Lm C fe eager hC hK _ _) (fun o => ?_)) (ih _ _ _)) (ih _ _ _)
        split
        · exact kDeclKeep_pure _
        · exact ih _ _ _

/-- **`whnfCore`'s body.** -/
theorem kDeclKeep_whnfCoreBodyW (cheap : Bool) (d : Nat) (e : H) : KDeclKeep (whnfCoreBodyWF2 Lm C fe eager K cheap d e) := by
  unfold whnfCoreBodyWF2
  exact kDeclKeep_bind (kDeclKeep_view _) (fun _ => kDeclKeep_whnfCoreLoopW Lm C fe eager hC hK d cheap _ _ [] e)

end Bodies

/-! ## The knot -/

section Knot

variable (Lm : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) {lr : EnvV → H → H → Array H → RM H}
  (hC : ∀ eager K, KnotKeeps K → FnsKeep (C fe eager K)) (hlr : ∀ L t args, KDeclKeep (lr fe L t args))
  {F : RawFns} (hF : RawKeep F)
include hC hlr hF

theorem bodiesKeep_headBodies : BodiesKeep (headBodiesF2 Lm C fe F (defeqBodyWF2 Lm C lr fe)) where
  whnfCore := fun e _ hK c d i => kDeclKeep_whnfCoreBodyW Lm C fe e (hC e _ hK) hK c d i
  whnf := fun e _ hK d i => kDeclKeep_whnfBodyW Lm C fe e (hC e _ hK) hK d i
  infer := fun e _ hK d i => kDeclKeep_inferBodyRH Lm hF fe ConLecheX86.Prove.F11.KnotKeepPropPW.kDeclKeep_instLevelParamsHF2 e hK d i
  inferIO := (bodiesKeep_m3BodiesU5F2 Lm fe).inferIO
  defeq := fun e K hK d a b => kDeclKeep_movedH fe e d a b (kDeclKeep_defeqBodyW Lm hK C fe e
    (fun d lim t L args i => kDeclKeep_wmCoreH Lm (P := wmPc C fe e K d lim) (hC e K hK) hK t L args i) hlr (hC e K hK).askRaw d a b)
  inferW := (bodiesKeep_m3BodiesU5F2 Lm fe).inferW

end Knot

end ConLecheX86.F2.Compose.Values.HeadKeepsF2

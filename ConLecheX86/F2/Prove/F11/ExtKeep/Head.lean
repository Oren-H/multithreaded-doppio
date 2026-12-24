import ConLecheX86.F2.Prove.F11.ExtKeep.Moved
import ConLecheX86.Hand.F2.Prove.F11.ExtKeep.ProjOne
import ConLecheX86.F2.Prove.F11.ExtKeep.UnfoldLim
import ConLecheX86.F2.Prove.F11.ExtKeep.BodiesU5
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.F2.Prove.F11.ExtKeep.HeadTyRaw

open Kraken.X64

open ConLecheX86.Model
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F11.EnvKeepRead.Knot
open ConLecheX86.Prove.F11.ExtKeep ConLecheX86.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.Knot
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep
open ConLecheX86.Prove.F11.ExtKeep.M3c
open_if_ns ConLecheX86.F2.Prove.F11.ExtKeep.M3c

open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.Prove.F11.ExtKeep.Infer
open ConLecheX86.Prove.F11.ExtKeep.M3a
open ConLecheX86.Prove.F11.ExtKeep.M3aShared
open ConLecheX86.Prove.F11.ExtKeep.PropPW
open ConLecheX86.Prove.F11.ExtKeep.Iota
open scoped ConLecheX86.F2.Prove.F11.ExtKeep.Iota

namespace ConLecheX86.F2.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove.F11.ExtKeep.Defeq
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.Link.Head ConLecheX86.Model.WhnfCoreH ConLecheX86.Hand.Model.ProjLazy

/-! ## The routines that the machine calls -/

/-- **What the routines beside the knot's must give**: every one of them only lets the store grow. -/
structure FnsKeepX (C : WmFns) : Prop where
  force : ∀ A i, KExtKeep (C.force A i)
  inst : ∀ A t e, KExtKeep (C.inst A t e)
  lv : ∀ t L, KExtKeep (C.lv t L)
  lr : ∀ L t args, KExtKeep (C.lr L t args)
  iota : ∀ d c us ci x, KExtKeep (C.iota d c us ci x)
  iotaRec : ∀ d c us ci args, KExtKeep (C.iotaRec d c us ci args)
  seenBy : ∀ h n, KExtKeep (C.seenBy h n)
  askRaw : ∀ h, KExtKeep (C.askRaw h)
  enter : KExtKeep C.enter
  leave : KExtKeep C.leave
  head : ∀ p d k, KExtKeep (C.head p d k)
  apps : ∀ f xs, KExtKeep (C.apps f xs)
  keepHead : ∀ p q, KExtKeep (C.keepHead p q)

/-! ## Reads -/

theorem kExtKeep_linkT (fe : EnvV) (n : H) : KExtKeep (linkT fe n) := by
  unfold linkT; exact kExtKeep_of_stateSame (kStateSame_get_pure _)

theorem kExtKeep_keptVal (c : H) : KExtKeep (keptVal c) := by
  unfold keptVal; exact kExtKeep_of_stateSame (kStateSame_probeConstVal _)

theorem kExtKeep_view (t : H) : KExtKeep (Red.view t) := kExtKeep_of_stateSame (kStateSame_Red_view t)

theorem kExtKeep_appFn (t : H) : KExtKeep (Red.appFn t) := kExtKeep_of_stateSame (kStateSame_Red_appFn t)

theorem kExtKeep_lsLen (us : H) : KExtKeep (Red.lsLen us) := kExtKeep_of_stateSame (kStateSame_Red_lsLen us)

/-! ## The steps, an arm each -/

section Steps

variable {P : WmP}

theorem kExtKeep_rEnter (s : MS) : KExtKeep (rEnter s) := by
  unfold rEnter
  exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))

theorem kExtKeep_rLconv (hC : FnsKeepX P.C) (s : MS) : KExtKeep (rLconv P s) := by
  unfold rLconv
  exact kExtKeep_bind (hC.lv _ _) (fun _ => kExtKeep_pure _)

theorem kExtKeep_rApp (hC : FnsKeepX P.C) (s : MS) (f x : H) : KExtKeep (rApp P s f x) := by
  unfold rApp
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (hC.inst _ _ _) (fun _ => kExtKeep_pure _))

theorem kExtKeep_rLapp (hC : FnsKeepX P.C) (s : MS) (f x : H) : KExtKeep (rLapp P s f x) := by
  unfold rLapp
  refine kExtKeep_ite (kExtKeep_rLconv hC s) ?_
  have hw : ∀ L : H, KExtKeep (if s.A.room then
      (pure (Lab.ldisp, { s with A := (s.A.newRec x s.e L).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }) : RM Next) else rLconv P s) :=
    fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_rLconv hC s)
  refine kExtKeep_bind (kExtKeep_hasLPM _) (fun _ => ?_)
  refine kExtKeep_ite (hw _) ?_
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · exact kExtKeep_pure _
  · exact hw _

theorem kExtKeep_rBvar (s : MS) (j : Nat) : KExtKeep (rBvar s j) := by
  unfold rBvar; dsimp only; repeat' split
  all_goals exact kExtKeep_pure _

/-- An operation on two numbers: the binary arm of `reduceNatH`. -/
theorem kExtKeep_natTwoH {K : KnotH} (hK : KnotKeepsX K) (fe : EnvV) (depth : Nat) (c a b : H) : KExtKeep (natTwoHF2 K fe depth c a b) := by
  unfold natTwoHF2
  refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_viewE c)) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_levelsNilQH _)) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    split
    · refine kExtKeep_bind (hK.whnf _ _) (fun w₁ => ?_)
      refine kExtKeep_bind (M3c.kExtKeep_rawNatLitH fe w₁) (fun o₁ => ?_)
      split
      · refine kExtKeep_bind (hK.whnf _ _) (fun w₂ => ?_)
        refine kExtKeep_bind (M3c.kExtKeep_rawNatLitH fe w₂) (fun o₂ => ?_)
        split
        · refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_maxNatSizeH) (fun m => ?_)
          split
          · exact kExtKeep_failE _
          · split
            · dsimp only
              split
              · exact kExtKeep_failE _
              · exact kExtKeep_bind (kExtKeep_ite (M3c.kExtKeep_mkNatLitH _) (M3c.kExtKeep_mkNatLitHMk _)) (fun _ => kExtKeep_pure _)
            · refine kExtKeep_bind M3c.kExtKeep_lsNil (fun u => ?_)
              exact kExtKeep_bind (M3c.kExtKeep_mkConstWk fe _ u) (fun _ => kExtKeep_pure _)
        · exact kExtKeep_pure _
      · exact kExtKeep_pure _
    · exact kExtKeep_pure _
  · exact kExtKeep_pure _

theorem kExtKeep_rKept (s : MS) (v : H) : KExtKeep (rKept s v) := by
  unfold rKept
  exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _)

/-- The question for the states met before writes its table alone. -/
theorem kExtKeep_rAsk (s : MS) (v : H) : KExtKeep (rAsk P s v) := fun _ _ _ h => by
  obtain ⟨_, rfl, _⟩ := rAsk_ok h
  exact extTop_of_eq rfl

theorem kExtKeep_rCval (s : MS) (n : H) : KExtKeep (rCval P s n) := by
  unfold rCval
  refine kExtKeep_bind (kExtKeep_keptVal _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · refine kExtKeep_bind (kExtKeep_linkC _ _) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
    exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_rAsk _ _) (kExtKeep_rKept _ _))

/-- The room given back and taken again. -/
theorem kExtKeep_giveM : KExtKeep giveM := kExtKeep_modify (fun s => ExtTop.refl _)
theorem kExtKeep_giveAM : KExtKeep giveAM := kExtKeep_modify (fun s => ExtTop.refl _)
theorem kExtKeep_takeAM : KExtKeep takeAM := kExtKeep_modify (fun s => ExtTop.refl _)
theorem kExtKeep_takeM : KExtKeep takeM := kExtKeep_modify (fun s => ExtTop.refl _)

theorem kExtKeep_rNat (hC : FnsKeepX P.C) (hK : KnotKeepsX P.k) (s : MS) (q : Nat) : KExtKeep (rNatF2 P s q) := by
  unfold rNatF2
  refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) ?_)))
  refine kExtKeep_bind (hC.force _ _) (fun x => ?_)
  refine kExtKeep_bind (hC.force _ _) (fun y => ?_)
  refine kExtKeep_bind kExtKeep_giveM (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_natTwoH hK _ _ _ _ _) (fun o => ?_)
  refine kExtKeep_bind kExtKeep_takeM (fun _ => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_isLitH _)) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))

theorem kExtKeep_rConst (hC : FnsKeepX P.C) (hK : KnotKeepsX P.k) (s : MS) (n : H) : KExtKeep (rConstF2 P s n) := by
  unfold rConstF2
  exact kExtKeep_ite (kExtKeep_rCval s n) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_rNat hC hK s _))

theorem kExtKeep_rDefnV (s : MS) (v : H) : KExtKeep (rDefnV s v) := by
  unfold rDefnV
  exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))

theorem kExtKeep_rDefnX (hC : FnsKeepX P.C) (s : MS) (x : H) : KExtKeep (rDefnXF2 P s x) := by
  unfold rDefnXF2; dsimp only
  have hc : KExtKeep (asks (constValHF2 P.fe s.t) >>= fun v => rDefnV s v) :=
    kExtKeep_bind (kExtKeep_asks (M3c.kExtKeep_constValH P.fe PropPW.kExtKeep_instLevelParamsH s.t)) (fun _ => kExtKeep_rDefnV s _)
  refine kExtKeep_bind (kExtKeep_hasLPM _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  exact kExtKeep_ite (kExtKeep_bind (hC.askRaw _) (fun _ => kExtKeep_ite (kExtKeep_pure _) hc)) hc

theorem kExtKeep_rDefn (hC : FnsKeepX P.C) (s : MS) (us : H) (cv : CValH) (x : H) : KExtKeep (rDefnF2 P s us cv x) := by
  unfold rDefnF2
  refine kExtKeep_bind (kExtKeep_lsLen _) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) ?_)
  refine kExtKeep_bind (kExtKeep_keptVal _) (fun o => ?_)
  split
  · exact kExtKeep_rDefnV _ _
  · exact kExtKeep_rDefnX hC _ _

theorem kExtKeep_rLim (hC : FnsKeepX P.C) (s : MS) : KExtKeep (rLimF2 P s) := by
  unfold rLimF2
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) ?_))
    refine kExtKeep_bind (kExtKeep_linkC _ _) (fun o => ?_)
    split
    · refine kExtKeep_ite (kExtKeep_pure _) ?_
      refine kExtKeep_bind (kExtKeep_lsLen _) (fun _ => ?_)
      refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) ?_)
      refine kExtKeep_bind (kExtKeep_keptVal _) (fun o => ?_)
      split
      · exact kExtKeep_rDefnV _ _
      · exact kExtKeep_rDefnX hC _ _
    · exact kExtKeep_pure _
  · exact kExtKeep_throw _

theorem kExtKeep_putFields : ∀ (n : Nat) (A : Area) (i : Nat) (m : H), KExtKeep (putFields A i m n)
  | 0, _, _, _ => by unfold putFields; exact kExtKeep_pure _
  | n + 1, A, i, m => by
    unfold putFields
    refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
    split
    · exact kExtKeep_putFields n _ _ _
    · exact kExtKeep_throw _

theorem kExtKeep_forceAll (hC : FnsKeepX P.C) : ∀ (n : Nat) (A : Area) (i : Nat), KExtKeep (forceAll P A i n)
  | 0, _, _ => by unfold forceAll; exact kExtKeep_pure _
  | n + 1, A, i => by
    unfold forceAll
    exact kExtKeep_bind (hC.force _ _) (fun _ => kExtKeep_bind (kExtKeep_forceAll hC n _ _) (fun _ => kExtKeep_pure _))

theorem kExtKeep_rFire (s : MS) (m p : Nat) (body major : H) (nf : Nat) : KExtKeep (rFire s m p body major nf) := by
  unfold rFire
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (kExtKeep_putFields _ _ _ _) (fun _ => kExtKeep_pure _))

theorem kExtKeep_rRecOld (hC : FnsKeepX P.C) (s : MS) (c us : H) (ci : CInfoH) (m : Nat) : KExtKeep (rRecOld P s c us ci m) := by
  unfold rRecOld
  refine kExtKeep_bind (kExtKeep_forceAll hC _ _ _) (fun _ => ?_)
  refine kExtKeep_bind (hC.iotaRec _ _ _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_rEnter _)

/-- The places of the recursors' steps met again. -/
theorem kExtKeep_putHot (i : Nat) (w : BitVec 64) : KExtKeep (putHot i w) := kExtKeep_modify (fun s => ExtTop.refl _)

theorem kExtKeep_putHotV (i v : Nat) : KExtKeep (putHotV i v) := kExtKeep_modify (fun s => ExtTop.refl _)

theorem kExtKeep_wantGet (eager : Bool) (fe : EnvV) (a : H) : KExtKeep (wantGetH eager fe a) := by
  unfold wantGetH; exact kExtKeep_of_stateSame (kStateSame_get_pure _)

theorem kExtKeep_wantPut1 (eager : Bool) (fe : EnvV) (a W : H) : KExtKeep (wantPut1H eager fe a W) := by
  unfold wantPut1H
  refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (kExtKeep_freshH fe a) (fun _ => kExtKeep_modify (fun s => ?_)))
  split
  · exact extTop_of_eq (ConLecheX86.Prove.F11.EnvKeepRead.Knot.store_xPut _ _ _)
  · exact extTop_of_eq rfl

theorem kExtKeep_rChain (c : Nat) (s : MS) : KExtKeep (rChain P c s) := kExtKeep_of_stateSame fun _ _ _ h => rChain_read h

theorem kExtKeep_rHotHit (s : MS) (m : Nat) (p : H) : KExtKeep (rHotHit P s m p) := by
  unfold rHotHit
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
  refine kExtKeep_bind (kExtKeep_wantGet _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_bind (kExtKeep_rChain _ _) fun _ => kExtKeep_pure _) (kExtKeep_pure _))

theorem kExtKeep_rHotMake (hC : FnsKeepX P.C) (s : MS) (m i : Nat) : KExtKeep (rHotMake P s m i) := by
  unfold rHotMake
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_putHotV _ _) ?_)))
  refine kExtKeep_bind (hC.apps _ _) (fun p => ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => kExtKeep_ite (kExtKeep_putHotV _ _) ?_)
  refine kExtKeep_bind (hC.head _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_putHotV _ _
  · exact kExtKeep_bind (kExtKeep_putHotV _ _) (fun _ => hC.keepHead _ _)

theorem kExtKeep_rHot (hC : FnsKeepX P.C) (s : MS) (mI : Nat) : KExtKeep (rHot P s mI) := by
  unfold rHot
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  dsimp only
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_ite (kExtKeep_pure _) ?_
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    refine kExtKeep_ite (kExtKeep_bind (kExtKeep_putHot _ _) (fun _ => kExtKeep_pure _)) ?_
    refine kExtKeep_ite (kExtKeep_bind (kExtKeep_putHotV _ _) (fun _ => kExtKeep_pure _)) ?_
    exact kExtKeep_ite (kExtKeep_bind (kExtKeep_rHotMake hC _ _ _) (fun _ => kExtKeep_pure _)) (kExtKeep_rHotHit _ _ _)
  · exact kExtKeep_pure _

theorem kExtKeep_rRecY (hC : FnsKeepX P.C) (s : MS) (c us : H) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    KExtKeep (rRecY P s c us cv mI rP isK rules) := by
  unfold rRecY
  refine kExtKeep_bind (hC.force _ _) (fun q => ?_)
  refine kExtKeep_bind (hC.iota _ _ _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_rRecOld hC _ _ _ _ _
  · exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_rRecOld hC _ _ _ _ _) (kExtKeep_rFire _ _ _ _ _ _))

theorem kExtKeep_rRec (hC : FnsKeepX P.C) (s : MS) (c us : H) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    KExtKeep (rRec P s c us cv mI rP isK rules) := by
  unfold rRec
  refine kExtKeep_bind (kExtKeep_lsLen _) (fun _ => ?_)
  refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) ?_)
  refine kExtKeep_bind (kExtKeep_rHot hC _ _) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_rRecY hC _ _ _ _ _ _ _ _

theorem kExtKeep_rClink (hC : FnsKeepX P.C) (s : MS) : KExtKeep (rClinkF2 P s) := by
  unfold rClinkF2
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_linkC _ _) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_rDefn hC _ _ _ _
    · exact kExtKeep_pure _
    · exact kExtKeep_ite (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _)) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))
    · exact kExtKeep_pure _
  · exact kExtKeep_throw _

theorem kExtKeep_rRecr (hC : FnsKeepX P.C) (s : MS) : KExtKeep (rRecr P s) := by
  unfold rRecr
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_linkC _ _) (fun o => ?_)
    split
    · exact kExtKeep_rRec hC _ _ _ _ _ _ _ _
    · exact kExtKeep_throw _
  · exact kExtKeep_throw _

theorem kExtKeep_lamStep (next : Lab) (s : MS) {no full : MS → RM Next} (h1 : ∀ s, KExtKeep (no s)) (h2 : ∀ s, KExtKeep (full s)) :
    KExtKeep (lamStep next s no full) := by
  unfold lamStep
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  refine kExtKeep_ite (h1 _) ?_
  refine kExtKeep_bind (kExtKeep_peelTo _ _ _) (fun q => ?_)
  exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (h2 _) (kExtKeep_pure _))

theorem kExtKeep_rLam (s : MS) : KExtKeep (rLam s) := by
  unfold rLam
  exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_lamStep _ _ (fun _ => kExtKeep_pure _) (fun _ => kExtKeep_pure _)))

theorem kExtKeep_rLlam (hC : FnsKeepX P.C) (s : MS) : KExtKeep (rLlam P s) := by
  unfold rLlam
  exact kExtKeep_ite (kExtKeep_rLconv hC s) (kExtKeep_ite (kExtKeep_rLconv hC s)
    (kExtKeep_lamStep _ _ (fun s => kExtKeep_rLconv hC s) (fun _ => kExtKeep_bind (hC.lv _ _) (fun _ => kExtKeep_pure _))))

theorem kExtKeep_rLet (s : MS) (v b : H) : KExtKeep (rLet s v b) := by
  unfold rLet
  exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_pure _)))

theorem kExtKeep_rLlet (hC : FnsKeepX P.C) (s : MS) (v b : H) : KExtKeep (rLlet P s v b) := by
  unfold rLlet
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => ?_)
  exact kExtKeep_ite (kExtKeep_rLconv hC s) (kExtKeep_bind (kExtKeep_hasLPM _) (fun _ => kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_pure _)))

theorem kExtKeep_ctorField (fe : EnvV) (S : H) (i : Nat) (c us : H) (n : Nat) : KExtKeep (ctorField fe S i c us n) := by
  unfold ctorField
  refine kExtKeep_bind (kExtKeep_linkC _ _) (fun o₁ => ?_)
  refine kExtKeep_bind (kExtKeep_linkC _ _) (fun o₂ => ?_)
  refine kExtKeep_bind (kExtKeep_linkT _ _) (fun o₃ => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_lsLen _) (fun _ => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
    exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _)
  · exact kExtKeep_pure _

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

theorem kExtKeep_followVar {P : WmP} (hC : FnsKeepX P.C) (s₀ : H) (e₀ : Nat) : ∀ (A : Area) (x : H) (e : Nat), KExtKeep (followVar P A s₀ e₀ x e) := by
  refine followVar.fixpoint_induct P s₀ e₀ (fun f => ∀ (A : Area) (x : H) (e : Nat), KExtKeep (f A x e)) (admissible_keeps3 _) ?_
  intro f ih A x e
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite ?_ (ih _ _ _)))
    exact kExtKeep_bind (hC.lv _ _) (fun _ => ih _ _ _)
  · exact kExtKeep_pure _

/-! ## Projections, constructors, frames -/

section Frames

variable (Lm : Lim2) {P : WmP}

theorem kExtKeep_rPkAns (s : MS) (v : H) : KExtKeep (rPkAns s v) := by
  unfold rPkAns
  exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_rEnter _))

theorem kExtKeep_rOpenRest (hC : FnsKeepX P.C) (s : MS) (S : H) (i : Nat) (y : H) (e : Nat) : KExtKeep (rOpenRest P s S i y e) := by
  unfold rOpenRest
  dsimp only
  have hb : KExtKeep (P.C.inst s.A s.t s.e >>= fun p => (pure (Lab.pk, { s with A := p.2, t := p.1 }) : RM Next)) :=
    kExtKeep_bind (hC.inst _ _ _) (fun _ => kExtKeep_pure _)
  refine kExtKeep_bind (kExtKeep_appFn _) (fun _ => ?_)
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgs _)) (fun args => ?_)
    refine kExtKeep_bind (kExtKeep_ctorField _ _ _ _ _ _) (fun o => ?_)
    split
    · refine kExtKeep_ite (kExtKeep_pure _) ?_
      split
      · exact kExtKeep_pure _
      · exact kExtKeep_throw _
    · exact hb
  · exact hb

theorem kExtKeep_rProjOpen (hC : FnsKeepX P.C) (s : MS) (S : H) (i : Nat) (x : H) : KExtKeep (rProjOpenF2 P s S i x) := by
  unfold rProjOpenF2
  refine kExtKeep_bind (kExtKeep_followVar hC _ _ _ _ _) (fun q => ?_)
  dsimp only
  split
  · refine kExtKeep_bind (kExtKeep_mkProjH _ _ _) (fun t => ?_)
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)) (fun o => ?_)
    split
    · exact kExtKeep_rPkAns _ _
    · exact kExtKeep_rOpenRest hC _ _ _ _ _
  · exact kExtKeep_rOpenRest hC _ _ _ _ _

theorem kExtKeep_pkHead (x : H) : KExtKeep (pkHead x) := by
  unfold pkHead
  refine kExtKeep_bind (kExtKeep_appFn _) (fun h => ?_)
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_bind (kExtKeep_keptVal _) (fun _ => kExtKeep_pure _)
  · exact kExtKeep_pure _

theorem kExtKeep_rPk (hC : FnsKeepX P.C) (hK : KnotKeepsX P.k) (s : MS) : KExtKeep (rPk P s) := by
  unfold rPk
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)) (fun o => ?_)
    split
    · exact kExtKeep_rPkAns _ _
    · have ho : KExtKeep (P.k.whnfCore false P.d s.t >>= fun v => rPkAns s v) := kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => kExtKeep_rPkAns _ _)
      refine kExtKeep_bind (kExtKeep_pkHead _) (fun _ => ?_)
      refine kExtKeep_ite ?_ ho
      exact kExtKeep_bind (hC.seenBy _ _) (fun _ => kExtKeep_ite ho (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _)))
  · exact kExtKeep_throw _

theorem kExtKeep_frameK (s : MS) : KExtKeep (frameK s) := by
  unfold frameK
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · exact kExtKeep_pure _
  · exact kExtKeep_throw _

theorem kExtKeep_rFrBuilt (hK : KnotKeepsX P.k) (s : MS) (v : H) : KExtKeep (rFrBuiltF2 Lm P s v) := by
  unfold rFrBuiltF2
  refine kExtKeep_bind (hK.whnfCore _ _ _) (fun r => ?_)
  exact kExtKeep_bind (Knot.kExtKeep_putUM _ _ _ _ _ _) (fun _ => kExtKeep_rEnter _)

theorem kExtKeep_rFrField (hC : FnsKeepX P.C) (hK : KnotKeepsX P.k) (s : MS) (j : Nat) : KExtKeep (rFrFieldF2 Lm P s j) := by
  unfold rFrFieldF2
  refine kExtKeep_ite (kExtKeep_rFrBuilt Lm hK _ _) (kExtKeep_ite (kExtKeep_rFrBuilt Lm hK _ _) ?_)
  refine kExtKeep_bind (kExtKeep_of_stateSame kStateSame_get) (fun _ => ?_)
  exact kExtKeep_ite (kExtKeep_bind (hC.force _ _) (fun _ => kExtKeep_rFrBuilt Lm hK _ _)) (kExtKeep_pure _)

theorem kExtKeep_rCtor (hC : FnsKeepX P.C) (hK : KnotKeepsX P.k) (s : MS) : KExtKeep (rCtorF2 Lm P s) := by
  unfold rCtorF2
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  split
  · refine kExtKeep_bind (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (kExtKeep_frameK _) (fun _ => kExtKeep_pure _))) (fun q => ?_)
    refine kExtKeep_bind (kExtKeep_ctorField _ _ _ _ _ _) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_ite (kExtKeep_bind (hC.force _ _) (fun _ => kExtKeep_pure _)) (kExtKeep_rFrField Lm hC hK _ _)
  · exact kExtKeep_throw _

theorem kExtKeep_rFrRes (s : MS) (r : Option H) : KExtKeep (rFrResF2 Lm P s r) := by
  unfold rFrResF2
  dsimp only
  split
  · exact kExtKeep_rEnter _
  · exact kExtKeep_bind (Knot.kExtKeep_putUM _ _ _ _ _ _) (fun _ => kExtKeep_pure _)

theorem kExtKeep_rFrStop (s : MS) : KExtKeep (rFrStopF2 Lm P s) := by
  unfold rFrStopF2
  refine kExtKeep_bind (kExtKeep_frameK _) (fun q => ?_)
  refine kExtKeep_bind (Knot.kExtKeep_putUM _ _ _ _ _ _) (fun _ => ?_)
  exact kExtKeep_bind (M3a.kExtKeep_reduceProjCoreH _ _ _ _) (fun _ => kExtKeep_rFrRes Lm _ _)

/-! ## The ends, and one step -/

theorem kExtKeep_rGive (hC : FnsKeepX P.C) (s : MS) : KExtKeep (rGiveF2 P s) := by
  unfold rGiveF2
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  exact kExtKeep_bind (hC.force _ _) (fun _ => kExtKeep_bind (M3c.kExtKeep_Red_mkApp _ _) (fun _ => kExtKeep_pure _))

theorem kExtKeep_rOld (hK : KnotKeepsX P.k) (s : MS) : KExtKeep (rOldF2 P s) := by
  unfold rOldF2
  refine kExtKeep_ite (kExtKeep_throw _) ?_
  refine kExtKeep_bind kExtKeep_giveM (fun _ => ?_)
  refine kExtKeep_bind (hK.whnfCore _ _ _) (fun e₁ => ?_)
  refine kExtKeep_bind (M3c.kExtKeep_reduceNatH hK _ _ _) (fun o => ?_)
  split
  · exact kExtKeep_bind kExtKeep_takeM fun _ => kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_isLitH _)) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))
  · refine kExtKeep_bind (kExtKeep_asks (M3c.kExtKeep_unfoldDefinitionH _ PropPW.kExtKeep_instLevelParamsH _)) (fun o => ?_)
    split
    · exact kExtKeep_bind kExtKeep_takeM fun _ => kExtKeep_pure _
    · exact kExtKeep_bind kExtKeep_takeM fun _ => kExtKeep_pure _

/-- **One step of the machine.** -/
theorem kExtKeep_wmStep (hC : FnsKeepX P.C) (hK : KnotKeepsX P.k) (l : Lab) (s : MS) : KExtKeep (wmStepF2 Lm P l s) := by
  unfold wmStepF2
  cases l with
  | round => exact kExtKeep_ite (kExtKeep_throw _) (kExtKeep_pure _)
  | disp =>
    refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
    split
    · exact kExtKeep_rApp hC _ _ _
    · exact kExtKeep_rConst hC hK _ _
    · exact kExtKeep_rLam _
    · refine kExtKeep_ite (kExtKeep_pure _) ?_
      exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_rProjOpen hC _ _ _ _))
    · exact kExtKeep_rBvar _ _
    · exact kExtKeep_rLet _ _ _
    · exact kExtKeep_pure _
  | ldisp =>
    refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
    split
    · exact kExtKeep_rLapp hC _ _ _
    · exact kExtKeep_rLlam hC _
    · exact kExtKeep_rBvar _ _
    · exact kExtKeep_rLlet hC _ _ _
    · exact kExtKeep_rLconv hC _
  | clink => exact kExtKeep_rClink hC _
  | lim => exact kExtKeep_rLim hC _
  | recr => exact kExtKeep_rRecr hC _
  | ctor => exact kExtKeep_rCtor Lm hC hK _
  | pk => exact kExtKeep_rPk hC hK _
  | halt => exact kExtKeep_bind (hC.inst _ _ _) (fun _ => kExtKeep_pure _)
  | stopT =>
    refine kExtKeep_bind (kExtKeep_rGive hC _) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _)
  | hand => exact kExtKeep_bind (hC.inst _ _ _) (fun _ => kExtKeep_pure _)
  | handT =>
    refine kExtKeep_bind (kExtKeep_rGive hC _) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · exact kExtKeep_ite (kExtKeep_bind kExtKeep_giveAM fun _ => kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => kExtKeep_bind kExtKeep_takeAM fun _ => kExtKeep_pure _)) (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))
  | old => exact kExtKeep_rOld hK _
  | again => exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) (kExtKeep_pure _))
  | frStop => exact kExtKeep_rFrStop Lm _
  | frHand => exact kExtKeep_throw _
  | ret _ => exact kExtKeep_throw _

end Frames

/-! ## The runs -/

theorem kExtKeep_wmLoop_wmProjH (Lm : Lim2) :
    (∀ P : WmP, FnsKeepX P.C → KnotKeepsX P.k → ∀ (l : Lab) (s : MS), KExtKeep (wmLoopF2 Lm P l s)) ∧
    (∀ P : WmP, FnsKeepX P.C → KnotKeepsX P.k → ∀ (pe S : H) (i : Nat), KExtKeep (wmProjHF2 Lm P pe S i)) := by
  delta wmLoopF2 wmProjHF2 wmLoop.mutualF2
  refine Lean.Order.fix_induct _ (fun x : (WmP → Lab → MS → RM (H × Bool)) ×' (WmP → H → H → Nat → RM (Option H)) =>
    (∀ P : WmP, FnsKeepX P.C → KnotKeepsX P.k → ∀ (l : Lab) (s : MS), KExtKeep (x.1 P l s)) ∧
    (∀ P : WmP, FnsKeepX P.C → KnotKeepsX P.k → ∀ (pe S : H) (i : Nat), KExtKeep (x.2 P pe S i))) ?_ ?_
  · refine Lean.Order.admissible_and _ _
      (Lean.Order.admissible_pprod_fst (fun f : WmP → Lab → MS → RM (H × Bool) =>
        ∀ P : WmP, FnsKeepX P.C → KnotKeepsX P.k → ∀ (l : Lab) (s : MS), KExtKeep (f P l s)) ?_)
      (Lean.Order.admissible_pprod_snd (fun g : WmP → H → H → Nat → RM (Option H) =>
        ∀ P : WmP, FnsKeepX P.C → KnotKeepsX P.k → ∀ (pe S : H) (i : Nat), KExtKeep (g P pe S i)) ?_)
    · exact Lean.Order.admissible_pi_apply (P := fun (P : WmP) (f : Lab → MS → RM (H × Bool)) => FnsKeepX P.C → KnotKeepsX P.k → ∀ (l : Lab) (s : MS), KExtKeep (f l s))
        (fun P => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ => admissible_keeps2 _)))
    · exact Lean.Order.admissible_pi_apply (P := fun (P : WmP) (g : H → H → Nat → RM (Option H)) => FnsKeepX P.C → KnotKeepsX P.k → ∀ (pe S : H) (i : Nat), KExtKeep (g pe S i))
        (fun P => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ => admissible_keeps3 _)))
  · rintro ⟨f, g⟩ ⟨hf, hg⟩
    dsimp only at hf hg
    refine ⟨fun P hC hK l s => ?_, fun P hC hK pe S i => ?_⟩
    · have hs : ∀ l : Lab, KExtKeep (wmStepF2 Lm P l s >>= fun q => f P q.1 q.2) :=
        fun l => kExtKeep_bind (kExtKeep_wmStep Lm hC hK l s) (fun q => hf P hC hK q.1 q.2)
      cases l with
      | ret b => exact kExtKeep_pure _
      | frHand =>
        refine kExtKeep_bind (kExtKeep_frameK _) (fun q => ?_)
        refine kExtKeep_bind (hg P hC hK _ _ _) (fun r => ?_)
        exact kExtKeep_bind (kExtKeep_rFrRes Lm _ _) (fun q => hf P hC hK q.1 q.2)
      | _ => exact hs _
    · have old : KExtKeep (P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w) :=
        kExtKeep_bind (hK.whnf _ _) (fun _ => M3a.kExtKeep_reduceProjCoreH _ _ _ _)
      have go : KExtKeep (do
          if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
          if !(← P.C.enter) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
          let (v, b) ← f { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
          P.C.leave
          if b then pure (some v) else do
            putUMF2 Lm P.fe P.eager .whnf pe v
            reduceProjCoreHF2 P.fe S i v) := by
        refine kExtKeep_bind (hC.seenBy _ _) (fun _ => kExtKeep_ite old ?_)
        refine kExtKeep_bind hC.enter (fun _ => kExtKeep_ite old ?_)
        refine kExtKeep_bind (hf { P with want := true, sn := S, i := i } hC hK _ _) (fun q => ?_)
        refine kExtKeep_bind hC.leave (fun _ => ?_)
        exact kExtKeep_ite (kExtKeep_pure _) (kExtKeep_bind (Knot.kExtKeep_putUM _ _ _ _ _ _) (fun _ => M3a.kExtKeep_reduceProjCoreH _ _ _ _))
      have hd : ∀ h : H, KExtKeep (do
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
        refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
        split
        · refine kExtKeep_bind (kExtKeep_keptVal _) (fun _ => kExtKeep_ite go ?_)
          refine kExtKeep_bind (ConLecheX86.Hand.F2.Prove.F11.ExtKeep.ProjOne.kExtKeep_projLazyOH _ hC.lr _ _ _ _ _) (fun o => ?_)
          split
          · exact kExtKeep_pure _
          · exact go
        · exact go
      dsimp only
      refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_probeU _ _ _ _)) (fun o => ?_)
      split
      · exact M3a.kExtKeep_reduceProjCoreH _ _ _ _
      · refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite old ?_)
        refine kExtKeep_bind (kExtKeep_appFn _) (fun h => ?_)
        refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
        cases v with
        | proj _ _ _ => exact go
        | const _ _ => exact hd h
        | app _ _ => exact hd h
        | _ => exact old

section Runs

variable (Lm : Lim2) {P : WmP} (hC : FnsKeepX P.C) (hK : KnotKeepsX P.k)
include hC hK

/-- **The run from a label on.** -/
theorem kExtKeep_wmLoop (l : Lab) (s : MS) : KExtKeep (wmLoopF2 Lm P l s) := (kExtKeep_wmLoop_wmProjH Lm).1 P hC hK l s

/-- **`wm_proj`.** -/
theorem kExtKeep_wmProjH (pe S : H) (i : Nat) : KExtKeep (wmProjHF2 Lm P pe S i) := (kExtKeep_wmLoop_wmProjH Lm).2 P hC hK pe S i

theorem kExtKeep_wmRunG (A : Area) (t : H) : KExtKeep (wmRunGF2 Lm P A t) := by
  unfold wmRunGF2
  refine kExtKeep_bind hC.enter (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
  exact kExtKeep_bind (kExtKeep_wmLoop Lm hC hK _ _) (fun _ => kExtKeep_bind hC.leave (fun _ => kExtKeep_pure _))

/-- **`wm_run`.** -/
theorem kExtKeep_wmRunH (t : H) : KExtKeep (wmRunHF2 Lm P t) := by
  unfold wmRunHF2; exact kExtKeep_wmRunG Lm hC hK _ _

theorem kExtKeep_wmCoreG (A : Area) (b L : H) (args : List H) (i : Nat) : KExtKeep (wmCoreGF2 Lm P A b L args i) := by
  unfold wmCoreGF2
  refine kExtKeep_ite (kExtKeep_pure _) ?_
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
  refine kExtKeep_bind hC.enter (fun _ => kExtKeep_ite (kExtKeep_pure _) ?_)
  exact kExtKeep_bind (kExtKeep_wmLoop Lm hC hK _ _) (fun _ => kExtKeep_bind hC.leave (fun _ => kExtKeep_pure _))

/-- **`wm_core`.** -/
theorem kExtKeep_wmCoreH (b L : H) (args : List H) (i : Nat) : KExtKeep (wmCoreHF2 Lm P b L args i) := by
  unfold wmCoreHF2; exact kExtKeep_wmCoreG Lm hC hK _ _ _ _ _

end Runs

/-! ## The bodies -/

section Bodies

variable (Lm : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) {K : KnotH} (hC : FnsKeepX (C fe eager K)) (hK : KnotKeepsX K)
include hC hK

/-- **`whnf`'s body.** -/
theorem kExtKeep_whnfBodyW (d : Nat) (e : H) : KExtKeep (whnfBodyWF2 Lm C fe eager K d e) := by
  unfold whnfBodyWF2
  have hl : ∀ n, KExtKeep (whnfLoopFHF2 K fe d n e) := fun n => kExtKeep_whnfLoopFH hK fe PropPW.kExtKeep_instLevelParamsH d n e
  refine kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite ?_ (hl _))
  refine kExtKeep_bind (kExtKeep_wmRunH Lm (P := wmPm C fe eager K d) hC hK e) (fun o => ?_)
  split
  · exact kExtKeep_pure _
  · exact hl _

theorem kExtKeep_whnfCoreStepW (d : Nat) (cheap : Bool) (h e : H) : KExtKeep (whnfCoreStepWF2 Lm C fe eager K d cheap h e) := by
  unfold whnfCoreStepWF2
  refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
  cases v with
  | app _ _ =>
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_isStuckHead _)) (fun _ => ?_)
    refine kExtKeep_ite (WhnfCore.kExtKeep_whnfStuckH hK _ _ _ _ _) ?_
    refine kExtKeep_bind (kExtKeep_of_stateSame (kStateSame_Red_appArgsArr _)) (fun _ => ?_)
    exact kExtKeep_bind (hK.whnfCore _ _ _) (fun _ => WhnfCore.kExtKeep_whnfAppH hK _ _ _ _ _ _ _)
  | proj sn i pe =>
    refine kExtKeep_bind (kExtKeep_ite (kExtKeep_pure _) (kExtKeep_wmProjH Lm (P := wmPm C fe eager K d) hC hK _ _ _)) (fun o => ?_)
    split
    · exact kExtKeep_pure _
    · have hc : ∀ c : H, KExtKeep (reduceProjCoreHF2 fe sn i c >>= fun o => match o with
          | some m' => (pure (.cont m') : RM WhnfStepH)
          | none => pure (.done e)) :=
        fun c => kExtKeep_bind (M3a.kExtKeep_reduceProjCoreH _ _ _ _) (fun o => by split <;> exact kExtKeep_pure _)
      exact kExtKeep_ite (kExtKeep_bind (hK.whnfCore _ _ _) hc) (kExtKeep_bind (hK.whnf _ _) hc)
  | letE _ _ _ => exact kExtKeep_bind (kExtKeep_asks (M3c.kExtKeep_Red_inst1 _ _ _)) (fun _ => kExtKeep_pure _)
  | bvar _ => exact kExtKeep_throw _
  | _ => exact kExtKeep_pure _

/-- The head machine for the rest of a cheap question. -/
theorem kExtKeep_coreAgainH (d : Nat) (e : H) : KExtKeep (coreAgainHF2 Lm C fe eager K d e) := by
  unfold coreAgainHF2
  exact kExtKeep_bind (kExtKeep_lbrM _) (fun _ => kExtKeep_ite (kExtKeep_wmCoreH Lm (P := wmPt C fe eager K d) hC hK _ _ _ _) (kExtKeep_pure _))

theorem kExtKeep_whnfCoreLoopW (d : Nat) (cheap : Bool) : ∀ (n r : Nat) (pend : List H) (e : H), KExtKeep (whnfCoreLoopWF2 Lm C fe eager K d cheap n r pend e) := by
  intro n
  induction n with
  | zero => intro r pend e; exact kExtKeep_throw _
  | succ n ih =>
    intro rl pend e
    show KExtKeep (do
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
    refine kExtKeep_bind (kExtKeep_view _) (fun v => ?_)
    refine kExtKeep_ite (kExtKeep_bind (Knot.kExtKeep_storeChainFH _ _ _ _ _ _ _) (fun _ => kExtKeep_pure _)) ?_
    refine kExtKeep_bind (kExtKeep_appFn _) (fun h => ?_)
    refine kExtKeep_bind (kExtKeep_view _) (fun hv => ?_)
    refine kExtKeep_bind (kExtKeep_ite (kExtKeep_of_stateSame (kStateSame_whnfCoreLookupH _ _ _ _)) (kExtKeep_pure _)) (fun o => ?_)
    split
    · exact kExtKeep_bind (Knot.kExtKeep_storeChainFH _ _ _ _ _ _ _) (fun _ => kExtKeep_pure _)
    · refine kExtKeep_bind (kExtKeep_whnfCoreStepW Lm C fe eager hC hK _ _ _ _) (fun r => ?_)
      split
      · exact kExtKeep_bind (Knot.kExtKeep_storeChainFH _ _ _ _ _ _ _) (fun _ => kExtKeep_pure _)
      · refine kExtKeep_ite (kExtKeep_ite (kExtKeep_bind (kExtKeep_coreAgainH Lm C fe eager hC hK _ _) (fun o => ?_)) (ih _ _ _)) (ih _ _ _)
        split
        · exact kExtKeep_pure _
        · exact ih _ _ _

/-- **`whnfCore`'s body.** -/
theorem kExtKeep_whnfCoreBodyW (cheap : Bool) (d : Nat) (e : H) : KExtKeep (whnfCoreBodyWF2 Lm C fe eager K cheap d e) := by
  unfold whnfCoreBodyWF2
  exact kExtKeep_bind (kExtKeep_view _) (fun _ => kExtKeep_whnfCoreLoopW Lm C fe eager hC hK d cheap _ _ [] e)

end Bodies

/-! ## The knot -/

section Knot

variable (Lm : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) {lr : EnvV → H → H → Array H → RM H}
  (hC : ∀ eager K, KnotKeepsX K → FnsKeepX (C fe eager K)) (hlr : ∀ L t args, KExtKeep (lr fe L t args))
  {F : RawFns} (hF : Infer.RawKeepX F)
include hC hlr hF

theorem bodiesKeepX_headBodies : BodiesKeepX (headBodiesF2 Lm C fe F (defeqBodyWF2 Lm C lr fe)) where
  whnfCore := fun e _ hK c d i => kExtKeep_whnfCoreBodyW Lm C fe e (hC e _ hK) hK c d i
  whnf := fun e _ hK d i => kExtKeep_whnfBodyW Lm C fe e (hC e _ hK) hK d i
  infer := fun e _ hK d i => Infer.kExtKeep_inferBodyRH Lm hF fe PropPW.kExtKeep_instLevelParamsH e hK d i
  inferIO := (Bodies.bodiesKeepX_m3BodiesU5 Lm fe).inferIO
  defeq := fun e K hK d a b => kExtKeep_movedH fe e d a b (kExtKeep_defeqBodyW Lm hK C fe e
    (fun d lim t L args i => kExtKeep_wmCoreH Lm (P := wmPc C fe e K d lim) (hC e K hK) hK t L args i) hlr (hC e K hK).askRaw d a b)
  inferW := (Bodies.bodiesKeepX_m3BodiesU5 Lm fe).inferW

/-- **The knot of these bodies**, at every level and in both towers. -/
theorem knotKeepsX_headBodies (f : Nat) (e : Bool) : KnotKeepsX (knotHF2 Lm fe (headBodiesF2 Lm C fe F (defeqBodyWF2 Lm C lr fe)) f e) :=
  Knot.knotH_keepsX Lm fe (bodiesKeepX_headBodies Lm C fe hC hlr hF) f e

end Knot

end ConLecheX86.F2.Prove.F11.ExtKeep.Defeq

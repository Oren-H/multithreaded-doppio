import ConLecheX86.F2.Prove.F11.Strict.Moved
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Prove.F11.Strict.Record
import ConLecheX86.F2.Prove.F11.Strict.Walks
import ConLecheX86.F2.Prove.F11.Strict.HeadTyRaw
import ConLecheX86.F2.Prove.F11.Strict.ProjOne

set_option autoImplicit false

open ConLecheX86.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict ConLecheX86.F2.Prove.F11.Strict.Knot ConLecheX86.F2.Prove.F11.Strict.Walks
open ConLecheX86.Prove.F11.EnvKeepRead (DeclFlags)
open ConLecheX86.Prove.F11.OpenRun (bind_run)
open ConLecheX86.F2.Prove.F11.EnvKeepRead (intern_flags2 internC2_declFlags)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F11.Strict.M3c
open ConLecheX86.Model ConLecheX86.Model.M3c
open ConLecheX86.F2.Prove.F11.Strict.Infer
open ConLecheX86.F2.Prove.F11.Strict.M3a
open ConLecheX86.F2.Prove.F11.Strict.M3aShared
open ConLecheX86.F2.Prove.F11.Strict.PropPW
open ConLecheX86.F2.Prove.F11.Strict.Iota
open ConLecheX86.F2.Prove.F11.Strict.WhnfCore

namespace ConLecheX86.F2.Prove.F11.Strict.Defeq

variable {dd : Nat}

open ConLecheX86.F2.Prove.F11.Strict.Defeq
open ConLecheX86.Link.Head ConLecheX86.Model.WhnfCoreH ConLecheX86.Hand.Model.ProjLazy

/-- **What the routines beside the knot's must give**: each has the law, at every depth or at the one it is given. -/
structure StFns (C : WmFns) : Prop where
  force : ∀ {dp : Nat} A i, St dp (C.force A i)
  inst : ∀ {dp : Nat} A t e, St dp (C.inst A t e)
  lv : ∀ {dp : Nat} t L, St dp (C.lv t L)
  lr : ∀ {dp : Nat} L t args, St dp (C.lr L t args)
  iota : ∀ d c us ci x, St d (C.iota d c us ci x)
  iotaRec : ∀ d c us ci args, St d (C.iotaRec d c us ci args)
  seenBy : ∀ {dp : Nat} h n, St dp (C.seenBy h n)
  askRaw : ∀ {dp : Nat} h, St dp (C.askRaw h)
  enter : ∀ {dp : Nat}, St dp C.enter
  leave : ∀ {dp : Nat}, St dp C.leave
  head : ∀ p d k, St d (C.head p d k)
  apps : ∀ {dp : Nat} f xs, St dp (C.apps f xs)
  keepHead : ∀ {dp : Nat} p q, St dp (C.keepHead p q)

theorem st_linkT (fe : EnvV) (n : H) : St dd (linkT fe n) := by
  unfold linkT; exact st_get_pure (fun _ => rfl)

theorem st_keptVal (c : H) : St dd (keptVal c) := by
  unfold keptVal; exact st_probeConstVal _

theorem st_view (t : H) : St dd (Red.view t) := rd_Red_view t

theorem st_appFn (t : H) : St dd (Red.appFn t) := rd_Red_appFn t

theorem st_lsLen (us : H) : St dd (Red.lsLen us) := rd_Red_lsLen us

section Steps

variable {P : WmP}

theorem st_rEnter (s : MS) : St dd (rEnter s) := by
  unfold rEnter
  exact st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_pure _))

theorem st_rLconv (hC : StFns P.C) (s : MS) : St P.d (rLconv P s) := by
  unfold rLconv
  exact st_bind (hC.lv _ _) (fun _ => st_pure _)

theorem st_rApp (hC : StFns P.C) (s : MS) (f x : H) : St P.d (rApp P s f x) := by
  unfold rApp
  refine st_ite (st_pure _) ?_
  refine st_bind (st_lbrM _) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (st_view _) (fun v => ?_)
  split
  · exact st_pure _
  · exact st_ite (st_pure _) (st_bind (hC.inst _ _ _) (fun _ => st_pure _))

theorem st_rLapp (hC : StFns P.C) (s : MS) (f x : H) : St P.d (rLapp P s f x) := by
  unfold rLapp
  refine st_ite (st_rLconv hC s) ?_
  have hw : ∀ L : H, St P.d (if s.A.room then
      (pure (Lab.ldisp, { s with A := (s.A.newRec x s.e L).setRec (s.a - 1) s.A.nx, a := s.a - 1, t := f }) : RM Next) else rLconv P s) :=
    fun _ => st_ite (st_pure _) (st_rLconv hC s)
  refine st_bind (st_hasLPM _) (fun _ => ?_)
  refine st_ite (hw _) ?_
  refine st_bind (st_lbrM _) (fun _ => ?_)
  refine st_ite (st_pure _) ?_
  refine st_bind (st_view _) (fun v => ?_)
  split
  · exact st_pure _
  · exact hw _

theorem st_rBvar (s : MS) (j : Nat) : St dd (rBvar s j) := by
  unfold rBvar; dsimp only; repeat' split
  all_goals exact st_pure _

theorem st_natTwoH {K : KnotH} (hK : StKnot K) (fe : EnvV) (depth : Nat) (c a b : H) : St depth (natTwoHF2 K fe depth c a b) := by
  unfold natTwoHF2
  refine st_bind (rd_viewE c) (fun v => ?_)
  split
  · refine st_bind (rd_levelsNilQH _) (fun _ => ?_)
    refine st_ite (st_pure _) ?_
    split
    · refine st_bind (hK.whnf _ _) (fun w₁ => ?_)
      refine st_bind (M3c.st_rawNatLitH fe w₁) (fun o₁ => ?_)
      split
      · refine st_bind (hK.whnf _ _) (fun w₂ => ?_)
        refine st_bind (M3c.st_rawNatLitH fe w₂) (fun o₂ => ?_)
        split
        · refine st_bind (rd_maxNatSizeH) (fun m => ?_)
          split
          · exact st_failE _
          · split
            · dsimp only
              split
              · exact st_failE _
              · exact st_bind (st_ite (M3c.st_mkNatLitH _) (M3c.st_mkNatLitHMk _)) (fun _ => st_pure _)
            · refine st_bind M3c.st_lsNil (fun u => ?_)
              exact st_bind (M3c.st_mkConstWk fe _ u) (fun _ => st_pure _)
        · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_frameK (s : MS) : St dd (frameK s) := by
  unfold frameK
  refine st_bind (st_view _) (fun v => ?_)
  split
  · exact st_pure _
  · exact st_throw _

theorem st_rKept (s : MS) (v : H) : St dd (rKept s v) := by
  unfold rKept
  exact st_ite (st_pure _) (st_pure _)

theorem st_putAsk (i : Nat) (q : AskSlot) : St dd (putAsk i q) :=
  st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The question for the states met before reads the store and the table; it writes the table alone. -/
theorem st_rAsk (s : MS) (v : H) : St dd (rAsk P s v) := by
  unfold rAsk
  refine st_get_bind (fun _ => rfl) (fun σ => ?_)
  dsimp only
  split
  · exact st_rKept _ _
  · refine st_ite (st_rKept _ _) ?_
    refine st_bind ?_ (fun e => st_ite (st_rKept _ _) (st_ite (st_rKept _ _) ?_))
    · unfold askTerm
      exact st_ite (st_pure _) (st_bind (st_frameK _) (fun _ => st_pure _))
    · unfold rAskAt
      dsimp only
      have new : ∀ (i : Nat) (q : AskSlot) (s' : MS), St dd (putAsk i q >>= fun _ => rKept s' v) := fun i q s' => st_bind (st_putAsk i q) (fun _ => st_rKept _ _)
      refine st_get_bind (fun _ => rfl) (fun σ' => ?_)
      split
      · exact new _ _ _
      · refine st_ite (st_ite (st_rKept _ _) (st_bind (st_askGot (st_probeU _ _ _ _)) (fun o => ?_))) (new _ _ _)
        split
        · exact st_pure _
        · exact new _ _ _

theorem st_rCval (s : MS) (n : H) : St dd (rCval P s n) := by
  unfold rCval
  refine st_bind (st_keptVal _) (fun o => ?_)
  split
  · exact st_pure _
  · refine st_bind (st_linkC _ _) (fun _ => ?_)
    refine st_ite (st_pure _) ?_
    refine st_bind (st_lbrM _) (fun _ => ?_)
    exact st_ite (st_pure _) (st_ite (st_rAsk _ _) (st_rKept _ _))

/-- The room given back and taken again. -/
theorem st_giveM {dp : Nat} : St dp giveM := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem st_giveAM {dp : Nat} : St dp giveAM := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem st_takeAM {dp : Nat} : St dp takeAM := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem st_takeM {dp : Nat} : St dp takeM := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem st_rNat (hC : StFns P.C) (hK : StKnot P.k) (s : MS) (q : Nat) : St P.d (rNatF2 P s q) := by
  unfold rNatF2
  refine st_ite (st_pure _) (st_ite (st_pure _) (st_ite (st_pure _) (st_ite (st_pure _) ?_)))
  refine st_bind (hC.force _ _) (fun x => ?_)
  refine st_bind (hC.force _ _) (fun y => ?_)
  refine st_bind st_giveM (fun _ => ?_)
  refine st_bind (st_natTwoH hK _ _ _ _ _) (fun o => ?_)
  refine st_bind st_takeM (fun _ => ?_)
  split
  · exact st_pure _
  · exact st_bind (rd_isLitH _) (fun _ => st_ite (st_pure _) (st_pure _))

theorem st_rConst (hC : StFns P.C) (hK : StKnot P.k) (s : MS) (n : H) : St P.d (rConstF2 P s n) := by
  unfold rConstF2
  exact st_ite (st_rCval s n) (st_ite (st_pure _) (st_rNat hC hK s _))

theorem st_rDefnV (s : MS) (v : H) : St dd (rDefnV s v) := by
  unfold rDefnV
  exact st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_pure _))

theorem st_rDefnX (hC : StFns P.C) (s : MS) (x : H) : St P.d (rDefnXF2 P s x) := by
  unfold rDefnXF2; dsimp only
  have hc : St P.d (asks (constValHF2 P.fe s.t) >>= fun v => rDefnV s v) :=
    st_bind (st_asks (M3c.st_constValH P.fe PropPW.st_instLevelParamsH s.t)) (fun _ => st_rDefnV s _)
  refine st_bind (st_hasLPM _) (fun _ => ?_)
  refine st_bind (st_lbrM _) (fun _ => ?_)
  exact st_ite (st_bind (hC.askRaw _) (fun _ => st_ite (st_pure _) hc)) hc

theorem st_rDefn (hC : StFns P.C) (s : MS) (us : H) (cv : CValH) (x : H) : St P.d (rDefnF2 P s us cv x) := by
  unfold rDefnF2
  refine st_bind (st_lsLen _) (fun _ => ?_)
  refine st_ite (st_pure _) (st_ite (st_pure _) ?_)
  refine st_bind (st_keptVal _) (fun o => ?_)
  split
  · exact st_rDefnV _ _
  · exact st_rDefnX hC _ _

theorem st_rLim (hC : StFns P.C) (s : MS) : St P.d (rLimF2 P s) := by
  unfold rLimF2
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_ite (st_pure _) (st_ite (st_pure _) (st_ite (st_pure _) ?_))
    refine st_bind (st_linkC _ _) (fun o => ?_)
    split
    · refine st_ite (st_pure _) ?_
      refine st_bind (st_lsLen _) (fun _ => ?_)
      refine st_ite (st_pure _) (st_ite (st_pure _) ?_)
      refine st_bind (st_keptVal _) (fun o => ?_)
      split
      · exact st_rDefnV _ _
      · exact st_rDefnX hC _ _
    · exact st_pure _
  · exact st_throw _

theorem st_putFields : ∀ (n : Nat) (A : Area) (i : Nat) (m : H), St dd (putFields A i m n)
  | 0, _, _, _ => by unfold putFields; exact st_pure _
  | n + 1, A, i, m => by
    unfold putFields
    refine st_bind (st_view _) (fun v => ?_)
    split
    · exact st_putFields n _ _ _
    · exact st_throw _

theorem st_forceAll (hC : StFns P.C) : ∀ (n : Nat) (A : Area) (i : Nat), St P.d (forceAll P A i n)
  | 0, _, _ => by unfold forceAll; exact st_pure _
  | n + 1, A, i => by
    unfold forceAll
    exact st_bind (hC.force _ _) (fun _ => st_bind (st_forceAll hC n _ _) (fun _ => st_pure _))

theorem st_rFire (s : MS) (m p : Nat) (body major : H) (nf : Nat) : St dd (rFire s m p body major nf) := by
  unfold rFire
  refine st_bind (st_lbrM _) (fun _ => ?_)
  exact st_ite (st_pure _) (st_bind (st_putFields _ _ _ _) (fun _ => st_pure _))

theorem st_rRecOld (hC : StFns P.C) (s : MS) (c us : H) (ci : CInfoH) (m : Nat) : St P.d (rRecOld P s c us ci m) := by
  unfold rRecOld
  refine st_bind (st_forceAll hC _ _ _) (fun _ => ?_)
  refine st_bind (hC.iotaRec _ _ _ _ _) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_ite (st_pure _) (st_rEnter _)

/-- The places of the recursors' steps met again. -/
theorem st_putHot (i : Nat) (w : BitVec 64) : St dd (putHot i w) := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem st_putHotV (i v : Nat) : St dd (putHotV i v) := st_modify (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem st_wantGet (eager : Bool) (fe : EnvV) (a : H) : St dd (wantGetH eager fe a) := by
  unfold wantGetH; exact st_get_pure (fun _ => rfl)

theorem st_wantPut1 (eager : Bool) (fe : EnvV) (a W : H) : St dd (wantPut1H eager fe a W) := by
  unfold wantPut1H
  refine st_ite (st_pure _) (st_bind (ConLecheX86.Prove.F11.Strict.st_freshH fe a) (fun _ => ConLecheX86.Prove.F11.Strict.st_pass
    (ConLecheX86.Prove.F11.Strict.Pass.ite (p := fun s => s.store.resBit a = true) (fun _ => Iff.rfl) (ConLecheX86.Prove.F11.Strict.pass_xPut a _) .id)))

theorem st_chainNext (Q : H) : St dd (chainNext P Q) := by
  unfold chainNext
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_bind (st_view _) (fun v => ?_)
    split
    · refine st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_bind (st_view _) (fun v => ?_)))
      split
      · refine st_bind (st_wantGet _ _ _) (fun o => ?_)
        split
        · exact st_pure _
        · refine st_bind (st_view _) (fun v => ?_)
          split
          · refine st_bind (st_view _) (fun v => ?_)
            split
            · exact st_pure _
            · exact st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_pure _))
          · exact st_pure _
      · exact st_pure _
    · exact st_pure _
  · exact st_pure _

theorem st_chainPush (s : MS) (q x : H) : St dd (chainPush s q x) := by
  unfold chainPush
  dsimp only
  refine st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_bind (st_view _) (fun v => ?_)))
  split <;> exact st_pure _

theorem st_rChain : ∀ (c : Nat) (s : MS), St dd (rChain P c s)
  | 0, s => by rw [rChain]; exact st_pure _
  | c + 1, s => by
    rw [rChain]
    refine st_ite (st_pure _) (st_bind (st_chainNext _) (fun o => ?_))
    split
    · exact st_pure _
    · exact st_bind (st_chainPush _ _ _) (fun s' => st_rChain c s')

theorem st_rHotHit (s : MS) (m : Nat) (p : H) : St dd (rHotHit P s m p) := by
  unfold rHotHit
  refine st_ite (st_pure _) ?_
  refine st_get_bind (fun _ => rfl) (fun _ => st_ite (st_pure _) ?_)
  refine st_bind (st_wantGet _ _ _) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_get_bind (fun _ => rfl) (fun _ => st_ite (st_bind (st_rChain _ _) fun _ => st_pure _) (st_pure _))

theorem st_rHotMake (hC : StFns P.C) (s : MS) (m i : Nat) : St P.d (rHotMake P s m i) := by
  unfold rHotMake
  refine st_ite (st_pure _) ?_
  refine st_get_bind (fun _ => rfl) (fun _ => st_ite (st_pure _) (st_ite (st_pure _) (st_ite (st_putHotV _ _) ?_)))
  refine st_bind (hC.apps _ _) (fun p => ?_)
  refine st_get_bind (fun _ => rfl) (fun _ => st_ite (st_putHotV _ _) ?_)
  refine st_bind (hC.head _ _ _) (fun o => ?_)
  split
  · exact st_putHotV _ _
  · exact st_bind (st_putHotV _ _) (fun _ => hC.keepHead _ _)

theorem st_rHot (hC : StFns P.C) (s : MS) (mI : Nat) : St P.d (rHot P s mI) := by
  unfold rHot
  refine st_ite (st_pure _) ?_
  dsimp only
  refine st_ite (st_pure _) ?_
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_ite (st_pure _) ?_
    refine st_get_bind (fun _ => rfl) (fun _ => ?_)
    refine st_ite (st_bind (st_putHot _ _) (fun _ => st_pure _)) ?_
    refine st_ite (st_bind (st_putHotV _ _) (fun _ => st_pure _)) ?_
    exact st_ite (st_bind (st_rHotMake hC _ _ _) (fun _ => st_pure _)) (st_rHotHit _ _ _)
  · exact st_pure _

theorem st_rRecY (hC : StFns P.C) (s : MS) (c us : H) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    St P.d (rRecY P s c us cv mI rP isK rules) := by
  unfold rRecY
  refine st_bind (hC.force _ _) (fun q => ?_)
  refine st_bind (hC.iota _ _ _ _ _) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_rRecOld hC _ _ _ _ _
  · exact st_bind (st_lbrM _) (fun _ => st_ite (st_rRecOld hC _ _ _ _ _) (st_rFire _ _ _ _ _ _))

theorem st_rRec (hC : StFns P.C) (s : MS) (c us : H) (cv : CValH) (mI rP : Nat) (isK : Bool) (rules : List RecRuleH) :
    St P.d (rRec P s c us cv mI rP isK rules) := by
  unfold rRec
  refine st_bind (st_lsLen _) (fun _ => ?_)
  refine st_ite (st_pure _) (st_ite (st_pure _) ?_)
  refine st_bind (st_rHot hC _ _) (fun o => ?_)
  split
  · exact st_pure _
  · exact st_rRecY hC _ _ _ _ _ _ _ _

theorem st_rClink (hC : StFns P.C) (s : MS) : St P.d (rClinkF2 P s) := by
  unfold rClinkF2
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_bind (st_linkC _ _) (fun o => ?_)
    split
    · exact st_pure _
    · exact st_rDefn hC _ _ _ _
    · exact st_pure _
    · exact st_ite (st_ite (st_pure _) (st_pure _)) (st_ite (st_pure _) (st_pure _))
    · exact st_pure _
  · exact st_throw _

theorem st_rRecr (hC : StFns P.C) (s : MS) : St P.d (rRecr P s) := by
  unfold rRecr
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_bind (st_linkC _ _) (fun o => ?_)
    split
    · exact st_rRec hC _ _ _ _ _ _ _ _
    · exact st_throw _
  · exact st_throw _

theorem st_lamStep (next : Lab) (s : MS) {no full : MS → RM Next} (h1 : ∀ s, St dd (no s)) (h2 : ∀ s, St dd (full s)) :
    St dd (lamStep next s no full) := by
  unfold lamStep
  refine st_bind (st_lbrM _) (fun _ => ?_)
  refine st_ite (h1 _) ?_
  refine st_bind (st_peelTo _ _ _) (fun q => ?_)
  exact st_ite (st_pure _) (st_ite (h2 _) (st_pure _))

theorem st_rLam (s : MS) : St dd (rLam s) := by
  unfold rLam
  exact st_ite (st_pure _) (st_ite (st_pure _) (st_lamStep _ _ (fun _ => st_pure _) (fun _ => st_pure _)))

theorem st_rLlam (hC : StFns P.C) (s : MS) : St P.d (rLlam P s) := by
  unfold rLlam
  exact st_ite (st_rLconv hC s) (st_ite (st_rLconv hC s)
    (st_lamStep _ _ (fun s => st_rLconv hC s) (fun _ => st_bind (hC.lv _ _) (fun _ => st_pure _))))

theorem st_rLet (s : MS) (v b : H) : St dd (rLet s v b) := by
  unfold rLet
  exact st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_bind (st_lbrM _) (fun _ => st_pure _)))

theorem st_rLlet (hC : StFns P.C) (s : MS) (v b : H) : St P.d (rLlet P s v b) := by
  unfold rLlet
  refine st_bind (st_lbrM _) (fun _ => ?_)
  exact st_ite (st_rLconv hC s) (st_bind (st_hasLPM _) (fun _ => st_bind (st_lbrM _) (fun _ => st_pure _)))

theorem st_ctorField (fe : EnvV) (S : H) (i : Nat) (c us : H) (n : Nat) : St dd (ctorField fe S i c us n) := by
  unfold ctorField
  refine st_bind (st_linkC _ _) (fun o₁ => ?_)
  refine st_bind (st_linkC _ _) (fun o₂ => ?_)
  refine st_bind (st_linkT _ _) (fun o₃ => ?_)
  split
  · refine st_bind (st_lsLen _) (fun _ => ?_)
    refine st_get_bind (fun _ => rfl) (fun _ => ?_)
    exact st_ite (st_pure _) (st_pure _)
  · exact st_pure _

end Steps

theorem st_followVar {P : WmP} (hC : StFns P.C) (s₀ : H) (e₀ : Nat) : ∀ (A : Area) (x : H) (e : Nat), St P.d (followVar P A s₀ e₀ x e) := by
  refine followVar.fixpoint_induct P s₀ e₀ (fun f => ∀ (A : Area) (x : H) (e : Nat), St P.d (f A x e)) (admissible_st3 _) ?_
  intro f ih A x e
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_ite (st_pure _) (st_ite (st_pure _) (st_ite ?_ (ih _ _ _)))
    exact st_bind (hC.lv _ _) (fun _ => ih _ _ _)
  · exact st_pure _

section Frames

variable (Lm : Lim2) {P : WmP}

theorem st_rPkAns (s : MS) (v : H) : St dd (rPkAns s v) := by
  unfold rPkAns
  exact st_ite (st_pure _) (st_ite (st_pure _) (st_rEnter _))

theorem st_rOpenRest (hC : StFns P.C) (s : MS) (S : H) (i : Nat) (y : H) (e : Nat) : St P.d (rOpenRest P s S i y e) := by
  unfold rOpenRest
  dsimp only
  have hb : St P.d (P.C.inst s.A s.t s.e >>= fun p => (pure (Lab.pk, { s with A := p.2, t := p.1 }) : RM Next)) :=
    st_bind (hC.inst _ _ _) (fun _ => st_pure _)
  refine st_bind (st_appFn _) (fun _ => ?_)
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_bind (rd_Red_appArgs _) (fun args => ?_)
    refine st_bind (st_ctorField _ _ _ _ _ _) (fun o => ?_)
    split
    · refine st_ite (st_pure _) ?_
      split
      · exact st_pure _
      · exact st_throw _
    · exact hb
  · exact hb

theorem st_rProjOpen (hC : StFns P.C) (s : MS) (S : H) (i : Nat) (x : H) : St P.d (rProjOpenF2 P s S i x) := by
  unfold rProjOpenF2
  refine st_bind (st_followVar hC _ _ _ _ _) (fun q => ?_)
  dsimp only
  split
  · refine st_bind (st_mkProjH _ _ _) (fun t => ?_)
    refine st_bind (st_whnfCoreLookupH _ _ _ _) (fun o => ?_)
    split
    · exact st_rPkAns _ _
    · exact st_rOpenRest hC _ _ _ _ _
  · exact st_rOpenRest hC _ _ _ _ _

theorem st_pkHead (x : H) : St dd (pkHead x) := by
  unfold pkHead
  refine st_bind (st_appFn _) (fun h => ?_)
  refine st_bind (st_view _) (fun v => ?_)
  split
  · exact st_pure _
  · exact st_bind (st_keptVal _) (fun _ => st_pure _)
  · exact st_pure _

theorem st_rPk (hC : StFns P.C) (hK : StKnot P.k) (s : MS) : St P.d (rPk P s) := by
  unfold rPk
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_bind (st_whnfCoreLookupH _ _ _ _) (fun o => ?_)
    split
    · exact st_rPkAns _ _
    · have ho : St P.d (P.k.whnfCore false P.d s.t >>= fun v => rPkAns s v) := st_bind (hK.whnfCore _ _ _) (fun _ => st_rPkAns _ _)
      refine st_bind (st_pkHead _) (fun _ => ?_)
      refine st_ite ?_ ho
      exact st_bind (hC.seenBy _ _) (fun _ => st_ite ho (st_ite (st_pure _) (st_pure _)))
  · exact st_throw _

theorem st_rFrBuilt (hK : StKnot P.k) (s : MS) (v : H) : St P.d (rFrBuiltF2 Lm P s v) := by
  unfold rFrBuiltF2
  refine st_bind (hK.whnfCore _ _ _) (fun r => ?_)
  exact st_bind (Knot.st_putUM _ _ _ _ _ _) (fun _ => st_rEnter _)

theorem st_rFrField (hC : StFns P.C) (hK : StKnot P.k) (s : MS) (j : Nat) : St P.d (rFrFieldF2 Lm P s j) := by
  unfold rFrFieldF2
  refine st_ite (st_rFrBuilt Lm hK _ _) (st_ite (st_rFrBuilt Lm hK _ _) ?_)
  refine st_get_bind (fun _ => rfl) (fun _ => ?_)
  exact st_ite (st_bind (hC.force _ _) (fun _ => st_rFrBuilt Lm hK _ _)) (st_pure _)

theorem st_rCtor (hC : StFns P.C) (hK : StKnot P.k) (s : MS) : St P.d (rCtorF2 Lm P s) := by
  unfold rCtorF2
  refine st_bind (st_view _) (fun v => ?_)
  split
  · refine st_bind (st_ite (st_pure _) (st_bind (st_frameK _) (fun _ => st_pure _))) (fun q => ?_)
    refine st_bind (st_ctorField _ _ _ _ _ _) (fun o => ?_)
    split
    · exact st_pure _
    · exact st_ite (st_bind (hC.force _ _) (fun _ => st_pure _)) (st_rFrField Lm hC hK _ _)
  · exact st_throw _

theorem st_rFrRes (s : MS) (r : Option H) : St dd (rFrResF2 Lm P s r) := by
  unfold rFrResF2
  dsimp only
  split
  · exact st_rEnter _
  · exact st_bind (Knot.st_putUM _ _ _ _ _ _) (fun _ => st_pure _)

theorem st_rFrStop (s : MS) : St dd (rFrStopF2 Lm P s) := by
  unfold rFrStopF2
  refine st_bind (st_frameK _) (fun q => ?_)
  refine st_bind (Knot.st_putUM _ _ _ _ _ _) (fun _ => ?_)
  exact st_bind (M3a.st_reduceProjCoreH _ _ _ _) (fun _ => st_rFrRes Lm _ _)

theorem st_rGive (hC : StFns P.C) (s : MS) : St P.d (rGiveF2 P s) := by
  unfold rGiveF2
  refine st_ite (st_pure _) ?_
  exact st_bind (hC.force _ _) (fun _ => st_bind (M3c.st_Red_mkApp _ _) (fun _ => st_pure _))

theorem st_rOld (hK : StKnot P.k) (s : MS) : St P.d (rOldF2 P s) := by
  unfold rOldF2
  refine st_ite (st_throw _) ?_
  refine st_bind st_giveM (fun _ => ?_)
  refine st_bind (hK.whnfCore _ _ _) (fun e₁ => ?_)
  refine st_bind (M3c.st_reduceNatH hK _ _ _) (fun o => ?_)
  split
  · exact st_bind st_takeM fun _ => st_bind (rd_isLitH _) (fun _ => st_ite (st_pure _) (st_pure _))
  · refine st_bind (st_asks (M3c.st_unfoldDefinitionH _ PropPW.st_instLevelParamsH _)) (fun o => ?_)
    split
    · exact st_bind st_takeM fun _ => st_pure _
    · exact st_bind st_takeM fun _ => st_pure _

theorem st_wmStep (hC : StFns P.C) (hK : StKnot P.k) (l : Lab) (s : MS) : St P.d (wmStepF2 Lm P l s) := by
  unfold wmStepF2
  cases l with
  | round => exact st_ite (st_throw _) (st_pure _)
  | disp =>
    refine st_bind (st_view _) (fun v => ?_)
    split
    · exact st_rApp hC _ _ _
    · exact st_rConst hC hK _ _
    · exact st_rLam _
    · refine st_ite (st_pure _) ?_
      exact st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_rProjOpen hC _ _ _ _))
    · exact st_rBvar _ _
    · exact st_rLet _ _ _
    · exact st_pure _
  | ldisp =>
    refine st_bind (st_view _) (fun v => ?_)
    split
    · exact st_rLapp hC _ _ _
    · exact st_rLlam hC _
    · exact st_rBvar _ _
    · exact st_rLlet hC _ _ _
    · exact st_rLconv hC _
  | clink => exact st_rClink hC _
  | lim => exact st_rLim hC _
  | recr => exact st_rRecr hC _
  | ctor => exact st_rCtor Lm hC hK _
  | pk => exact st_rPk hC hK _
  | halt => exact st_bind (hC.inst _ _ _) (fun _ => st_pure _)
  | stopT =>
    refine st_bind (st_rGive hC _) (fun o => ?_)
    split
    · exact st_pure _
    · exact st_ite (st_pure _) (st_pure _)
  | hand => exact st_bind (hC.inst _ _ _) (fun _ => st_pure _)
  | handT =>
    refine st_bind (st_rGive hC _) (fun o => ?_)
    split
    · exact st_pure _
    · exact st_ite (st_bind st_giveAM fun _ => st_bind (hK.whnfCore _ _ _) (fun _ => st_bind st_takeAM fun _ => st_pure _)) (st_ite (st_pure _) (st_pure _))
  | old => exact st_rOld hK _
  | again => exact st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) (st_pure _))
  | frStop => exact st_rFrStop Lm _
  | frHand => exact st_throw _
  | ret _ => exact st_throw _

end Frames

theorem st_wmLoop_wmProjH (Lm : Lim2) :
    (∀ P : WmP, StFns P.C → StKnot P.k → ∀ (l : Lab) (s : MS), St P.d (wmLoopF2 Lm P l s)) ∧
    (∀ P : WmP, StFns P.C → StKnot P.k → ∀ (pe S : H) (i : Nat), St P.d (wmProjHF2 Lm P pe S i)) := by
  delta wmLoopF2 wmProjHF2 wmLoop.mutualF2
  refine Lean.Order.fix_induct _ (fun x : (WmP → Lab → MS → RM (H × Bool)) ×' (WmP → H → H → Nat → RM (Option H)) =>
    (∀ P : WmP, StFns P.C → StKnot P.k → ∀ (l : Lab) (s : MS), St P.d (x.1 P l s)) ∧
    (∀ P : WmP, StFns P.C → StKnot P.k → ∀ (pe S : H) (i : Nat), St P.d (x.2 P pe S i))) ?_ ?_
  · refine Lean.Order.admissible_and _ _
      (Lean.Order.admissible_pprod_fst (fun f : WmP → Lab → MS → RM (H × Bool) =>
        ∀ P : WmP, StFns P.C → StKnot P.k → ∀ (l : Lab) (s : MS), St P.d (f P l s)) ?_)
      (Lean.Order.admissible_pprod_snd (fun g : WmP → H → H → Nat → RM (Option H) =>
        ∀ P : WmP, StFns P.C → StKnot P.k → ∀ (pe S : H) (i : Nat), St P.d (g P pe S i)) ?_)
    · exact Lean.Order.admissible_pi_apply (P := fun (P : WmP) (f : Lab → MS → RM (H × Bool)) => StFns P.C → StKnot P.k → ∀ (l : Lab) (s : MS), St P.d (f l s))
        (fun P => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ => admissible_st2 _)))
    · exact Lean.Order.admissible_pi_apply (P := fun (P : WmP) (g : H → H → Nat → RM (Option H)) => StFns P.C → StKnot P.k → ∀ (pe S : H) (i : Nat), St P.d (g pe S i))
        (fun P => Lean.Order.admissible_pi _ (fun _ => Lean.Order.admissible_pi _ (fun _ => admissible_st3 _)))
  · rintro ⟨f, g⟩ ⟨hf, hg⟩
    dsimp only at hf hg
    refine ⟨fun P hC hK l s => ?_, fun P hC hK pe S i => ?_⟩
    · have hs : ∀ l : Lab, St P.d (wmStepF2 Lm P l s >>= fun q => f P q.1 q.2) :=
        fun l => st_bind (st_wmStep Lm hC hK l s) (fun q => hf P hC hK q.1 q.2)
      cases l with
      | ret b => exact st_pure _
      | frHand =>
        refine st_bind (st_frameK _) (fun q => ?_)
        refine st_bind (hg P hC hK _ _ _) (fun r => ?_)
        exact st_bind (st_rFrRes Lm _ _) (fun q => hf P hC hK q.1 q.2)
      | _ => exact hs _
    · have old : St P.d (P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w) :=
        st_bind (hK.whnf _ _) (fun _ => M3a.st_reduceProjCoreH _ _ _ _)
      have go : St P.d (do
          if 1 < (← P.C.seenBy pe (i % 2 ^ 32)) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
          if !(← P.C.enter) then P.k.whnf P.d pe >>= fun w => reduceProjCoreHF2 P.fe S i w else
          let (v, b) ← f { P with want := true, sn := S, i := i } .round (wmStart Area.zero pe)
          P.C.leave
          if b then pure (some v) else do
            putUMF2 Lm P.fe P.eager .whnf pe v
            reduceProjCoreHF2 P.fe S i v) := by
        refine st_bind (hC.seenBy _ _) (fun _ => st_ite old ?_)
        refine st_bind hC.enter (fun _ => st_ite old ?_)
        refine st_bind (hf { P with want := true, sn := S, i := i } hC hK _ _) (fun q => ?_)
        refine st_bind hC.leave (fun _ => ?_)
        exact st_ite (st_pure _) (st_bind (Knot.st_putUM _ _ _ _ _ _) (fun _ => M3a.st_reduceProjCoreH _ _ _ _))
      have hd : ∀ h : H, St P.d (do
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
        refine st_bind (st_view _) (fun v => ?_)
        split
        · refine st_bind (st_keptVal _) (fun _ => st_ite go ?_)
          refine st_bind (ConLecheX86.F2.Prove.F11.Strict.ProjOne.st_projLazyOH _ hC.lr _ _ _ _ _) (fun o => ?_)
          split
          · exact st_pure _
          · exact go
        · exact go
      dsimp only
      refine st_bind (st_probeU _ _ _ _) (fun o => ?_)
      split
      · exact M3a.st_reduceProjCoreH _ _ _ _
      · refine st_bind (st_lbrM _) (fun _ => st_ite old ?_)
        refine st_bind (st_appFn _) (fun h => ?_)
        refine st_bind (st_view _) (fun v => ?_)
        cases v with
        | proj _ _ _ => exact go
        | const _ _ => exact hd h
        | app _ _ => exact hd h
        | _ => exact old

section Runs

variable (Lm : Lim2) {P : WmP} (hC : StFns P.C) (hK : StKnot P.k)

include hC hK

theorem st_wmLoop (l : Lab) (s : MS) : St P.d (wmLoopF2 Lm P l s) := (st_wmLoop_wmProjH Lm).1 P hC hK l s

theorem st_wmProjH (pe S : H) (i : Nat) : St P.d (wmProjHF2 Lm P pe S i) := (st_wmLoop_wmProjH Lm).2 P hC hK pe S i

theorem st_wmRunG (A : Area) (t : H) : St P.d (wmRunGF2 Lm P A t) := by
  unfold wmRunGF2
  refine st_bind hC.enter (fun _ => st_ite (st_pure _) ?_)
  exact st_bind (st_wmLoop Lm hC hK _ _) (fun _ => st_bind hC.leave (fun _ => st_pure _))

theorem st_wmRunH (t : H) : St P.d (wmRunHF2 Lm P t) := by
  unfold wmRunHF2; exact st_wmRunG Lm hC hK _ _

theorem st_wmCoreG (A : Area) (b L : H) (args : List H) (i : Nat) : St P.d (wmCoreGF2 Lm P A b L args i) := by
  unfold wmCoreGF2
  refine st_ite (st_pure _) ?_
  refine st_bind (st_lbrM _) (fun _ => st_ite (st_pure _) ?_)
  refine st_bind hC.enter (fun _ => st_ite (st_pure _) ?_)
  exact st_bind (st_wmLoop Lm hC hK _ _) (fun _ => st_bind hC.leave (fun _ => st_pure _))

theorem st_wmCoreH (b L : H) (args : List H) (i : Nat) : St P.d (wmCoreHF2 Lm P b L args i) := by
  unfold wmCoreHF2; exact st_wmCoreG Lm hC hK _ _ _ _ _

end Runs

section Bodies

variable (Lm : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) (eager : Bool) {K : KnotH} (hC : StFns (C fe eager K)) (hK : StKnot K)

include hC hK

theorem st_whnfBodyW (d : Nat) (e : H) : St d (whnfBodyWF2 Lm C fe eager K d e) := by
  unfold whnfBodyWF2
  have hl : ∀ n, St d (whnfLoopFHF2 K fe d n e) := fun n => st_whnfLoopFH hK fe PropPW.st_instLevelParamsH d n e
  refine st_bind (st_lbrM _) (fun _ => st_ite ?_ (hl _))
  refine st_bind (st_wmRunH Lm (P := wmPm C fe eager K d) hC hK e) (fun o => ?_)
  split
  · exact st_pure _
  · exact hl _

theorem st_whnfCoreStepW (d : Nat) (cheap : Bool) (h e : H) : St d (whnfCoreStepWF2 Lm C fe eager K d cheap h e) := by
  unfold whnfCoreStepWF2
  refine st_bind (st_view _) (fun v => ?_)
  cases v with
  | app _ _ =>
    refine st_bind (rd_Red_isStuckHead _) (fun _ => ?_)
    refine st_ite (WhnfCore.st_whnfStuckH hK _ _ _ _ _) ?_
    refine st_bind (rd_Red_appArgsArr _) (fun _ => ?_)
    exact st_bind (hK.whnfCore _ _ _) (fun _ => WhnfCore.st_whnfAppH hK _ _ _ _ _ _ _)
  | proj sn i pe =>
    refine st_bind (st_ite (st_pure _) (st_wmProjH Lm (P := wmPm C fe eager K d) hC hK _ _ _)) (fun o => ?_)
    split
    · exact st_pure _
    · have hc : ∀ c : H, St d (reduceProjCoreHF2 fe sn i c >>= fun o => match o with
          | some m' => (pure (.cont m') : RM WhnfStepH)
          | none => pure (.done e)) :=
        fun c => st_bind (M3a.st_reduceProjCoreH _ _ _ _) (fun o => by split <;> exact st_pure _)
      exact st_ite (st_bind (hK.whnfCore _ _ _) hc) (st_bind (hK.whnf _ _) hc)
  | letE _ _ _ => exact st_bind (st_asks (M3c.st_Red_inst1 _ _ _)) (fun _ => st_pure _)
  | bvar _ => exact st_throw _
  | _ => exact st_pure _

/-- The head machine for the rest of a cheap question. -/
theorem st_coreAgainH (d : Nat) (e : H) : St d (coreAgainHF2 Lm C fe eager K d e) := by
  unfold coreAgainHF2
  exact st_bind (st_lbrM _) (fun _ => st_ite (st_wmCoreH Lm (P := wmPt C fe eager K d) hC hK _ _ _ _) (st_pure _))

theorem st_whnfCoreLoopW (d : Nat) (cheap : Bool) : ∀ (n r : Nat) (pend : List H) (e : H), St d (whnfCoreLoopWF2 Lm C fe eager K d cheap n r pend e) := by
  intro n
  induction n with
  | zero => intro r pend e; exact st_throw _
  | succ n ih =>
    intro rl pend e
    show St d (do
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
    refine st_bind (st_view _) (fun v => ?_)
    refine st_ite (st_bind (Knot.st_storeChainFH _ _ _ _ _ _ _) (fun _ => st_pure _)) ?_
    refine st_bind (st_appFn _) (fun h => ?_)
    refine st_bind (st_view _) (fun hv => ?_)
    refine st_bind (st_ite (st_whnfCoreLookupH _ _ _ _) (st_pure _)) (fun o => ?_)
    split
    · exact st_bind (Knot.st_storeChainFH _ _ _ _ _ _ _) (fun _ => st_pure _)
    · refine st_bind (st_whnfCoreStepW Lm C fe eager hC hK _ _ _ _) (fun r => ?_)
      split
      · exact st_bind (Knot.st_storeChainFH _ _ _ _ _ _ _) (fun _ => st_pure _)
      · refine st_ite (st_ite (st_bind (st_coreAgainH Lm C fe eager hC hK _ _) (fun o => ?_)) (ih _ _ _)) (ih _ _ _)
        split
        · exact st_pure _
        · exact ih _ _ _

theorem st_whnfCoreBodyW (cheap : Bool) (d : Nat) (e : H) : St d (whnfCoreBodyWF2 Lm C fe eager K cheap d e) := by
  unfold whnfCoreBodyWF2
  exact st_bind (st_view _) (fun _ => st_whnfCoreLoopW Lm C fe eager hC hK d cheap _ _ [] e)

end Bodies

section Knot

variable (Lm : Lim2) (C : EnvV → Bool → KnotH → WmFns) (fe : EnvV) {lr : EnvV → H → H → Array H → RM H}
  (hC : ∀ eager K, StKnot K → StFns (C fe eager K)) (hlr : ∀ {dp : Nat} L t args, St dp (lr fe L t args))
  {F : RawFns} (hF : Infer.StRaw F)

include hC hlr hF

theorem stBodies_headBodies : StBodies (headBodiesF2 Lm C fe F (defeqBodyWF2 Lm C lr fe)) where
  whnfCore := fun e _ hK c d i => st_whnfCoreBodyW Lm C fe e (hC e _ hK) hK c d i
  whnf := fun e _ hK d i => st_whnfBodyW Lm C fe e (hC e _ hK) hK d i
  infer := fun e _ hK d i => Infer.st_inferBodyRH Lm hF fe PropPW.st_instLevelParamsH e hK d i
  inferIO := (Bodies.stBodies_m3BodiesU5 Lm fe).inferIO
  defeq := fun e K hK d a b => st_movedH fe e d a b (st_defeqBodyW Lm hK C fe e
    (fun d lim t L args i => st_wmCoreH Lm (P := wmPc C fe e K d lim) (hC e K hK) hK t L args i) hlr (hC e K hK).askRaw d a b)
  inferW := (Bodies.stBodies_m3BodiesU5 Lm fe).inferW

end Knot

end ConLecheX86.F2.Prove.F11.Strict.Defeq

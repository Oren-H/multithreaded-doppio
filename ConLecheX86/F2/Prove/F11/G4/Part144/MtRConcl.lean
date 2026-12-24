import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.G4.Part144.MtRConclC
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.Part144.MtRConcl
import X86WP.Heap.Words
import ConLecheX86.Prove.F11.G4.Part144.MtRConclC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144

open ConLecheX86.Prove.F11.Dread ConLecheX86.Prove.F11.WalkPureAux
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits)

/-! ## What the region owes the copy loops -/

section Model

variable {σ : Type} [IndCtx σ]

theorem cdone_of {g : ClassGen} {c : Nat} {x : ClassCtor} {d : Nat}
    {sA s1 s2 s0 sn sa sb sc sd se sf : σ}
    {ci : TargetMajor} {res cc capp mc concl : Handle} {fvs ws ihs ra bs : List Handle}
    (h1 : (targetMajorAtF2 g.cls c : AM σ _).run sA = .ok (ci, s1))
    (h2 : (openPisAtFvarsFF2 x.nF x.tyD d : AM σ _).run s1 = .ok (some (fvs, res), s2))
    (h3 : (targetPiDomsWithF2 fvs x.tyN : AM σ _).run s2 = .ok (some ws, s0))
    (hl : IDone g x d fvs ws s0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x).length sn ihs)
    (hra : (getAppArgs coreWalkFuel res : AM σ _).run sn = .ok (ra, sa))
    (hcc : (internEF2 (.const x.cv.name ci.lvls) : AM σ _).run sa = .ok (cc, sb))
    (hcapp : (mkAppNF2 cc (ci.ds ++ fvs) : AM σ _).run sb = .ok (capp, sc))
    (hmc : (g.motVarF2 c : AM σ _).run sc = .ok (mc, sd))
    (hconcl : (mkAppNF2 mc (ra.drop ci.nPc ++ [capp]) : AM σ _).run sd = .ok (concl, se))
    (hbs : (fvs.mapM g.binder : AM σ _).run se = .ok (bs, sf)) :
    CDone g c x d sA bs ihs concl sf := by
  intro r s' h
  rw [minorTy_eq, StateT.run_bind, h1]
  show (do let v ← (openPisAtFvarsFF2 x.nF x.tyD d : AM σ _).run s1; _) = _
  rw [h2]
  show (do let v ← (targetPiDomsWithF2 fvs x.tyN : AM σ _).run s2; _) = _
  rw [h3]
  show (do let v ← (ClassGen.minorTy.ihsGoF2 g x d fvs ws 0 (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf x) : AM σ _).run s0; _) = _
  rw [IDone.last hl]
  show (do let v ← (getAppArgs coreWalkFuel res : AM σ _).run sn; _) = _
  rw [hra]
  show (do let v ← (internEF2 (.const x.cv.name ci.lvls) : AM σ _).run sa; _) = _
  rw [hcc]
  show (do let v ← (mkAppNF2 cc (ci.ds ++ fvs) : AM σ _).run sb; _) = _
  rw [hcapp]
  show (do let v ← (g.motVarF2 c : AM σ _).run sc; _) = _
  rw [hmc]
  show (do let v ← (mkAppNF2 mc (ra.drop ci.nPc ++ [capp]) : AM σ _).run sd; _) = _
  rw [hconcl]
  show (do let v ← (fvs.mapM g.binder : AM σ _).run se; _) = _
  rw [hbs]
  show (do let v ← (closeTelescopeF2 (bs ++ ihs) d concl : AM σ _).run sf; _) = _
  rw [h]
  rfl

/-- **`mk_app_n` twice is `mkAppN` of the two lists**: the model applies the arguments by a left fold, so the
block's two calls (`ci.ds` at `24(ciA)`, then `fvs` at `fvsA`) are the model's one step
`mkAppN cc (ci.ds ++ fvs)`. -/
theorem mkAppN_append : ∀ (as bs : List Handle) (f : Handle),
    (mkAppNF2 f (as ++ bs) : AM σ Handle) = ((mkAppNF2 f as : AM σ Handle) >>= fun g => mkAppNF2 g bs)
  | [], bs, f => by
    show (mkAppNF2 f bs : AM σ Handle) = ((pure f : AM σ Handle) >>= fun g => mkAppNF2 g bs)
    rw [pure_bind]
  | a :: as, bs, f => by
    show ((internEF2 (.app f a) : AM σ Handle) >>= fun g => mkAppNF2 g (as ++ bs)) =
      (((internEF2 (.app f a) : AM σ Handle) >>= fun g => mkAppNF2 g as) >>= fun g => mkAppNF2 g bs)
    rw [bind_assoc]
    congr 1
    funext g
    exact mkAppN_append as bs g

end Model

theorem spine_once (T : TierI) {s sB : RState} {res : Handle} {n : Nat} {hd : Handle}
    (hwf : s.store.WF2) (hl : LiveE s.store res)
    (hrun : ((do
        let h ← @getAppFn RState T.I coreWalkFuel res
        let as ← @getAppArgs RState T.I coreWalkFuel res
        pure (as.length, h)) : AM RState (Nat × Handle)).run s = .ok ((n, hd), sB)) :
    sB = s ∧ n = (appArgsP s.store res).length ∧ hd = appFnP s.store res := by
  have hst : @IndCtx.store RState T.I s = s.store := T.store_eq s
  have hwf' : (@IndCtx.store RState T.I s).WF := by rw [hst]; exact hwf.toWF
  have hl' : LiveX (@IndCtx.store RState T.I s) res := by rw [hst]; exact hl
  have h32 : res < 3 * coreWalkFuel := lt_fuel (ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf hl)
  rw [StateT.run_bind, @getAppFn_run RState T.I s hwf' coreWalkFuel res hl' h32, ok_bind,
    StateT.run_bind, @getAppArgs_run RState T.I s hwf' coreWalkFuel res hl' h32, ok_bind,
    StateT.run_pure, pure_ok, hst] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  exact ⟨hrun.2.symm, hrun.1.1.symm, hrun.1.2.symm⟩

/-! ## The spine the machine counts -/

/-- **The machine's spine count is the length of the model's argument list**: `spine_len`'s answer is what
`spine_fill` is asked for (`SfA.regs`' `Red.numArgsS σ.store e 0 = some k`), out of the store's well-
formedness and the liveness of the node alone. -/
theorem numArgsS_appArgsP {st : Store} (hwf : st.WF2) (h : Handle) (hl : LiveX st h) : ∀ n : Nat,
    Red.numArgsS st h n = some (n + (appArgsP st h).length) := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  intro n
  match w, hv with
  | .app f a, hv =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf.toWF hv
    rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_app hv (lt3 hf3) n, numArgsS_appArgsP hwf f hf (n + 1), appArgsP_app hv (lt3 hf3)]
    simp only [List.length_append, List.length_cons, List.length_nil]
    congr 1
    lia
  | .bvar i, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .fvar i t, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .sort u, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .const c us, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .lam t b, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .forallE t b, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .letE t v b, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .natLit k, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .strLit k, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
  | .proj S i e, hv => rw [ConLecheX86.Prove.F11.G4.Part144.Mt.numArgsS_other hv (by intro f a hc; cases hc) n,
      appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; rfl
termination_by h
decreasing_by exact lt3 hf3

/-! ## The class record inside the G -/

section RO

variable [XHost]

theorem appArgsP_length_le {st : Store} (hwf : st.WF2) (h : Handle) (hl : LiveX st h) :
    (appArgsP st h).length ≤ h := by
  obtain ⟨w, hv⟩ := Option.isSome_iff_exists.mp hl
  match w, hv with
  | .app f a, hv =>
    obtain ⟨⟨hf, hf3⟩, -⟩ := kids hwf.toWF hv
    rw [appArgsP_app hv (lt3 hf3)]
    have ih := appArgsP_length_le hwf f hf
    have hlt := lt3 hf3
    simp only [List.length_append, List.length_cons, List.length_nil]
    lia
  | .bvar i, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .fvar i t, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .sort u, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .const c us, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .lam t b, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .forallE t b, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .letE t v b, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .natLit k, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .strLit k, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
  | .proj S i e, hv => rw [appArgsP_not (by intro f a hc; cases hc.symm.trans hv)]; simp
termination_by h
decreasing_by exact lt3 hf3

end RO

end ConLecheX86.F2.Prove.F11.G4.Part144.Mt

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.F2.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The conclusion region**: the motive's spine, the `all` array and the fall into the copy loop `cp1`. -/
theorem r_concl {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GH T) :
    (cuts2 T nd a R ra t).Region ((mtC T (nd + 64)).Outcome 0 a R ra t) (.concl g) := by
  xenter hk
  obtain ⟨hlr, hieq⟩ := hpre
  obtain ⟨hsp, hbx, h12, h13, hbp, hile, hlrec, hihl, hfvl, hwsl, htmat, hlive, h14s, h15s, hdf,
    hkept, h14, h15, ⟨s0, hs0, hargs, hacc⟩, hal16, hopened, hidone, hrep, hgeo, hka, hext, hphi,
    hext_pk, hrtle, hroom, haddr⟩ := hlr
  obtain ⟨-, -, -, -, hftop, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hr1 := t.regs.rsp.toBitVec.isLt
  have hlo0 := a.lo.isLt
  have hsp' : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    lia
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := harea
  have hwf : g.σ.store.WF := hrep.1.wf
  have hres32 : g.res < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlive.1
  have hareaS : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h144 := harea'.below (n := 144) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 144 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h144
  have halS : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hneedS : a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hrlG : g.rt.toNat ≤ a.rl.toNat := hroom.le2
  have hraG : IbRoomAcc a.S g.rt a.rl :=
    ⟨hra.1, hra.2.1, hra.2.2.1, room_wr T hacc hrtle (by lia)⟩
  have hslot : ∀ j : Nat, j + 8 ≤ 144 → WrOK (s.regs.rsp.toBitVec + BitVec.ofNat 64 j) 8 := by
    intro j hj
    refine hsw.within ?_
    rw [show s.regs.rsp.toBitVec + BitVec.ofNat 64 j - s.regs.rsp.toBitVec = BitVec.ofNat 64 j by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia
  unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots LoopSlots at hmem ⊢
  xnorm_at hmem
  simp only [cellsDown, sepConj_emp, sepConj_assoc] at hmem
  xnormt
  xrun hk
  xcallK hsl with ((⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨g.res⟩⟩ :
      KArgs T.V E1)) (frame := F1)
  case hmem =>
    delta KAt
    dsimp only
    xent
  case h14 => show s.regs.r14.toBitVec = _; rw [h14s]; exact h14
  case h15 => show s.regs.r15.toBitVec = _; rw [h15s]; exact h15
  case hregs =>
    refine ⟨?_, hlive.1⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.res))).toNat = g.res
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia)),
      BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hres32 (by lia)), Nat.mod_eq_of_lt hres32]
  case hrep => exact hrep
  case hn => exact Nat.le_trans hphi hftop
  case htop => exact Nat.le_trans hphi hftop
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ _; exact hneedS
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact hareaS
  case hal => exact halS
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14s
    · rw [F7.callEntry_r15]; exact h15s
    · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtC hm' (by xent)
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    delta KAt
    dsimp only
    obtain ⟨n1, hd1⟩ := v1
    obtain ⟨hrax1, hrdx1, hlivehd⟩ := hres1
    obtain ⟨hσ1, hcnt, hhd⟩ := spine_once T hrep.1.wf2 hlive.1 hm1
    subst hσ1
    simp only [afterCall]
    have hw88 : WrOK (s.regs.rsp.toBitVec + 88#64) 8 := hslot 88 (by lia)
    refine P2.wpS_sat_ex (by
      conv => lhs; simp only [cellsDown, sepConj_emp, sepConj_assoc, memRegion_eight,
        sepExists_sepConj, sepConj_sepExists]
      exact entails_refl _) (fun w56 => ?_)
    refine P2.wpS_sat_ex (entails_refl _) (fun w64 => ?_)
    refine P2.wpS_sat_ex (entails_refl _) (fun w72 => ?_)
    refine P2.wpS_sat_ex (entails_refl _) (fun w80 => ?_)
    refine P2.wpS_sat_ex (entails_refl _) (fun w88 => ?_)
    refine P2.wpS_sat_ex (entails_refl _) (fun w96 => ?_)
    xstep 2
    have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      lia
    xcallRe hal with (⟨a.rb, g.rt, a.rl⟩ : AllocArgs)
    case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
    case hroom => lia
    case hD => lia
    case hmem =>
      simp only [Reg64s.get64, ibAllocC, ConLecheX86.Prove.F11.G4.Part144.MinorTy.callEntry_r14s]
      rw [h14s, h14, hlo']
      xent
    case hargs => exact hroom
    case hacc =>
      show IbRoomAcc _ _ _
      simp only [Reg64s.get64, ConLecheX86.Prove.F11.G4.Part144.MinorTy.callEntry_r14s]
      first | exact hraG | (rw [h14s, h14]; exact hraG)
    case hstk =>
      simp only [Reg64s.get64]
      exact hareaS.guard (slack := 0) (by rw [hsub8]; lia)
    case hal =>
      simp only [Reg64s.get64]
      first | lia | (rw [hsub8]; lia)
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14s
      · rw [F7.callEntry_r15]; exact h15s
      · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtC hm' (by xent)
    case hret =>
      intro s2 hres2
      obtain ⟨hrax2, -⟩ := hres2
      have hbuf : s2.regs.rax.toBitVec = g.rt := hrax2
      refine P2.wpS_sat_pure (by
        conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
        exact entails_refl _) (fun hal1 => ?_)
      simp only [afterCall]
      have hn1le : n1 ≤ g.res := by rw [hcnt]; exact appArgsP_length_le hrep.1.wf2 g.res hlive.1
      have hn1lt : n1 < 4294967296 := Nat.lt_of_le_of_lt hn1le hres32
      simp only [Reg64s.get64, afterCall] at hrax1
      have hrdi : (s1.regs.rax.toBitVec * 4#64).toNat = 4 * n1 := by
        have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
        have hlt : n1 * 4 < 2 ^ 64 :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hn1lt (by decide)) (by decide)
        rw [BitVec.toNat_mul, hrax1, h4, Nat.mod_eq_of_lt hlt]
        exact Nat.mul_comm n1 4
      have hsize : 4 * n1 ≤ a.rl.toNat - g.rt.toNat := by
        have h := hal1.1
        simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.callEntry_rdis] at h
        rw [hrdi] at h
        exact h
      have hmod8 : (a.rl.toNat - g.rt.toNat) % 8 = 0 := by
        have h1 := hroom.le2; have h2 := hroom.al_top; have h3 := hroom.al_lim; lia
      have hr8 : round8 (4 * n1) ≤ a.rl.toNat - g.rt.toNat := ConLecheX86.Prove.F11.G4.Part144.MinorTy.round8_le hsize hmod8
      obtain ⟨hroom8, htop8⟩ := ConLecheX86.Prove.F11.G4.Part144.MinorTy.roomOK_allocX hroom hr8 (by unfold round8; lia)
      have hle2 := hroom.le2
      have hspan : g.rt.toNat + 4 * n1 ≤ a.rl.toNat := by lia
      have hspan8 : g.rt.toNat + round8 (4 * n1) ≤ a.rl.toNat := by lia
      xstep 4
      refine wpS_callIW T (F := ?F3) (by xtgt) hsf
        (⟨a.S, a.B, a.fe, x1, g.σ, φ1, a.lo, a.lim, a.rb,
          g.rt + BitVec.ofNat 64 (round8 (4 * n1)), a.rl, ⟨g.res, g.rt, n1⟩⟩ : IArgs T SfA)
        ?hmem ?h14w ?h15w ?hregsw ?hrepw ?htopw ?hlow ?hneedw ?hroomw ?hw ?haccw ?haccrw ?hxaccw ?hareaw
        ?halw ?hdfw ?hretw ?hendw
      case h14w => first | exact h14 | (rw [h14s]; exact h14) | (show s.regs.r14.toBitVec = _; rw [h14s]; exact h14)
      case h15w => first | exact h15 | (rw [h15s]; exact h15) | (show s.regs.r15.toBitVec = _; rw [h15s]; exact h15)
      case hrepw => exact hrep1
      case htopw => exact Nat.le_trans hφ1 (Nat.le_trans hphi hftop)
      case hlow => exact hlim
      case hneedw => first | exact hneedS | (show a.lo.toNat + nd + 8 ≤ _; exact hneedS)
      case hw => trivial
      case hareaw => exact hareaS
      case halw => exact halS
      case hdfw => first | rfl | exact hdf
      case hroomw => exact hroom8
      case haccrw =>
        show IbRoomAcc _ _ _
        refine ⟨hra.1, hra.2.1, hra.2.2.1, room_wr T hacc ?hp1 ?hp2⟩
        case hp1 => dsimp only; lia
        case hp2 => dsimp only; lia
      case hxaccw => exact room_wr T hacc hrtle (by lia)
      case hmem =>
        delta IAt
        dsimp only
        simp only [hrdi]
        rw [show memRegion g.rt (round8 (4 * n1)) = memRegion g.rt (4 * n1) ∗
              memRegion (g.rt + BitVec.ofNat 64 (4 * n1)) (round8 (4 * n1) - 4 * n1) from by
            rw [← memRegion_split g.rt (4 * n1) (round8 (4 * n1) - 4 * n1) (by unfold round8; lia)]
            congr 1
            unfold round8; lia]
        rw [h14s, h14, hlo']
        simp only [emp_sepConj]
        xent
      case hregsw =>
        refine ⟨?_, ?_, ?_, hlive.1, ?_, ?_⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 g.res))).toNat = g.res
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia)),
            BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.lt_trans hres32 (by lia)), Nat.mod_eq_of_lt hres32]
        · show s2.regs.rax.toBitVec = g.rt
          exact hbuf
        · show s1.regs.rax.toBitVec.toNat = n1
          exact hrax1
        · show Red.numArgsS g.σ.store g.res 0 = some n1
          rw [numArgsS_appArgsP hrep.1.wf2 g.res hlive.1 0]
          congr 1
          lia
        · show g.rt.toNat + 4 * n1 ≤ 2 ^ 64
          have := a.rl.isLt
          lia
      case haccw => exact hka.of_geom hgeo1
      case hretw =>
        intro s3 v3 σ3 x3 φ3 rt3 hm3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
        delta IAt
        dsimp only
        refine P2.wpS_sat_pure (by
          conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hlen3 => ?_)
        refine P2.wpS_sat_ex (by
          conv => lhs; simp only [cctRO_eq, sepConj_assoc, sepExists_sepConj, sepConj_sepExists]
          exact entails_refl _) (fun cw => ?_)
        refine P2.wpS_sat_pure (by
          conv => lhs; simp only [CctROw, sepConj_assoc, sepConj_pure_left_comm]
          exact entails_refl _) (fun hcct => ?_)
        obtain ⟨hcok, hrd, hrdk⟩ := hcct
        match cw, hcok.len with
        | [w0, w1, w2], _ =>
          simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
          have hrdX : RdOK a.a.X 24 := hrd
          rw [← h12] at hrd
          rw [← h12, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
          xstep 3
          have hext03 : a.σ.store.Ext σ3.store := hext.trans hext3
          have hcctl : CctLive σ3.store a.a.x :=
            (hargs.2.2.1.2.2.2.2.2.2 : CctLive a.σ.store a.a.x).ext hext03
          have htmlv : (σ3.store.decodeLs g.ci.lvls).isSome :=
            ConLecheX86.Link.isSome_decodeLs_ext hext3 hlive.2.2.2.2.1.2
          by_cases hc : a.a.c < a.a.g.cls.length
          · simp only [TmAt, if_pos hc] at htmat
            have hcieq : g.ci = a.a.g.cls[a.a.c]'hc := by
              obtain ⟨σ1, σ2, hrun, -, -⟩ := hopened
              unfold targetMajorAtF2 at hrun
              rw [show a.a.g.cls[a.a.c]? = some (a.a.g.cls[a.a.c]'hc) from by
                first
                  | exact List.getElem?_eq_getElem hc
                  | exact getElem?_pos _ _ hc] at hrun
              rw [StateT.run_pure, WalkPureAux.pure_ok] at hrun
              simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
              exact hrun.1.symm
            rw [ConLecheX86.Prove.F11.G4.Part144.Mt.gro_tmaj_split hc]
            refine P2.wpS_sat_ex (by
              conv => lhs; simp only [TmajRO, sepConj_assoc, sepExists_sepConj, sepConj_sepExists]
              exact entails_refl _) (fun tm => ?_)
            refine P2.wpS_sat_pure (by
              conv => lhs; simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
              exact entails_refl _) (fun htmj => ?_)
            obtain ⟨htmok, hrdtm⟩ := htmj
            match tm, htmok.len with
            | [t0, t1, t2, t3, t4, t5, t6, t7], _ =>
              have hlvl : (BitVec.extractLsb' 32 32 t0).toNat = g.ci.lvls := by
                rw [hcieq]
                first
                  | exact htmok.lvls
                  | simpa [BitVec.extractLsb', hi32] using htmok.lvls
              have hrd4 : RdOK (g.ciA + 4#64) 4 := by
                rw [htmat]
                refine hrdtm.within ?_
                rw [show gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) + 4#64 -
                    (gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c)) = 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
                decide
              simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
              rw [← htmat]
              rw [ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves g.ciA t0]
              xstep 1
              xcallK hmc with ((⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim,
                  ⟨a.a.x.cv.name, g.ci.lvls⟩⟩ : KArgs T.V NuArgs)) (frame := F4)
              case hmem =>
                delta KAt
                dsimp only
                xent
              case h14 => first | exact h14 | (show s.regs.r14.toBitVec = _; rw [h14s]; exact h14)
              case h15 => first | exact h15 | (show s.regs.r15.toBitVec = _; rw [h15s]; exact h15)
              case hregs =>
                refine ⟨?_, ?_, hcctl.name, htmlv⟩
                · show (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 w0)).toNat = a.a.x.cv.name
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia))]
                  first
                    | exact hcok.name
                    | simpa [BitVec.extractLsb', lo32] using hcok.name
                · show (BitVec.setWidth 64 (BitVec.extractLsb' 32 32 t0)).toNat = g.ci.lvls
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia))]
                  exact hlvl
              case hrep => exact hrep3
              case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop))
              case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop))
              case hlo => exact hlim
              case hneed => first | exact hneedS | (show a.lo.toNat + nd + 8 ≤ _; exact hneedS)
              case hacc => exact hka3
              case hxacc => trivial
              case harea => exact hareaS
              case hal => exact halS
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg hm'
                refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                · rw [F7.callEntry_r14]; first | exact h14s | (rw [h14s]; exact h14) | exact h14
                · rw [F7.callEntry_r15]; first | exact h15s | (rw [h15s]; exact h15) | exact h15
                · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtC hm' (by xent)
              case hret =>
                intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
                obtain ⟨hrax4, hlive4⟩ := hres4
                delta KAt
                dsimp only
                rw [← hcieq]
                have hrd24 : RdOK (g.ciA + 24#64) 8 := by
                  rw [htmat]
                  refine hrdtm.within ?_
                  rw [show gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) + 24#64 -
                      (gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c)) = 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
                  decide
                have hrd8 : RdOK (g.ciA + 8#64) 4 := by
                  rw [htmat]
                  refine hrdtm.within ?_
                  rw [show gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) + 8#64 -
                      (gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c)) = 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
                  decide
                rw [ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves (g.ciA + 8#64) t1]
                have hv32 : v4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlive4
                have hrax4' : s4.regs.rax.toBitVec.toNat = v4 := by
                  simp only [afterCall] at hrax4; exact hrax4
                have hdsl : ∀ c ∈ g.ci.ds, LiveE σ4.store c := fun c hc' =>
                  ((hlive.2.2.2.2.2 c hc').ext hext3).ext hext4
                xstep 5
                xcallK han with ((⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim,
                    ⟨v4, t3, 0, g.ci.ds⟩⟩ : KArgs T.V AnA)) (frame := F5)
                case hmem =>
                  delta KAt
                  dsimp only
                  rw [show t3 + BitVec.ofNat 64 (4 * 0) =
                      tmDs [t0, t1, t2, t3, t4, t5, t6, t7] from by simp [tmDs]]
                  xent
                case h14 => first | exact h14 | (show s.regs.r14.toBitVec = _; rw [h14s]; exact h14)
                case h15 => first | exact h15 | (show s.regs.r15.toBitVec = _; rw [h15s]; exact h15)
                case hregs =>
                  refine ⟨?_, rfl, rfl, ?_, hlive4, hdsl⟩
                  · show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = v4
                    rw [BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia)),
                      BitVec.toNat_setWidth, hrax4', Nat.mod_eq_of_lt hv32]
                  ·
                    show g.ci.ds.length = (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 t1)).toNat - 0
                    have hnpc5 : (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 t1)).toNat =
                        g.ci.ds.length := by
                      rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia)),
                        hcieq, htmok.nds]
                      first
                        | exact htmok.npc
                        | simpa [BitVec.extractLsb', lo32] using htmok.npc
                    lia
                case hrep => exact hrep4
                case hn =>
                  exact Nat.le_trans hφ4
                    (Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop)))
                case htop =>
                  exact Nat.le_trans hφ4
                    (Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop)))
                case hlo => exact hlim
                case hneed => first | exact hneedS | (show a.lo.toNat + nd + 8 ≤ _; exact hneedS)
                case hacc => exact hka3.of_geom hgeo4
                case hxacc => trivial
                case harea => exact hareaS
                case hal => exact halS
                case hdf => first | rfl | exact hdf
                case hend =>
                  intro ra' a' s' hg hm'
                  refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                  · rw [F7.callEntry_r14]; first | exact h14s | (rw [h14s]; exact h14) | exact h14
                  · rw [F7.callEntry_r15]; first | exact h15s | (rw [h15s]; exact h15) | exact h15
                  · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtC hm' (by xent)
                case hret =>
                  intro s5 v5 σ5' x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
                  obtain ⟨hrax5, hlive5⟩ := hres5
                  have hext05 : a.σ.store.Ext σ5'.store :=
                    ((hext.trans hext3).trans hext4).trans hext5
                  have hext05_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ5'.store a.x.img x5.img :=
                    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext ((hext3.trans hext4).trans hext5) hext_pk
                      (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 ((hext3.trans hext4).trans hext5) hext1_pk
                        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 (hext4.trans hext5) hext3_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 hext5 hext4_pk hext5_pk)))
                  have hka5 : KAcc T.V a.S a.B x5 := (hka3.of_geom hgeo4).of_geom hgeo5
                  have hphi5 : φ5 ≤ a.φ :=
                    Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ1 hphi)))
                  have htmat5 : TmAt T a g.toPre4 := by
                    simp only [TmAt, if_pos hc]; exact htmat
                  have hghl5 : ConLecheX86.Prove.F11.G4.Part144.MinorTy.GhLive σ5'.store g.toPre4 g.ihs :=
                    ConLecheX86.Prove.F11.G4.Part144.MinorTy.ghLive_ext hext5 (ConLecheX86.Prove.F11.G4.Part144.MinorTy.ghLive_ext hext4 (ConLecheX86.Prove.F11.G4.Part144.MinorTy.ghLive_ext hext3 hlive))
                  have hroom5 : IbRoomOK a.rb rt3 a.rl := by first | exact hroom3 | exact hroom8
                  have hrtle5 : a.rt.toNat ≤ g.rt.toNat := by first | exact hrtle | lia
                  have haddr5 : Addrs T a g.toPre4 g.rt := by first | exact haddr | exact haddr5
                  have hspine5 : v3.length = n1 := by first | exact hlen3 | exact hlen3.symm | lia
                  have hbufn5 : g.rt.toNat + 4 * n1 ≤ rt3.toNat := by
                    have h := hrt3
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
                    have h9 : 4 * n1 ≤ round8 (4 * n1) := by unfold round8; lia
                    have hrlb2 := a.rl.isLt
                    lia
                  have hsplive5 : ∀ h ∈ v3, LiveE σ5'.store h := fun h hh =>
                    (((ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.cc_spine_live T hrep.1.wf2 hlive.1 hm3 h hh).ext hext3).ext hext4).ext hext5
                  have hlrec5 : g.l = (ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto a.a.x a.a.x.nF).length := by rw [hlrec, hieq]
                  have hlnF5 : g.l ≤ a.a.x.nF := by
                    rw [hlrec5]
                    exact ConclC.cc_recsUpto_length_le a.a.x a.a.x.nF
                  have hgeo05 : IGeom T a.x x5 :=
                    ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)) hgeo3)
                      (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo4 hgeo5))
                  have hrax5' : (afterCall s4 s5).regs.rax.toBitVec.toNat = v5 := by
                    first
                      | exact hrax5
                      | (simp only [afterCall] at hrax5 ⊢; exact hrax5)
                  have hcd5 : ∀ (capp mc concl : Handle) (σ6 σ7 σ9 : RState),
                      (@mkAppNF2 RState T.I v5 g.fvs).run σ5' = .ok (capp, σ6) →
                      (@ClassGen.motVarF2 RState T.I a.a.g a.a.c).run σ6 = .ok (mc, σ7) →
                      (@mkAppNF2 RState T.I mc (v3.drop g.ci.nPc ++ [capp])).run σ7 = .ok (concl, σ9) →
                      (∀ h ∈ g.fvs, LiveE σ9.store h) →
                      @CDone RState T.I a.a.g a.a.c a.a.x a.a.d a.σ
                        (g.fvs.map (Dread.fvarTyP σ9.store)) g.ihs concl σ9 := by
                    intro capp mc concl σ6 σ7 σ9 h6 h7 h9 hfv9
                    obtain ⟨σo1, σo2, hop1, hop2, hop3⟩ := hopened
                    refine @cdone_of RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                      hop1 hop2 hop3 ?hl hm3 hm4 ?hcapp h7 h9 ?hbs
                    case hl =>
                      rw [show (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf a.a.x).length = g.l from by rw [hlrec, hieq]]
                      exact hidone
                    case hcapp =>
                      dsimp only at hm5
                      have hm5' : StateT.run (@mkAppNF2 RState T.I v4 g.ci.ds) σ4 = _ := hm5
                      rw [@mkAppN_append RState T.I g.ci.ds g.fvs v4, StateT.run_bind, hm5']
                      exact h6
                    case hbs =>
                      rw [← T.store_eq σ9]
                      exact @binders_run RState T.I a.a.g σ9 g.fvs
                        (fun y hy => by rw [T.store_eq σ9]; exact hfv9 y hy)
                  refine P2.wpS_sat_ent (show _ ⊢ ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.Mem5 T a R ra t g.toPre4 g.l g.ihs x5 φ5 n1 v3
                      g.rt rt3 s.regs.rsp.toBitVec from ?_) ?_
                  · refine Entails.trans ?_ (ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.mem5_tmaj_fold T a R ra t g.toPre4 g.l g.ihs x5 φ5 n1
                      v3 w0 w1 w2 g.rt rt3 s.regs.rsp.toBitVec a.a.c hc htmat
                      [t0, t1, t2, t3, t4, t5, t6, t7] htmok (by rw [htmat]; exact hrdtm) hcok hrdX hrdk)
                    simp only [KAt, afterCall]
                    unfold ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.Slots5
                    simp only [cellsDown, sepConj_emp, sepConj_assoc]
                    try rw [h12]
                    try rw [hcieq]
                    try rw [hbuf]
                    try rw [show s1.regs.rax.toBitVec = BitVec.ofNat 64 n1 from by
                        apply BitVec.eq_of_toNat_eq
                        rw [BitVec.toNat_ofNat, hrax1, Nat.mod_eq_of_lt (by lia)]]
                    unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots ConclC.CctOpen ConclC.cc_groTmajHole ConLecheX86.Prove.F11.G4.Part144.Mt.groTmajHole
                    rw [show tmDs [t0, t1, t2, t3, t4, t5, t6, t7] = t3 from rfl,
                      show cctKinds [w0, w1, w2] = w2 from rfl,
                      pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
                      pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
                      pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil,
                      sepConj_emp, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves g.ciA t0,
                      ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves (g.ciA + 8#64) t1]
                    rw [ConclC.cc_region_join g.rt rt3 (4 * n1) (round8 (4 * n1))
                      (by
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                        have := a.rl.isLt
                        lia)
                      (by
                        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                        have := a.rl.isLt
                        lia)
                      (by unfold round8; lia)
                      (by
                        have h := hrt3
                        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
                        have := a.rl.isLt
                        lia)]
                    xnormt
                    xent
                  · exact ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.r_concl_from_call6 T hk nd han hmv hap hal a R ra t g σ5' x5 φ5 n1 v3
                      g.rt rt3 v5 _ hsp hbx h12 hbp hrax5' hlive5 hlrec5 hihl hfvl hwsl htmat5 hghl5
                      h14s h15s (by first | rfl | exact hdf) hkept h14 h15 ⟨s0, hs0, hargs, hacc⟩ hal16
                      hrep5 hgeo05 hka5 hext05
                      hphi5 hext05_pk hrtle5 hroom5 haddr5 hspine5 hbufn5 hcd5 hopened hsplive5 hlnF5
          · simp only [TmAt, if_neg hc] at htmat
            obtain ⟨hcia, hrt64, htmok⟩ := htmat
            simp only [RoomRecs, TmHeld, if_neg hc, P1.tmDefaultWords, pointsToWords64_cons,
              pointsToWords64_nil, sepConj_emp]
            rw [X86WP.Heap.pointsTo64_halves g.ciA
              (BitVec.ofNat 64 (g.ci.ind + g.ci.lvls * 4294967296))]
            have hrl2 := hroom.le2
            have hfv2 := haddr.fvs2
            have hws2 := haddr.ws2
            have hihs2 := haddr.ihs2
            have hrlb := a.rl.isLt
            have hcib : g.ciA.toNat + 64 ≤ a.rl.toNat := by rw [hcia]; lia
            have hci4 : (g.ciA + 4#64).toNat = g.ciA.toNat + 4 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              lia
            have hrdci : RdOK (g.ciA + 4#64) 4 := by
              refine room_rd T hacc ?_ ?_ <;> rw [hci4] <;> rw [hcia] at hcib ⊢ <;> lia
            xstep 1
            have hlvl : (BitVec.extractLsb' 32 32
                (BitVec.ofNat 64 (g.ci.ind + g.ci.lvls * 4294967296))).toNat = g.ci.lvls := by
              first
                | exact htmok.lvls
                | simpa [BitVec.extractLsb', hi32, P1.tmDefaultWords] using htmok.lvls
            xcallK hmc with ((⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim,
                ⟨a.a.x.cv.name, g.ci.lvls⟩⟩ : KArgs T.V NuArgs)) (frame := F4b)
            case hmem =>
              delta KAt
              dsimp only
              xent
            case h14 => first | exact h14 | (show s.regs.r14.toBitVec = _; rw [h14s]; exact h14)
            case h15 => first | exact h15 | (show s.regs.r15.toBitVec = _; rw [h15s]; exact h15)
            case hregs =>
              refine ⟨?_, ?_, hcctl.name, htmlv⟩
              · show (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 w0)).toNat = a.a.x.cv.name
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia))]
                first
                  | exact hcok.name
                  | simpa [BitVec.extractLsb', lo32] using hcok.name
              · show (BitVec.setWidth 64 (BitVec.extractLsb' 32 32
                    (BitVec.ofNat 64 (g.ci.ind + g.ci.lvls * 4294967296)))).toNat = g.ci.lvls
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia))]
                exact hlvl
            case hrep => exact hrep3
            case hn => exact Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop))
            case htop => exact Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop))
            case hlo => exact hlim
            case hneed => first | exact hneedS | (show a.lo.toNat + nd + 8 ≤ _; exact hneedS)
            case hacc => exact hka3
            case hxacc => trivial
            case harea => exact hareaS
            case hal => exact halS
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
              · rw [F7.callEntry_r14]; first | exact h14s | (rw [h14s]; exact h14) | exact h14
              · rw [F7.callEntry_r15]; first | exact h15s | (rw [h15s]; exact h15) | exact h15
              · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtC hm' (by xent)
            case hret =>
              intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
              obtain ⟨hrax4, hlive4⟩ := hres4
              delta KAt
              dsimp only
              have hnpc0 : g.ci.nPc = 0 := by
                first
                  | exact htmok.npc.symm
                  | simpa [lo32, P1.tmDefaultWords, BitVec.extractLsb'] using htmok.npc.symm
              have hds0 : g.ci.ds = [] := by
                have h := htmok.nds
                rw [hnpc0] at h
                first
                  | exact List.eq_nil_of_length_eq_zero h
                  | simpa using h
              have hci24 : (g.ciA + 24#64).toNat = g.ciA.toNat + 24 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              have hci8 : (g.ciA + 8#64).toNat = g.ciA.toNat + 8 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              have hrd24 : RdOK (g.ciA + 24#64) 8 := by
                refine room_rd T hacc ?_ ?_ <;> rw [hci24] <;> rw [hcia] at hcib ⊢ <;> lia
              have hrd8 : RdOK (g.ciA + 8#64) 4 := by
                refine room_rd T hacc ?_ ?_ <;> rw [hci8] <;> rw [hcia] at hcib ⊢ <;> lia
              rw [X86WP.Heap.pointsTo64_halves (g.ciA + 8#64) 0#64]
              have hv32 : v4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlive4
              have hrax4' : s4.regs.rax.toBitVec.toNat = v4 := by
                simp only [afterCall] at hrax4; exact hrax4
              xstep 5
              refine P2.wpS_sat_ent (SepProp.entails_trans
                (Entails.of_eq (emp_sepConj _).symm)
                (sepConj_mono_left (ConLecheX86.Prove.F11.G4.Part144.MinorTy.hsRO_nil (0#64 + BitVec.ofNat 64 (4 * 0))))) ?_
              xcallK han with ((⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim,
                  ⟨v4, 0#64, 0, []⟩⟩ : KArgs T.V AnA)) (frame := F5b)
              case hmem =>
                delta KAt
                dsimp only
                xent
              case h14 => first | exact h14 | (show s.regs.r14.toBitVec = _; rw [h14s]; exact h14)
              case h15 => first | exact h15 | (show s.regs.r15.toBitVec = _; rw [h15s]; exact h15)
              case hregs =>
                refine ⟨?_, rfl, rfl, ?_, hlive4, by simp⟩
                · show (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = v4
                  rw [BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by lia)),
                    BitVec.toNat_setWidth, hrax4', Nat.mod_eq_of_lt hv32]
                · show (0 : Nat) = (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 (0#64 : BitVec 64))).toNat - 0
                  decide
              case hrep => exact hrep4
              case hn =>
                exact Nat.le_trans hφ4
                  (Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop)))
              case htop =>
                exact Nat.le_trans hφ4
                  (Nat.le_trans hφ3 (Nat.le_trans hφ1 (Nat.le_trans hphi hftop)))
              case hlo => exact hlim
              case hneed => first | exact hneedS | (show a.lo.toNat + nd + 8 ≤ _; exact hneedS)
              case hacc => exact hka3.of_geom hgeo4
              case hxacc => trivial
              case harea => exact hareaS
              case hal => exact halS
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg hm'
                refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                · rw [F7.callEntry_r14]; first | exact h14s | (rw [h14s]; exact h14) | exact h14
                · rw [F7.callEntry_r15]; first | exact h15s | (rw [h15s]; exact h15) | exact h15
                · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtC hm' (by xent)
              case hret =>
                intro s5 v5 σ5' x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
                obtain ⟨hrax5, hlive5⟩ := hres5
                have hext05 : a.σ.store.Ext σ5'.store :=
                  ((hext.trans hext3).trans hext4).trans hext5
                have hext05_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ5'.store a.x.img x5.img :=
                  ConLecheX86.F2.Prove.F7.KPadsKept.trans hext ((hext3.trans hext4).trans hext5) hext_pk
                    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 ((hext3.trans hext4).trans hext5) hext1_pk
                      (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 (hext4.trans hext5) hext3_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4 hext5 hext4_pk hext5_pk)))
                have hka5 : KAcc T.V a.S a.B x5 := (hka3.of_geom hgeo4).of_geom hgeo5
                have hphi5 : φ5 ≤ a.φ :=
                  Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ1 hphi)))
                have htmat5 : TmAt T a g.toPre4 := by
                  simp only [TmAt, if_neg hc]; exact ⟨hcia, hrt64, htmok⟩
                have hghl5 : ConLecheX86.Prove.F11.G4.Part144.MinorTy.GhLive σ5'.store g.toPre4 g.ihs :=
                  ConLecheX86.Prove.F11.G4.Part144.MinorTy.ghLive_ext hext5 (ConLecheX86.Prove.F11.G4.Part144.MinorTy.ghLive_ext hext4 (ConLecheX86.Prove.F11.G4.Part144.MinorTy.ghLive_ext hext3 hlive))
                have hroom5 : IbRoomOK a.rb rt3 a.rl := by first | exact hroom3 | exact hroom8
                have hrtle5 : a.rt.toNat ≤ g.rt.toNat := by first | exact hrtle | lia
                have haddr5 : Addrs T a g.toPre4 g.rt := by first | exact haddr | exact haddr5
                have hspine5 : v3.length = n1 := by first | exact hlen3 | exact hlen3.symm | lia
                have hbufn5 : g.rt.toNat + 4 * n1 ≤ rt3.toNat := by
                  have h := hrt3
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
                  have h9 : 4 * n1 ≤ round8 (4 * n1) := by unfold round8; lia
                  have hrlb2 := a.rl.isLt
                  lia
                have hnpc5 : g.ci.nPc ≤ n1 := by rw [hnpc0]; lia
                have hsplive5 : ∀ h ∈ v3, LiveE σ5'.store h := fun h hh =>
                  (((ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.cc_spine_live T hrep.1.wf2 hlive.1 hm3 h hh).ext hext3).ext hext4).ext hext5
                have hlrec5 : g.l = (ConLecheX86.Prove.F11.G4.Part144.Mt.recsUpto a.a.x a.a.x.nF).length := by rw [hlrec, hieq]
                have hlnF5 : g.l ≤ a.a.x.nF := by
                  rw [hlrec5]
                  exact ConclC.cc_recsUpto_length_le a.a.x a.a.x.nF
                have hgeo05 : IGeom T a.x x5 :=
                  ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1)) hgeo3)
                    (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.trans hgeo4 hgeo5))
                have hrax5' : (afterCall s4 s5).regs.rax.toBitVec.toNat = v5 := by
                  first
                    | exact hrax5
                    | (simp only [afterCall] at hrax5 ⊢; exact hrax5)
                have hcd5 : ∀ (capp mc concl : Handle) (σ6 σ7 σ9 : RState),
                    (@mkAppNF2 RState T.I v5 g.fvs).run σ5' = .ok (capp, σ6) →
                    (@ClassGen.motVarF2 RState T.I a.a.g a.a.c).run σ6 = .ok (mc, σ7) →
                    (@mkAppNF2 RState T.I mc (v3.drop g.ci.nPc ++ [capp])).run σ7 = .ok (concl, σ9) →
                    (∀ h ∈ g.fvs, LiveE σ9.store h) →
                    @CDone RState T.I a.a.g a.a.c a.a.x a.a.d a.σ
                      (g.fvs.map (Dread.fvarTyP σ9.store)) g.ihs concl σ9 := by
                  intro capp mc concl σ6 σ7 σ9 h6 h7 h9 hfv9
                  obtain ⟨σo1, σo2, hop1, hop2, hop3⟩ := hopened
                  refine @cdone_of RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    hop1 hop2 hop3 ?hl hm3 hm4 ?hcapp h7 h9 ?hbs
                  case hl =>
                    rw [show (ConLecheX86.Prove.F11.G4.Part144.Mt.recsOf a.a.x).length = g.l from by rw [hlrec, hieq]]
                    exact hidone
                  case hcapp =>
                    dsimp only at hm5
                    have hm5' : StateT.run (@mkAppNF2 RState T.I v4 []) σ4 = _ := hm5
                    rw [hds0, @mkAppN_append RState T.I [] g.fvs v4, StateT.run_bind, hm5']
                    exact h6
                  case hbs =>
                    rw [← T.store_eq σ9]
                    exact @binders_run RState T.I a.a.g σ9 g.fvs
                      (fun y hy => by rw [T.store_eq σ9]; exact hfv9 y hy)
                refine P2.wpS_sat_ent (show _ ⊢ ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.Mem5 T a R ra t g.toPre4 g.l g.ihs x5 φ5 n1 v3
                    g.rt rt3 s.regs.rsp.toBitVec from ?_) ?_
                · refine Entails.trans ?_ (ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.mem5_cct_fold T a R ra t g.toPre4 g.l g.ihs x5 φ5 n1
                    v3 w0 w1 w2 g.rt rt3 s.regs.rsp.toBitVec hcok hrdX hrdk)
                  simp only [KAt, afterCall]
                  unfold ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.Slots5
                  simp only [cellsDown, sepConj_emp, sepConj_assoc]
                  try rw [h12]
                  try rw [hbuf]
                  try rw [show s1.regs.rax.toBitVec = BitVec.ofNat 64 n1 from by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_ofNat, hrax1, Nat.mod_eq_of_lt (by lia)]]
                  unfold ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots ConclC.CctOpen
                  simp only [RoomRecs, TmHeld, if_neg hc, P1.tmDefaultWords, pointsToWords64_cons,
                    pointsToWords64_nil, sepConj_emp]
                  rw [show cctKinds [w0, w1, w2] = w2 from rfl,
                    X86WP.Heap.pointsTo64_halves g.ciA
                      (BitVec.ofNat 64 (g.ci.ind + g.ci.lvls * 4294967296)),
                    X86WP.Heap.pointsTo64_halves (g.ciA + 8#64) 0#64]
                  rw [ConclC.cc_hsRO_nil, emp_sepConj]
                  rw [ConclC.cc_region_join g.rt rt3 (4 * n1) (round8 (4 * n1))
                    (by
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                      have := a.rl.isLt
                      lia)
                    (by
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                      have := a.rl.isLt
                      lia)
                    (by unfold round8; lia)
                    (by
                      have h := hrt3
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
                      have := a.rl.isLt
                      lia)]
                  xnormt
                  xent
                · exact ConLecheX86.F2.Prove.F11.G4.Part144.ConclC.r_concl_from_call6 T hk nd han hmv hap hal a R ra t g σ5' x5 φ5 n1 v3
                    g.rt rt3 v5 _ hsp hbx h12 hbp hrax5' hlive5 hlrec5 hihl hfvl hwsl htmat5 hghl5
                    h14s h15s (by first | rfl | exact hdf) hkept h14 h15 ⟨s0, hs0, hargs, hacc⟩ hal16
                    hrep5 hgeo05 hka5 hext05
                    hphi5 hext05_pk hrtle5 hroom5 haddr5 hspine5 hbufn5 hcd5 hopened hsplive5 hlnF5
      case hendw =>
        intro ra' a' s' hg hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; first | exact h14s | (rw [h14s]; exact h14) | exact h14
        · rw [F7.callEntry_r15]; first | exact h15s | (rw [h15s]; exact h15) | exact h15
        · exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.end_any_mtC hm' (by xent)

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy

import ConLecheX86.F2.Prove.F11.Nest.ContNewDefs
import ConLecheX86.F2.Prove.F11.Nest.CycleWarg
import ConLecheX86.F2.Prove.F11.Nest.ContNewRet
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.Nest.ContKey
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.NestSt (DCArgs WSArgs AGArgs resB01 walkStackSig dsClosedSig acceptSig)
open ConLecheX86.F2.Prove.F11.NestSt (dsClosedC walkStackC acceptC closedM dsClosedKC acceptKC)

section Model

variable {σ : Type} [IndCtx σ]

/-- **The names of the group** `nestGrowGroup` grows: the seed's names, then the mates, in order. -/
theorem growGroup_names (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx) (hi : Nat) (us : Handle)
    (ds : List Handle) : ∀ (cs : List Handle) (grp r : List (Handle × Handle)) (s s' : σ),
    (@nestGrowGroupF2 σ _ mode fe ctx hi us ds cs grp) s = .ok (r, s') →
      r.map Prod.fst = grp.map Prod.fst ++ cs
  | [], grp, r, s, s', h => by
    rw [nestGrowGroupF2] at h
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.append_nil]
  | c :: cs, grp, r, s, s', h => by
    rw [nestGrowGroupF2] at h
    obtain ⟨p, s1, -, h⟩ := am_bind_inv h
    have ih := growGroup_names mode fe ctx hi us ds cs _ r s1 s' h
    rw [ih, List.map_append]
    simp

/-- The group's length: one entry per seed and per mate. -/
theorem growGroup_length {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {hi : Nat} {us : Handle}
    {ds : List Handle} {cs : List Handle} {grp r : List (Handle × Handle)} {s s' : σ}
    (h : (@nestGrowGroupF2 σ _ mode fe ctx hi us ds cs grp) s = .ok (r, s')) :
    r.length = grp.length + cs.length := by
  have e := congrArg List.length (growGroup_names mode fe ctx hi us ds cs grp r s s' h)
  simpa using e

/-- A group member's name is the seed's or a mate's. -/
theorem growGroup_mem {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {hi : Nat} {us : Handle}
    {ds : List Handle} {cs : List Handle} {grp r : List (Handle × Handle)} {s s' : σ}
    (h : (@nestGrowGroupF2 σ _ mode fe ctx hi us ds cs grp) s = .ok (r, s')) {g : Handle × Handle}
    (hg : g ∈ r) : g.1 ∈ grp.map Prod.fst ∨ g.1 ∈ cs := by
  have e := growGroup_names mode fe ctx hi us ds cs grp r s s' h
  have : g.1 ∈ r.map Prod.fst := List.mem_map_of_mem hg
  rw [e, List.mem_append] at this
  exact this

/-- **`nestContNew`'s run, assembled** from the runs of its five steps. -/
theorem nestContNew_run {mode : ConLeche.CheckMode} {fe : EnvV} {ctx : NestCtx} {fuel : Nat}
    {prog : List NestHole} {kb : Nat} {n us : Handle} {ds : List Handle} {nPc : Nat} {cty : Handle}
    {ns : NestState} {s0 s1 s2 s3 s4 s5 : σ} {wp : List NestHole} {mates : List Handle}
    {grp : List (Handle × Handle)} {ns2 : NestState} {c : Bool}
    (hW : (@nestWalkStack σ _ ctx prog ds) s0 = .ok (wp, s1))
    (hM : (@nestFrameMates σ _ fe n) s1 = .ok (mates, s2))
    (hG : (@nestGrowGroupF2 σ _ mode fe ctx (ctx.hiAt wp.length) us ds mates [(n, cty)]) s2 = .ok (grp, s3))
    (hF : (@nestFrameF2 σ _ mode fe ctx fuel wp (ctx.hiAt wp.length) us ds nPc grp
      { keys := ns.keys, active := grp.map (fun g => (⟨g.1, us, ds⟩ : NestKey)) ++ ns.active,
        ctorNfs := ns.ctorNfs }) s3 = .ok (ns2, s4))
    (hC : (ds.allM fun x => do
      let b ← @fvarB σ _ coreWalkFuel x
      Pure.pure (decide (b ≤ ctx.hiAt 0)) : AM σ Bool) s4 = .ok (c, s5)) :
    (@nestContNewF2 σ _ mode fe ctx fuel prog kb n us ds nPc cty ns) s0 =
      .ok ((.nested (kb != 0), (NestState.mk (if c then nestAcceptGroup us ds grp ns2.keys else ns2.keys)
        ns.active ns2.ctorNfs)), s5) := by
  rw [nestContNewF2]
  simp only [bind, StateT.bind, Except.bind] at hC ⊢
  simp only [hW, hM, hG, hF, hC]
  rfl

end Model

variable (T : TierI) [XHost]

omit [XHost] in
/-- The eight slot words as eight cells, at the addresses `n(%rbp)` carries. -/
theorem slots_cells (b : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (b ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) =
      ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗
        ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [show b + 8#64 + 8#64 = b + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 16#64 + 8#64 = b + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 24#64 + 8#64 = b + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 32#64 + 8#64 = b + 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 40#64 + 8#64 = b + 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 48#64 + 8#64 = b + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-! ## Moves on the memory assertion -/

omit [XHost] in
/-- A pure factor as an existential over its own proof. -/
theorem pure_as_existsF (φ : Prop) (Q : SepProp) : (⌜φ⌝ ∗ Q) = ∃∗ _ : φ, Q := by
  refine SepProp.ext (funext fun h => ?_)
  rw [pure_sepConj]
  exact propext ⟨fun hh => ⟨hh.1, hh.2⟩, fun hh => ⟨hh.1, hh.2⟩⟩

/-- **Opening an existential of the memory assertion** of a `wpS` goal. -/
theorem wpS_openEF {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ a, wpS p Q E s (SepProp.Satisfies (P a))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ a, P a)) := by
  refine wpS_conseq (M' := fun m => ∃ a, SepProp.Satisfies (P a) m) (fun m hm => ?_) (wpS_exists h)
  obtain ⟨hh, ⟨a, ha⟩, hk⟩ := hm
  exact ⟨a, hh, ha, hk⟩

omit [XHost] in
/-- **One move on the memory assertion**. -/
theorem sat_replF' {P P' Q F : SepProp} {m : Mem 64} (hq : Q ⊢ P ∗ F) (hp : P ⊢ P') (h : m ⊨ Q) :
    m ⊨ P' ∗ F := Satisfies.mono (sepConj_mono_left hp) (Satisfies.mono hq h)

theorem wpS_rwF {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A B Rest : SepProp} (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) (h : wpS p Q E s (Satisfies (B ∗ Rest))) :
    wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => sat_replF' h1 h2 hm) h

/-- **A pure fact out of the memory** (`he` by `xent`). -/
theorem wpS_pureF {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {φ : Prop} (he : P ⊢ ⌜φ⌝ ∗ F)
    (h : φ → wpS p Q E s (Satisfies F)) : wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := Satisfies.mono he hm
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- **The four state words and their chains are the state** `ns` (folding `NsCells`). -/
theorem nsCells_intro (C kh ah nh nn : BitVec 64) (ns : NestState) (hnn : nn.toNat = ns.ctorNfs.size) :
    ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
      KChain kh ns.keys.toList.reverse ∗ KChain ah ns.active ∗ NfsChain nh ns.ctorNfs.toList.reverse ⊢
    NsCells C ns := by
  unfold NsCells
  refine entails_trans ?_ (sepExists_intro kh)
  refine entails_trans ?_ (sepExists_intro ah)
  refine entails_trans ?_ (sepExists_intro nh)
  refine entails_trans ?_ (sepExists_intro nn)
  exact pure_intro hnn

omit [XHost] in
theorem ex_intro_pureF {α : Type} {φ : α → Prop} {C : α → SepProp} (a : α) (h : φ a) :
    C a ⊢ ∃∗ x, ⌜φ x⌝ ∗ C x :=
  entails_trans (pure_intro h) (sepExists_intro (P := fun x => ⌜φ x⌝ ∗ C x) a)

theorem nctx_progF {X : BitVec 64} (ctx : NestCtx) (holes : List Handle) :
    NctxFix X ctx holes ⊢ NctxFix X ctx holes ∗ (ProgRO (X + 80#64) [] ∗ anyHeap) := by
  unfold NctxFix
  refine sepExists_elim fun cw => pure_elim fun hc => ?_
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, h10, hrd⟩ := id hc
  have hsp := wordsRO_split X cw 10
  have hd : cw.drop 10 = [0#64] := by
    rw [List.drop_eq_getElem_cons (by lia), List.drop_eq_nil_of_le (by lia)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some] at h10
    rw [h10]
  rw [hd, List.length_take, Nat.min_eq_left (by lia), pointsToWords64RO_cons, pointsToWords64RO_nil,
    sepConj_emp, show X + BitVec.ofNat 64 (8 * 10) = X + 80#64 from rfl] at hsp
  have hP : ((X + 80#64) ↦₆₄ᵣ 0#64) ⊢ ProgRO (X + 80#64) [] := by
    unfold ProgRO
    refine entails_trans ?_ (ex_intro_pureF (C := fun w => ((X + 80#64) ↦₆₄ᵣ w) ∗ HolesNRO (X + 80#64 + 8#64) [])
      (0#64) ⟨rfl, hrd.sub 80 8 (by lia)⟩)
    simp only [HolesNRO, sepConj_emp]
    exact entails_refl _
  have hs2 : (X ↦₆₄ᵣ* cw) ⊢ (X ↦₆₄ᵣ* cw.take 10) ∗ ((X + 80#64) ↦₆₄ᵣ 0#64) := by
    rw [hsp]; exact entails_refl _
  refine entails_trans (sepConj_mono_left (entails_trans (Lend.dup (ROPlain.pointsToWords64RO X cw))
    (sepConj_mono_right hs2))) ?_
  refine entails_trans ?_ (sepConj_mono (ex_intro_pureF cw hc)
    (sepConj_mono hP (entails_anyHeap (X ↦₆₄ᵣ* cw.take 10))))
  try dsimp only
  xent

/-- `nsCells_intro` at the frame's state `ns1Of`: the incoming keys and constructors' records, the new chain. -/
theorem nsCells_ns1 (x : IArgs T NKA) (grp : List (Handle × Handle)) (C kh ah nh nn : BitVec 64)
    (hnn : nn.toNat = x.a.ns.ctorNfs.size) :
    ((C + 88#64) ↦₆₄ kh) ∗ ((C + 96#64) ↦₆₄ ah) ∗ ((C + 104#64) ↦₆₄ nh) ∗ ((C + 112#64) ↦₆₄ nn) ∗
      KChain kh x.a.ns.keys.toList.reverse ∗ KChain ah (actOf T x grp ++ x.a.ns.active) ∗
      NfsChain nh x.a.ns.ctorNfs.toList.reverse ⊢
    NsCells C (ns1Of T x grp) :=
  nsCells_intro C kh ah nh nn (ns1Of T x grp) hnn

theorem prog_copy (C P L : BitVec 64) (ctx : NestCtx) (nh : List Handle) (prog wp : List NestHole)
    (h : (wp = [] ∧ L = C + 80#64) ∨ (wp = prog ∧ L = P)) :
    NctxFix C ctx nh ∗ ProgRO P prog ⊢ (NctxFix C ctx nh ∗ ProgRO P prog) ∗ (ProgRO L wp ∗ anyHeap) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine entails_trans (sepConj_mono_left (nctx_progF ctx nh)) ?_
    xent
  · refine entails_trans (sepConj_mono_right (dupRO (roPlain_ProgRO L wp))) ?_
    refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (entails_anyHeap emp)))
    rw [sepConj_emp]
    xent

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
syntax "sdropF " term : tactic
macro_rules
  | `(tactic| sdropF $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | with_reducible exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

omit [XHost] in
theorem ext_transF {a b c : Store} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c :=
  ⟨fun h e he => h2.nodes h e (h1.nodes h e he), Nat.le_trans h1.top h2.top, h2.cap.trans h1.cap, h2.ctx.trans h1.ctx⟩

omit [XHost] in
theorem isNameN_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : IsNameN st h) : IsNameN st' h := by
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, hx.node? hv⟩

omit [XHost] in
theorem viewLs_isSome {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : (st.lsLen? h).isSome) :
    (st'.viewLs? h).isSome := by
  unfold Store.lsLen? at hl
  rw [Option.isSome_map] at hl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [hx.viewLs? hv]; rfl

/-- A copy of the KEY as the plain `KeyRO` record (`ib_nest_ds_closed`, `ib_nest_accept_group` read it). -/
theorem key_roF (A : BitVec 64) (k : NestKey) (n : Nat) : KeyPRO A k n ⊢ KeyPRO A k n ∗ KeyRO A k :=
  entails_trans (dupRO (roPlain_KeyPRO A k n)) (sepConj_mono_right (KeyPRO.weaken A k n))

/-- The state the callees hand back, as `DoneMem`'s factor with its active list left open. -/
theorem nsPre_ex (C : BitVec 64) (v : NestFieldKind × NestState) (ns' : NestState)
    (h : nsPreAt v ns'.active = ns') : NsCells C ns' ⊢ ∃∗ act, NsCells C (nsPreAt v act) := by
  refine entails_trans ?_ (sepExists_intro ns'.active)
  rw [h]
  exact entails_refl _

set_option maxHeartbeats 4000000 in
theorem r_frame {k : Nat} (hk : XInfixAt newCode k) (nd ndF : Nat) (Q : Nat → Prop)
    (hnf : (restrictC (nfC T ndF) (fun a => Q a.a.fuel)).Meets 0 (Kraken.Labels.label! "ib_nest_frame"))
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (hag : (acceptKC T).Meets 0 (Kraken.Labels.label! "ib_nest_accept_group"))
    (hndF : ndF + 112 ≤ cStackSlack)
    (x : IArgs T NKA) (R : SepProp) (ra : Int64) (t : MachineData) (M : Mid T) (hQ : Q x.a.fuel) :
    (cuts2 T nd x R ra t).Region ((ncnC T nd).Outcome 0 x R ra t) (.frame M) := by
  xenter hk
  letI : IndCtx RState := T.I
  obtain ⟨hregs, hmid, hfix, hr8⟩ := hpre
  obtain ⟨hsp, hbp, hbx, h13, h12, h14, h15, hdf, hkept⟩ := hregs
  simp only [FrameMem, Slots, NsCells, pure_as_existsF, sepExists_sepConj, sepConj_sepExists] at hmem ⊢
  refine wpS_openEF fun kh => ?_
  refine wpS_openEF fun ah => ?_
  refine wpS_openEF fun nh => ?_
  refine wpS_openEF fun nn => ?_
  refine wpS_openEF fun hnn => ?_
  rw [slots_cells, ← hbp, ← hbx]
  have hwA : WrOK (s.regs.rbx.toBitVec + 96#64) 8 := by
    have := hfix.nsacc
    unfold NsAcc at this
    rw [hbx]
    exact this.within (by simp; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hslk := hfix.slack
  have hguard := hfix.guard
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hslk; lia
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 104) h104
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rbp.toBitVec from by rw [hbp]] at hsr hsw
  have hr8' : s.regs.r8.toBitVec = headOf T M := by rw [hr8]; rfl
  xrun hk
  rw [hr8', hbx]
  simp only [nkSig]
  refine wpS_rwF (by xent) (prog_copy x.a.C x.a.P M.L x.a.ctx x.a.nh x.a.prog M.wp hmid.wpL) ?_
  refine wpS_rwF (by xent) (nsCells_ns1 T x M.grp x.a.C kh (headOf T M) nh nn hnn) ?_
  refine wpS_callKWC T (F := ?F1) (by xtgt) (ibKWC_warg T hnf)
    (⟨x.S, x.B, x.fe, M.x1, M.σ1, M.φ1, x.lo, x.lim, x.rb, M.rt1, x.rl,
      ⟨x.a.mode, x.a.C, x.a.ctx, x.a.nh, M.L, M.wp, x.a.fuel, x.a.ctx.hiAt M.wp.length, x.a.K, x.a.key, x.a.nPc,
        M.G, M.grp, ns1Of T x M.grp⟩⟩ : IArgs T NFA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [IAt, nfSig]
    rw [show s.regs.rsp.toBitVec = s.regs.rbp.toBitVec from hsp.trans hbp.symm]
    xent
  case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
  case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
  case hregs =>
    obtain ⟨-, hsi, -, -, -, -, -, hds, hcn, -, hlv, -, hhi, hfv, hsort⟩ := hfix.regs
    have hfl : x.a.fuel < 2 ^ 64 := by rw [← hsi]; exact BitVec.isLt _
    have hwl : M.wp.length ≤ x.a.prog.length := by
      rcases hmid.wpL with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp
    have hhw : x.a.ctx.hiAt M.wp.length < 2 ^ 64 := by unfold NestCtx.hiAt at hhi ⊢; lia
    have hgl := growGroup_length (σ := RState) hmid.runG
    have hml := hmid.mlen
    refine ⟨hbx, ?_, rfl, ?_, h13, rfl, hmid.glive, fun h hh => LiveE.ext hmid.ext (hds h hh),
      viewLs_isSome hmid.ext hlv, fun g hg => ?_, ?_, ?_, Leaf.LiveL.ext hmid.ext hsort⟩
    · show (BitVec.ofNat 64 x.a.fuel).toNat = x.a.fuel
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfl]
    · show (BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length)).toNat = x.a.ctx.hiAt M.wp.length
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    · rcases growGroup_mem (σ := RState) hmid.runG hg with h | h
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
        rw [h]; exact isNameN_ext hmid.ext hcn
      · exact hmid.mnames _ h
    ·
      show M.wp.length ≤ x.a.ctx.hiAt M.wp.length ∧ M.grp.length < 2 ^ 58
      simp only [List.length_singleton] at hgl
      exact ⟨by unfold NestCtx.hiAt; lia, by lia⟩
    ·
      have hfv1 := Replace.FvMapOK.mono hmid.ext hfv
      show Replace.FvMapOK M.σ1.store (.holeImg x.a.ctx M.wp M.wp.length)
      rcases hmid.wpL with ⟨hw, -⟩ | ⟨hw, -⟩
      · rw [hw]
        obtain ⟨-, h1, h2, h3, -⟩ := hfv1
        exact ⟨Nat.le_refl _, h1, h2, h3, fun _ hl => absurd hl List.not_mem_nil⟩
      · rw [hw]; exact hfv1
  case hrep => exact hmid.rep
  case htop => exact Nat.le_trans hmid.φle hfix.top
  case hlo => exact hfix.slack
  case hneed =>
    show x.lo.toNat + ndF + 8 ≤ s.regs.rsp.toBitVec.toNat
    rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt
    unfold cStackSlack at hslk hndF
    lia
  case hroom => exact hmid.room
  case hw => exact ⟨⟨hfix.warg.1, NsRoomOK.mono (ns := ns1Of T x M.grp) hfix.warg.2 hmid.rtle⟩, hQ⟩
  case hacc => exact hmid.acc
  case hracc => exact hmid.racc
  case hxacc => exact hfix.nsacc
  case harea =>
    show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
    have := hfix.area.below (n := 112) (by unfold cStackSlack at hslk; lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have hal := hfix.al
    rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := t.regs.rsp.toBitVec.isLt
    lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [ncnC]
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · sdropF hm'
  case hret =>
    rintro s1 ns2 σ2 x2 φ2 rt2 hm2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
    simp only [IAt, nfSig, nsOutR]
    refine wpS_pureF (φ := NsRoomOK ns2 rt2) (by xent) (fun hnsr2 => ?_)
    refine wpS_rwF (A := RoomBytes x.rt (M.rt1.toNat - x.rt.toNat) ∗ RoomBytes M.rt1 (rt2.toNat - M.rt1.toNat))
      (by xent) (roomSpan_join hmid.rtle hrt2) ?_
    xrun hk
    refine wpS_rwF (by xent) (key_roF x.a.K x.a.key x.a.nPc) ?_
    have hext12 : x.σ.store.Ext σ2.store := ext_transF hmid.ext hext2
    have hext12_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hmid.ext hext2 hmid.ext_pk hext2_pk
    xcallIE hdc with (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.lo, x.lim, x.rb, rt2, x.rl,
      ⟨x.a.C, x.a.ctx, x.a.nh, x.a.K, x.a.key⟩⟩ : IArgs T DCArgs) (frame := F2)
    case hmem =>
      simp only [IAt, dsClosedSig, DCArgs.cells]
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
    case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
    case hregs =>
      obtain ⟨-, -, -, -, -, -, -, hds, -⟩ := hfix.regs
      exact ⟨hbx, h13, fun h hh => LiveE.ext hext12 (hds h hh)⟩
    case hxargs => trivial
    case hrep => exact hrep2
    case htop => exact Nat.le_trans hφ2 (Nat.le_trans hmid.φle hfix.top)
    case hlo => exact hfix.slack
    case hneed =>
      show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt
      unfold cStackSlack at hslk
      lia
    case hroom => exact hroom2
    case hacc => exact hka2
    case hracc => exact hmid.racc.mono hrt2 hroom2.le2
    case hxacc => trivial
    case harea =>
      show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
      have := hfix.area.below (n := 112) (by unfold cStackSlack at hslk; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have hal := hfix.al
      rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt
      lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      rw [ncnC]
      refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · sdropF hm'
    case hret =>
      rintro s3 c σ3 x3 φ3 rt3 hm3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
      have henv13 : x3.env = x.x.env := henv3.trans (henv2.trans hmid.env)
      simp only [IAt, dsClosedSig, DCArgs.cells]
      have hrax : s3.regs.rax.toBitVec = if c then 1#64 else 0#64 := hres3
      have hgeo13 : IGeom T x.x x3 := ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hmid.geom hgeo2) hgeo3
      have hext13 : x.σ.store.Ext σ3.store := ext_transF hext12 hext3
      have hext13_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans hext12 hext3 hext12_pk hext3_pk
      have hφ13 : φ3 ≤ x.φ := Nat.le_trans hφ3 (Nat.le_trans hφ2 hmid.φle)
      have hrt13 : x.rt.toNat ≤ rt3.toNat := Nat.le_trans hmid.rtle (Nat.le_trans hrt2 hrt3)
      refine wpS_rwF (A := RoomBytes x.rt (rt2.toNat - x.rt.toNat) ∗ memRegion rt2 (rt3.toNat - rt2.toNat))
        (by xent) (entails_trans (sepConj_mono_right (roomSpan_of_mem _ _))
          (roomSpan_join (Nat.le_trans hmid.rtle hrt2) hrt3)) ?_
      xrun hk
      ·
        rename_i hz
        have hc : c = false := by
          cases c
          · rfl
          · rw [hrax] at hz; exact absurd hz (by decide)
        subst hc
        have hrun := nestContNew_run (σ := RState) (mode := x.a.mode) (kb := x.a.kb) (nPc := x.a.nPc)
          (fuel := x.a.fuel) hmid.runW hmid.runM hmid.runG hm2 hm3
        simp only [Bool.false_eq_true, ite_false] at hrun
        xcut (.done M (.nested (x.a.kb != 0), NestState.mk ns2.keys x.a.ns.active ns2.ctorNfs) σ3 x3 φ3 rt3)
        · refine ⟨⟨hsp, hbp, hbx, h13, h14, h15, rfl, hkept⟩, ⟨hrun, hrep3, hgeo13, hka3, hext13, hφ13, hext13_pk, hrt13,
            hroom3, NsRoomOK.mono (ns := ns2) hnsr2 hrt3, henv13⟩, hfix, hmid⟩
        · have h1 := sat_replF' (P := NsCells x.a.C ns2) (by xent)
            (nsPre_ex x.a.C (.nested (x.a.kb != 0), NestState.mk ns2.keys x.a.ns.active ns2.ctorNfs) ns2 rfl) hm
          have h2 := sat_replF' (P := KeyRO x.a.K x.a.key ∗
            ProgRO M.L M.wp ∗ GrpRO M.G M.grp ∗ anyHeap ∗ KChain ah x.a.ns.active) (by xent)
            (entails_anyHeap _) h1
          rw [hsp, ← hbp] at h2
          simp only [DoneMem, Slots, nkSig]
          rw [slots_cells, ← hbp]
          xsep h2
      ·
        rename_i hz
        have hc : c = true := by
          cases c
          · rw [hrax] at hz; exact absurd hz (by decide)
          · rfl
        subst hc
        have hrun := nestContNew_run (σ := RState) (mode := x.a.mode) (kb := x.a.kb) (nPc := x.a.nPc)
          (fuel := x.a.fuel) hmid.runW hmid.runM hmid.runG hm2 hm3
        simp only [ite_true] at hrun
        have hgl : 8 * (M.grp.length + 1) ≤ 2 ^ 64 := by
          have := hmid.alloc; have := hmid.nz; have := M.rt1.isLt; lia
        refine wpS_callKWC T (F := ?F3) (by xtgt) hag
          (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.lo, x.lim, x.rb, rt3, x.rl,
            ⟨x.a.C, ns2, x.a.K, x.a.key, M.G, M.grp⟩⟩ : IArgs T AGArgs)
          ?hmem3 ?h14c ?h15c ?hregs3 ?hrep3 ?htop3 ?hlo3 ?hneed3 ?hroom3 ?hw3 ?hacc3 ?hracc3 ?hxacc3 ?harea3
          ?hal3 ?hdf3 ?hret3 ?hend3
        case hmem3 =>
          simp only [IAt, acceptSig, AGArgs.cells]
          xent
        case h14c => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hfix.S
        case h15c => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hfix.B
        case hregs3 => exact ⟨hbx, h13, rfl, hgl⟩
        case hrep3 => exact hrep3
        case htop3 => exact Nat.le_trans hφ13 hfix.top
        case hlo3 => exact hfix.slack
        case hneed3 =>
          show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
          rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := t.regs.rsp.toBitVec.isLt
          unfold cStackSlack at hslk
          lia
        case hroom3 => exact hroom3
        case hw3 => exact hfix.warg.1
        case hacc3 => exact hka3
        case hracc3 => exact hmid.racc.mono (Nat.le_trans hrt2 hrt3) hroom3.le2
        case hxacc3 => exact hfix.nsacc
        case harea3 =>
          show StackArea x.lo (s.regs.rsp.toBitVec - 8#64)
          have := hfix.area.below (n := 112) (by unfold cStackSlack at hslk; lia)
          rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
            at this
        case hal3 =>
          show s.regs.rsp.toBitVec.toNat % 16 = 0
          have hal := hfix.al
          rw [hsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := t.regs.rsp.toBitVec.isLt
          lia
        case hdf3 => first | rfl | exact hdf
        case hend3 =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl ?_)
          rw [ncnC]
          refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ hkept ?_
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · sdropF hm'
        case hret3 =>
          rintro s4 ns3 σ4 x4 φ4 rt4 hm4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4 henv4
          simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm4
          obtain ⟨hns3, hσ4⟩ := hm4
          subst hns3 hσ4
          simp only [IAt, acceptSig, AGArgs.cells, nsOutR]
          refine wpS_rwF (A := RoomBytes x.rt (rt3.toNat - x.rt.toNat) ∗ RoomBytes rt3 (rt4.toNat - rt3.toNat))
            (by xent) (roomSpan_join hrt13 hrt4) ?_
          xrun hk
          xcut (.done M (.nested (x.a.kb != 0),
            NestState.mk (nestAcceptGroup x.a.key.lvls x.a.key.ds M.grp ns2.keys) x.a.ns.active ns2.ctorNfs)
            σ3 x4 φ4 rt4)
          · refine ⟨⟨hsp, hbp, hbx, h13, h14, h15, rfl, hkept⟩, ⟨hrun, hrep4, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo13 hgeo4, hka4,
              ext_transF hext13 hext4, Nat.le_trans hφ4 hφ13, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext13 hext4 hext13_pk hext4_pk,
              Nat.le_trans hrt13 hrt4, hroom4,
              NsRoomOK.mono (ns := ns2) hnsr2 (Nat.le_trans hrt3 hrt4), henv4.trans henv13⟩, hfix, hmid⟩
          · have h1 := sat_replF' (P := NsCells x.a.C
                { keys := nestAcceptGroup x.a.key.lvls x.a.key.ds M.grp ns2.keys, active := ns2.active,
                  ctorNfs := ns2.ctorNfs }) (by xent)
              (nsPre_ex x.a.C (.nested (x.a.kb != 0),
                NestState.mk (nestAcceptGroup x.a.key.lvls x.a.key.ds M.grp ns2.keys) x.a.ns.active ns2.ctorNfs)
                _ rfl) hm
            have h2 := sat_replF' (P := KeyRO x.a.K x.a.key ∗ GrpRO M.G M.grp ∗
              ProgRO M.L M.wp ∗ anyHeap ∗ KChain ah x.a.ns.active) (by xent) (entails_anyHeap _) h1
            rw [hsp, ← hbp] at h2
            simp only [DoneMem, Slots, nkSig]
            rw [slots_cells, ← hbp]
            xsep h2

end ConLecheX86.F2.Prove.F11.Nest.ContNew

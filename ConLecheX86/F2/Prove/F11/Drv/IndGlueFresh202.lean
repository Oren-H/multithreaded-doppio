import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockShape
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Copies.BelowKeepH2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.QuotAt
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.EnvKeepRead
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

/-! ## Why the field as stated is empty -/

/-! ## What `Ext` does carry, and the transport the chosen repair needs -/

theorem fresh_ext {st st' : Store} {cs : List CInfoH} (hF : Block.Fresh st cs)
    (hext : Store.Ext st st') (hd : ∀ c ∈ cs, st'.declOf c.cv.name = st.declOf c.cv.name) :
    Block.Fresh st' cs where
  names := fun c hc => by
    obtain ⟨v, hv⟩ := hF.names c hc
    exact ⟨v, hext.node? hv⟩
  nodup := hF.nodup
  undecl := fun c hc => by rw [hd c hc]; exact hF.undecl c hc

def DeclKept (cs : List CInfoH) (st st' : Store) : Prop :=
  ∀ c ∈ cs, st'.declOf c.cv.name = st.declOf c.cv.name

/-- `fresh_ext` at the named clause. -/
theorem fresh_of_declKept {st st' : Store} {cs : List CInfoH} (hF : Block.Fresh st cs)
    (hext : Store.Ext st st') (hd : DeclKept cs st st') : Block.Fresh st' cs :=
  fresh_ext hF hext hd

section Producer

open ConLecheX86.Model.Arms

variable [X86WP.XHost]

theorem fail_ne_ok {σ α : Type} {e : ConLecheX86.Model.Ind.CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := nomatch h

/-- **The block check's own duplicate guard, read back**: `checkBlockQ`
begins with `if !nameNodup ctorNames || !nameNodup p₀.memberNames then fail …`, so an `.ok` of call 3 carries
both tests, whatever happened afterwards. This is the `nodup` component's source INSIDE each of the two groups;
the cross-group part (a constructor at a member's name) comes from the per-constant check at the pass's grown
view, not from here. -/
theorem checkBlockQ_nodup {σ : Type} [IndCtx σ] {mode : ConLeche.CheckMode} {fe : EnvV}
    {block : List CInfoH} {p₀ : BlockShape} {Q : List ProjTableH} {s s' : σ}
    (h : (checkBlockQ mode fe block p₀ : AM σ _) s = .ok (Q, s')) :
    nameNodup (p₀.allCtors.map (·.1.name)) = true ∧ nameNodup p₀.memberNames = true := by
  revert h
  unfold checkBlockQ
  cases h1 : nameNodup (p₀.allCtors.map (·.1.name)) <;>
    cases h2 : nameNodup p₀.memberNames <;>
    intro h <;> simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.or_self, Bool.or_true,
      Bool.true_or, Bool.false_or, ite_true, ite_false] at h ⊢ <;>
    first
      | exact ⟨trivial, trivial⟩
      | rfl
      | exact ⟨rfl, rfl⟩
      | exact (fail_ne_ok h).elim
      | simp only [fail, throw, throwThe, MonadExceptOf.throw] at h

theorem declOf_zero_of_declared_rep {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {n : Handle}
    (hrep : F2.Prove.Env.EnvRep st V img e) (h : V.base.declared st n = false) :
    st.declOf n = 0 := by
  cases hz : st.declOf n with
  | zero => rfl
  | succ k =>
    exfalso
    obtain ⟨v, hv⟩ := hrep.decl_name n (by rw [hz]; exact Nat.succ_ne_zero k)
    obtain ⟨-, hk⟩ := hrep.word n v hv
    have hoff := hk k hz
    have hlt : k < e.off.length := by
      rcases Nat.lt_or_ge k e.off.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hoff; exact absurd hoff (by simp)
    have hsize : k < V.base.consts.size := by rw [← hrep.off_len]; exact hlt
    have hsome : V.base.consts[k]? = some V.base.consts[k] := Array.getElem?_eq_getElem hsize
    have hfh : V.base.findH st n = V.base.consts[k]? := ConLecheX86.Prove.Env.findH_succ hz
    unfold EnvT.declared at h
    rw [hfh, hsome] at h
    exact absurd h (by simp)

def FreshPremise (T : TierI) : Prop :=
  ∀ {mode : ConLeche.CheckMode} {fe : EnvV} {img : StoreImg2} {en : ConLecheX86.Prove.Env.EnvImg}
    {blk : List CInfoH} {p : BlockShape} {Q : List ProjTableH} {cs : List CInfoH}
    {c0 c1 c2 : RState},
    F2.Prove.F7.EnvOKW fe c0.store img en →
    (∀ ms ∈ p.members, ms.declared.name = ms.cvT.name) →
    (∀ c ∈ cs, G2.CInfoLive c2.store c) →
    @checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1) →
    @blockConstantsF2 RState T.I p c1 = .ok (cs, c2) →
    Block.Fresh c2.store cs

section Inversion

theorem findV_eq_of_decl {st st' : Store} (hd : st'.decl = st.decl) (V : EnvV) (n : Handle) :
    V.findV st' n = V.findV st n := by
  have h0 : st'.declOf n = st.declOf n := by unfold Store.declOf; rw [hd]
  unfold EnvV.findV EnvT.findH
  rw [h0]

theorem findV_of_ovlX {V V' : EnvV} (h : CheckBlock.OvlX V V') {st : Store} {n : Handle}
    (hm : (V'.findV st n).isSome = false) : (V.findV st n).isSome = false := by
  obtain ⟨cs, rfl⟩ := h
  unfold EnvV.findV at hm ⊢
  dsimp only at hm ⊢
  rw [List.find?_append] at hm
  cases hc : cs.find? (fun c => c.cv.name == n) with
  | some c => rw [hc] at hm; simp at hm
  | none =>
    rw [hc] at hm
    simpa using hm

def MissIn {α : Type} (V : EnvV) (ns : List Handle) (x : AM RState α) : Prop :=
  ∀ s a s', x s = .ok (a, s') → ∀ n ∈ ns, (V.findV s.store n).isSome = false

theorem MissIn.nil {α : Type} (V : EnvV) (x : AM RState α) : MissIn V [] x :=
  fun _ _ _ _ _ hn => nomatch hn

/-- The first component alone, which needs no keeping: its run starts at the entry state. -/
theorem MissIn.bind_left {α β : Type} {V : EnvV} {ns : List Handle} {x : AM RState α}
    {f : α → AM RState β} (h1 : MissIn V ns x) : MissIn V ns (x >>= f) := by
  intro s b s' hr n hn
  obtain ⟨a, s1, hx, -⟩ := CheckBlock.cb_am_bind_ok hr
  exact h1 s a s1 hx n hn

/-- The second component alone, which needs the first to keep the declaration words. -/
theorem MissIn.bind_right {α β : Type} {V : EnvV} {ns : List Handle} {x : AM RState α}
    {f : α → AM RState β} (hdk : ConLecheX86.Prove.F11.DeclKeepA.DK x)
    (h2 : ∀ a, MissIn V ns (f a)) : MissIn V ns (x >>= f) := by
  intro s b s' hr n hn
  obtain ⟨a, s1, hx, hf⟩ := CheckBlock.cb_am_bind_ok hr
  have hdecl : s1.store.decl = s.store.decl := congrArg Prod.fst (hdk s a s1 hx)
  rw [← findV_eq_of_decl hdecl]
  exact h2 a s1 b s' hf n hn

/-- Two name lists of the SAME run. -/
theorem MissIn.append {α : Type} {V : EnvV} {ns1 ns2 : List Handle} {x : AM RState α}
    (h1 : MissIn V ns1 x) (h2 : MissIn V ns2 x) : MissIn V (ns1 ++ ns2) x := by
  intro s a s' hr n hn
  rcases List.mem_append.mp hn with h | h
  · exact h1 s a s' hr n h
  · exact h2 s a s' hr n h

/-- Both branches of a guard. -/
theorem MissIn.ite {α : Type} {V : EnvV} {ns : List Handle} {c : Prop} [Decidable c]
    {a b : AM RState α} (ha : MissIn V ns a) (hb : MissIn V ns b) :
    MissIn V ns (if c then a else b) := by
  intro s x s' hr n hn
  by_cases h : c
  · rw [if_pos h] at hr; exact ha s x s' hr n hn
  · rw [if_neg h] at hr; exact hb s x s' hr n hn

/-- A `fail` has no accepting run, so it misses everything. -/
theorem MissIn.fail {α : Type} (T : TierI) (V : EnvV) (ns : List Handle)
    (e : ConLecheX86.Model.Ind.CheckError) :
    MissIn V ns (@ConLecheX86.Model.Ind.fail RState α e) :=
  fun _ _ _ hr _ _ => (fail_ne_ok hr).elim

/-- **The leaf**: the tier's constant check itself, by the producer's own `hccv`. -/
theorem MissIn.ccv (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (V : EnvV) (cv : CValH) (aO aR aS : Bool) :
    MissIn V [cv.name] (@checkConstantVal RState T.I mode V cv aO aR aS) := by
  intro s u s' hr n hn
  rw [List.mem_singleton.mp hn]
  exact hccv V cv aO aR aS s s' u hr

theorem MissIn.bind_right_post {α β : Type} {V : EnvV} {ns : List Handle} {x : AM RState α}
    {Q : α → Prop} {f : α → AM RState β} (hdk : ConLecheX86.Prove.F11.DeclKeepA.DK x)
    (hpost : CheckBlock.cbPost x Q) (h2 : ∀ a, Q a → MissIn V ns (f a)) :
    MissIn V ns (x >>= f) := by
  intro s b s' hr n hn
  obtain ⟨a, s1, hx, hf⟩ := CheckBlock.cb_am_bind_ok hr
  have hdecl : s1.store.decl = s.store.decl := congrArg Prod.fst (hdk s a s1 hx)
  rw [← findV_eq_of_decl hdecl]
  exact h2 a (hpost s a s1 hx) s1 b s' hf n hn

/-- One member's former: its check is the stage's first instruction. -/
theorem missIn_checkBlockTele (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : MemberShape) :
    MissIn fe [ms.cvT.name] (@checkBlockTeleF2 RState T.I mode fe nP ms) := by
  unfold checkBlockTeleF2
  exact MissIn.bind_left (MissIn.ccv T hccv mode fe ms.cvT false false false)

theorem missIn_checkBlockTeles (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat)
    (hdkT : ∀ ms : MemberShape, ConLecheX86.Prove.F11.DeclKeepA.DK
      (@checkBlockTeleF2 RState T.I mode fe nP ms)) :
    ∀ L : List MemberShape,
      MissIn fe (L.map (·.cvT.name)) (@checkBlockTelesF2 RState T.I mode fe nP L)
  | [] => MissIn.nil _ _
  | ms :: rest => by
    show MissIn fe ((ms :: rest).map (·.cvT.name))
      (do let r ← @checkBlockTeleF2 RState T.I mode fe nP ms
          let rs ← @checkBlockTelesF2 RState T.I mode fe nP rest
          pure (r :: rs))
    exact MissIn.append
      (MissIn.bind_left (missIn_checkBlockTele T hccv mode fe nP ms))
      (MissIn.bind_right (hdkT ms) fun _ =>
        MissIn.bind_left (missIn_checkBlockTeles T hccv mode fe nP hdkT rest))

/-- The stage: the head member's former and then the rest's. An empty block
fails before any check, which is why the `nil` arm needs nothing. -/
theorem missIn_checkBlockInds (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool)
    (hdkT : ∀ ms : MemberShape, ConLecheX86.Prove.F11.DeclKeepA.DK
      (@checkBlockTeleF2 RState T.I mode fe p.nP ms)) :
    MissIn fe (p.members.map (·.cvT.name)) (@checkBlockIndsF2 RState T.I mode fe p isRec) := by
  unfold checkBlockIndsF2
  cases h : p.members with
  | nil => exact MissIn.nil _ _
  | cons ms rest =>
    exact MissIn.append
      (MissIn.bind_left (missIn_checkBlockTele T hccv mode fe p.nP ms))
      (MissIn.bind_right (hdkT ms) fun a => by
        obtain ⟨-, -⟩ := a
        exact MissIn.bind_left (missIn_checkBlockTeles T hccv mode fe p.nP hdkT rest))

/-- The pass, whose first step is the formers' stage. -/
theorem missIn_checkBlockPass (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool)
    (hdkT : ∀ ms : MemberShape, ConLecheX86.Prove.F11.DeclKeepA.DK
      (@checkBlockTeleF2 RState T.I mode fe p.nP ms)) :
    MissIn fe (p.members.map (·.cvT.name)) (@checkBlockPassOnceF2 RState T.I mode fe p isRec) := by
  unfold checkBlockPassOnceF2
  exact MissIn.bind_left (missIn_checkBlockInds T hccv mode fe p isRec hdkT)

/-- **The reduced members carry the same names**, which is what moves the pass's conclusion (about the reduced
list) to the premise's (about the original members). One reading of `RMRel`, whose relation is `m' = { m with cvT := { m.cvT with type := ty } }`. -/
theorem rmrel_names : ∀ {ms v : List MemberShape}, CheckBlock.RMRel ms v →
    v.map (·.cvT.name) = ms.map (·.cvT.name)
  | _, _, h => by
    induction h with
    | nil => rfl
    | @cons a b as bs hab _ ih =>
      obtain ⟨ty, rfl⟩ := hab
      simpa using ih

theorem missIn_checkBlockQ
    (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (blk : List CInfoH) (p : BlockShape)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T) :
    MissIn fe (p.members.map (·.cvT.name)) (@checkBlockQ RState T.I mode fe blk p) := by
  have dk_pinBoolTrue : ∀ T : TierI, ConLecheX86.Prove.F11.DeclKeepA.DK (@pinBoolTrueF2 RState T.I) :=
    ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrueF2
  have dk_pinBoolFalse : ∀ T : TierI, ConLecheX86.Prove.F11.DeclKeepA.DK (@pinBoolFalseF2 RState T.I) :=
    ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalseF2
  have dk_checkBlockTele : ∀ T : TierI, ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T →
      ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : MemberShape),
        ConLecheX86.Prove.F11.DeclKeepA.DK (@checkBlockTeleF2 RState T.I mode fe nP ms) :=
    fun T h mode fe nP ms => ConLecheX86.Prove.F11.Drv.DkInds.dk_checkBlockTeleF2 T h mode fe nP ms
  have dk_reduceMembers : ∀ T : TierI, ConLecheX86.Prove.F11.DeclKeepA.KeepsFlagsF2 T →
      ∀ (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : List MemberShape),
        ConLecheX86.Prove.F11.DeclKeepA.DK (@reduceMembersF2 RState T.I mode fe nP ms) :=
    fun T h mode fe nP ms => ConLecheX86.Prove.F11.Drv.DeclKeepRM.dk_reduceMembersF2 T h mode fe nP ms
  have hdkT := dk_checkBlockTele T hkf mode fe p.nP
  have hdkRM := dk_reduceMembers T hkf mode fe p.nP
  unfold checkBlockQ
  refine MissIn.ite (MissIn.fail T _ _ _) ?_
  refine MissIn.bind_right (dk_pinBoolTrue T) fun bt => ?_
  refine MissIn.bind_right (dk_pinBoolFalse T) fun bf => ?_
  refine MissIn.ite (MissIn.fail T _ _ _) ?_
  refine MissIn.bind_right_post (hdkRM _) (@ConLecheX86.F2.Prove.F11.Drv.CheckBlock.reduceMembers_post RState T.I mode fe p.nP p.members)
    fun ms hrel => ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.Drv.DeclKeep.dk_blockIsRecF2 T p) fun isRec => ?_
  refine MissIn.bind_left ?_
  have h := missIn_checkBlockPass T hccv mode fe { p with members := ms } isRec hdkT
  rw [rmrel_names hrel] at h
  exact h

end Inversion

end Producer

end ConLecheX86.F2.Prove.F11.Drv

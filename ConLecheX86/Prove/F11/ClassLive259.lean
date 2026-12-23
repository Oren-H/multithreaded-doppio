import ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc
import ConLecheX86.Prove.F11.Blk.DecDLive
import ConLecheX86.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.Prove.F11.DgenLive

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry)
open ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc (CSrc MSrc targetMajorOf_post)
open ConLecheX86.Prove.F11.Blk.DecDLive (rbl_decCV_live)
open ConLecheX86.Prove.F11.G4.Part144.EntryModel (live_of_decode_w90 live_of_denoteEList_w90)

namespace ConLecheX86.Prove.F11.ClassLive259

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 1. Leaves: name nodes, level-list nodes, and the view's entries -/

/-- A handle whose name decodes is a NAME NODE (`G4T.FSpec.NameNode`, as `ib_class_former_ty` reads it). -/
theorem nameNode_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    G4T.FSpec.NameNode st h := by
  cases hv : st.node? h with
  | none => rw [Store.decodeN, Store.viewN?, hv] at hd; simp at hd
  | some w =>
    cases w with
    | n v => exact ⟨v, hv⟩
    | e _ => rw [Store.decodeN, Store.viewN?, hv] at hd; simp at hd
    | l _ => rw [Store.decodeN, Store.viewN?, hv] at hd; simp at hd
    | ls _ => rw [Store.decodeN, Store.viewN?, hv] at hd; simp at hd
    | s _ => rw [Store.decodeN, Store.viewN?, hv] at hd; simp at hd
    | bs _ => rw [Store.decodeN, Store.viewN?, hv] at hd; simp at hd

/-- A handle whose level list decodes is an `ls` NODE (`G4T.FSpec.LsNode`). -/
theorem lsNode_of_decodeLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome = true) :
    G4T.FSpec.LsNode st h := by
  cases hv : st.viewLs? h with
  | none => rw [Store.decodeLs, hv] at hd; simp at hd
  | some vs => exact ⟨vs, hv⟩

/-- Every element of a list the store decodes with `mapM` decodes itself. -/
theorem mem_isSome_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, (f x).isSome = true
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, rest, hrest, -⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hb]; rfl
    · exact mem_isSome_of_mapM hrest x hx

/-- A constant that decodes has common data that decodes (every arm of `Store.decCI` binds `decCV` first). -/
theorem decCV_isSome_of_decCI {st : Store} {ci : CInfoH} (h : (st.decCI ci).isSome = true) :
    (st.decCV ci.cv).isSome = true := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  cases ci <;> dsimp only [CInfoH.cv] <;>
    simp only [Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc <;>
    (first
      | (obtain ⟨a, ha, -⟩ := hc; rw [ha]; rfl)
      | (obtain ⟨a, ha, -, -, -⟩ := hc; rw [ha]; rfl))

/-- **An entry of the view has live common data**: the overlay's constants decode (`OvlDec`) and the table's
do (`EnvDec`, through `EnvT.decode`'s `mapM`), and a constant whose common data decodes is `G2.CVLiveN`. -/
theorem cvLiveN_of_viewEntry {st : Store} {fe : EnvV} {ci : CInfoH}
    (hov : OvlDec st fe) (hbd : EnvDec st fe) (hv : ViewEntry fe ci) : G2.CVLiveN st ci.cv := by
  refine rbl_decCV_live (decCV_isSome_of_decCI ?_)
  rcases hv with hm | ⟨k, hk⟩
  · exact hov ci hm
  · obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp hbd
    simp only [EnvT.decode, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨cs, hcs, rest⟩ := he
    refine mem_isSome_of_mapM hcs ci ?_
    obtain ⟨hlt, he'⟩ := Array.getElem?_eq_some_iff.mp hk
    exact he' ▸ Array.getElem_mem_toList hlt

/-- **A class's constructor has live common data**: `CSrc`'s two sources, the block's shape and the view. -/
theorem cvLiveN_of_csrc {st : Store} {fe : EnvV} {p : Ind.BlockShape} {c : CValH × Nat}
    (hsh : G2.ShapeLive st p) (hov : OvlDec st fe) (hbd : EnvDec st fe) (h : CSrc fe p c) :
    G2.CVLiveN st c.1 := by
  rcases h with ⟨mb, hmb, hc⟩ | ⟨nPc, nF, T, hv⟩
  · exact (hsh.1 mb hmb).2.2 c hc
  · exact cvLiveN_of_viewEntry hov hbd hv

/-- Two handle lists that decode to the same expressions are the same list (`decodeE_inj` elementwise). -/
theorem eq_of_denoteEList {st : Store} (hwf : st.WF) :
    ∀ {as bs : List Handle} {xs : List Expr},
      denoteEList st as = some xs → denoteEList st bs = some xs → as = bs
  | [], [], _, _, _ => rfl
  | [], b :: bs, xs, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at ha
    subst ha
    cases hd : st.decodeE b with
    | none => simp [denoteEList, hd] at hb
    | some x =>
      cases hr : denoteEList st bs with
      | none => simp [denoteEList, hd, hr] at hb
      | some ys => simp [denoteEList, hd, hr] at hb
  | a :: as, [], xs, ha, hb => by
    simp only [denoteEList, Option.some.injEq] at hb
    subst hb
    cases hd : st.decodeE a with
    | none => simp [denoteEList, hd] at ha
    | some x =>
      cases hr : denoteEList st as with
      | none => simp [denoteEList, hd, hr] at ha
      | some ys => simp [denoteEList, hd, hr] at ha
  | a :: as, b :: bs, xs, ha, hb => by
    cases hda : st.decodeE a with
    | none => simp [denoteEList, hda] at ha
    | some x =>
    cases hra : denoteEList st as with
    | none => simp [denoteEList, hda, hra] at ha
    | some ys =>
    cases hdb : st.decodeE b with
    | none => simp [denoteEList, hdb] at hb
    | some x' =>
    cases hrb : denoteEList st bs with
    | none => simp [denoteEList, hdb, hrb] at hb
    | some ys' =>
    simp only [denoteEList, hda, hra, Option.some.injEq] at ha
    simp only [denoteEList, hdb, hrb, Option.some.injEq] at hb
    subst ha
    simp only [List.cons.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [decodeE_inj hwf hda hdb, eq_of_denoteEList hwf hra hrb]

section LPost

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- Every accepting run of `x` FROM `s` answers something with `P`. -/
def lPost {α : Type} (s : σ) (x : AM σ α) (P : α → Prop) : Prop :=
  ∀ a s', x s = .ok (a, s') → P a

theorem lPost_pure {α : Type} {s : σ} {a : α} {P : α → Prop} (h : P a) :
    lPost s (Pure.pure a : AM σ α) P := by
  intro b s' hr
  obtain ⟨rfl, -⟩ := AM.pure_ok hr
  exact h

theorem lPost_fail {α : Type} {s : σ} (e : Ind.CheckError) (P : α → Prop) :
    lPost s (Ind.fail e : AM σ α) P := by
  intro a s' hr
  exact absurd hr (fun h => AM.fail_ok h)

theorem lPost_fail_bind {α β : Type} {s : σ} (e : Ind.CheckError) (f : α → AM σ β) (P : β → Prop) :
    lPost s ((Ind.fail e : AM σ α) >>= f) P := by
  intro a s' hr
  obtain ⟨b, s₁, k1, -⟩ := AM.bind_ok hr
  exact absurd k1 (fun h => AM.fail_ok h)

theorem lPost_bind {α β : Type} {s : σ} {x : AM σ α} {f : α → AM σ β} {P : β → Prop}
    (h : ∀ a s₁, x s = .ok (a, s₁) → lPost s₁ (f a) P) : lPost s (x >>= f) P := by
  intro b s' hr
  obtain ⟨a, s₁, k1, k2⟩ := AM.bind_ok hr
  exact h a s₁ k1 b s' k2

/-- The bind rule when nothing of the first half is needed. -/
theorem lPost_bind' {α β : Type} {s : σ} {x : AM σ α} {f : α → AM σ β} {P : β → Prop}
    (h : ∀ a s₁, lPost s₁ (f a) P) : lPost s (x >>= f) P :=
  lPost_bind fun a s₁ _ => h a s₁

end LPost

/-! ## 3. The fields of the major: which handles they are -/

section Fields

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- **What `targetMajorOf` writes into the major**: its name and level list are the head constant's two kids,
its `pfvs` the argument, its `nfs` empty, and its parameters either the opened variables' prefix (the member
arm) or a prefix of the head's own arguments (the outside arm). The run is not followed past the point where
the two kids are read: every later step is a read or a check, and the two `pure`s are the only exits. -/
theorem targetMajorOf_fields_w259 {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape}
    {pfvs fvs ds : List Handle} {c0 mty ind lvls : Handle} {nP' : ConLeche.Name} {usP : List Level}
    {dsP : List Expr} {s : σ}
    (hok : StateOK s)
    (hc0v : (IndCtx.store s).viewE? c0 = some (.const ind lvls))
    (hc0 : (IndCtx.store s).decodeE c0 = some (.const nP' usP))
    (hdsP : denoteEList (IndCtx.store s) ds = some dsP)
    (hmty : (IndCtx.store s).decodeE mty = some (Expr.mkAppN (.const nP' usP) dsP)) :
    lPost s (Ind.targetMajorOf mode fe p pfvs fvs mty : AM σ Ind.TargetMajor)
      (fun (M : Ind.TargetMajor) => M.ind = ind ∧ M.lvls = lvls ∧ M.pfvs = pfvs ∧ M.nfs = [] ∧
        (M.ds = fvs.take p.nP ∨ ∃ k, M.ds = ds.take k)) := by
  unfold Ind.targetMajorOf
  refine lPost_bind fun args s1 k1 => ?_
  obtain ⟨rfl, hargs⟩ := getAppArgs_run_gr' hok hmty k1
  rw [Expr.getAppArgs_mkAppN] at hargs
  simp only [Expr.getAppArgs, List.nil_append] at hargs
  have hargs' : args = ds := eq_of_denoteEList hok.wf hargs hdsP
  subst hargs'
  refine lPost_bind fun hdr s2 k2 => ?_
  obtain ⟨rfl, hhdr⟩ := getAppFn_run_gr' hok hmty k2
  rw [Expr.getAppFn_mkAppN] at hhdr
  simp only [Expr.getAppFn] at hhdr
  have hhdr' : hdr = c0 := decodeE_inj hok.wf hhdr hc0
  subst hhdr'
  refine lPost_bind fun t s3 k3 => ?_
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k3
  rw [hc0v] at hv
  cases hv
  refine lPost_bind fun o s4 k4 => ?_
  obtain ⟨rfl, ho⟩ := viewConst_run_cr' k4
  have hoo := ho ind lvls hc0v
  subst hoo
  dsimp only
  split
  ·
    refine lPost_bind' fun _ _ => lPost_bind' fun _ _ => ?_
    split
    · exact lPost_pure ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact lPost_fail _ _
  ·
    repeat' (first
      | exact lPost_fail _ _
      | exact lPost_fail_bind _ _ _
      | exact lPost_pure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
      | refine lPost_bind' fun _ _ => ?_
      | split
      | (dsimp only; done)
      | dsimp only)

end Fields

/-! ## 4. The row's fact -/

section Live

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- **A class of the block's check is `TmLiveG` at the store the resolution starts from**. The hypotheses are the caller's: a well-formed store, the block's handles live
(`G2.ShapeLive`), the view's entries decoding (`OvlDec`, `EnvDec`), the opened variables and the class's
openers live, and the class key's three handles live — the key's name and level list are the kids of the head
constant `c0` the caller interned, its parameters are `ds`. -/
theorem targetMajorOf_tmLiveG_w259 {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape}
    {pfvs fvs ds : List Handle} {c0 mty ind lvls : Handle} {nP' : ConLeche.Name} {usP : List Level}
    {dsP : List Expr} {s s' : σ} {M : Ind.TargetMajor}
    (hok : StateOK s)
    (hsh : G2.ShapeLive (IndCtx.store s) p)
    (hov : OvlDec (IndCtx.store s) fe) (hbd : EnvDec (IndCtx.store s) fe)
    (hpf : ∀ h ∈ pfvs, LiveE (IndCtx.store s) h)
    (hfv : ∀ h ∈ fvs, LiveE (IndCtx.store s) h)
    (hn : (IndCtx.store s).decodeN ind = some nP')
    (hus : (IndCtx.store s).decodeLs lvls = some usP)
    (hc0v : (IndCtx.store s).viewE? c0 = some (.const ind lvls))
    (hc0 : (IndCtx.store s).decodeE c0 = some (.const nP' usP))
    (hdsP : denoteEList (IndCtx.store s) ds = some dsP)
    (hmty : (IndCtx.store s).decodeE mty = some (Expr.mkAppN (.const nP' usP) dsP))
    (hrun : (Ind.targetMajorOf mode fe p pfvs fvs mty : AM σ Ind.TargetMajor) s = .ok (M, s')) :
    Dgen.TmLiveG (IndCtx.store s) M := by
  obtain ⟨hind, hlvls, hpfvs, hnfs, hdsE⟩ :=
    targetMajorOf_fields_w259 hok hc0v hc0 hdsP hmty M s' hrun
  have hM : MSrc (CSrc fe p) M := targetMajorOf_post mode fe p pfvs fvs mty s M s' hrun
  have hnm : (Store.decodeN (IndCtx.store s) M.ind).isSome = true := by rw [hind, hn]; rfl
  have hls : (Store.decodeLs (IndCtx.store s) M.lvls).isSome = true := by rw [hlvls, hus]; rfl
  refine ⟨hnm, hls, fun _ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact nameNode_of_decodeN hnm
  · exact lsNode_of_decodeLs hls
  · intro d hd
    rcases hdsE with he | ⟨k, he⟩
    · exact hfv d (List.mem_of_mem_take (he ▸ hd))
    · exact live_of_denoteEList_w90 hdsP d (List.mem_of_mem_take (he ▸ hd))
  · rw [hpfvs]; exact hpf
  · exact fun c hc => cvLiveN_of_csrc hsh hov hbd (hM c hc)
  · rw [hnfs]; exact fun e he => absurd he List.not_mem_nil

/-- **The same fact at a later store** (the shape a region proof reads it in): every `ibC` post carries
`Store.Ext` from the call's state to the return's, and `Dgen.gm_TmLiveG_ext` carries the fact along it. -/
theorem targetMajorOf_tmLiveG_at_w259 {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape}
    {pfvs fvs ds : List Handle} {c0 mty ind lvls : Handle} {nP' : ConLeche.Name} {usP : List Level}
    {dsP : List Expr} {s s' : σ} {st' : Store} {M : Ind.TargetMajor}
    (hok : StateOK s)
    (hsh : G2.ShapeLive (IndCtx.store s) p)
    (hov : OvlDec (IndCtx.store s) fe) (hbd : EnvDec (IndCtx.store s) fe)
    (hpf : ∀ h ∈ pfvs, LiveE (IndCtx.store s) h)
    (hfv : ∀ h ∈ fvs, LiveE (IndCtx.store s) h)
    (hn : (IndCtx.store s).decodeN ind = some nP')
    (hus : (IndCtx.store s).decodeLs lvls = some usP)
    (hc0v : (IndCtx.store s).viewE? c0 = some (.const ind lvls))
    (hc0 : (IndCtx.store s).decodeE c0 = some (.const nP' usP))
    (hdsP : denoteEList (IndCtx.store s) ds = some dsP)
    (hmty : (IndCtx.store s).decodeE mty = some (Expr.mkAppN (.const nP' usP) dsP))
    (hrun : (Ind.targetMajorOf mode fe p pfvs fvs mty : AM σ Ind.TargetMajor) s = .ok (M, s'))
    (hx : (IndCtx.store s).Ext st') :
    Dgen.TmLiveG st' M :=
  Dgen.gm_TmLiveG_ext hx
    (targetMajorOf_tmLiveG_w259 hok hsh hov hbd hpf hfv hn hus hc0v hc0 hdsP hmty hrun)

end Live

section Shallow

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- A node of the store stays a node of every later store. -/
theorem viewE_ext_w259 {st st' : Store} (hx : st.Ext st') {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : st'.viewE? h = some v := by
  unfold Store.viewE? at hv ⊢
  cases hn : st.node? h with
  | none => rw [hn] at hv; simp at hv
  | some w =>
    rw [hn] at hv
    cases w with
    | e x => rw [hx.node? hn]; exact hv
    | l _ => simp at hv
    | ls _ => simp at hv
    | n _ => simp at hv
    | s _ => simp at hv
    | bs _ => simp at hv

/-- **The application spine, as NODES, outermost first**: `m` is `hd` applied to the arguments whose REVERSE
is `rs`. Every clause is a node of the store, so `Store.Ext` keeps it and no decoding is involved. This is
what `Ind.mkAppN`'s interns hand back. -/
def SpineRev (st : Store) (hd : Handle) : List Handle → Handle → Prop
  | [], m => m = hd
  | a :: rs, m => ∃ m', st.viewE? m = some (.app m' a) ∧ SpineRev st hd rs m'

theorem SpineRev.ext {st st' : Store} (hx : st.Ext st') {hd : Handle} :
    ∀ {rs : List Handle} {m : Handle}, SpineRev st hd rs m → SpineRev st' hd rs m
  | [], _, h => h
  | _ :: _, _, ⟨m', hv, h⟩ => ⟨m', viewE_ext_w259 hx hv, SpineRev.ext hx h⟩

/-- **The head of a spine, read off the nodes**: an accepting `getAppFn` on `m` answers `hd` and leaves the
state. No well-formedness: the walk only views nodes. -/
theorem getAppFn_spine_w259 {c0 ind lvls : Handle} {s : σ}
    (hc0 : (IndCtx.store s).viewE? c0 = some (.const ind lvls)) :
    ∀ {rs : List Handle} {m : Handle} {fuel : Nat} {r : Handle} {s' : σ},
      SpineRev (IndCtx.store s) c0 rs m →
      (getAppFn fuel m : AM σ Handle) s = .ok (r, s') → s' = s ∧ r = c0
  | [], m, fuel, r, s', hsp, hrun => by
    cases fuel with
    | zero => exact absurd hrun (fun h => AM.fail_ok h)
    | succ fuel =>
      have hm : m = c0 := hsp
      subst hm
      unfold getAppFn at hrun
      obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
      rw [hc0] at hv
      cases hv
      rcases AM.ite_ok z1 with ⟨htg, -⟩ | ⟨-, z2⟩
      · exact absurd htg (by simp [tagN_gr'])
      · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        exact ⟨rfl, rfl⟩
  | a :: rs, m, fuel, r, s', hsp, hrun => by
    obtain ⟨m', hv', hsp'⟩ := hsp
    cases fuel with
    | zero => exact absurd hrun (fun h => AM.fail_ok h)
    | succ fuel =>
      unfold getAppFn at hrun
      obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
      rw [hv'] at hv
      cases hv
      rcases AM.ite_ok z1 with ⟨-, z2⟩ | ⟨htg, -⟩
      · obtain ⟨o, s2, k2, z3⟩ := AM.bind_ok z2
        obtain ⟨rfl, ho⟩ := viewApp_run_gr' k2
        cases o with
        | none => exact absurd z3 (fun h => failDanglingE_ok_gr' h)
        | some pr =>
          obtain ⟨f, x⟩ := pr
          have hfx := ho f x rfl
          rw [hv'] at hfx
          cases hfx
          exact getAppFn_spine_w259 hc0 hsp' z3
      · exact absurd htg (by simp [tagN_gr'])

/-- **The arguments of a spine, read off the nodes**: an accepting `getAppArgs` on `m` answers the arguments
and leaves the state. No well-formedness, for the same reason. -/
theorem getAppArgs_spine_w259 {c0 ind lvls : Handle} {s : σ}
    (hc0 : (IndCtx.store s).viewE? c0 = some (.const ind lvls)) :
    ∀ {rs : List Handle} {m : Handle} {fuel : Nat} {as : List Handle} {s' : σ},
      SpineRev (IndCtx.store s) c0 rs m →
      (getAppArgs fuel m : AM σ (List Handle)) s = .ok (as, s') → s' = s ∧ as = rs.reverse
  | [], m, fuel, as, s', hsp, hrun => by
    cases fuel with
    | zero => exact absurd hrun (fun h => AM.fail_ok h)
    | succ fuel =>
      have hm : m = c0 := hsp
      subst hm
      unfold getAppArgs at hrun
      obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
      rw [hc0] at hv
      cases hv
      rcases AM.ite_ok z1 with ⟨htg, -⟩ | ⟨-, z2⟩
      · exact absurd htg (by simp [tagN_gr'])
      · obtain ⟨rfl, rfl⟩ := AM.pure_ok z2
        exact ⟨rfl, rfl⟩
  | a :: rs, m, fuel, as, s', hsp, hrun => by
    obtain ⟨m', hv', hsp'⟩ := hsp
    cases fuel with
    | zero => exact absurd hrun (fun h => AM.fail_ok h)
    | succ fuel =>
      unfold getAppArgs at hrun
      obtain ⟨t, s1, k1, z1⟩ := AM.bind_ok hrun
      obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k1
      rw [hv'] at hv
      cases hv
      rcases AM.ite_ok z1 with ⟨-, z2⟩ | ⟨htg, -⟩
      · obtain ⟨o, s2, k2, z3⟩ := AM.bind_ok z2
        obtain ⟨rfl, ho⟩ := viewApp_run_gr' k2
        cases o with
        | none => exact absurd z3 (fun h => failDanglingE_ok_gr' h)
        | some pr =>
          obtain ⟨f, x⟩ := pr
          have hfx := ho f x rfl
          rw [hv'] at hfx
          cases hfx
          obtain ⟨as', s3, k3, z4⟩ := AM.bind_ok z3
          obtain ⟨rfl, rfl⟩ := getAppArgs_spine_w259 hc0 hsp' k3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
          exact ⟨rfl, by rw [List.reverse_cons]⟩
      · exact absurd htg (by simp [tagN_gr'])

/-- **The fields of the major, with no well-formedness**: section 3's statement, proved from the spine's nodes
alone. -/
theorem targetMajorOf_fields_shallow_w259 {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape}
    {pfvs fvs ds : List Handle} {c0 mty ind lvls : Handle} {s : σ}
    (hc0v : (IndCtx.store s).viewE? c0 = some (.const ind lvls))
    (hsp : SpineRev (IndCtx.store s) c0 ds.reverse mty) :
    lPost s (Ind.targetMajorOf mode fe p pfvs fvs mty : AM σ Ind.TargetMajor)
      (fun (M : Ind.TargetMajor) => M.ind = ind ∧ M.lvls = lvls ∧ M.pfvs = pfvs ∧ M.nfs = [] ∧
        (M.ds = fvs.take p.nP ∨ ∃ k, M.ds = ds.take k)) := by
  unfold Ind.targetMajorOf
  refine lPost_bind fun args s1 k1 => ?_
  obtain ⟨rfl, hargs⟩ := getAppArgs_spine_w259 hc0v hsp k1
  rw [List.reverse_reverse] at hargs
  subst hargs
  refine lPost_bind fun hdr s2 k2 => ?_
  obtain ⟨rfl, rfl⟩ := getAppFn_spine_w259 hc0v hsp k2
  refine lPost_bind fun t s3 k3 => ?_
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k3
  rw [hc0v] at hv
  cases hv
  refine lPost_bind fun o s4 k4 => ?_
  obtain ⟨rfl, ho⟩ := viewConst_run_cr' k4
  have hoo := ho ind lvls hc0v
  subst hoo
  dsimp only
  split
  · refine lPost_bind' fun _ _ => lPost_bind' fun _ _ => ?_
    split
    · exact lPost_pure ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact lPost_fail _ _
  · repeat' (first
      | exact lPost_fail _ _
      | exact lPost_fail_bind _ _ _
      | exact lPost_pure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
      | refine lPost_bind' fun _ _ => ?_
      | split
      | (dsimp only; done)
      | dsimp only)

/-- **A class of the block's check is `TmLiveG`, at the store the CALLER has the facts at**. The resolution runs from a state whose store need not be well formed;
what is asked is the spine's two nodes there, and the handles' own facts at `st`, the store the answer is
wanted at. Every one of those is kept by `Store.Ext`, so `st` may be the call's EXIT store, where `ibC`'s post
carries well-formedness, and nothing is asked in between. -/
theorem targetMajorOf_tmLiveG_shallow_w259 {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape}
    {pfvs fvs ds : List Handle} {c0 mty ind lvls : Handle} {s s' : σ} {st : Store}
    {M : Ind.TargetMajor}
    (hc0v : (IndCtx.store s).viewE? c0 = some (.const ind lvls))
    (hsp : SpineRev (IndCtx.store s) c0 ds.reverse mty)
    (hsh : G2.ShapeLive st p) (hov : OvlDec st fe) (hbd : EnvDec st fe)
    (hpf : ∀ h ∈ pfvs, LiveE st h) (hfv : ∀ h ∈ fvs, LiveE st h)
    (hds : ∀ d ∈ ds, LiveE st d)
    (hn : (st.decodeN ind).isSome = true) (hus : (st.decodeLs lvls).isSome = true)
    (hrun : (Ind.targetMajorOf mode fe p pfvs fvs mty : AM σ Ind.TargetMajor) s = .ok (M, s')) :
    Dgen.TmLiveG st M := by
  obtain ⟨hind, hlvls, hpfvs, hnfs, hdsE⟩ :=
    targetMajorOf_fields_shallow_w259 hc0v hsp M s' hrun
  have hM : MSrc (CSrc fe p) M := targetMajorOf_post mode fe p pfvs fvs mty s M s' hrun
  have hnm : (Store.decodeN st M.ind).isSome = true := by rw [hind]; exact hn
  have hls : (Store.decodeLs st M.lvls).isSome = true := by rw [hlvls]; exact hus
  refine ⟨hnm, hls, fun _ => ⟨nameNode_of_decodeN hnm, lsNode_of_decodeLs hls⟩, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases hdsE with he | ⟨k, he⟩
    · exact hfv d (List.mem_of_mem_take (he ▸ hd))
    · exact hds d (List.mem_of_mem_take (he ▸ hd))
  · rw [hpfvs]; exact hpf
  · exact fun c hc => cvLiveN_of_csrc hsh hov hbd (hM c hc)
  · rw [hnfs]; exact fun e he => absurd he List.not_mem_nil

end Shallow

section Anchors

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- A node read-back is a view read-back, by the definition of `Store.viewE?`. -/
theorem viewE_of_node_w259 {st : Store} {h : Handle} {v : NodeE}
    (hn : st.node? h = some (.e v)) : st.viewE? h = some v := by
  simp only [Store.viewE?, hn]

/-- **The head anchor.** An accepting `internE (.const n us)` answers a handle that IS the constant node,
with those KID HANDLES, at the store it ends in. The companion of `internConstE_run_gr'`, which answers the same run's DECODING. -/
theorem internConstE_node_w259 {s s' : σ} {n us h : Handle} {nP : ConLeche.Name} {usP : List Level}
    (hok : StateOK s) (hn : (IndCtx.store s).decodeN n = some nP)
    (hus : (IndCtx.store s).decodeLs us = some usP)
    (hrun : (internE (.const n us) : AM σ Handle) s = .ok (h, s')) :
    PStep s s' ∧ (IndCtx.store s').viewE? h = some (.const n us) := by
  have hk : (IndCtx.store s).KidsOK (.e (.const n us)) := by
    simp only [Store.KidsOK, hn, hus, Option.isSome_some, and_self]
  obtain ⟨hs, hi⟩ := intern_run_gr' (v := .e (.const n us)) hok hk hrun
  exact ⟨hs, viewE_of_node_w259 (intern_spec hok.wf hk hi).2.2.1⟩

/-- **One argument more.** A node `st.viewE? g = some (.app f a)` extends a spine that ends at `g` into one
that ends at `f`, with `a` as its innermost argument — the shape `Ind.mkAppN` builds, one intern per step. -/
theorem SpineRev.snoc {st : Store} {f g a : Handle} (hg : st.viewE? g = some (.app f a)) :
    ∀ {rs : List Handle} {m : Handle}, SpineRev st g rs m → SpineRev st f (rs ++ [a]) m
  | [], m, h => ⟨f, by rw [show m = g from h]; exact hg, rfl⟩
  | _ :: _, _, ⟨m', hv, h⟩ => ⟨m', hv, SpineRev.snoc hg h⟩

/-- **The spine anchor.** An accepting `Ind.mkAppN f args` answers a handle that is, AS NODES, `f` applied to
`args` — the second hypothesis of `targetMajorOf_tmLiveG_shallow_w259`, at the store the walk ends in and the
call begins at. The hypotheses are those of `mkAppN_run_gr'`: they are what the
interns need to fit their fields, and the caller holds them already for that lemma. -/
theorem mkAppN_spine_w259 : ∀ (args : List Handle) (argsP : List Expr) {s s' : σ}
    {f : Handle} {fP : Expr} {r : Handle}, StateOK s →
    (IndCtx.store s).decodeE f = some fP →
    denoteEList (IndCtx.store s) args = some argsP →
    (Ind.mkAppN f args : AM σ Handle) s = .ok (r, s') →
    PStep s s' ∧ SpineRev (IndCtx.store s') f args.reverse r := by
  intro args
  induction args with
  | nil =>
    intro argsP s s' f fP r hok hf hargs hrun
    simp only [Ind.mkAppN] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨PStep.refl hok, rfl⟩
  | cons a as ih =>
    intro argsP s s' f fP r hok hf hargs hrun
    simp only [denoteEList] at hargs
    cases ha : (IndCtx.store s).decodeE a with
    | none => rw [ha] at hargs; simp at hargs
    | some x =>
      cases has : denoteEList (IndCtx.store s) as with
      | none => rw [ha, has] at hargs; simp at hargs
      | some xs =>
        simp only [Ind.mkAppN] at hrun
        obtain ⟨g, s₁, h1, h2⟩ := AM.bind_ok hrun
        have hk : (IndCtx.store s).KidsOK (.e (.app f a)) := by
          simp only [Store.KidsOK, hf, ha, Option.isSome_some, and_self]
        obtain ⟨hstep1, hi1⟩ := intern_run_gr' (v := .e (.app f a)) hok hk h1
        have hg1 : (IndCtx.store s₁).viewE? g = some (.app f a) :=
          viewE_of_node_w259 (intern_spec hok.wf hk hi1).2.2.1
        obtain ⟨-, hgd⟩ := internAppE_run_gr' hok hf ha h1
        obtain ⟨hstep2, hsp⟩ :=
          ih xs hstep1.ok hgd (denoteEList_ext_gr' hstep1.ext _ _ has) h2
        refine ⟨hstep1.trans hstep2, ?_⟩
        rw [List.reverse_cons]
        exact SpineRev.snoc (viewE_ext_w259 hstep2.ext hg1) hsp

/-- **Both anchors of one class key**, as `Ind.classMajors` makes them: intern the head constant, apply it to
the key's arguments, and call `Ind.targetMajorOf` on the result. What comes out is exactly the pair
`targetMajorOf_tmLiveG_shallow_w259` asks for, at that call's own entry state, plus the pure step from the
loop's entry — so the caller may also move anything it holds at `s` forward to `s₂`. -/
theorem classKey_anchors_w259 {s s₁ s₂ : σ} {ind lvls hd mty : Handle} {ds : List Handle}
    {dsP : List Expr} {nP : ConLeche.Name} {usP : List Level}
    (hok : StateOK s) (hn : (IndCtx.store s).decodeN ind = some nP)
    (hus : (IndCtx.store s).decodeLs lvls = some usP)
    (h1 : (internE (.const ind lvls) : AM σ Handle) s = .ok (hd, s₁))
    (hds : denoteEList (IndCtx.store s₁) ds = some dsP)
    (h2 : (Ind.mkAppN hd ds : AM σ Handle) s₁ = .ok (mty, s₂)) :
    PStep s s₂ ∧ (IndCtx.store s₂).viewE? hd = some (.const ind lvls)
      ∧ SpineRev (IndCtx.store s₂) hd ds.reverse mty := by
  obtain ⟨hstep1, hv1⟩ := internConstE_node_w259 hok hn hus h1
  obtain ⟨-, hd1⟩ := internConstE_run_gr' hok hn hus h1
  obtain ⟨hstep2, hsp⟩ := mkAppN_spine_w259 ds dsP hstep1.ok hd1 hds h2
  exact ⟨hstep1.trans hstep2, viewE_ext_w259 hstep2.ext hv1, hsp⟩

end Anchors

end ConLecheX86.Prove.F11.ClassLive259

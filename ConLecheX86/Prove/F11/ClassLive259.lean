import ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc
import ConLecheX86.Prove.F11.Blk.DecDLive
import ConLecheX86.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.Prove.F11.DgenLive

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry)
open ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc (CSrc MSrc)
open ConLecheX86.Prove.F11.Blk.DecDLive (rbl_decCV_live)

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

end Fields

/-! ## 4. The row's fact -/

section Live

variable {σ : Type} [IndCtx σ] [IndLaw σ]

end Live

section Shallow

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- A node of the store stays a node of every later store. -/
theorem viewE_ext_part259 {st st' : Store} (hx : st.Ext st') {h : Handle} {v : NodeE}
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
  | _ :: _, _, ⟨m', hv, h⟩ => ⟨m', viewE_ext_part259 hx hv, SpineRev.ext hx h⟩

/-- **The head of a spine, read off the nodes**: an accepting `getAppFn` on `m` answers `hd` and leaves the
state. No well-formedness: the walk only views nodes. -/
theorem getAppFn_spine_part259 {c0 ind lvls : Handle} {s : σ}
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
          exact getAppFn_spine_part259 hc0 hsp' z3
      · exact absurd htg (by simp [tagN_gr'])

/-- **The arguments of a spine, read off the nodes**: an accepting `getAppArgs` on `m` answers the arguments
and leaves the state. No well-formedness, for the same reason. -/
theorem getAppArgs_spine_part259 {c0 ind lvls : Handle} {s : σ}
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
          obtain ⟨rfl, rfl⟩ := getAppArgs_spine_part259 hc0 hsp' k3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok z4
          exact ⟨rfl, by rw [List.reverse_cons]⟩
      · exact absurd htg (by simp [tagN_gr'])

end Shallow

section Anchors

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- A node read-back is a view read-back, by the definition of `Store.viewE?`. -/
theorem viewE_of_node_part259 {st : Store} {h : Handle} {v : NodeE}
    (hn : st.node? h = some (.e v)) : st.viewE? h = some v := by
  simp only [Store.viewE?, hn]

/-- **One argument more.** A node `st.viewE? g = some (.app f a)` extends a spine that ends at `g` into one
that ends at `f`, with `a` as its innermost argument — the shape `Ind.mkAppN` builds, one intern per step. -/
theorem SpineRev.snoc {st : Store} {f g a : Handle} (hg : st.viewE? g = some (.app f a)) :
    ∀ {rs : List Handle} {m : Handle}, SpineRev st g rs m → SpineRev st f (rs ++ [a]) m
  | [], m, h => ⟨f, by rw [show m = g from h]; exact hg, rfl⟩
  | _ :: _, _, ⟨m', hv, h⟩ => ⟨m', hv, SpineRev.snoc hg h⟩

end Anchors

end ConLecheX86.Prove.F11.ClassLive259

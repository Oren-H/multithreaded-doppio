import ConLecheX86.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.Prove.Env.BlockView
import ConLecheX86.Prove.Env.BlockRep
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.F9.ArmsRead
import ConLecheX86.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.Prove.F11.DgenDeclKeepA
import ConLecheX86.Prove.F11.Drv.CheckBlockShape
import ConLecheX86.Prove.F11.Drv.CheckBlockDeclKeep
import ConLecheX86.Prove.F11.Drv.ReduceMembersDeclKeep
import ConLecheX86.Prove.F11.Drv.DkInds

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open ConLecheX86.Prove.Env

namespace ConLecheX86.Prove.F11.Drv

/-! ## Why the field as stated is empty -/

/-! ## What `Ext` does carry, and the transport the chosen repair needs -/

def DeclKept (cs : List CInfoH) (st st' : Store) : Prop :=
  ∀ c ∈ cs, st'.declOf c.cv.name = st.declOf c.cv.name

theorem DeclKept.refl (cs : List CInfoH) (st : Store) : DeclKept cs st st := fun _ _ => rfl

/-- The clause composes along a chain of calls, which is how a five-callee arm would use it. -/
theorem DeclKept.trans {cs : List CInfoH} {st st' st'' : Store} (h : DeclKept cs st st')
    (h' : DeclKept cs st' st'') : DeclKept cs st st'' := fun c hc => (h' c hc).trans (h c hc)

section Producer

open ConLecheX86.Model.Arms

variable [X86WP.XHost]

theorem fail_ne_ok {σ α : Type} {e : ConLecheX86.Model.Ind.CheckError} {s s' : σ} {a : α}
    (h : (fail e : AM σ α) s = .ok (a, s')) : False := nomatch h

def FreshPremise (T : TierI) : Prop :=
  ∀ {mode : ConLeche.CheckMode} {fe : EnvV} {img : StoreImg} {en : ConLecheX86.Prove.Env.EnvImg}
    {blk : List CInfoH} {p : BlockShape} {Q : List ProjTableH} {cs : List CInfoH}
    {c0 c1 c2 : RState},
    ConLecheX86.Prove.F7.EnvOKW fe c0.store img en →
    (∀ ms ∈ p.members, ms.declared.name = ms.cvT.name) →
    (∀ c ∈ cs, G2.CInfoLive c2.store c) →
    @checkBlockQ RState T.I mode fe blk p c0 = .ok (Q, c1) →
    @blockConstants RState T.I p c1 = .ok (cs, c2) →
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

theorem MissIn.mono {α : Type} {V : EnvV} {ns ns' : List Handle} {x : AM RState α}
    (h : MissIn V ns x) (hsub : ∀ n ∈ ns', n ∈ ns) : MissIn V ns' x :=
  fun s a s' hr n hn => h s a s' hr n (hsub n hn)

/-- **The bind rule**: the first component's names are missed at the entry state outright; the second's are
missed at the middle state, and come back to the entry store because the first component wrote no declaration
word (`DK`). -/
theorem MissIn.bind {α β : Type} {V : EnvV} {ns1 ns2 : List Handle} {x : AM RState α}
    {f : α → AM RState β} (hdk : ConLecheX86.Prove.F11.DeclKeepA.DK x)
    (h1 : MissIn V ns1 x) (h2 : ∀ a, MissIn V ns2 (f a)) :
    MissIn V (ns1 ++ ns2) (x >>= f) := by
  intro s b s' hr n hn
  obtain ⟨a, s1, hx, hf⟩ := CheckBlock.cb_am_bind_ok hr
  rcases List.mem_append.mp hn with hn1 | hn2
  · exact h1 s a s1 hx n hn1
  · have hdecl : s1.store.decl = s.store.decl := congrArg Prod.fst (hdk s a s1 hx)
    rw [← findV_eq_of_decl hdecl]
    exact h2 a s1 b s' hf n hn2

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

end Inversion

end Producer

end ConLecheX86.Prove.F11.Drv

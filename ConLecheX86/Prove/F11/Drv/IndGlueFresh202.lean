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

/-- **A declaration write is an `Ext` extension**: `setDecl` changes the store's `decl` field alone, so every
node entry, the top and the capacity are the ones `Ext` asks for, definitionally. -/
theorem ext_setDecl (st : Store) (n : Handle) (d : Nat) : Store.Ext st (st.setDecl n d) :=
  ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩

/-- **A block name declared after the fact breaks `Fresh`**: `undecl` asks for `declOf = 0` and the write put a
non-zero number there. -/
theorem fresh_setDecl_mem {st : Store} {cs : List CInfoH} {c : CInfoH} (hc : c ∈ cs) {d : Nat}
    (hd : d ≠ 0) : ¬ Block.Fresh (st.setDecl c.cv.name d) cs := by
  intro hF
  have h0 := hF.undecl c hc
  have h1 : (st.setDecl c.cv.name d).declOf c.cv.name = d := by
    rw [declOf_setDecl]; simp
  rw [h1] at h0
  exact hd h0

/-- **The field `fresh`, as it stood, forces the block's constant list to be empty.** Take the field at the
store the premises give with ONE declaration written into it: the write keeps every premise (`ext_setDecl`, and
`Ext` is transitive), and the field's conclusion then says that a name it has just declared is undeclared.

Read as a plan: a discharge of the old `fresh` is a proof that no block with a constant ever reaches it. -/
theorem fresh_forces_empty {I : IndCtx RState}
    (F : ∀ (fe : EnvV) (p : Ind.BlockShape) (blk : List CInfoH) (Q : List ProjTableH)
        (cs : List CInfoH) (c0 c1 c2 : RState) (mode : ConLeche.CheckMode) (st : Store),
      @Drv.checkBlockQ RState I mode fe blk p c0 = .ok (Q, c1) →
      @blockConstants RState I p c1 = .ok (cs, c2) → Store.Ext c2.store st →
      Block.Fresh st cs)
    (fe : EnvV) (p : Ind.BlockShape) (blk : List CInfoH) (Q : List ProjTableH) (cs : List CInfoH)
    (c0 c1 c2 : RState) (mode : ConLeche.CheckMode) (st : Store)
    (hQ : @Drv.checkBlockQ RState I mode fe blk p c0 = .ok (Q, c1))
    (hcs : @blockConstants RState I p c1 = .ok (cs, c2)) (hext : Store.Ext c2.store st) :
    cs = [] := by
  cases hcs0 : cs with
  | nil => rfl
  | cons c rest =>
    exfalso
    have hc : c ∈ cs := by rw [hcs0]; exact List.Mem.head _
    exact fresh_setDecl_mem hc (d := 1) (by decide)
      (F fe p blk Q cs c0 c1 c2 mode (st.setDecl c.cv.name 1) hQ hcs
        (hext.trans (ext_setDecl st c.cv.name 1)))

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

theorem DeclKept.refl (cs : List CInfoH) (st : Store) : DeclKept cs st st := fun _ _ => rfl

/-- The clause composes along a chain of calls, which is how a five-callee arm would use it. -/
theorem DeclKept.trans {cs : List CInfoH} {st st' st'' : Store} (h : DeclKept cs st st')
    (h' : DeclKept cs st' st'') : DeclKept cs st st'' := fun c hc => (h' c hc).trans (h c hc)

/-- `fresh_ext` at the named clause. -/
theorem fresh_of_declKept {st st' : Store} {cs : List CInfoH} (hF : Block.Fresh st cs)
    (hext : Store.Ext st st') (hd : DeclKept cs st st') : Block.Fresh st' cs :=
  fresh_ext hF hext hd

/-- A name of the installed prefix is never a name of the rest: the block's names are pairwise distinct. -/
theorem name_ne_of_nodup_append :
    ∀ {L R : List CInfoH}, ((L ++ R).map (·.cv.name)).Nodup →
      ∀ {c' c : CInfoH}, c' ∈ L → c ∈ R → c'.cv.name ≠ c.cv.name
  | [], _, _, _, _, hc', _ => nomatch hc'
  | a :: L, R, h, c', c, hc', hc => by
    rw [List.cons_append, List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hc' with rfl | hc'2
    · exact fun he => h.1 (List.mem_map.mpr ⟨c, List.mem_append_right L hc, he.symm⟩)
    · exact name_ne_of_nodup_append h.2 hc'2 hc

/-- The rest of a pairwise distinct list is pairwise distinct. -/
theorem nodup_map_append_right :
    ∀ {L R : List CInfoH}, ((L ++ R).map (·.cv.name)).Nodup → ((R.map (·.cv.name)).Nodup)
  | [], _, h => h
  | _ :: L, R, h => by
    rw [List.cons_append, List.map_cons, List.nodup_cons] at h
    exact nodup_map_append_right h.2

theorem fresh_instAll_tail (wk : Wk) (L R : List CInfoH) (st : Store) (E : EnvT)
    (hfr : Block.Fresh st (L ++ R)) : Block.Fresh (Block.instAll wk L (st, E)).1 R where
  names := fun c hc => by
    obtain ⟨v, hv⟩ := hfr.names c (List.mem_append_right L hc)
    have hx : Store.Ext st (Block.instAll wk L (st, E)).1 :=
      ⟨fun h ent he => by rw [(Block.instAll_same wk L (st, E)).1.1]; exact he,
        Nat.le_of_eq ((Block.instAll_same wk L (st, E)).1.2.2.1).symm,
        (Block.instAll_same wk L (st, E)).1.2.2.2.1⟩
    exact ⟨v, hx.node? hv⟩
  nodup := nodup_map_append_right hfr.nodup
  undecl := fun c hc => by
    rw [Block.instAll_declOf_other wk L (st, E) c.cv.name
      (fun c' hc' => name_ne_of_nodup_append hfr.nodup hc' hc)]
    exact hfr.undecl c (List.mem_append_right L hc)

section Producer

open ConLecheX86.Model.Arms

variable [X86WP.XHost]

/-- **`check_constant_val`'s first test, read back at the UNLIFTED spelling** -- the one the inductive block
runs, over the core state, where F9's `fresh_of_ccv` is stated over the declaration-level state. Same proof
without `liftC`: the `.ok` could not have come out of the `.error .reject` branch. -/
theorem fresh_of_ccv_core {C : CoreI} {K : ColdI C} {V : EnvV} {cv : CValH} {aO aR aS : Bool}
    {c c' : C.CS} {u : Unit}
    (h : Arms.checkConstantValAt C K V cv aO aR aS c = .ok (u, c')) :
    (V.findV (C.store c) cv.name).isSome = false := by
  cases hf : (V.findV (C.store c) cv.name).isSome with
  | false => rfl
  | true =>
    exfalso
    unfold Arms.checkConstantValAt at h
    simp only [hf, if_true] at h
    exact absurd h (by simp)

/-- The same `.ok`, as the TABLE's `declared = false` at the view's base (F9's `declared_of_findV`). -/
theorem declared_false_of_ccv_core {C : CoreI} {K : ColdI C} {V : EnvV} {cv : CValH} {aO aR aS : Bool}
    {c c' : C.CS} {u : Unit}
    (h : Arms.checkConstantValAt C K V cv aO aR aS c = .ok (u, c')) :
    V.base.declared (C.store c) cv.name = false :=
  ConLecheX86.Prove.F9.Arms.declared_of_findV (fresh_of_ccv_core h)

/-- **A name the table does not declare has the WORD zero**, which is what `Block.Fresh.undecl` asks: by
`EnvOK.word`, a nonzero word would put a record at that name and `declared` would be `true`. -/
theorem declOf_zero_of_declared {st : Store} {E : EnvT} {env : ConLeche.Env} {n : Handle}
    (hok : EnvOK st E env) (h : E.declared st n = false) : st.declOf n = 0 := by
  cases hz : st.declOf n with
  | zero => rfl
  | succ k =>
    exfalso
    obtain ⟨-, c, -, hfind, -⟩ := hok.word n (by rw [hz]; exact Nat.succ_ne_zero k)
    unfold EnvT.declared at h
    rw [hfind] at h
    exact absurd h (by simp)

/-- **`Block.Fresh` MADE, not transported**: the names are nodes (the arm's live predicates), they are
pairwise distinct (the block's own `nameNodup` guards) and the table declares none of them (each constant's
`check_constant_val`, read back above). -/
theorem fresh_of_checks {st : Store} {E : EnvT} {env : ConLeche.Env} {cs : List CInfoH}
    (hok : EnvOK st E env)
    (hnames : ∀ c ∈ cs, ∃ v, st.node? c.cv.name = some (.n v))
    (hnodup : (cs.map (·.cv.name)).Nodup)
    (hdecl : ∀ c ∈ cs, E.declared st c.cv.name = false) :
    Block.Fresh st cs where
  names := hnames
  nodup := hnodup
  undecl := fun c hc => declOf_zero_of_declared hok (hdecl c hc)

/-- The same at the shape the arm has it in: one `check_constant_val` run per constant of `cs`, all at one
view whose base is the table, so the caller hands over the runs and not the `declared` facts. -/
theorem fresh_of_ccv_runs {C : CoreI} {K : ColdI C} {V : EnvV} {env : ConLeche.Env} {aO aR aS : Bool}
    {c : C.CS} {cs : List CInfoH}
    (hok : EnvOK (C.store c) V.base env)
    (hnames : ∀ x ∈ cs, ∃ v, (C.store c).node? x.cv.name = some (.n v))
    (hnodup : (cs.map (·.cv.name)).Nodup)
    (hruns : ∀ x ∈ cs, ∃ (c' : C.CS) (u : Unit),
      Arms.checkConstantValAt C K V x.cv aO aR aS c = .ok (u, c')) :
    Block.Fresh (C.store c) cs :=
  fresh_of_checks hok hnames hnodup (fun x hx =>
    match hruns x hx with
    | ⟨_, _, h⟩ => declared_false_of_ccv_core h)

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

theorem declOf_zero_of_declared_rep {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {n : Handle}
    (hrep : ConLecheX86.Prove.Env.EnvRep st V img e) (h : V.base.declared st n = false) :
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

/-- The same for the `Bool` the premise's `undecl` and `hccv` are written with. -/
theorem declared_eq_of_decl {st st' : Store} (hd : st'.decl = st.decl) (V : EnvV) (n : Handle) :
    (V.findV st' n).isSome = (V.findV st n).isSome := by
  rw [findV_eq_of_decl hd]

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

/-- One member's former: its check is the stage's first instruction. -/
theorem missIn_checkBlockTele (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) (ms : MemberShape) :
    MissIn fe [ms.cvT.name] (@checkBlockTele RState T.I mode fe nP ms) := by
  unfold checkBlockTele
  exact MissIn.bind_left (MissIn.ccv T hccv mode fe ms.cvT false false false)

theorem missIn_checkBlockTeles (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat)
    (hdkT : ∀ ms : MemberShape, ConLecheX86.Prove.F11.DeclKeepA.DK
      (@checkBlockTele RState T.I mode fe nP ms)) :
    ∀ L : List MemberShape,
      MissIn fe (L.map (·.cvT.name)) (@checkBlockTeles RState T.I mode fe nP L)
  | [] => MissIn.nil _ _
  | ms :: rest => by
    unfold checkBlockTeles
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
      (@checkBlockTele RState T.I mode fe p.nP ms)) :
    MissIn fe (p.members.map (·.cvT.name)) (@checkBlockInds RState T.I mode fe p isRec) := by
  unfold checkBlockInds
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
      (@checkBlockTele RState T.I mode fe p.nP ms)) :
    MissIn fe (p.members.map (·.cvT.name)) (@checkBlockPass RState T.I mode fe p isRec) := by
  unfold checkBlockPass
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

/-- **The reduced members carry the same constructor groups.** `BlockShape.ctorGroups` is
`members.map fun ms => (ms.cvT.name, ms.ctors)`, and `RMRel` touches neither
`cvT.name` nor `ctors`, so the pass's groups at `{ p₀ with members := ms }` are `p₀`'s. The recursors' cross
row needs this to carry the constructor names it misses at `fe₂` back to `p₀`. -/
theorem rmrel_ctorGroups : ∀ {ms v : List MemberShape}, CheckBlock.RMRel ms v →
    (v.map fun m => (m.cvT.name, m.ctors)) = ms.map fun m => (m.cvT.name, m.ctors)
  | _, _, h => by
    induction h with
    | nil => rfl
    | @cons a b as bs hab _ ih =>
      obtain ⟨ty, rfl⟩ := hab
      simpa using ih

theorem missIn_checkBlockQ (T : TierI)
    (hccv : ∀ (V : EnvV) (cv : CValH) (aO aR aS : Bool) (s s' : RState) (u : Unit),
        T.I.checkConstantVal V cv aO aR aS s = .ok (u, s') →
          (V.findV s.store cv.name).isSome = false)
    (mode : ConLeche.CheckMode) (fe : EnvV) (blk : List CInfoH) (p : BlockShape)
    (hkf : ConLecheX86.Prove.F11.DeclKeepA.KeepsFlags T) :
    MissIn fe (p.members.map (·.cvT.name)) (@checkBlockQ RState T.I mode fe blk p) := by
  have hdkT := DkInds.dk_checkBlockTele T hkf mode fe p.nP
  have hdkRM := DeclKeepRM.dk_reduceMembers T hkf mode fe p.nP
  unfold checkBlockQ
  refine MissIn.ite (MissIn.fail T _ _ _) ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolTrue T) fun bt => ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.dk_pinBoolFalse T) fun bf => ?_
  refine MissIn.ite (MissIn.fail T _ _ _) ?_
  refine MissIn.bind_right_post (hdkRM _) (@CheckBlock.reduceMembers_post RState T.I mode fe p.nP p.members)
    fun ms hrel => ?_
  refine MissIn.bind_right (ConLecheX86.Prove.F11.DeclKeepA.DK.pure _) fun _ => ?_
  refine MissIn.bind_right (DeclKeep.dk_blockIsRec T p) fun isRec => ?_
  refine MissIn.bind_left ?_
  have h := missIn_checkBlockPass T hccv mode fe { p with members := ms } isRec hdkT
  rw [rmrel_names hrel] at h
  exact h

end Inversion

end Producer

end ConLecheX86.Prove.F11.Drv

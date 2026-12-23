import ConLecheX86.Prove.F9.ClCheckCapTierLawSm
import ConLecheX86.Prove.F9.FlushInstW
import ConLecheX86.M2.ResOK
import ConLecheX86.M1.LinkRestrict
import ConLecheX86.Prove.Env.Step
import ConLecheX86.Prove.F7.EnvKView

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open ConLecheX86.Prove.F9.IfaceWhole (St fvW)
open ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F9.ClCheckCap

/-! ## 0. The state's view -/

/-! ## 1. The identity renaming -/

theorem ptH_mapH_id (t : ProjTableH) : t.mapH (fun h => h) = t := by
  cases t; simp [ProjTableH.mapH]

theorem envT_mapH_id (E : EnvT) : E.mapH (fun h => h) = E := by
  have h1 : (CInfoH.mapH fun h => h) = id := funext ConLecheX86.Prove.F9.FlushInst.ci_mapH_id
  have h2 : (ProjTableH.mapH fun h => h) = id := funext ptH_mapH_id
  cases E
  simp [EnvT.mapH, h1, h2]

/-! ## 2. Stores with the same nodes, numbers and decodes -/

section Congr
variable {st st' : Store}

/-- A name that decodes is a NAME node. -/
theorem isNameN_of_decodeN' {h : Handle} (hd : (st.decodeN h).isSome = true) : IsNameN st h := by
  rw [Store.decodeN] at hd
  cases hn : st.node? h with
  | none => simp [Store.viewN?, hn] at hd
  | some nd =>
    cases nd with
    | n v => exact ⟨v, hn⟩
    | _ => simp [Store.viewN?, hn] at hd

/-- **Every decode is kept** between stores whose decodes agree, at every set of handles. -/
theorem decKept_congr (hE : ∀ h, st'.decodeE h = st.decodeE h) (hN : ∀ h, st'.decodeN h = st.decodeN h)
    (hL : ∀ h, st'.decodeL h = st.decodeL h) (hLs : ∀ h, st'.decodeLs h = st.decodeLs h) (K : Handle → Bool) :
    ConLecheX86.Link.Kept.DecKept st st' K :=
  ⟨fun h x _ hx => by rw [hE]; exact hx, fun h x _ hx => by rw [hN]; exact hx,
   fun h x _ hx => by rw [hL]; exact hx, fun h x _ hx => by rw [hLs]; exact hx⟩

theorem isNameN_congr (hn : ∀ h, st'.node? h = st.node? h) {h : Handle} (H : IsNameN st h) : IsNameN st' h := by
  obtain ⟨v, hv⟩ := H
  exact ⟨v, by rw [hn]; exact hv⟩

theorem cNames_congr (hn : ∀ h, st'.node? h = st.node? h) : ∀ {c : CInfoH}, CNames st c → CNames st' c
  | .ctorInfo _ _ _ _, h => isNameN_congr hn h
  | .recInfo _ _ _ _ _, h => fun rl hr => isNameN_congr hn (h rl hr)
  | .indInfo _ _, h => ⟨fun x hx' => isNameN_congr hn (h.1 x hx'), fun x hx' => isNameN_congr hn (h.2 x hx')⟩
  | .axiomInfo _, _ => trivial
  | .defnInfo _ _ _, _ => trivial
  | .thmInfo _, _ => trivial

/-- The view's lookup reads the store only through the declaration numbers (`findV_of_decl`'s proof, at equal
numbers instead of equal maps). -/
theorem findV_congr (hd : ∀ n, st'.declOf n = st.declOf n) (fe : EnvV) (n : Handle) :
    fe.findV st' n = fe.findV st n := by
  show (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st'.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none)) =
    (match fe.ovl.find? (fun c => c.cv.name == n) with
      | some c => some c
      | none => (match st.declOf n with | i + 1 => fe.base.consts[i]? | 0 => none))
  rw [hd]

theorem findTableV_congr (hd : ∀ n, st'.declOf n = st.declOf n) (fe : EnvV) (T : Handle) :
    fe.findTableV st' T = fe.findTableV st T := by
  unfold EnvV.findTableV
  rw [findV_congr hd]

theorem fireLive_congr (hE : ∀ h, st'.decodeE h = st.decodeE h) (hL : ∀ h, st'.decodeL h = st.decodeL h) :
    ∀ {f : RecRuleFireH}, FireLive st f → FireLive st' f
  | .plain, _ => trivial
  | .nested _ _, h => ⟨fun l hl => by rw [hL]; exact h.1 l hl, fun p hp => by rw [hE]; exact h.2 p hp⟩
  | .levels _, h => fun l hl => by rw [hL]; exact h l hl

theorem constLive_congr (hn : ∀ h, st'.node? h = st.node? h) (hE : ∀ h, st'.decodeE h = st.decodeE h)
    (hL : ∀ h, st'.decodeL h = st.decodeL h) {c : CInfoH} (h : ConstLive st c) : ConstLive st' c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨isNameN_congr hn h1, fun p hp => isNameN_congr hn (h2 p hp), ?_⟩
  cases c with
  | recInfo _ _ _ _ rules => exact fun rl hr => fireLive_congr hE hL (h3 rl hr)
  | _ => trivial

theorem constDecs_congr (hE : ∀ h, st'.decodeE h = st.decodeE h) (hN : ∀ h, st'.decodeN h = st.decodeN h)
    {c : CInfoH} (h : ConstDecs st c) : ConstDecs st' c :=
  ⟨by rw [hN]; exact h.1, fun p hp => by rw [hN]; exact h.2.1 p hp,
    fun cv v hint hc => by rw [hE]; exact h.2.2.1 cv v hint hc,
    fun cv mI rP isK rules hc rl hr => by rw [hE]; exact h.2.2.2 cv mI rP isK rules hc rl hr⟩

theorem envDec_congr (hk : ConLecheX86.Link.Kept.DecKept st st' (fun _ => true)) {fe : EnvV}
    (h : EnvDec st fe) : EnvDec st' fe := by
  obtain ⟨env, he⟩ := Option.isSome_iff_exists.mp h
  have hr := ConLecheX86.Link.Kept.EnvT.decode_ren (ρ := fun h => h)
    (fun _ _ _ _ => ConLecheX86.Prove.F9.FlushInst.renAt_id hk rfl)
    (fun _ _ _ _ => ConLecheX86.Prove.F9.FlushInst.renAt_id hk rfl) he
  rw [envT_mapH_id] at hr
  unfold EnvDec
  rw [hr]
  rfl

theorem ovlDec_congr (hk : ConLecheX86.Link.Kept.DecKept st st' (fun _ => true)) {fe : EnvV}
    (h : OvlDec st fe) : OvlDec st' fe := by
  intro c hc
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (h c hc)
  rw [ConLecheX86.Prove.F9.FlushInst.decCI_kept hk (fun _ _ => rfl) hci]
  rfl

open ConLecheX86.Prove.Env in
/-- **`EnvRep` at a store with the same nodes and declaration numbers**, and an image with the same name words. -/
theorem envRep_congr {V : EnvV} {img img' : ConLecheX86.Prove.Store.StoreImg} {e : EnvImg}
    (hr : EnvRep st V img e) (hn : ∀ h, st'.node? h = st.node? h) (hd : ∀ n, st'.declOf n = st.declOf n)
    (hnw : ∀ (h : Handle) (v : NodeN), st.node? h = some (.n v) → nw img'.ws h = nw img.ws h) :
    EnvRep st' V img' e :=
  { hr with
    word := fun h v hv => by
      rw [hn] at hv
      rw [hd, hnw h v hv]
      exact hr.word h v hv
    decl_name := fun h hne => by
      rw [hd] at hne
      rw [hn]
      exact hr.decl_name h hne
    own_decl := fun k c hk => by
      rw [hd]
      exact hr.own_decl k c hk
    name := fun h v k c hv hdk hk => by
      rw [hn] at hv
      rw [hd] at hdk
      exact hr.name h v k c hv hdk hk
    own := fun k c o hk ho => by
      obtain ⟨v, hv⟩ := hr.decl_name c.cv.name (by rw [hr.own_decl k c hk]; omega)
      rw [hnw _ v hv]
      exact hr.own k c o hk ho
    fresh := fun j hj => by
      obtain ⟨a, b, v, hv⟩ := hr.fresh j hj
      exact ⟨a, by rw [hnw _ v hv]; exact b, v, by rw [hn]; exact hv⟩ }

open ConLecheX86.Prove.Env in
/-- **The environment part (`EnvOKW`, all fourteen facts) at a store with the same nodes, declaration numbers and
decodes**, and an image with the same word 2 at every name node. -/
theorem envOKW_congr {fe : EnvV} {img img' : ConLecheX86.Prove.Store.StoreImg} {e : EnvImg}
    (h : EnvOKW fe st img e) (hn : ∀ h, st'.node? h = st.node? h) (hd : ∀ n, st'.declOf n = st.declOf n)
    (hE : ∀ h, st'.decodeE h = st.decodeE h) (hN : ∀ h, st'.decodeN h = st.decodeN h)
    (hL : ∀ h, st'.decodeL h = st.decodeL h) (hLs : ∀ h, st'.decodeLs h = st.decodeLs h)
    (hws : ∀ (n : Handle) (v : NodeN) (d : BitVec 64), st.node? n = some (.n v) →
      img'.ws.getD (n + 2) d = img.ws.getD (n + 2) d) :
    EnvOKW fe st' img' e where
  rep := envRep_congr h.rep hn hd (fun n v hv => by simp only [nw]; rw [hws n v _ hv])
  names := fun n c hf => cNames_congr hn (h.names n c (by rwa [findV_congr hd] at hf))
  types := fun n c hf => by rw [hE]; exact h.types n c (by rwa [findV_congr hd] at hf)
  tctors := fun T tb hf => isNameN_congr hn (h.tctors T tb (by rwa [findTableV_congr hd] at hf))
  lives := fun n c hf => constLive_congr hn hE hL (h.lives n c (by rwa [findV_congr hd] at hf))
  tbodies := fun T tb hf b hb => by
    rw [hE]
    exact h.tbodies T tb (by rwa [findTableV_congr hd] at hf) b hb
  decs := fun n c hf => constDecs_congr hE hN (h.decs n c (by rwa [findV_congr hd] at hf))
  flags := fun n v hv => by
    rw [hn] at hv
    rw [hws n v _ hv]
    exact h.flags n v hv
  wkN := fun k => isNameN_congr hn (h.wkN k)
  envDec := envDec_congr (decKept_congr hE hN hL hLs _) h.envDec
  decls := fun g hg => by
    rw [hN] at hg
    obtain ⟨v, hv⟩ := isNameN_of_decodeN' hg
    rw [hws g v _ hv, hd]
    exact h.decls g hg
  flagsX := fun c v hv op => by
    rw [hn] at hv
    rw [hws c v _ hv]
    exact h.flagsX c v hv op
  ovlDec := ovlDec_congr (decKept_congr hE hN hL hLs _) h.ovlDec

end Congr

/-! ## 3. The retopped store: nodes, decodes, declaration numbers -/

section Retop
variable {st : Store}

/-- No node at or above a well formed store's top. -/
theorem nodes_none_of_ge (hwf : st.WF) {h : Handle} (hh : ¬ h < st.top) : st.nodes[h]? = none := by
  cases he : st.nodes[h]? with
  | none => rfl
  | some ent => exact absurd (hwf.lt_top he) hh

/-- A handle that decodes to a name lies below the top. -/
theorem decodeN_lt_top (hwf : st.WF) {h : Handle} {N : _} (hd : st.decodeN h = some N) : h < st.top := by
  apply Classical.byContradiction
  intro hh
  rw [ConLecheX86.Link.decodeN_none (nodes_none_of_ge hwf hh)] at hd
  cases hd

/-- **Every decode is kept by the retop**, at every set of handles. -/
theorem decKept_retop (hwf : st.WF) (t c : Nat) (K : Handle → Bool) :
    ConLecheX86.Link.Kept.DecKept st (st.restrict (fun h => decide (h < st.top)) t c) K :=
  decKept_congr (ConLecheX86.Link.retop_decodeE hwf t c) (ConLecheX86.Link.retop_decodeN hwf t c)
    (ConLecheX86.Link.retop_decodeL hwf t c) (ConLecheX86.Link.retop_decodeLs hwf t c) K

/-- **The declaration numbers are kept by the retop**, when every declared handle lies below the top. -/
theorem retop_declOf (hdl : ∀ n, st.declOf n ≠ 0 → n < st.top) (t c : Nat) (n : Handle) :
    (st.restrict (fun h => decide (h < st.top)) t c).declOf n = st.declOf n := by
  rw [ConLecheX86.Link.restrict_declOf]
  split
  · rfl
  · rename_i hK
    apply Eq.symm
    apply Classical.byContradiction
    intro hn
    exact hK (by simpa using hdl n hn)

end Retop

/-! ## 4. `DeclRes` without `Ext` -/

/-! ## 5. The table's invariant at the retopped store (M2's renaming at `ρ = id`) -/

/-! ## 6. The environment part at the retopped store -/

open ConLecheX86.Prove.Env in
/-- **`EnvRep` at the retopped store and an image whose words agree below the old top.** -/
theorem envRep_retop {st : Store} {V : EnvV} {img img' : ConLecheX86.Prove.Store.StoreImg} {e : EnvImg}
    (hr : EnvRep st V img e) (hwf : st.WF) (t c : Nat)
    (hag : ∀ (j : Nat) (d : BitVec 64), j < st.top → img'.ws.getD j d = img.ws.getD j d) :
    EnvRep (st.restrict (fun h => decide (h < st.top)) t c) V img' e := by
  have hdl : ∀ n, st.declOf n ≠ 0 → n < st.top := fun n hn' => by
    obtain ⟨v, hv⟩ := hr.decl_name n hn'
    exact Nat.lt_of_le_of_lt (Nat.le_add_right n 2) (name_word_lt_top hwf hv)
  exact envRep_congr hr (ConLecheX86.Link.retop_node? hwf t c) (retop_declOf hdl t c)
    (fun h v hv => by simp only [nw]; rw [hag (h + 2) _ (name_word_lt_top hwf hv)])

open ConLecheX86.Prove.Env in
/-- **The environment part (`EnvOKW`) at the retopped store and an image whose words agree below the old top.** -/
theorem envOKW_retop {fe : EnvV} {st : Store} {img img' : ConLecheX86.Prove.Store.StoreImg} {e : EnvImg}
    (h : EnvOKW fe st img e) (hwf : st.WF) (t c : Nat)
    (hag : ∀ (j : Nat) (d : BitVec 64), j < st.top → img'.ws.getD j d = img.ws.getD j d) :
    EnvOKW fe (st.restrict (fun h => decide (h < st.top)) t c) img' e := by
  have hdl : ∀ n, st.declOf n ≠ 0 → n < st.top := fun n hn' => by
    obtain ⟨v, hv⟩ := h.rep.decl_name n hn'
    exact Nat.lt_of_le_of_lt (Nat.le_add_right n 2) (name_word_lt_top hwf hv)
  exact envOKW_congr h (ConLecheX86.Link.retop_node? hwf t c) (retop_declOf hdl t c)
    (ConLecheX86.Link.retop_decodeE hwf t c) (ConLecheX86.Link.retop_decodeN hwf t c)
    (ConLecheX86.Link.retop_decodeL hwf t c) (ConLecheX86.Link.retop_decodeLs hwf t c)
    (fun n v d hv => hag (n + 2) d (name_word_lt_top hwf hv))

end ConLecheX86.Prove.F9.ClCheckCap

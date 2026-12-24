import ConLecheX86.Hand.Lx.ModelG
import ConLecheX86.Hand.Lx.ReplayN

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.F5c (u32Of ULoc LPLists LvOK)
open ConLecheX86.F2.Prove.F5c ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Lx

/-- Every entry of the table means what it says at `st`. -/
def LxAll (st : Store) (lx : Nat → Option LxE) : Prop := ∀ j e, lx j = some e → EntOK st e

/-- The key `k` names the walk's pairs: its names are the first `n` names, its list node's payload `hs` gives the
first `n` levels, and they look up as the whole lists do. -/
def KeyOK (k : LxKey) (ks us : List Handle) (st : Store) : Prop :=
  ∃ hs, st.viewLs? k.us = some hs ∧ k.ks.length = k.n ∧ k.n ≤ hs.length ∧ SameLookup ks us k.ks (hs.take k.n)

/-- A set F_LPARAM bit is kept by a grown store. -/
theorem lx_hasLP_ext {st st' : Store} (hx : Ext st st') {h : Handle} (hl : st.hasLP h = true) :
    st'.hasLP h = true := by
  have hl' : (((st.nodes[h]?).map Entry.hdr).getD ({} : Hdr)).lp = true := hl
  show (((st'.nodes[h]?).map Entry.hdr).getD ({} : Hdr)).lp = true
  cases he : st.nodes[h]? with
  | none => rw [he] at hl'; cases hl'
  | some ent => rw [he] at hl'; rw [hx.nodes _ ent he]; exact hl'

/-- A level-list view is kept by a grown store. -/
theorem lx_viewLs_ext {st st' : Store} (hx : Ext st st') {h : Nat} {vs : List Handle}
    (hv : st.viewLs? h = some vs) : st'.viewLs? h = some vs := by
  have hn : st.node? h = some (.ls vs) := by
    cases hn : st.node? h with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hn' : st'.node? h = some (.ls vs) := by
    simp only [Store.node?, Option.map_eq_some_iff]; exact ⟨ent, hx.nodes _ _ he, hnode⟩
  simp [Store.viewLs?, hn']

/-- LX's shape is kept by a grown store (it reads the store only through `viewLs?`). -/
theorem lx_shape_ext {st st' : Store} {pb : BitVec 64} {tws pws : List (BitVec 64)} (h : LxShape st pb tws pws)
    (hx : Ext st st') : LxShape st' pb tws pws := by
  refine ⟨h.1, fun j hj hk => ?_⟩
  obtain ⟨a, b, c, d, e, f, hs, hv, hm⟩ := h.2 j hj hk
  exact ⟨a, b, c, d, e, f, hs, lx_viewLs_ext hx hv, hm⟩

/-- A change of the F_RES set is a growth of the store (the same nodes, top and capacity). -/
theorem ext_res (st : Store) (R : Std.HashSet Handle) : Ext st { st with res := R } :=
  ⟨fun _ _ he => he, Nat.le_refl _, rfl, rfl⟩

/-- A change of the F_RES set keeps `WF2` (no field of `WF2` reads it). -/
theorem wf2_res {st : Store} (hwf : st.WF2) (R : Std.HashSet Handle) : ({ st with res := R } : Store).WF2 :=
  ⟨hwf.top_two, hwf.top_le, hwf.cap_le, hwf.span, hwf.apart, hwf.parity,
    fun h ent he => ConLecheX86.Link.decodes_ext (ext_res st R) (hwf.decodes h ent he), hwf.fits, hwf.hdr,
    hwf.index⟩

/-- An entry keeps its meaning in a grown store. -/
theorem EntOK.grow {st st' : Store} {e : LxE} (h : EntOK st e) (hg : Grown st st') : EntOK st' e := by
  obtain ⟨hlp, hlen, hs, hv, hn, hl, hc⟩ := h
  refine ⟨lx_hasLP_ext hg.2.2 hlp, hlen, hs, lx_viewLs_ext hg.2.2 hv, hn,
    ConLecheX86.Prove.F5c.lvOK_ext hg.2.2 hl, ?_⟩
  rcases hc with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩
  · exact Or.inl ⟨ConLecheX86.Link.isSome_decodeE_ext hg.2.2 hd, replays_grow hl hr hg⟩
  · exact Or.inr (Or.inl ⟨ConLecheX86.Link.isSome_decodeLs_ext hg.2.2 hd, substLsNodeWMkF2_replay hg.1 hd hr hg⟩)
  · exact Or.inr (Or.inr ⟨isSome_decodeL_extX hg.2.2 hd, substLWF2_replay hg.1 hd hr hg⟩)

theorem LxAll.grow {st st' : Store} {lx : Nat → Option LxE} (h : LxAll st lx) (hg : Grown st st') :
    LxAll st' lx := fun j e he => (h j e he).grow hg

section Sim

open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F5c (lvOK_ext)

variable {sl : Handle → Nat} {k : LxKey} {ks us : List Handle}

/-- The header's level-parameter bit of a node is kept in a grown store. -/
theorem hasLP_extX {st st' : Store} (hx : Ext st st') {h : Handle} (hh : st.hasLP h = true) :
    st'.hasLP h = true := by
  unfold Store.hasLP Store.hdrD Store.hdr? at hh ⊢
  cases he : st.nodes[h]? with
  | none => rw [he] at hh; simp at hh
  | some ent => rw [hx.nodes _ _ he]; rw [he] at hh; exact hh

/-- A level-list view is kept in a grown store. -/
theorem viewLs_extX {st st' : Store} (hx : Ext st st') {h : Handle} {vs : List Handle}
    (hv : st.viewLs? h = some vs) : st'.viewLs? h = some vs := by
  have hn : st.node? h = some (.ls vs) := by
    cases hn : st.node? h with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hn' : st'.node? h = some (.ls vs) := by
    simp only [Store.node?, Option.map_eq_some_iff]; exact ⟨ent, hx.nodes _ _ he, hnode⟩
  simp [Store.viewLs?, hn']

/-- An expression intern grows the store. -/
theorem internE2_extX {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF2)
    (hi : st.internE2 v = some (r, st')) : Ext st st' := by
  rcases intern2_cases hi with ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · exact Ext.refl _
  · exact addNode2_ext hwf.toWF _

/-- The levels of a level-list node of a well-formed store decode, so any first pairs of it are `LvOK`. -/
theorem lvOK_of_ls {st : Store} (hwf : st.WF2) {u : Handle} {hs ks : List Handle} {n : Nat}
    (hv : st.viewLs? u = some hs) : LvOK ks (hs.take n) st = true := by
  have hn : st.node? u = some (.ls hs) := by
    cases hn : st.node? u with
    | none => simp [Store.viewLs?, hn] at hv
    | some w => cases w <;> simp_all [Store.viewLs?]
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hdec := hwf.decodes u ent he
  rw [hnode] at hdec
  have hd : (st.decodeLs u).isSome := hdec
  unfold Store.decodeLs at hd
  rw [hv] at hd
  simp only at hd
  split at hd
  · rw [decodeLList_isSome] at hd
    unfold LvOK
    rw [List.all_eq_true] at hd ⊢
    intro x hx
    exact hd x (List.mem_of_mem_take (List.mem_of_mem_take hx))
  · cases hd

theorem Grown.refl' {st : Store} (hwf : st.WF2) : Grown st st := ⟨hwf, hwf, Ext.refl _⟩

theorem Grown.trans' {st1 st2 st3 : Store} (h1 : Grown st1 st2) (h2 : Grown st2 st3) : Grown st1 st3 :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem KeyOK.ext {st st' : Store} (hk : KeyOK k ks us st) (hx : Ext st st') : KeyOK k ks us st' := by
  obtain ⟨hs, hv, h1, h2, h3⟩ := hk
  exact ⟨hs, viewLs_extX hx hv, h1, h2, h3⟩

/-- A replaying walk replays at pairs that look up alike. -/
theorem replays_congr {ks us ks' us' : List Handle} (hs : SameLookup ks us ks' us') {st : Store} {h r : Handle}
    (hr : Replays ks us st h r) : Replays ks' us' st h r := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨t, by rw [← instLPGoTF2_congr hs]; exact ht⟩

/-- A hit is an entry whose levels, count and names are the walk's key's, at the handle. -/
theorem lxHit_key {lx : Nat → Option LxE} {h r : Handle} (hh : lxHit sl k lx h = some r) :
    ∃ e, lx (sl h) = some e ∧ e.h = h ∧ e.us = k.us ∧ e.n = k.n ∧ e.ks = k.ks ∧ e.r = r := by
  unfold lxHit at hh
  split at hh
  · rename_i e he
    split at hh
    · rename_i hc
      cases hh
      exact ⟨e, he, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, rfl⟩
    · cases hh
  · cases hh

/-- A hit on an expression replays at the walk's pairs. -/
theorem hit_replays {st : Store} {lx : Nat → Option LxE} {h r : Handle} (hok : LxAll st lx)
    (hk : KeyOK k ks us st) (hd : (st.decodeE h).isSome) (hh : lxHit sl k lx h = some r) :
    Replays ks us st h r := by
  obtain ⟨e, he, rfl, hu, hn, hks, rfl⟩ := lxHit_key hh
  obtain ⟨-, -, hs, hv, -, -, hrep⟩ := hok _ e he
  obtain ⟨hs', hv', -, -, hsame⟩ := hk
  rw [hu] at hv
  rw [hv] at hv'
  cases hv'
  rcases hrep with ⟨-, hrep⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
  · rw [hn, hks] at hrep
    exact replays_congr (fun x => (hsame x).symm) hrep
  · exact (decodeE_decodeLs_false hd hl).elim
  · exact (decodeL_false hl (Or.inl hd)).elim

theorem hit_lsnode {st : Store} {lx : Nat → Option LxE} {vs r : Handle} (hok : LxAll st lx)
    (hk : KeyOK k ks us st) (hd : (st.decodeLs vs).isSome) (hh : lxHit sl k lx vs = some r) :
    substLsNodeWMkF2 st ks us vs = some (r, st) := by
  obtain ⟨e, he, rfl, hu, hn, hks, rfl⟩ := lxHit_key hh
  obtain ⟨-, -, hs, hv, -, -, hrep⟩ := hok _ e he
  obtain ⟨hs', hv', -, -, hsame⟩ := hk
  rw [hu] at hv
  rw [hv] at hv'
  cases hv'
  rcases hrep with ⟨hl, -⟩ | ⟨-, hrep⟩ | ⟨hl, -⟩
  · exact (decodeE_decodeLs_false hl hd).elim
  · rw [hn, hks] at hrep
    rw [substLsNodeWMkF2_congr hsame]
    exact hrep
  · exact (decodeL_false hl (Or.inr hd)).elim

/-- A hit on a level is `lvl_subst`'s model at the walk's pairs, the store unchanged. -/
theorem hit_level {st : Store} {lx : Nat → Option LxE} {u r : Handle} (hok : LxAll st lx)
    (hk : KeyOK k ks us st) (hd : (st.decodeL u).isSome) (hh : lxHit sl k lx u = some r) :
    substLWF2 st ks us u = some (r, st) := by
  obtain ⟨e, he, rfl, hu, hn, hks, rfl⟩ := lxHit_key hh
  obtain ⟨-, -, hs, hv, -, -, hrep⟩ := hok _ e he
  obtain ⟨hs', hv', -, -, hsame⟩ := hk
  rw [hu] at hv
  rw [hv] at hv'
  cases hv'
  rcases hrep with ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨-, hrep⟩
  · exact (decodeL_false hd (Or.inl hl)).elim
  · exact (decodeL_false hd (Or.inr hl)).elim
  · rw [hn, hks] at hrep
    rw [substLWF2_congr hsame]
    exact hrep

/-- The entry an arm writes means what it says. -/
theorem entOK_new {st : Store} {h r : Handle} (hwf : st.WF2) (hlp : st.hasLP h = true)
    (hk : KeyOK k ks us st)
    (hm : ((st.decodeE h).isSome ∧ Replays ks us st h r) ∨
      ((st.decodeLs h).isSome ∧ substLsNodeWMkF2 st ks us h = some (r, st)) ∨
      ((st.decodeL h).isSome ∧ substLWF2 st ks us h = some (r, st))) :
    EntOK st ⟨h, k.us, k.n, k.ks, r, k.pa⟩ := by
  obtain ⟨hs, hv, hlen, hn, hsame⟩ := hk
  unfold EntOK
  refine ⟨hlp, hlen, hs, hv, hn, lvOK_of_ls hwf hv, ?_⟩
  rcases hm with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a, replays_congr hsame b⟩
  · exact Or.inr (Or.inl ⟨a, by rw [← substLsNodeWMkF2_congr hsame]; exact b⟩)
  · exact Or.inr (Or.inr ⟨a, by rw [← substLWF2_congr hsame]; exact b⟩)

theorem LxAll.put {st : Store} {lx : Nat → Option LxE} {h r : Handle} (hok : LxAll st lx)
    (he : EntOK st ⟨h, k.us, k.n, k.ks, r, k.pa⟩) : LxAll st (lxPut sl k lx h r) := by
  intro j e hj
  unfold lxPut at hj
  split at hj
  · cases hj; exact he
  · exact hok j e hj

/-- The arm's intern and write, after the children: the entry written means what it says, the store grew. -/
theorem sim_fin {st st2 st3 : Store} {lx2 : Nat → Option LxE} {v : NodeE} {h r : Handle}
    {t : Nat → Option (Handle × Handle)} (hwf : st.WF2) (hl : LvOK ks us st = true)
    (hd : (st.decodeE h).isSome) (hlp : st.hasLP h = true) (hk : KeyOK k ks us st) (hg2 : Grown st st2)
    (hok2 : LxAll st2 lx2) (hi : st2.internE2 v = some (r, st3))
    (hb : instLPGoTF2 ks us h { st := st } = some (r, { st := st3, tab := t })) :
    LxAll st3 (lxPut sl k lx2 h r) ∧ Grown st st3 := by
  obtain ⟨w3, x3, -, -⟩ :=
    instLPGoTF2_grows h { st := st } r { st := st3, tab := t } hwf hl hd (LPTabDec.empty st) hb
  have hg23 : Grown st2 st3 := ⟨hg2.2.1, w3, internE2_extX hg2.2.1 hi⟩
  have hrep := (walk_replays (s := { st := st }) hwf hl (TabR.empty ks us st) hb).1
  exact ⟨(hok2.grow hg23).put
    (entOK_new w3 (hasLP_extX x3 hlp) (hk.ext x3) (Or.inl ⟨isSome_decodeE_ext x3 hd, hrep⟩)), ⟨hwf, w3, x3⟩⟩

/-- A walk from the empty T14 gives the same answer and store from every replaying table. -/
theorem sim_lift {st st' : Store} {h r : Handle} {t : Nat → Option (Handle × Handle)} (hwf : st.WF2)
    (hl : LvOK ks us st = true) (hb : instLPGoTF2 ks us h { st := st } = some (r, { st := st', tab := t })) :
    ∀ tab, TabR ks us st tab →
      ∃ tab', instLPGoTF2 ks us h { st := st, tab := tab } = some (r, { st := st', tab := tab' }) ∧
        TabR ks us st' tab' := by
  intro tab ht
  obtain ⟨t2, h2⟩ := walk_tab_indep (t1 := fun _ => none) hwf hl (TabR.empty ks us st) ht hb
  exact ⟨t2, h2, (walk_replays hwf hl ht h2).2⟩

/-- One level from LX is `lvl_subst`'s model. -/
theorem lvX_sim {u r : Handle} {s s' : ILPX} (hwf : s.st.WF2) (hl : LvOK ks us s.st = true) (hd : (s.st.decodeL u).isSome) (hk : KeyOK k ks us s.st)
    (hok : LxAll s.st s.lx) (hrun : lvX sl k ks us u s = some (r, s')) :
    substLWF2 s.st ks us u = some (r, s'.st) ∧ LxAll s'.st s'.lx ∧ Grown s.st s'.st := by
  rcases lvX_inv hrun with ⟨-, h1, e⟩ | ⟨-, hh, rfl⟩ | ⟨hp, -, h1, e⟩
  · obtain ⟨w, x, -⟩ := substLW_grows u s.st r s'.st hwf hl hd h1
    exact ⟨h1, by rw [e]; exact hok.grow ⟨hwf, w, x⟩, hwf, w, x⟩
  · exact ⟨hit_level hok hk hd hh, hok, Grown.refl' hwf⟩
  · obtain ⟨w, x, -⟩ := substLW_grows u s.st r s'.st hwf hl hd h1
    have hg : Grown s.st s'.st := ⟨hwf, w, x⟩
    have hlp : s.st.hasLP u = true := by
      cases h : s.st.hasLP u with
      | true => rfl
      | false => exact absurd (Or.inl h) hp
    refine ⟨h1, ?_, hg⟩
    rw [e]
    exact (hok.grow hg).put (entOK_new w (hasLP_extX x hlp) (hk.ext x) (Or.inr (Or.inr ⟨isSome_decodeL_extX x hd, substLWF2_replay hwf hd h1 (Grown.refl' w)⟩)))

/-- The list's levels from LX are the model's map. -/
theorem lvsX_sim : ∀ {hs rs : List Handle} {s s' : ILPX}, s.st.WF2 → LvOK ks us s.st = true → (∀ v ∈ hs, (s.st.decodeL v).isSome) → KeyOK k ks us s.st → LxAll s.st s.lx →
    lvsX sl k ks us hs s = some (rs, s') → substLsWF2 ks us s.st hs = some (rs, s'.st) ∧ LxAll s'.st s'.lx ∧ Grown s.st s'.st
  | [], rs, s, s', hwf, _, _, _, hok, h => by cases h; exact ⟨ConLecheX86.F2.Prove.F5c.substLsW_nil _, hok, Grown.refl' hwf⟩
  | u :: hs, rs, s, s', hwf, hl, hd, hk, hok, h => by
    obtain ⟨r, s1, rs', h1, h2, rfl⟩ := lvsX_cons_inv h
    obtain ⟨e1, o1, g1⟩ := lvX_sim hwf hl (hd u (by simp)) hk hok h1
    have x1 := g1.2.2
    obtain ⟨e2, o2, g2⟩ := lvsX_sim g1.2.1 (lvOK_ext x1 hl) (fun v hv => isSome_decodeL_extX x1 (hd v (by simp [hv]))) (hk.ext x1) o1 h2
    refine ⟨?_, o2, g1.trans' g2⟩
    rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons, e1]; dsimp only; rw [e2]

theorem lsNodeX_sim {vs r : Handle} {s s' : ILPX} (hwf : s.st.WF2) (hl : LvOK ks us s.st = true)
    (hd : (s.st.decodeLs vs).isSome) (hk : KeyOK k ks us s.st) (hok : LxAll s.st s.lx)
    (hrun : lsNodeX sl k ks us vs s = some (r, s')) :
    substLsNodeWMkF2 s.st ks us vs = some (r, s'.st) ∧ LxAll s'.st s'.lx ∧ Grown s.st s'.st := by
  by_cases hc : s.st.hasLP vs = true
  · have hrun' := hrun
    unfold lsNodeX at hrun'
    simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false] at hrun'
    cases hh : lxHit sl k s.lx vs with
    | some r0 =>
      simp only [hh, Option.some.injEq, Prod.mk.injEq] at hrun'
      obtain ⟨rfl, rfl⟩ := hrun'
      exact ⟨hit_lsnode hok hk hd hh, hok, Grown.refl' hwf⟩
    | none =>
      simp only [hh] at hrun'
      cases hv : s.st.viewLs? vs with
      | none => simp only [hv, reduceCtorEq] at hrun'
      | some hs =>
        simp only [hv] at hrun'
        cases h1 : lvsX sl k ks us hs s with
        | none => simp only [h1, reduceCtorEq] at hrun'
        | some p =>
          obtain ⟨hs', s1⟩ := p
          simp only [h1] at hrun'
          cases h2 : s1.st.internLsC2 hs' with
          | none => simp only [h2, reduceCtorEq] at hrun'
          | some q =>
            obtain ⟨g, st2⟩ := q
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at hrun'
            obtain ⟨rfl, rfl⟩ := hrun'
            obtain ⟨hs0, hv0, hall⟩ := ConLecheX86.Prove.F5c.lp_ls_kids hd
            rw [hv] at hv0; cases hv0
            obtain ⟨e1, o1, g1⟩ := lvsX_sim hwf hl hall hk hok h1
            have hn : substLsNodeWMkF2 s.st ks us vs = some (g, st2) := lsnode_run hc hv e1 h2
            obtain ⟨w2, x2, -⟩ := substLsNodeW_grows hwf hl hd hn
            have hg : Grown s.st st2 := ⟨hwf, w2, x2⟩
            have hL : (s1.st.decodeLList hs').isSome := by
              obtain ⟨-, -, d1⟩ := substLsW_grows hwf hl hall e1
              rw [decodeLList_isSome]; exact List.all_eq_true.mpr d1
            obtain ⟨L, hL'⟩ := Option.isSome_iff_exists.mp hL
            obtain ⟨-, x12, -⟩ := internLsC2_spec_WF2 g1.2.1 hL' h2
            have hrep := substLsNodeWMkF2_replay hwf hd hn (Grown.refl' w2)
            exact ⟨hn, (o1.grow ⟨g1.2.1, w2, x12⟩).put (entOK_new w2 (hasLP_extX x2 hc) (hk.ext x2)
              (Or.inr (Or.inl ⟨isSome_decodeLs_extX x2 hd, hrep⟩))), hg⟩
  · have hc' : s.st.hasLP vs = false := by simpa using hc
    rw [lsx_cut hc'] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨lsnode_cut hc', hok, Grown.refl' hwf⟩

/-- The cutoff on a child, from the walk past it. -/
theorem enter_of_go {x : Handle}
    (hgo : ∀ (s : ILPX) (r : Handle) (s' : ILPX), s.st.WF2 → LvOK ks us s.st = true →
      (s.st.decodeE x).isSome → s.st.hasLP x = true → KeyOK k ks us s.st → LxAll s.st s.lx →
      gxGo sl k ks us x s = some (r, s') →
      (∃ t, instLPGoTF2 ks us x { st := s.st } = some (r, { st := s'.st, tab := t })) ∧ LxAll s'.st s'.lx ∧
        Grown s.st s'.st)
    {s s' : ILPX} {r : Handle} (hwf : s.st.WF2) (hl : LvOK ks us s.st = true) (hd : (s.st.decodeE x).isSome)
    (hk : KeyOK k ks us s.st) (hok : LxAll s.st s.lx) (hrun : gxEnter sl k ks us x s = some (r, s')) :
    ∀ tab, TabR ks us s.st tab →
      (∃ tab', instLPEnterTF2 ks us x { st := s.st, tab := tab } = some (r, { st := s'.st, tab := tab' }) ∧
        TabR ks us s'.st tab') ∧ LxAll s'.st s'.lx ∧ Grown s.st s'.st := by
  intro tab htab
  by_cases hc : s.st.hasLP x = true
  · rw [gx_enter_go hc] at hrun
    obtain ⟨⟨t, hb⟩, hall, hg⟩ := hgo s r s' hwf hl hd hc hk hok hrun
    refine ⟨?_, hall, hg⟩
    rw [enter_go (s := { st := s.st, tab := tab }) hc]
    exact sim_lift hwf hl hb tab htab
  · have hc' : s.st.hasLP x = false := by simpa using hc
    rw [gx_enter_cut hc'] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨⟨tab, enter_cut (s := { st := s.st, tab := tab }) hc', htab⟩, hok, Grown.refl' hwf⟩

/-- **The walk from LX is the BASE walk from the empty T14**, by strong induction on the handle. -/
theorem gxGo_simE : ∀ (h : Handle) (s : ILPX) (r : Handle) (s' : ILPX), s.st.WF2 → LvOK ks us s.st = true →
    (s.st.decodeE h).isSome → s.st.hasLP h = true → KeyOK k ks us s.st → LxAll s.st s.lx →
    gxGo sl k ks us h s = some (r, s') →
    (∃ t, instLPGoTF2 ks us h { st := s.st } = some (r, { st := s'.st, tab := t })) ∧ LxAll s'.st s'.lx ∧
      Grown s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPX) (r : Handle) (s' : ILPX), s.st.WF2 → LvOK ks us s.st = true →
      (s.st.decodeE x).isSome → KeyOK k ks us s.st → LxAll s.st s.lx → gxEnter sl k ks us x s = some (r, s') →
      ∀ tab, TabR ks us s.st tab →
      (∃ tab', instLPEnterTF2 ks us x { st := s.st, tab := tab } = some (r, { st := s'.st, tab := tab' }) ∧
        TabR ks us s'.st tab') ∧ LxAll s'.st s'.lx ∧ Grown s.st s'.st :=
    fun x hx s r s' hwf hl hd hk hok hrun => enter_of_go (ih x hx) hwf hl hd hk hok hrun
  intro s r s' hwf hl hd hlp hk hok hrun
  have hm0 : ({ st := s.st } : ILPS).hit h = none := rfl
  rw [gxGo.eq_def] at hrun
  split at hrun
  · rename_i r0 hh
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    obtain ⟨t, ht⟩ := hit_replays hok hk hd hh
    exact ⟨⟨t, ht⟩, hok, Grown.refl' hwf⟩
  · obtain ⟨v, hv⟩ := view_of_isSome hd
    rw [hv] at hrun
    cases v with
    | bvar _ => cases hrun; exact ⟨⟨_, go_bvar hm0 hv⟩, hok, Grown.refl' hwf⟩
    | natLit _ => cases hrun; exact ⟨⟨_, go_lit hm0 hv (Or.inl ⟨_, rfl⟩)⟩, hok, Grown.refl' hwf⟩
    | strLit _ => cases hrun; exact ⟨⟨_, go_lit hm0 hv (Or.inr ⟨_, rfl⟩)⟩, hok, Grown.refl' hwf⟩
    | sort u =>
      have ku := ConLecheX86.Prove.F5c.lp_kids_sort hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
      split at ho
      · cases ho
      · rename_i u' st₁ h1
        obtain ⟨w1, x1, -⟩ := substLW_grows u s.st u' st₁ hwf hl ku h1
        obtain ⟨hi, hlx⟩ := internX_inv ho
        have hb := go_sort_run (s := { st := s.st }) hm0 hv h1
          (internF2_of (s := { st := st₁, tab := fun _ => none }) hi)
        obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk ⟨hwf, w1, x1⟩ (hok.grow ⟨hwf, w1, x1⟩) hi hb
        refine ⟨⟨_, hb⟩, ?_, hg⟩
        show LxAll s2.st (lxPut sl k s2.lx h r)
        rw [hlx]; exact hall
    | const n vs =>
      obtain ⟨-, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf.toWF hv
      simp only at hrun
      obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
      split at ho
      · cases ho
      · rename_i vs' s1 h1
        obtain ⟨hb1, hall1, hg1⟩ := lsNodeX_sim hwf hl kvs hk hok h1
        obtain ⟨hi, hlx⟩ := internX_inv ho
        have hb := go_const_run (s := { st := s.st }) hm0 hv hb1
          (internF2_of (s := { st := s1.st, tab := fun _ => none }) hi)
        obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk hg1 hall1 hi hb
        refine ⟨⟨_, hb⟩, ?_, hg⟩
        show LxAll s2.st (lxPut sl k s2.lx h r)
        rw [hlx]; exact hall
    | fvar idx ty =>
      have kt := ConLecheX86.Prove.F5c.lp_kids_fvar hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hty
        obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
        cases h1 : gxEnter sl k ks us ty s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨ty', s1⟩ := p1
          rw [h1] at ho
          simp only at ho
          split at ho
          case isFalse => cases ho
          rename_i hix
          obtain ⟨⟨t1, hb1, -⟩, hall1, hg1⟩ :=
            henter ty hty s ty' s1 hwf hl kt hk hok h1 _ (TabR.empty ks us s.st)
          obtain ⟨hi, hlx⟩ := internX_inv ho
          have hb := go_fvar_run (s := { st := s.st }) hm0 hv hty hix hb1
            (internF2_of (s := { st := s1.st, tab := t1 }) hi)
          obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk hg1 hall1 hi hb
          refine ⟨⟨_, hb⟩, ?_, hg⟩
          show LxAll s2.st (lxPut sl k s2.lx h r)
          rw [hlx]; exact hall
      · cases hrun
    | app f a =>
      obtain ⟨kf, ka⟩ := kids_app hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i hf
        split at hrun
        · rename_i ha
          obtain ⟨s3, ho, rfl⟩ := gxOut_inv hrun
          cases h1 : gxEnter sl k ks us f s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨f', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨⟨t1, hb1, ht1⟩, hall1, hg1⟩ :=
              henter f hf s f' s1 hwf hl kf hk hok h1 _ (TabR.empty ks us s.st)
            have x1 := hg1.2.2
            cases h2 : gxEnter sl k ks us a s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨a', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨⟨t2, hb2, -⟩, hall2, hg2⟩ :=
                henter a ha s1 a' s2 hg1.2.1 (lvOK_ext x1 hl) (isSome_ext x1 ka) (hk.ext x1) hall1 h2 t1 ht1
              obtain ⟨hi, hlx⟩ := internX_inv ho
              have hb := go_app_run (s := { st := s.st }) hm0 hv hf ha hb1 hb2
                (internF2_of (s := { st := s2.st, tab := t2 }) hi)
              obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk (hg1.trans' hg2) hall2 hi hb
              refine ⟨⟨_, hb⟩, ?_, hg⟩
              show LxAll s3.st (lxPut sl k s3.lx h r)
              rw [hlx]; exact hall
        · cases hrun
      · cases hrun
    | lam t b =>
      obtain ⟨kt, kb⟩ := kids_lam hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb0
          obtain ⟨s3, ho, rfl⟩ := gxOut_inv hrun
          cases h1 : gxEnter sl k ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨⟨t1, hb1, ht1⟩, hall1, hg1⟩ :=
              henter t htt s t' s1 hwf hl kt hk hok h1 _ (TabR.empty ks us s.st)
            have x1 := hg1.2.2
            cases h2 : gxEnter sl k ks us b s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨⟨t2, hb2, -⟩, hall2, hg2⟩ :=
                henter b hb0 s1 b' s2 hg1.2.1 (lvOK_ext x1 hl) (isSome_ext x1 kb) (hk.ext x1) hall1 h2 t1 ht1
              obtain ⟨hi, hlx⟩ := internX_inv ho
              have hb := go_lam_run (s := { st := s.st }) hm0 hv htt hb0 hb1 hb2
                (internF2_of (s := { st := s2.st, tab := t2 }) hi)
              obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk (hg1.trans' hg2) hall2 hi hb
              refine ⟨⟨_, hb⟩, ?_, hg⟩
              show LxAll s3.st (lxPut sl k s3.lx h r)
              rw [hlx]; exact hall
        · cases hrun
      · cases hrun
    | forallE t b =>
      obtain ⟨kt, kb⟩ := kids_forallE hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hb0
          obtain ⟨s3, ho, rfl⟩ := gxOut_inv hrun
          cases h1 : gxEnter sl k ks us t s with
          | none => rw [h1] at ho; cases ho
          | some p1 =>
            obtain ⟨t', s1⟩ := p1
            rw [h1] at ho
            simp only at ho
            obtain ⟨⟨t1, hb1, ht1⟩, hall1, hg1⟩ :=
              henter t htt s t' s1 hwf hl kt hk hok h1 _ (TabR.empty ks us s.st)
            have x1 := hg1.2.2
            cases h2 : gxEnter sl k ks us b s1 with
            | none => rw [h2] at ho; cases ho
            | some p2 =>
              obtain ⟨b', s2⟩ := p2
              rw [h2] at ho
              simp only at ho
              obtain ⟨⟨t2, hb2, -⟩, hall2, hg2⟩ :=
                henter b hb0 s1 b' s2 hg1.2.1 (lvOK_ext x1 hl) (isSome_ext x1 kb) (hk.ext x1) hall1 h2 t1 ht1
              obtain ⟨hi, hlx⟩ := internX_inv ho
              have hb := go_forallE_run (s := { st := s.st }) hm0 hv htt hb0 hb1 hb2
                (internF2_of (s := { st := s2.st, tab := t2 }) hi)
              obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk (hg1.trans' hg2) hall2 hi hb
              refine ⟨⟨_, hb⟩, ?_, hg⟩
              show LxAll s3.st (lxPut sl k s3.lx h r)
              rw [hlx]; exact hall
        · cases hrun
      · cases hrun
    | letE t x b =>
      obtain ⟨kt, kx, kb⟩ := kids_letE hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i htt
        split at hrun
        · rename_i hx0
          split at hrun
          · rename_i hb0
            obtain ⟨s4, ho, rfl⟩ := gxOut_inv hrun
            cases h1 : gxEnter sl k ks us t s with
            | none => rw [h1] at ho; cases ho
            | some p1 =>
              obtain ⟨t', s1⟩ := p1
              rw [h1] at ho
              simp only at ho
              obtain ⟨⟨t1, hb1, ht1⟩, hall1, hg1⟩ :=
                henter t htt s t' s1 hwf hl kt hk hok h1 _ (TabR.empty ks us s.st)
              have x1 := hg1.2.2
              cases h2 : gxEnter sl k ks us x s1 with
              | none => rw [h2] at ho; cases ho
              | some p2 =>
                obtain ⟨x', s2⟩ := p2
                rw [h2] at ho
                simp only at ho
                obtain ⟨⟨t2, hb2, ht2⟩, hall2, hg2⟩ :=
                  henter x hx0 s1 x' s2 hg1.2.1 (lvOK_ext x1 hl) (isSome_ext x1 kx) (hk.ext x1) hall1 h2 t1 ht1
                have x12 := (hg1.trans' hg2).2.2
                cases h3 : gxEnter sl k ks us b s2 with
                | none => rw [h3] at ho; cases ho
                | some p3 =>
                  obtain ⟨b', s3⟩ := p3
                  rw [h3] at ho
                  simp only at ho
                  obtain ⟨⟨t3, hb3, -⟩, hall3, hg3⟩ :=
                    henter b hb0 s2 b' s3 hg2.2.1 (lvOK_ext x12 hl) (isSome_ext x12 kb) (hk.ext x12) hall2 h3 t2 ht2
                  obtain ⟨hi, hlx⟩ := internX_inv ho
                  have hb := go_letE_run (s := { st := s.st }) hm0 hv htt hx0 hb0 hb1 hb2 hb3
                    (internF2_of (s := { st := s3.st, tab := t3 }) hi)
                  obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk ((hg1.trans' hg2).trans' hg3) hall3 hi hb
                  refine ⟨⟨_, hb⟩, ?_, hg⟩
                  show LxAll s4.st (lxPut sl k s4.lx h r)
                  rw [hlx]; exact hall
          · cases hrun
        · cases hrun
      · cases hrun
    | proj sn i e =>
      obtain ⟨-, ke⟩ := kids_proj hwf.toWF hv
      simp only at hrun
      split at hrun
      · rename_i he
        obtain ⟨s2, ho, rfl⟩ := gxOut_inv hrun
        cases h1 : gxEnter sl k ks us e s with
        | none => rw [h1] at ho; cases ho
        | some p1 =>
          obtain ⟨e', s1⟩ := p1
          rw [h1] at ho
          simp only at ho
          obtain ⟨⟨t1, hb1, -⟩, hall1, hg1⟩ :=
            henter e he s e' s1 hwf hl ke hk hok h1 _ (TabR.empty ks us s.st)
          obtain ⟨hi, hlx⟩ := internX_inv ho
          have hb := go_proj_run (s := { st := s.st }) hm0 hv he hb1
            (internF2_of (s := { st := s1.st, tab := t1 }) hi)
          obtain ⟨hall, hg⟩ := sim_fin hwf hl hd hlp hk hg1 hall1 hi hb
          refine ⟨⟨_, hb⟩, ?_, hg⟩
          show LxAll s2.st (lxPut sl k s2.lx h r)
          rw [hlx]; exact hall
      · cases hrun

end Sim

/-- **The walk from LX is the BASE walk** (past the cutoff). -/
theorem gxGo_sim {k : LxKey} {ks us : List Handle} {h r : Handle} {s s' : ILPX} (hwf : s.st.WF2)
    (hl : LvOK ks us s.st = true) (hd : (s.st.decodeE h).isSome) (hlp : s.st.hasLP h = true)
    (hk : KeyOK k ks us s.st) (hok : LxAll s.st s.lx) (hw : gxGo (slOf k) k ks us h s = some (r, s')) :
    ∀ tab, TabR ks us s.st tab → LPTabDec s.st tab →
      (∃ tab', instLPGoTF2 ks us h { st := s.st, tab := tab } = some (r, { st := s'.st, tab := tab' }) ∧
        TabR ks us s'.st tab') ∧ LxAll s'.st s'.lx ∧ Grown s.st s'.st := by
  intro tab htab _
  obtain ⟨⟨t, hb⟩, hall, hg⟩ := gxGo_simE h s r s' hwf hl hd hlp hk hok hw
  exact ⟨sim_lift hwf hl hb tab htab, hall, hg⟩

/-- The key of an LX call names its pairs. -/
theorem keyOK_of_pairs {V : Tables2} {x : GXArgs V} [XHost] (hp : LxPairsG x)
    (hL : ConLecheX86.F2.Prove.F5c.LPLists.OK x.L x.st x.img x.n) : KeyOK x.key x.L.ksL x.L.vsL x.st := by
  obtain ⟨-, hks, -, hvs, -⟩ := hp
  obtain ⟨hn, hk, -, -, -⟩ := hL
  rw [hks] at hk
  obtain ⟨-, hk⟩ := hk
  have hnames : namesAt x.L.xws x.pa x.n = x.L.ksL.take x.n := by
    apply List.ext_getElem
    · simp only [namesAt, List.length_map, List.length_range, List.length_take]; omega
    · intro i h1 h2
      simp only [namesAt, List.getElem_map, List.getElem_range, List.getElem_take]
      rw [hk i (by simpa [namesAt] using h1)]
      have : i < x.L.ksL.length := by simp only [List.length_take] at h2; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  refine ⟨x.L.vsL, hvs, ?_, (by show x.n ≤ x.L.vsL.length; omega), ?_⟩
  · show (namesAt x.L.xws x.pa x.n).length = x.n
    simp [namesAt]
  · show SameLookup x.L.ksL x.L.vsL (namesAt x.L.xws x.pa x.n) (x.L.vsL.take x.n)
    rw [hnames]; exact sameLookup_take hn

/-- The walk's answer and store at the top: past the cutoff and the identity test, `gxGo` from LX gives
`instLPWTF2`'s. -/
theorem instLPWTF2_of_gx {k : LxKey} {ks us : List Handle} {st st' : Store} {lx lx' : Nat → Option LxE}
    {e r : Handle} (hwf : st.WF2) (hl : LvOK ks us st = true) (hd : (st.decodeE e).isSome)
    (hlp : st.hasLP e = true) (hid : lpIdPairs st ks us = false) (hk : KeyOK k ks us st) (hok : LxAll st lx)
    (hw : gxGo (slOf k) k ks us e { st := st, lx := lx } = some (r, { st := st', lx := lx' })) :
    instLPWTF2 memoAlways st ks us e = some (r, st') ∧ LxAll st' lx' ∧ Grown st st' := by
  obtain ⟨⟨tab', hb, -⟩, hall, hg⟩ :=
    gxGo_sim (s := { st := st, lx := lx }) hwf hl hd hlp hk hok hw (fun _ => none) (TabR.empty ks us st)
      (LPTabDec.empty st)
  refine ⟨?_, hall, hg⟩
  unfold instLPWTF2
  rw [hlp, hid]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [show ({ st := st } : ILPS) = { st := st, tab := fun _ => none } from rfl, hb]

/-- Entries that mean what they say decode like their keys (what the arms need of a hit). -/
theorem LxAll.dec {st : Store} {lx : Nat → Option LxE} (hwf : st.WF2) (h : LxAll st lx) : LxDec st lx := by
  intro j e he
  obtain ⟨-, -, hs, -, -, hl, hc⟩ := h j e he
  rcases hc with ⟨hd, t, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩
  · exact Or.inl ⟨hd, (instLPGoTF2_grows e.h { st := st } e.r { st := st, tab := t } hwf hl hd
      (LPTabDec.empty st) hr).2.2.1⟩
  · exact Or.inr (Or.inl ⟨hd, (substLsNodeW_grows hwf hl hd hr).2.2⟩)
  · exact Or.inr (Or.inr ⟨hd, (substLW_grows e.h st e.r st hwf hl hd hr).2.2⟩)

/-- `LxOK` holds in a grown store. -/
theorem LxOK.grow {st st' : Store} {lxb : BitVec 64} {ws : List (BitVec 64)} (h : LxOK st lxb ws)
    (hg : Grown st st') : LxOK st' lxb ws :=
  ⟨h.1, lx_shape_ext h.2.1 hg.2.2, h.2.2.1, fun j e he => (h.2.2.2 j e he).grow hg⟩

/-- LX's shape is kept by a store that keeps the nodes. -/
theorem lx_shape_keptN {st st' : Store} {pb : BitVec 64} {tws pws : List (BitVec 64)} (h : LxShape st pb tws pws)
    (hx : NodesKept st st') : LxShape st' pb tws pws := by
  refine ⟨h.1, fun j hj hk => ?_⟩
  obtain ⟨a, b, c, d, e, f, hs, hv, hm⟩ := h.2 j hj hk
  exact ⟨a, b, c, d, e, f, hs, viewLs_keptN hx hv, hm⟩

/-- An entry keeps its meaning in a well-formed store that keeps the nodes. -/
theorem EntOK.growN {st st2 : Store} {e : LxE} (h : EntOK st e) (h1 : st.WF2) (h2 : st2.WF2)
    (hx : NodesKept st st2) : EntOK st2 e := by
  obtain ⟨hlp, hlen, hs, hv, hn, hl, hc⟩ := h
  refine ⟨hasLP_keptN' hx hlp, hlen, hs, viewLs_keptN hx hv, hn, lvOK_keptN h2.toWF hx hl, ?_⟩
  rcases hc with ⟨hd, hr⟩ | ⟨hd, hr⟩ | ⟨hd, hr⟩
  · exact Or.inl ⟨isSomeE_keptN h2.toWF hx hd, replays_growN hl hr h1 h2 hx⟩
  · exact Or.inr (Or.inl ⟨isSomeLs_keptN h2.toWF hx hd, substLsNodeWMkF2_replayN h1 hd hr h1 h2 hx⟩)
  · exact Or.inr (Or.inr ⟨isSomeL_keptN h2.toWF hx hd, substLWF2_replayN h1 hd hr h1 h2 hx⟩)

/-- `LxOK` holds in a store that keeps every node (top and cap free: `ExtN` of the free range, unfolded). -/
theorem LxOK.growN {st st2 : Store} {lxb : BitVec 64} {ws : List (BitVec 64)} (h : LxOK st lxb ws)
    (h1 : st.WF2) (h2 : st2.WF2)
    (hx : ∀ (g : Handle) (ent : Entry), st.nodes[g]? = some ent → st2.nodes[g]? = some ent) :
    LxOK st2 lxb ws :=
  ⟨h.1, lx_shape_keptN h.2.1 hx, h.2.2.1, fun j e he => (h.2.2.2 j e he).growN h1 h2 hx⟩

/-- A change of the store's F_RES set keeps `LxOK`. -/
theorem LxOK.res {st : Store} {lxb : BitVec 64} {ws : List (BitVec 64)} (R : Std.HashSet Handle) (hwf : st.WF2)
    (h : LxOK st lxb ws) :
    LxOK { st with res := R } lxb ws :=
  h.grow ⟨hwf, wf2_res hwf R, ext_res st R⟩

end ConLecheX86.Hand.Lx

import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.BlockRep
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.Block (nameAt chainOffs chainEnd BlockAt Fresh envAfter blockTabs instStep instAll instStep_fst instAll_snd instAll_declOf_mem instAll_declOf_other chainOffs_length chainOffs_mem_ge chainEnd_ge chain_tile chain_head chain_pairwise br_get_some_of_len br_arr_some br_arr_get_right br_list_get_right br_filterMap_congr br_crec_mono)

namespace ConLecheX86.F2.Prove.Env.Block

/-! ## The store after the block -/

/-- The store's nodes, index, top, capacity and F_RES bits after the installs are those before. -/
theorem instAll_same2 (wk : Wk) (L : List CInfoH) (p : Store × EnvT) :
    (instAll wk L p).1.nodes = p.1.nodes ∧ (instAll wk L p).1.index = p.1.index ∧
      (instAll wk L p).1.top = p.1.top ∧ (instAll wk L p).1.cap = p.1.cap ∧ (instAll wk L p).1.res = p.1.res :=
  (ConLecheX86.Prove.Env.Block.instAll_same wk L p).1

/-- **The installs keep the store's unit invariant**. -/
theorem instAll_WF2 (wk : Wk) : ∀ (L : List CInfoH) (p : Store × EnvT), p.1.WF2 → (instAll wk L p).1.WF2
  | [], _, h => h
  | c :: L, p, h => by
    show (instAll wk L (instStep wk p c)).1.WF2
    apply instAll_WF2 wk L
    obtain ⟨nr, sr, hs⟩ := instStep_fst wk p c
    rw [hs]
    exact ConLecheX86.Link.setLitRes_WF2 (ConLecheX86.Link.setDecl_WF2 h c.cv.name (p.2.consts.size + 1)) nr sr

/-! ## The machine's name words -/

/-- A name node's word, read as a number: unit `h + 4`. -/
theorem nw_eq (us : List (BitVec 32)) (h : Nat) : ConLecheX86.F2.Prove.Env.nw us h = (us.getD (h + 4) 0).toNat := by
  show (u64At us (h + 4)).toNat / 2 ^ 0 % 2 ^ 32 = _
  rw [Nat.pow_zero, Nat.div_one, u64At_low]

theorem nwFold_other (ews : List (BitVec 64)) (j : Nat) : ∀ (offs : List Nat) (us : List (BitVec 32)),
    (∀ o ∈ offs, nameAt ews o + 4 ≠ j) → (nwFold ews us offs).getD j 0 = us.getD j 0
  | [], _, _ => rfl
  | o :: offs, us, h => by
    show (nwFold ews (ConLecheX86.F2.Prove.Env.Block.setNW us (nameAt ews o) o) offs).getD j 0 = _
    rw [nwFold_other ews j offs _ (fun o' ho' => h o' (by simp [ho']))]
    exact getD_set_ne2 (h o (by simp))

theorem nwFold_hit (ews : List (BitVec 64)) : ∀ (offs : List Nat) (us : List (BitVec 32)) (o : Nat),
    (offs.map (nameAt ews)).Nodup → o ∈ offs → nameAt ews o + 4 < us.length →
    (nwFold ews us offs).getD (nameAt ews o + 4) 0 = BitVec.ofNat 32 o
  | [], _, _, _, h, _ => by simp at h
  | o0 :: offs, us, o, hnd, ho, hlt => by
    show (nwFold ews (ConLecheX86.F2.Prove.Env.Block.setNW us (nameAt ews o0) o0) offs).getD _ 0 = _
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases e : o = o0
    · subst e
      rw [nwFold_other ews _ offs _ (fun o' ho' hh => hnd.1 (List.mem_map.mpr ⟨o', ho', by omega⟩))]
      exact getD_set_self2 hlt
    · have ho' : o ∈ offs := by
        rcases List.mem_cons.mp ho with h | h
        · exact absurd h e
        · exact h
      exact nwFold_hit ews offs _ o hnd.2 ho' (by rw [ConLecheX86.F2.Prove.Env.Block.setNW_length]; exact hlt)

/-! ## The arena after the name words -/

/-- `ArenaOK2` reads of the store only its nodes, its capacity and its F_RES bits. -/
theorem arenaOK2_congr {st st' : Store} {us : List (BitVec 32)} (h : ArenaOK2 st us)
    (hnodes : st'.nodes = st.nodes) (hres : st'.res = st.res) (hcap : st'.cap = st.cap) : ArenaOK2 st' us where
  len := by rw [hcap]; exact h.len
  unit0 := h.unit0
  unit1 := h.unit1
  node := fun hh ent hent => by
    rw [hnodes] at hent
    have hrb : st'.resBit hh = st.resBit hh := by simp only [Store.resBit, hres]
    rw [hrb]
    exact h.node hh ent hent
  fvr := fun hh ent hent => h.fvr hh ent (by rw [hnodes] at hent; exact hent)

/-- **The arena view after the block's name words**: every CREC's name is a name node. -/
theorem arenaOK2_nwFold {st : Store} (hwf : st.WF2) (ews : List (BitVec 64)) :
    ∀ (offs : List Nat) (us : List (BitVec 32)), ArenaOK2 st us →
      (∀ o ∈ offs, ∃ v, st.node? (nameAt ews o) = some (.n v)) → ArenaOK2 st (nwFold ews us offs)
  | [], _, h, _ => h
  | o :: offs, us, h, hn => by
    show ArenaOK2 st (nwFold ews (ConLecheX86.F2.Prove.Env.Block.setNW us (nameAt ews o) o) offs)
    obtain ⟨v, hv⟩ := hn o (by simp)
    have h1 := ConLecheX86.F2.Prove.Env.ArenaOK2.setNW hwf h hv o 0 0
    exact arenaOK2_nwFold hwf ews offs _ (arenaOK2_congr h1 rfl rfl rfl) (fun o' ho' => hn o' (by simp [ho']))

/-- The names' words lie inside the names: nothing behind a node of three units is written. -/
theorem behindOK_nwFold {st : Store} (hwf : st.WF2) (ews : List (BitVec 64)) :
    ∀ (offs : List Nat) (us : List (BitVec 32)), BehindOK st us →
      (∀ o ∈ offs, ∃ v, st.node? (nameAt ews o) = some (.n v)) → BehindOK st (nwFold ews us offs)
  | [], _, h, _ => h
  | o :: offs, us, h, hn => by
    show BehindOK st (nwFold ews (ConLecheX86.F2.Prove.Env.Block.setNW us (nameAt ews o) o) offs)
    refine behindOK_nwFold hwf ews offs _ ?_ (fun o' ho' => hn o' (by simp [ho']))
    obtain ⟨v, hv⟩ := hn o (by simp)
    obtain ⟨en, hen, he⟩ := node?_eq_some hv
    refine h.write_in hwf (ConLecheX86.F2.Prove.Env.Block.setNW_length ..) (j := nameAt ews o + 4)
      ⟨nameAt ews o, en, hen, Nat.lt_add_of_pos_right (by decide), ?_⟩ (fun m hm => getD_set_ne2 (Ne.symm hm))
    have h6 : 6 ≤ en.node.units := by rw [he]; cases v <;> simp [Node.units, Node.small, Node.words]
    exact Nat.add_lt_add_left (by omega) _

/-! ## The theorem -/

/-- **The view after `env_install_block`**: from the view of the
constants before the block (`EnvRep` with the tiling ending at `j0`), the block's CRECs in ENV (`BlockAt`) and fresh
names (`Fresh`): the store image with the block's name words written stands for M4a's folded install, and the ENV
view with the ghost offsets extended stands for the table with the block pushed and its tables appended. -/
theorem blockRep {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {L : List CInfoH} {j0 : Nat}
    (hok : StoreImgOK2 st img) (hR : EnvRep st (EnvV.ofT E wk) img { e with et := j0 })
    (het : e.et ≤ e.ews.length) (hB : BlockAt e.ews e.et j0 L) (hF : Fresh st L) :
    StoreImgOK2 (instAll wk L (st, E)).1 { img with us := nwFold e.ews img.us (chainOffs e.ews j0 L.length) } ∧
    EnvRep (instAll wk L (st, E)).1
      (EnvV.ofT (envAfter wk st E L (blockTabs e.ews (chainOffs e.ews j0 L.length) L)) wk)
      { img with us := nwFold e.ews img.us (chainOffs e.ews j0 L.length) }
      { e with off := e.off ++ chainOffs e.ews j0 L.length } := by
  have hV : EnvV.ofT (envAfter wk st E L (blockTabs e.ews (chainOffs e.ews j0 L.length) L)) wk =
      ⟨⟨E.consts ++ L.toArray, E.tables ++ (blockTabs e.ews (chainOffs e.ews j0 L.length) L).toArray⟩, [], wk⟩ := by
    simp only [EnvV.ofT, envAfter, instAll_snd]
  rw [hV]
  have hsame := instAll_same2 wk L (st, E)
  have hnodes : (instAll wk L (st, E)).1.nodes = st.nodes := hsame.1
  have htop : (instAll wk L (st, E)).1.top = st.top := hsame.2.2.1
  have hcap : (instAll wk L (st, E)).1.cap = st.cap := hsame.2.2.2.1
  have hres : (instAll wk L (st, E)).1.res = st.res := hsame.2.2.2.2
  have hwf' : (instAll wk L (st, E)).1.WF2 := instAll_WF2 wk L (st, E) hok.wf2
  have hdA : ∀ (i : Nat) (c : CInfoH), L[i]? = some c → (instAll wk L (st, E)).1.declOf c.cv.name = E.consts.size + i + 1 :=
    instAll_declOf_mem wk L (st, E) hF.nodup
  have hdB : ∀ h, (∀ c ∈ L, c.cv.name ≠ h) → (instAll wk L (st, E)).1.declOf h = st.declOf h :=
    fun h hn => instAll_declOf_other wk L (st, E) h hn
  clear hsame
  generalize (instAll wk L (st, E)).1 = st' at hnodes htop hcap hres hwf' hdA hdB ⊢
  have hnode : ∀ h, st'.node? h = st.node? h := fun h => by simp only [Store.node?, hnodes]
  have hlast : chainEnd e.ews j0 L.length = e.et := hB.last
  have hlenO : (chainOffs e.ews j0 L.length).length = L.length := chainOffs_length _ _ _
  have hge : ∀ o ∈ chainOffs e.ews j0 L.length, j0 ≤ o := fun o ho => chainOffs_mem_ge _ _ _ _ ho
  have hj0 : j0 ≤ e.et := by rw [← hlast]; exact chainEnd_ge _ _ _
  have htile : ∀ i p, (chainOffs e.ews j0 L.length)[i]? = some p →
      p + crecSize e.ews p = ((chainOffs e.ews j0 L.length)[i + 1]?).getD e.et := by
    intro i p h; rw [← hlast]; exact chain_tile _ _ _ _ _ h
  have hhead : ((chainOffs e.ews j0 L.length)[0]?).getD e.et = j0 := by
    rw [← hlast]; exact chain_head _ _ _
  have hcrec := hB.crec
  have htin := hB.tables_in
  have hlaid := hB.laid
  have hthm := hB.thm0
  have hlt : ∀ o ∈ chainOffs e.ews j0 L.length, o + 6 ≤ e.et := by
    intro o ho
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    obtain ⟨c, hc⟩ := br_get_some_of_len hlenO hi
    exact (hcrec i c o hc hi).1
  have hmono : (chainOffs e.ews j0 L.length).Pairwise (· < ·) :=
    chain_pairwise _ _ _ (fun p hp => by have := hlt p hp; rw [hlast]; omega)
  generalize chainOffs e.ews j0 L.length = offs at hlenO hge htile hhead hcrec htin hlaid hthm hlt hmono ⊢
  have h1j0 : 1 ≤ j0 := hR.et_pos
  have hcap32 : e.ews.length < 2 ^ 32 := hR.ews_cap
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  have hlen : e.off.length = E.consts.size := hR.off_len
  have hRcrec : ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o → CRecOK e.ews j0 o c := hR.crec
  have hRword : ∀ (h : Nat) (v : NodeN), st.node? h = some (.n v) →
      (st.declOf h = 0 ↔ ConLecheX86.F2.Prove.Env.nw img.us h = 0) ∧
      ∀ k, st.declOf h = k + 1 → e.off[k]? = some (ConLecheX86.F2.Prove.Env.nw img.us h) := hR.word
  have hRname : ∀ (h : Nat) (v : NodeN) (k : Nat) (c : CInfoH), st.node? h = some (.n v) → st.declOf h = k + 1 → E.consts[k]? = some c →
      c.cv.name = h := hR.name
  have hRtile : ∀ k o, e.off[k]? = some o → o + crecSize e.ews o = (e.off[k + 1]?).getD j0 := hR.tile
  have hRown : ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o →
      ConLecheX86.F2.Prove.Env.nw img.us c.cv.name = o := hR.own
  have hRtables : E.tables.toList =
      (List.range E.consts.size).filterMap (tableOfK (EnvV.ofT E wk) e.ews e.off) := hR.tables
  have hRtin : ∀ (k : Nat) (c : CInfoH) (o : Nat), E.consts[k]? = some c → e.off[k]? = some o → kindOf e.ews o = 4 → c5Of e.ews o ≠ 0 →
      c5Of e.ews o + tableWords (ConLecheX86.Prove.Store.fld (e.ews.getD (c5Of e.ews o) 0) 32 32) ≤ j0 :=
    hR.tables_in
  have hn0 : e.n = 0 := by
    have h : ([] : List CInfoH).length = e.n := hR.ovl_len
    simp only [List.length_nil] at h; omega
  have hnm : ∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → offs[i]? = some o → nameAt e.ews o = c.cv.name :=
    fun i c o hc ho => (hcrec i c o hc ho).2.1
  have hoffB : ∀ o ∈ offs, ∃ c ∈ L, nameAt e.ews o = c.cv.name := by
    intro o ho
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    obtain ⟨c, hc⟩ := br_get_some_of_len hlenO hi
    exact ⟨c, List.mem_of_getElem? hc, hnm i c o hc hi⟩
  have hmapeq : offs.map (nameAt e.ews) = L.map (fun c : CInfoH => c.cv.name) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map]
    cases hO : offs[i]? with
    | none =>
      cases hL : L[i]? with
      | none => rfl
      | some c =>
        obtain ⟨o, ho⟩ := br_get_some_of_len hlenO.symm hL
        rw [hO] at ho; cases ho
    | some o =>
      obtain ⟨c, hc⟩ := br_get_some_of_len hlenO hO
      rw [hc]; simp [hnm i c o hc hO]
  have hnd : (offs.map (nameAt e.ews)).Nodup := by rw [hmapeq]; exact hF.nodup
  have hnames : ∀ o ∈ offs, ∃ v, st.node? (nameAt e.ews o) = some (.n v) := by
    intro o ho
    obtain ⟨c, hc, hnmc⟩ := hoffB o ho
    rw [hnmc]; exact hF.names c hc
  have hnwB : ∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → offs[i]? = some o →
      ConLecheX86.F2.Prove.Env.nw (nwFold e.ews img.us offs) c.cv.name = o := by
    intro i c o hc ho
    have hcm := List.mem_of_getElem? hc
    have hom := List.mem_of_getElem? ho
    obtain ⟨vb, hvb⟩ := hF.names c hcm
    have hw := name_word_lt hok hvb
    rw [nw_eq, ← hnm i c o hc ho]
    rw [← hnm i c o hc ho] at hw
    have hw4 : nameAt e.ews o + 4 < img.us.length := by simp only [Handle] at hw; omega
    rw [nwFold_hit _ _ _ _ hnd hom hw4, BitVec.toNat_ofNat]
    have := hlt o hom
    exact Nat.mod_eq_of_lt (by omega)
  have hnwO : ∀ h : Nat, (∀ c ∈ L, c.cv.name ≠ h) →
      ConLecheX86.F2.Prove.Env.nw (nwFold e.ews img.us offs) h = ConLecheX86.F2.Prove.Env.nw img.us h := by
    intro h hh
    rw [nw_eq, nw_eq, nwFold_other]
    intro o ho
    obtain ⟨c, hc, hnmc⟩ := hoffB o ho
    rw [hnmc]
    exact fun heq => hh c hc (Nat.add_right_cancel heq)
  have hold : ∀ (k : Nat) (c : CInfoH), E.consts[k]? = some c → ∀ c' ∈ L, c'.cv.name ≠ c.cv.name := by
    intro k c hc c' hc' heq
    have hk : k < e.off.length := by rw [hlen]; exact (Array.getElem?_eq_some_iff.mp hc).1
    have ho : e.off[k]? = some e.off[k] := List.getElem?_eq_getElem hk
    have hown := hRown k c _ hc ho
    have hpos : 0 < e.off[k] := hR.off_pos k _ ho
    obtain ⟨vb, hvb⟩ := hF.names c' hc'
    have hw := (hRword c'.cv.name vb hvb).1.mp (hF.undecl c' hc')
    rw [heq] at hw
    omega
  refine ⟨⟨hwf', arenaOK2_congr (arenaOK2_nwFold hok.wf2 e.ews offs img.us hok.arena hnames) hnodes hres hcap,
    ?_, ?_, hok.tapp.congr hnode, hok.tlam.congr hnode, hok.tpi.congr hnode, ?_, hok.floor, hok.tie_same hnode⟩, ?_⟩
  · show img.top = st'.top
    rw [htop]; exact hok.top
  · show img.limit = st'.cap
    rw [hcap]; exact hok.limit
  · exact (behindOK_nwFold hok.wf2 e.ews _ img.us hok.behind hnames).congr hnode htop rfl (fun _ _ => rfl)
  refine
    { et_pos := by show 1 ≤ e.et; omega
      et_le := het
      ews_cap := hcap32
      rt_le := hR.rt_le
      eb_geom := hR.eb_geom
      rb_geom := hR.rb_geom
      ob_geom := hR.ob_geom
      rb_eb := hR.rb_eb
      ows_len := hR.ows_len
      mws_len := hR.mws_len
      rws_len := hR.rws_len
      decl_name := by
        show ∀ (h : Nat), st'.declOf h ≠ 0 → ∃ v, st'.node? h = some (.n v)
        intro h hd
        rw [hnode]
        by_cases hb : ∃ c ∈ L, c.cv.name = h
        · obtain ⟨c, hcL, rfl⟩ := hb
          exact hF.names c hcL
        · have hb' : ∀ c ∈ L, c.cv.name ≠ h := fun c hc e => hb ⟨c, hc, e⟩
          rw [hdB h hb'] at hd
          exact hR.decl_name h hd
      own_decl := by
        show ∀ (k : Nat) (c : CInfoH), (E.consts ++ L.toArray)[k]? = some c → st'.declOf c.cv.name = k + 1
        intro k c hc
        rcases Nat.lt_or_ge k E.consts.size with h1 | h1
        · rw [Array.getElem?_append_left h1] at hc
          rw [hdB c.cv.name (hold k c hc)]
          exact hR.own_decl k c hc
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
          rw [br_arr_get_right] at hc
          rw [hdA i c hc]
      off_len := ?_
      off_pos := ?_
      off_mono := ?_
      crec := ?_
      word := ?_
      name := ?_
      tile := ?_
      own := ?_
      tables := ?_
      tables_in := ?_
      n_le := hR.n_le
      ovl_len := hR.ovl_len
      ovl := ?_
      map := ?_
      probe := ?_
      fresh := ?_
      laid := ?_
      w0 := hR.w0
      thm0 := ?_ }
  ·
    show (e.off ++ offs).length = (E.consts ++ L.toArray).size
    simp [hlen, hlenO]
  ·
    show ∀ k o, (e.off ++ offs)[k]? = some o → 0 < o
    intro k o hk
    rcases Nat.lt_or_ge k e.off.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk; exact hR.off_pos k o hk
    · rw [List.getElem?_append_right h1] at hk
      have := hge o (List.mem_of_getElem? hk); omega
  ·
    show (e.off ++ offs).Pairwise (· < ·)
    refine List.pairwise_append.mpr ⟨hR.off_mono, hmono, fun x hx y hy => ?_⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    have hkl : k < E.consts.size := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨c, hc⟩ := br_arr_some hkl
    have := (hRcrec k c x hc hk).1
    have := hge y hy
    omega
  ·
    show ∀ k c o, (E.consts ++ L.toArray)[k]? = some c → (e.off ++ offs)[k]? = some o → CRecOK e.ews e.et o c
    intro k c o hc ho
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · rw [Array.getElem?_append_left h1] at hc
      have h1' : k < e.off.length := by omega
      rw [List.getElem?_append_left h1'] at ho
      exact br_crec_mono (hRcrec k c o hc ho) hj0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_arr_get_right] at hc
      rw [← hlen, br_list_get_right] at ho
      exact hcrec i c o hc ho
  ·
    show ∀ h v, st'.node? h = some (.n v) →
      (st'.declOf h = 0 ↔ ConLecheX86.F2.Prove.Env.nw (nwFold e.ews img.us offs) h = 0) ∧
        ∀ k, st'.declOf h = k + 1 → (e.off ++ offs)[k]? = some (ConLecheX86.F2.Prove.Env.nw (nwFold e.ews img.us offs) h)
    intro h v hv
    rw [hnode] at hv
    by_cases hb : ∃ c ∈ L, c.cv.name = h
    · obtain ⟨c, hcL, rfl⟩ := hb
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcL
      obtain ⟨o, ho⟩ := br_get_some_of_len hlenO.symm hi
      rw [hdA i c hi, hnwB i c o hi ho]
      have := hge o (List.mem_of_getElem? ho)
      refine ⟨⟨fun hh => by omega, fun hh => by omega⟩, fun k hk => ?_⟩
      have hk' : k = E.consts.size + i := by omega
      subst hk'
      rw [← hlen, br_list_get_right]; exact ho
    · have hb' : ∀ c ∈ L, c.cv.name ≠ h := fun c hc e => hb ⟨c, hc, e⟩
      rw [hdB h hb', hnwO h hb']
      obtain ⟨w1, w2⟩ := hRword h v hv
      refine ⟨w1, fun k hk => ?_⟩
      have := w2 k hk
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
  ·
    show ∀ h v k c, st'.node? h = some (.n v) → st'.declOf h = k + 1 → (E.consts ++ L.toArray)[k]? = some c →
        c.cv.name = h
    intro h v k c hv hd hc
    rw [hnode] at hv
    by_cases hb : ∃ c ∈ L, c.cv.name = h
    · obtain ⟨c0, hcL, rfl⟩ := hb
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hcL
      rw [hdA i c0 hi] at hd
      have hk' : k = E.consts.size + i := by omega
      subst hk'
      rw [br_arr_get_right, hi] at hc
      obtain rfl : c0 = c := Option.some.inj hc
      rfl
    · have hb' : ∀ c ∈ L, c.cv.name ≠ h := fun c hc e => hb ⟨c, hc, e⟩
      rw [hdB h hb'] at hd
      have hk := (List.getElem?_eq_some_iff.mp ((hRword h v hv).2 k hd)).1
      have hk' : k < E.consts.size := by omega
      rw [Array.getElem?_append_left hk'] at hc
      exact hRname h v k c hv hd hc
  ·
    show ∀ k o, (e.off ++ offs)[k]? = some o → o + crecSize e.ews o = ((e.off ++ offs)[k + 1]?).getD e.et
    intro k o hk
    rcases Nat.lt_or_ge k e.off.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk
      have ht := hRtile k o hk
      rcases Nat.lt_or_ge (k + 1) e.off.length with h2 | h2
      · rw [List.getElem?_append_left h2, ht]
        simp [List.getElem?_eq_getElem h2]
      · rw [List.getElem?_eq_none h2] at ht
        rw [List.getElem?_append_right h2, show k + 1 - e.off.length = 0 by omega, hhead]
        exact ht
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_list_get_right] at hk
      rw [show e.off.length + i + 1 = e.off.length + (i + 1) by omega, br_list_get_right]
      exact htile i o hk
  ·
    show ∀ (k : Nat) (c : CInfoH) (o : Nat), (E.consts ++ L.toArray)[k]? = some c → (e.off ++ offs)[k]? = some o →
        ConLecheX86.F2.Prove.Env.nw (nwFold e.ews img.us offs) c.cv.name = o
    intro k c o hc ho
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · rw [Array.getElem?_append_left h1] at hc
      have h1' : k < e.off.length := by omega
      rw [List.getElem?_append_left h1'] at ho
      rw [hnwO c.cv.name (hold k c hc)]
      exact hRown k c o hc ho
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_arr_get_right] at hc
      rw [← hlen, br_list_get_right] at ho
      exact hnwB i c o hc ho
  ·
    show (E.tables ++ (blockTabs e.ews offs L).toArray).toList =
      (List.range (E.consts ++ L.toArray).size).filterMap
        (tableOfK ⟨⟨E.consts ++ L.toArray, E.tables ++ (blockTabs e.ews offs L).toArray⟩, [], wk⟩ e.ews (e.off ++ offs))
    simp only [Array.toList_append, Array.size_append, List.size_toArray]
    rw [List.range_add, List.filterMap_append, List.filterMap_map]
    congr 1
    · rw [hRtables]
      apply br_filterMap_congr
      intro x hx
      have hx' : x < E.consts.size := List.mem_range.mp hx
      have hx'' : x < e.off.length := by omega
      simp only [tableOfK, EnvV.ofT]
      rw [Array.getElem?_append_left hx', List.getElem?_append_left hx'']
    · unfold blockTabs
      apply br_filterMap_congr
      intro i _
      simp only [Function.comp_apply, tableOfK]
      rw [br_arr_get_right, ← hlen, br_list_get_right]
      cases L[i]? <;> cases offs[i]? <;> rfl
  ·
    intro k c o hc ho hk h5
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · have hc' : (E.consts ++ L.toArray)[k]? = some c := hc
      rw [Array.getElem?_append_left h1] at hc'
      have h1' : k < e.off.length := by omega
      have ho' : (e.off ++ offs)[k]? = some o := ho
      rw [List.getElem?_append_left h1'] at ho'
      exact Nat.le_trans (hRtin k c o hc' ho' hk h5) hj0
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      have ho' : (e.off ++ offs)[E.consts.size + i]? = some o := ho
      rw [← hlen, br_list_get_right] at ho'
      exact htin i o ho' hk h5
  ·
    intro j c hc
    simp at hc
  ·
    show e.mws = mapAt { e with off := e.off ++ offs } e.n
    have hm : e.mws = mapAt { e with et := j0 } e.n := hR.map
    rw [hn0] at hm ⊢
    exact hm
  ·
    intro j hj
    exact absurd (show j < e.n from hj) (by omega)
  ·
    intro j hj
    exact absurd (show j < e.n from hj) (by omega)
  ·
    show ∀ k c o, (E.consts ++ L.toArray)[k]? = some c → (e.off ++ offs)[k]? = some o → Laid.LaidOut e.ews o c
    intro k c o hc ho
    rcases Nat.lt_or_ge k E.consts.size with h1 | h1
    · rw [Array.getElem?_append_left h1] at hc
      have h1' : k < e.off.length := by omega
      rw [List.getElem?_append_left h1'] at ho
      exact hR.laid k c o hc ho
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_arr_get_right] at hc
      rw [← hlen, br_list_get_right] at ho
      exact hlaid i c o hc ho
  ·
    show ∀ k o, (e.off ++ offs)[k]? = some o → kindOf e.ews o = 3 → ConLecheX86.Prove.Env.u32At e.ews (o + 2) 1 = 0
    intro k o ho hk3
    rcases Nat.lt_or_ge k e.off.length with h1 | h1
    · rw [List.getElem?_append_left h1] at ho
      exact hR.thm0 k o ho hk3
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [br_list_get_right] at ho
      exact hthm i o ho hk3

end ConLecheX86.F2.Prove.Env.Block

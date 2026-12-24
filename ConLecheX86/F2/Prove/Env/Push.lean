import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.M1.LinkIntern
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.Env.Push
import ConLecheX86.F2.Store.BehindKeep

open Kraken.X64

open X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-! ## The store after `setDecl` -/

/-! ## The name-word store -/

def setNW (us : List (BitVec 32)) (n o : Nat) : List (BitVec 32) :=
  us.set (n + 4) (BitVec.ofNat 32 o)

/-- The store image after the name-word store (nothing else changed). -/
def nameImg (img : StoreImg2) (n o : Nat) : StoreImg2 := { img with us := setNW img.us n o }

theorem setNW_length (us : List (BitVec 32)) (n o : Nat) : (setNW us n o).length = us.length :=
  List.length_set ..

theorem setNW_getD_ne {us : List (BitVec 32)} {n o j : Nat} (hj : n + 4 ≠ j) :
    (setNW us n o).getD j 0 = us.getD j 0 :=
  getD_set_ne2 hj

theorem nw_setNW_self {us : List (BitVec 32)} {n o : Nat} (hn : n + 4 < us.length) (ho : o < 2 ^ 32) :
    nw (setNW us n o) n = o := by
  show (u64At (setNW us n o) (n + 4)).toNat / 2 ^ 0 % 2 ^ 32 = o
  rw [Nat.pow_zero, Nat.div_one, u64At_low, setNW, getD_set_self2 hn, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ho

theorem nw_setNW_ne {us : List (BitVec 32)} {n o h : Nat} (hne : h ≠ n) : nw (setNW us n o) h = nw us h := by
  show (u64At (setNW us n o) (h + 4)).toNat / 2 ^ 0 % 2 ^ 32 = (u64At us (h + 4)).toNat / 2 ^ 0 % 2 ^ 32
  rw [Nat.pow_zero, Nat.div_one, Nat.div_one, u64At_low, u64At_low, setNW_getD_ne (by omega)]

/-- `FieldsOK2` reads only units strictly inside the node (the store's `fieldsOK2_of_eq`, with the lower bound). -/
theorem fieldsOK_inside {us us' : List (BitVec 32)} {h : Nat} {v : Node}
    (H : ∀ m, h < m → m < h + v.units → us'.getD m 0 = us.getD m 0) (hf : FieldsOK2 us h v) :
    FieldsOK2 us' h v := by
  have U : ∀ j, h < j → j + 2 ≤ h + v.units → u64At us' j = u64At us j := fun j hj1 hj2 => by
    unfold u64At; rw [H j (by omega) (by omega), H (j + 1) (by omega) (by omega)]
  rcases v with ((i|⟨i, ty⟩|u|⟨n, ls⟩|⟨f, a⟩|⟨t, b⟩|⟨t, b⟩|⟨t, x, b⟩|x|x|⟨sn, i, e⟩)|
    (_|u|⟨u, w⟩|⟨u, w⟩|n)|hs|(_|⟨p, x⟩|⟨p, k⟩)|x)
  all_goals simp only [FieldsOK2] at hf ⊢
  all_goals simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, ite_true] at H U
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [H _ (by omega) (by omega), H _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · intro hx
    have hx' : x < 2 ^ 64 := hx
    simp only [hx', ite_true] at U
    rw [U _ (by omega) (by omega)]; exact hf hx
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U _ (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 4 + i) (by omega) (by omega)]
    exact hf.2 i hi
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (h + 2) (by omega) (by omega), U (h + 6) (by omega) (by omega)]; exact hf
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj
  · refine ⟨by rw [U _ (by omega) (by omega)]; exact hf.1, fun j hj => ?_⟩
    rw [U (h + 4 + 2 * j) (by omega) (by omega)]
    exact hf.2 j hj

/-- The fields of a name node do not read its unit 4 (the name word). -/
theorem fieldsOK_setNW_name {us : List (BitVec 32)} {n o : Nat} {v : NodeN} (hf : FieldsOK2 us n (.n v)) :
    FieldsOK2 (setNW us n o) n (.n v) := by
  have U : ∀ j, j ≠ n + 4 → j + 1 ≠ n + 4 → u64At (setNW us n o) j = u64At us j := fun j h1 h2 => by
    unfold u64At; rw [setNW_getD_ne (Ne.symm h1), setNW_getD_ne (Ne.symm h2)]
  cases v <;> simp only [FieldsOK2] at hf ⊢
  · rw [U _ (by omega) (by omega)]; exact hf
  · rw [U (n + 2) (by omega) (by omega), U (n + 6) (by omega) (by omega)]; exact hf

/-- A live node's start is not inside another live node. -/
theorem start_not_inside {st : Store} (hwf : st.WF2) {h j : Handle} {eh ej : Entry} (hh : st.nodes[h]? = some eh)
    (hj : st.nodes[j]? = some ej) {m : Nat} (hjm : j < m) (hm : m < j + ej.node.units) : m ≠ h := by
  intro e
  subst e
  have := hwf.apart j ej m eh hj hh hjm
  simp only [Handle] at this
  omega

/-- **The arena view after the name-word store of a name node** (and any `setDecl`: the nodes, the F_RES bits and
the capacity are `st`'s). -/
theorem ArenaOK2.setNW {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {n : Handle}
    {v : NodeN} (hn : st.node? n = some (.n v)) (o : Nat) (n' : Handle) (d : Nat) :
    ArenaOK2 (st.setDecl n' d) (setNW us n o) := by
  obtain ⟨en, hen, hen'⟩ := ConLecheX86.Prove.Env.entry_of_node? hn
  have hu6 : 6 ≤ en.node.units := by
    rw [hen']; cases v <;> simp [Node.units, Node.small, Node.words]
  have hfvr' : ∀ (j : Handle) (ej : Entry), (st.setDecl n' d).nodes[j]? = some ej →
      FvrW (hdrAt (ConLecheX86.F2.Prove.Env.setNW us n o) j) (ConLecheX86.F2.Prove.Env.setNW us n o) ej.node := by
    intro j ej hj
    refine fvr_frame hwf.toWF (fun g eg hg => ?_) hj (har.fvr j ej hj)
    exact setNW_getD_ne (start_not_inside hwf hg hen (m := n + 4) (Nat.lt_add_of_pos_right (by decide))
      (Nat.add_lt_add_left (by omega : 4 < en.node.units) n))
  refine ⟨by rw [setNW_length]; exact har.len, by rw [setNW_getD_ne (by omega)]; exact har.unit0,
    by rw [setNW_getD_ne (by omega)]; exact har.unit1, ?_, hfvr'⟩
  intro j ej hj
  have hj' : st.nodes[j]? = some ej := hj
  obtain ⟨hH, hF⟩ := har.node j ej hj'
  have hres : (st.setDecl n' d).resBit j = st.resBit j := rfl
  rw [hres]
  have hj4 : n + 4 ≠ j := start_not_inside hwf hj' hen (m := n + 4) (Nat.lt_add_of_pos_right (by decide))
    (Nat.add_lt_add_left (by omega : 4 < en.node.units) n)
  refine ⟨by unfold hdrAt; rw [setNW_getD_ne hj4]; exact hH, ?_⟩
  by_cases hjn : j = n
  · subst hjn
    rw [hen] at hj'
    cases hj'
    rw [hen'] at hF ⊢
    exact fieldsOK_setNW_name hF
  · apply fieldsOK_inside _ hF
    intro m hjm hm
    apply setNW_getD_ne
    intro e
    rcases Nat.lt_or_gt_of_ne hjn with hlt | hgt
    · have := hwf.apart j ej n en hj' hen hlt
      simp only [Handle] at this
      omega
    · have := hwf.apart n en j ej hen hj' hgt
      simp only [Handle] at this
      omega

/-- **The store image of `st.setDecl n' d` after the name-word store of a name node `n`.** -/
theorem StoreImgOK2.setNW {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {n : Handle} {v : NodeN}
    (hn : st.node? n = some (.n v)) (o : Nat) (n' : Handle) (d : Nat) :
    StoreImgOK2 (st.setDecl n' d) (nameImg img n o) :=
  { wf2 := ConLecheX86.Link.setDecl_WF2 hok.wf2 n' d
    arena := ArenaOK2.setNW hok.wf2 hok.arena hn o n' d
    top := hok.top
    limit := hok.limit
    tapp := hok.tapp.congr (fun _ => rfl)
    tlam := hok.tlam.congr (fun _ => rfl)
    tpi := hok.tpi.congr (fun _ => rfl)
    behind := by
      obtain ⟨en, hen, hv⟩ := node?_eq_some hn
      refine BehindOK.congr (st := st) ?_ (fun _ => rfl) rfl rfl (fun _ _ => rfl)
      refine hok.behind.write_in hok.wf2 (setNW_length ..) (j := n + 4) ⟨n, en, hen, Nat.lt_add_of_pos_right (by decide), ?_⟩
        (fun m hm => setNW_getD_ne (Ne.symm hm))
      have h6 : 6 ≤ en.node.units := by rw [hv]; cases v <;> simp [Node.units, Node.small, Node.words]
      simp only [Handle] at *
      omega
    floor := hok.floor
    tie := hok.tie_same (fun _ => rfl) }

/-! ## The view after an install -/

/-- **An install keeps the view** (`installH`'s first half, `E.pushConst st c`): from the view of `E` with no
overlay, the store image, the name `c.cv.name` a name node that `E` does not declare, the room, new ENV words
`ews1` that agree with the old below `et`, the new CREC decoding to `c` at `et` below `et + size` with size word
`size` and no projection table (`c5 = 0`): the store image and the view of `E.pushConst st c`, with the name word
of `c.cv.name` set to `et`. -/
theorem EnvRep.install {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {v : NodeN} {ews1 : List (BitVec 64)} {size : Nat}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (hok : StoreImgOK2 st img)
    (hnode : st.node? c.cv.name = some (.n v)) (hfresh : E.declared st c.cv.name = false)
    (hroom : e.et + size ≤ e.ews.length) (hlen : ews1.length = e.ews.length)
    (hbelow : AgreeBelow e.ews ews1 e.et) (hcrec : CRecOK ews1 (e.et + size) e.et c)
    (hsize : crecSize ews1 e.et = size) (hc5 : c5Of ews1 e.et = 0)
    (hlaid : ConLecheX86.Prove.Env.Laid.LaidOut ews1 e.et c) (hthm : kindOf ews1 e.et = 3 → u32At ews1 (e.et + 2) 1 = 0) :
    StoreImgOK2 (E.pushConst st c).1 (nameImg img c.cv.name e.et) ∧
      EnvRep (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) (nameImg img c.cv.name e.et)
        (ConLecheX86.Prove.Env.installImg e ews1 size) := by
  show StoreImgOK2 (st.setDecl c.cv.name (E.consts.size + 1)) (nameImg img c.cv.name e.et) ∧
    EnvRep (st.setDecl c.cv.name (E.consts.size + 1)) (EnvV.ofT { E with consts := E.consts.push c } wk)
      (nameImg img c.cv.name e.et) (ConLecheX86.Prove.Env.installImg e ews1 size)
  have hn0 : e.n = 0 := by
    have h := hR.ovl_len
    change ([] : List CInfoH).length = e.n at h
    rw [List.length_nil] at h
    exact h.symm
  have hoff_len : e.off.length = E.consts.size := hR.off_len
  have hd0 : st.declOf c.cv.name = 0 := by
    cases hd : st.declOf c.cv.name with
    | zero => rfl
    | succ k =>
      exfalso
      have ho := (hR.word c.cv.name v hnode).2 k hd
      have hk : k < E.consts.size := by have := (List.getElem?_eq_some_iff.mp ho).1; omega
      have hf : E.findH st c.cv.name = E.consts[k]? := ConLecheX86.Prove.Env.findH_succ hd
      have : E.declared st c.cv.name = true := by
        show (E.findH st c.cv.name).isSome = true
        rw [hf, Array.getElem?_eq_getElem hk]; rfl
      rw [this] at hfresh; cases hfresh
  have hn2 : c.cv.name + 5 < img.us.length := name_word_lt hok hnode
  have hsz6 : 6 ≤ size := by have := hcrec.1; omega
  have het32 : e.et < 2 ^ 32 := by have := hR.ews_cap; omega
  have hnwS : nw (setNW img.us c.cv.name e.et) c.cv.name = e.et := nw_setNW_self (Nat.lt_of_succ_lt hn2) het32
  have hnwO : ∀ h, h ≠ c.cv.name → nw (setNW img.us c.cv.name e.et) h = nw img.us h :=
    fun h hh => nw_setNW_ne hh
  have hdecl := ConLecheX86.Prove.Env.declOf_setDecl st c.cv.name (E.consts.size + 1)
  have hcP : ∀ k, k < E.consts.size → (E.consts.push c)[k]? = E.consts[k]? := fun k hk => by
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hk)]
  have hcN : (E.consts.push c)[E.consts.size]? = some c := by
    rw [Array.getElem?_push, ite_eq_left rfl]
  have hcG : ∀ k, E.consts.size < k → (E.consts.push c)[k]? = none := fun k hk => by
    rw [Array.getElem?_eq_none]; rw [Array.size_push]; omega
  have hoP : ∀ k, k < E.consts.size → (e.off ++ [e.et])[k]? = e.off[k]? := fun k hk =>
    List.getElem?_append_left (by omega)
  have hoN : (e.off ++ [e.et])[E.consts.size]? = some e.et := by
    rw [List.getElem?_append_right (by omega), hoff_len, Nat.sub_self]; rfl
  have hoG : ∀ k, E.consts.size < k → (e.off ++ [e.et])[k]? = none := fun k hk => by
    rw [List.getElem?_eq_none_iff, List.length_append, hoff_len]; simp only [List.length_singleton]; omega
  have hoff_lt : ∀ (k o : Nat), e.off[k]? = some o → o + 6 ≤ e.et := by
    intro k o hk
    have hkN : k < E.consts.size := by have := (List.getElem?_eq_some_iff.mp hk).1; omega
    have hc : E.consts[k]? = some E.consts[k] := Array.getElem?_eq_getElem hkN
    exact (hR.crec k _ o hc hk).1
  have hname_ne : ∀ (k : Nat) (c' : CInfoH), E.consts[k]? = some c' → c'.cv.name ≠ c.cv.name := by
    intro k c' hk heq
    have := hR.own_decl k c' hk
    rw [heq, hd0] at this
    omega
  have hkind : ∀ o, o < e.et → kindOf ews1 o = kindOf e.ews o := fun o ho => by
    show fld (ews1.getD o 0) 0 8 = fld (e.ews.getD o 0) 0 8
    rw [hbelow o ho]
  have hc5E : ∀ o, o + 5 < e.et → c5Of ews1 o = c5Of e.ews o := fun o ho => by
    show fld (ews1.getD (o + 5) 0) 0 32 = fld (e.ews.getD (o + 5) 0) 0 32
    rw [hbelow _ ho]
  have hszE : ∀ o, o < e.et → crecSize ews1 o = crecSize e.ews o := fun o ho => by
    show fld (ews1.getD o 0) 32 32 = fld (e.ews.getD o 0) 32 32
    rw [hbelow o ho]
  have htabK : ∀ k, k < E.consts.size →
      tableOfK (EnvV.ofT { E with consts := E.consts.push c } wk) ews1 (e.off ++ [e.et]) k =
        tableOfK (EnvV.ofT E wk) e.ews e.off k := by
    intro k hk
    delta tableOfK
    show (match (E.consts.push c)[k]?, (e.off ++ [e.et])[k]? with
      | some c, some o =>
        if kindOf ews1 o = 4 ∧ c5Of ews1 o ≠ 0 then some (tableAt ews1 (c5Of ews1 o) c) else none
      | _, _ => none) =
      (match E.consts[k]?, e.off[k]? with
      | some c, some o =>
        if kindOf e.ews o = 4 ∧ c5Of e.ews o ≠ 0 then some (tableAt e.ews (c5Of e.ews o) c) else none
      | _, _ => none)
    rw [hcP k hk, hoP k hk]
    cases hc' : E.consts[k]? with
    | none => rfl
    | some c' =>
      cases ho' : e.off[k]? with
      | none => rfl
      | some o =>
        have h6 := hoff_lt k o ho'
        dsimp only
        rw [hkind o (by omega), hc5E o (by omega)]
        by_cases hif : kindOf e.ews o = 4 ∧ c5Of e.ews o ≠ 0
        · rw [ite_eq_left hif, ite_eq_left hif]
          have hb := hR.tables_in k c' o hc' ho' hif.1 hif.2
          rw [tableAt_frame c' hb hbelow]
        · rw [ite_eq_right hif, ite_eq_right hif]
  have htabN : tableOfK (EnvV.ofT { E with consts := E.consts.push c } wk) ews1 (e.off ++ [e.et])
      E.consts.size = none := by
    delta tableOfK
    show (match (E.consts.push c)[E.consts.size]?, (e.off ++ [e.et])[E.consts.size]? with
      | some c, some o =>
        if kindOf ews1 o = 4 ∧ c5Of ews1 o ≠ 0 then some (tableAt ews1 (c5Of ews1 o) c) else none
      | _, _ => none) = none
    rw [hcN, hoN]
    dsimp only
    rw [ite_eq_right (fun h => h.2 hc5)]
  refine ⟨StoreImgOK2.setNW hok hnode e.et c.cv.name (E.consts.size + 1), ?_⟩
  refine
    { et_pos := by show 1 ≤ e.et + size; have := hR.et_pos; omega
      et_le := by show e.et + size ≤ ews1.length; omega
      ews_cap := by show ews1.length < 2 ^ 32; rw [hlen]; exact hR.ews_cap
      rt_le := hR.rt_le
      eb_geom := by
        show 0 < e.eb.toNat ∧ e.eb.toNat + 8 * ews1.length ≤ 2 ^ 64
        rw [hlen]; exact hR.eb_geom
      rb_geom := hR.rb_geom
      ob_geom := hR.ob_geom
      rb_eb := hR.rb_eb
      ows_len := hR.ows_len
      mws_len := hR.mws_len
      rws_len := hR.rws_len
      off_len := by
        show (e.off ++ [e.et]).length = (E.consts.push c).size
        rw [List.length_append, hoff_len, Array.size_push]; rfl
      off_pos := ?_, off_mono := ?_, crec := ?_, word := ?_, decl_name := ?_, own_decl := ?_, name := ?_,
      tile := ?_, own := ?_, tables := ?_, tables_in := ?_
      n_le := hR.n_le
      ovl_len := by show ([] : List CInfoH).length = e.n; rw [List.length_nil, hn0]
      ovl := by
        intro j c' hj
        change ([] : List CInfoH).reverse[j]? = some c' at hj
        rw [List.reverse_nil, List.getElem?_nil] at hj
        cases hj
      map := by
        show e.mws = mapAt (ConLecheX86.Prove.Env.installImg e ews1 size) e.n
        rw [hn0, hR.map, hn0]; rfl
      probe := by intro j hj; exact absurd hj (by show ¬ j < e.n; omega)
      fresh := by intro j hj; exact absurd hj (by show ¬ j < e.n; omega)
      laid := ?_, w0 := ?_, thm0 := ?_ }
  ·
    intro k o hk
    change (e.off ++ [e.et])[k]? = some o at hk
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hoP k hlt] at hk; exact hR.off_pos k o hk
    · subst heq; rw [hoN] at hk; cases hk; have := hR.et_pos; omega
    · rw [hoG k hgt] at hk; cases hk
  ·
    show (e.off ++ [e.et]).Pairwise (· < ·)
    rw [List.pairwise_append]
    refine ⟨hR.off_mono, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ha
    have := hoff_lt k a hk
    omega
  ·
    intro k c' o hk ho
    change (E.consts.push c)[k]? = some c' at hk
    change (e.off ++ [e.et])[k]? = some o at ho
    show CRecOK ews1 (e.et + size) o c'
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hcP k hlt] at hk; rw [hoP k hlt] at ho
      exact ((hR.crec k c' o hk ho).frame hbelow).mono (by omega)
    · subst heq; rw [hcN] at hk; rw [hoN] at ho; cases hk; cases ho; exact hcrec
    · rw [hcG k hgt] at hk; cases hk
  ·
    intro h v' hv'
    change st.node? h = some (.n v') at hv'
    show ((st.setDecl c.cv.name (E.consts.size + 1)).declOf h = 0 ↔ nw (setNW img.us c.cv.name e.et) h = 0) ∧
      ∀ k, (st.setDecl c.cv.name (E.consts.size + 1)).declOf h = k + 1 →
        (e.off ++ [e.et])[k]? = some (nw (setNW img.us c.cv.name e.et) h)
    rw [hdecl h]
    by_cases hh : h = c.cv.name
    · subst hh
      rw [ite_eq_left rfl, hnwS]
      have := hR.et_pos
      refine ⟨⟨fun h' => by omega, fun h' => by omega⟩, fun k hk => ?_⟩
      have hkN : k = E.consts.size := by omega
      subst hkN
      exact hoN
    · rw [ite_eq_right hh, hnwO h hh]
      obtain ⟨h1, h2⟩ := hR.word h v' hv'
      refine ⟨h1, fun k hk => ?_⟩
      have ho := h2 k hk
      have hkN : k < E.consts.size := by have := (List.getElem?_eq_some_iff.mp ho).1; omega
      rw [hoP k hkN]
      exact ho
  ·
    intro h hh
    change (st.setDecl c.cv.name (E.consts.size + 1)).declOf h ≠ 0 at hh
    show ∃ v, st.node? h = some (.n v)
    rw [hdecl h] at hh
    by_cases hc : h = c.cv.name
    · subst hc; exact ⟨v, hnode⟩
    · rw [ite_eq_right hc] at hh; exact hR.decl_name h hh
  ·
    intro k c' hk
    change (E.consts.push c)[k]? = some c' at hk
    show (st.setDecl c.cv.name (E.consts.size + 1)).declOf c'.cv.name = k + 1
    rw [hdecl]
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hcP k hlt] at hk
      rw [ite_eq_right (hname_ne k c' hk)]
      exact hR.own_decl k c' hk
    · subst heq; rw [hcN] at hk; cases hk; rw [ite_eq_left rfl]
    · rw [hcG k hgt] at hk; cases hk
  ·
    intro h v' k c' hv' hk hc'
    change st.node? h = some (.n v') at hv'
    change (st.setDecl c.cv.name (E.consts.size + 1)).declOf h = k + 1 at hk
    change (E.consts.push c)[k]? = some c' at hc'
    rw [hdecl] at hk
    by_cases hh : h = c.cv.name
    · subst hh
      rw [ite_eq_left rfl] at hk
      have hkN : k = E.consts.size := by omega
      subst hkN
      rw [hcN] at hc'
      cases hc'
      rfl
    · rw [ite_eq_right hh] at hk
      have ho := (hR.word h v' hv').2 k hk
      have hkN : k < E.consts.size := by have := (List.getElem?_eq_some_iff.mp ho).1; omega
      rw [hcP k hkN] at hc'
      exact hR.name h v' k c' hv' hk hc'
  ·
    intro k o ho
    change (e.off ++ [e.et])[k]? = some o at ho
    show o + crecSize ews1 o = ((e.off ++ [e.et])[k + 1]?).getD (e.et + size)
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hoP k hlt] at ho
      have hold := hR.tile k o ho
      have h6 := hoff_lt k o ho
      rw [hszE o (by omega)]
      rcases Nat.lt_or_ge (k + 1) E.consts.size with h1 | h1
      · rw [hoP (k + 1) h1]
        cases hx : e.off[k + 1]? with
        | none => rw [List.getElem?_eq_none_iff] at hx; omega
        | some o' => rw [hx] at hold; exact hold
      · have hk1 : k + 1 = E.consts.size := by omega
        rw [hk1, hoN]
        rw [hk1, List.getElem?_eq_none (by omega)] at hold
        exact hold
    · subst heq; rw [hoN] at ho; cases ho
      rw [hoG _ (by omega), hsize]; rfl
    · rw [hoG k hgt] at ho; cases ho
  ·
    intro k c' o hk ho
    change (E.consts.push c)[k]? = some c' at hk
    change (e.off ++ [e.et])[k]? = some o at ho
    show nw (setNW img.us c.cv.name e.et) c'.cv.name = o
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hcP k hlt] at hk; rw [hoP k hlt] at ho
      rw [hnwO _ (hname_ne k c' hk)]
      exact hR.own k c' o hk ho
    · subst heq; rw [hcN] at hk; rw [hoN] at ho; cases hk; cases ho; exact hnwS
    · rw [hcG k hgt] at hk; cases hk
  ·
    show E.tables.toList = (List.range (E.consts.push c).size).filterMap
      (tableOfK (EnvV.ofT { E with consts := E.consts.push c } wk) ews1 (e.off ++ [e.et]))
    have ht : E.tables.toList = (List.range E.consts.size).filterMap (tableOfK (EnvV.ofT E wk) e.ews e.off) :=
      hR.tables
    rw [ht, Array.size_push, List.range_succ, List.filterMap_append, List.filterMap_cons, htabN,
      List.filterMap_nil, List.append_nil]
    apply ConLecheX86.Prove.Env.filterMap_congr_mem
    intro k hk
    rw [List.mem_range] at hk
    exact (htabK k hk).symm
  ·
    intro k c' o hk ho hkd hc5'
    change (E.consts.push c)[k]? = some c' at hk
    change (e.off ++ [e.et])[k]? = some o at ho
    change kindOf ews1 o = 4 at hkd
    change c5Of ews1 o ≠ 0 at hc5'
    show c5Of ews1 o + tableWords (fld (ews1.getD (c5Of ews1 o) 0) 32 32) ≤ e.et + size
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hcP k hlt] at hk; rw [hoP k hlt] at ho
      have h6 := hoff_lt k o ho
      rw [hkind o (by omega)] at hkd
      rw [hc5E o (by omega)] at hc5' ⊢
      have hb := hR.tables_in k c' o hk ho hkd hc5'
      have hlt' : c5Of e.ews o < e.et := by
        have : 2 ≤ tableWords (fld (e.ews.getD (c5Of e.ews o) 0) 32 32) := by
          show 2 ≤ 2 + _; omega
        omega
      rw [hbelow _ hlt']
      omega
    · subst heq; rw [hoN] at ho; cases ho; exact absurd hc5 hc5'
    · rw [hcG k hgt] at hk; cases hk
  ·
    intro k c' o hk ho
    change (E.consts.push c)[k]? = some c' at hk
    change (e.off ++ [e.et])[k]? = some o at ho
    show ConLecheX86.Prove.Env.Laid.LaidOut ews1 o c'
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hcP k hlt] at hk; rw [hoP k hlt] at ho
      exact ConLecheX86.F2.Prove.Env.Laid.laid_frame hR hbelow hk ho
    · subst heq; rw [hcN] at hk; rw [hoN] at ho; cases hk; cases ho; exact hlaid
    · rw [hcG k hgt] at hk; cases hk
  ·
    show u32At ews1 0 0 = 0
    have h1 := hR.et_pos
    have h0 : ews1.getD 0 0 = e.ews.getD 0 0 := hbelow 0 (by omega)
    have hw := hR.w0
    unfold u32At at hw ⊢
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at hw ⊢
    rw [h0]; exact hw
  ·
    intro k o ho hk3
    change (e.off ++ [e.et])[k]? = some o at ho
    change kindOf ews1 o = 3 at hk3
    show u32At ews1 (o + 2) 1 = 0
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hoP k hlt] at ho
      have h6 := hoff_lt k o ho
      have hk3' : kindOf e.ews o = 3 := by rw [← hkind o (by omega)]; exact hk3
      have hw := hR.thm0 k o ho hk3'
      have hw2 : ews1.getD (o + 2 + 1 / 2) 0 = e.ews.getD (o + 2 + 1 / 2) 0 := hbelow _ (by omega)
      unfold u32At at hw ⊢
      rw [hw2]; exact hw
    · subst heq; rw [hoN] at ho; cases ho; exact hthm hk3
    · rw [hoG k hgt] at ho; cases ho

/-! ## The CREC that `env_install_cv` writes -/

end ConLecheX86.F2.Prove.Env

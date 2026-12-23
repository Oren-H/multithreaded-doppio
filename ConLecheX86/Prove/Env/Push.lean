import ConLecheX86.Prove.Env.Frame
import ConLecheX86.Prove.Env.GateKeep
import ConLecheX86.Prove.Env.PushLemmas
import ConLecheX86.M1.LinkIntern
import X86WP.Heap.Field

open Kraken.X64

open X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Env

/-! ## The store after `setDecl` -/

theorem declOf_setDecl (st : Store) (n : Handle) (d : Nat) (m : Handle) :
    (st.setDecl n d).declOf m = if m = n then d else st.declOf m := by
  show (st.decl.insert n d).getD m 0 = if m = n then d else st.decl.getD m 0
  by_cases h : m = n
  · subst h; rw [Std.HashMap.getD_insert_self, ite_eq_left rfl]
  · rw [Std.HashMap.getD_insert, ite_eq_right h]
    have : (n == m) = false := by rw [beq_eq_false_iff_ne]; exact Ne.symm h
    rw [this]; rfl

theorem node?_setDecl (st : Store) (n : Handle) (d : Nat) (h : Handle) :
    (st.setDecl n d).node? h = st.node? h := rfl

theorem HotOK.setDecl {keyOf : Node → Option (BitVec 64)} {st : Store} {t : HotImg} (ht : HotOK keyOf st t)
    (n : Handle) (d : Nat) : HotOK keyOf (st.setDecl n d) t :=
  ⟨ht.lg_pos, ht.lg_le, ht.len, ht.count, ht.limit, ht.limit_lt, ht.sound, ht.complete⟩

/-! ## The name-word store -/

def setNW (ws : List (BitVec 64)) (n o : Nat) : List (BitVec 64) :=
  ws.set (n + 2) (putW (ws.getD (n + 2) 0#64) 0 .W32 (BitVec.ofNat 32 o))

/-- The store image after the name-word store (nothing else changed). -/
def nameImg (img : StoreImg) (n o : Nat) : StoreImg := { img with ws := setNW img.ws n o }

theorem setNW_length (ws : List (BitVec 64)) (n o : Nat) : (setNW ws n o).length = ws.length :=
  List.length_set ..

theorem setNW_getD_ne {ws : List (BitVec 64)} {n o j : Nat} (hj : n + 2 ≠ j) :
    (setNW ws n o).getD j 0 = ws.getD j 0 :=
  getD_set_ne' _ hj

theorem nw_setNW_self {ws : List (BitVec 64)} {n o : Nat} (hn : n + 2 < ws.length) (ho : o < 2 ^ 32) :
    nw (setNW ws n o) n = o := by
  show ((ws.set (n + 2) (putW (ws.getD (n + 2) 0#64) 0 .W32 (BitVec.ofNat 32 o))).getD (n + 2) 0).toNat
    / 2 ^ 0 % 2 ^ 32 = o
  rw [getD_set_self' _ hn, toNat_putW _ _ _ _ (by decide)]
  have hv : (BitVec.ofNat 32 o).toNat = o := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ho
  have hb : Width.bytes .W32 = 4 := rfl
  rw [hv, hb]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mul_one, Nat.div_one]
  omega

theorem nw_setNW_ne {ws : List (BitVec 64)} {n o h : Nat} (hne : h ≠ n) : nw (setNW ws n o) h = nw ws h := by
  show fld ((setNW ws n o).getD (h + 2) 0) 0 32 = fld (ws.getD (h + 2) 0) 0 32
  rw [setNW_getD_ne (by omega)]

theorem fieldsOK_inside {ws ws' : List (BitVec 64)} {h : Nat} {v : Node}
    (H : ∀ m, h < m → m < h + v.words → ws'.getD m 0 = ws.getD m 0) (hf : FieldsOK ws h v) :
    FieldsOK ws' h v := by
  have hw2 := two_le_words v
  have h1 : ws'.getD (h + 1) 0 = ws.getD (h + 1) 0 := H _ (by omega) (by omega)
  cases v with
  | e v =>
    cases v <;> delta FieldsOK at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | (rw [h1, H (h + 3) (by omega) (by show h + 3 < h + 4; omega)]; exact hf)
        | (rw [h1]; exact hf)
        | (intro hv; rw [h1]; exact hf hv)
  | l v =>
    cases v <;> delta FieldsOK at hf ⊢ <;> dsimp only at hf ⊢ <;> first | trivial | (rw [h1]; exact hf)
  | ls us =>
    delta FieldsOK at hf ⊢; dsimp only at hf ⊢
    refine ⟨by rw [h1]; exact hf.1, fun i hi => ?_⟩
    rw [H (h + 2 + i / 2) (by omega) (by show h + 2 + i / 2 < h + (2 + (us.length + 1) / 2); omega)]
    exact hf.2 i hi
  | n v =>
    cases v <;> delta FieldsOK at hf ⊢ <;> dsimp only at hf ⊢ <;>
      first
        | trivial
        | (rw [h1, H (h + 3) (by omega) (by show h + 3 < h + 4; omega)]; exact hf)
        | (rw [h1]; exact hf)
  | s x =>
    delta FieldsOK at hf ⊢; dsimp only at hf ⊢
    refine ⟨by rw [h1]; exact hf.1, fun j hj => ?_⟩
    rw [H (h + 2 + j) (by omega) (by show h + 2 + j < h + (2 + (x.utf8ByteSize + 7) / 8); omega)]
    exact hf.2 j hj
  | bs x =>
    delta FieldsOK at hf ⊢; dsimp only at hf ⊢
    refine ⟨by rw [h1]; exact hf.1, fun j hj => ?_⟩
    rw [H (h + 2 + j) (by omega) (by show h + 2 + j < h + (2 + (x.size + 7) / 8); omega)]
    exact hf.2 j hj

/-- The fields of a name node do not read its word 2 (the name word). -/
theorem fieldsOK_setNW_name {ws : List (BitVec 64)} {n o : Nat} {v : NodeN} (hf : FieldsOK ws n (.n v)) :
    FieldsOK (setNW ws n o) n (.n v) := by
  cases v <;> delta FieldsOK at hf ⊢ <;> dsimp only at hf ⊢ <;>
    first
      | trivial
      | (rw [setNW_getD_ne (by omega), setNW_getD_ne (by omega)]; exact hf)
      | (rw [setNW_getD_ne (by omega)]; exact hf)

/-- A live node's start is not inside another live node. -/
theorem start_not_inside {st : Store} (hwf : st.WF) {h j : Handle} {eh ej : Entry} (hh : st.nodes[h]? = some eh)
    (hj : st.nodes[j]? = some ej) {m : Nat} (hjm : j < m) (hm : m < j + ej.node.words) : m ≠ h := by
  intro e
  subst e
  have := hwf.apart j ej m eh hj hh hjm
  simp only [Handle] at this
  omega

theorem entry_of_node? {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  change st.nodes[h]?.map Entry.node = some v at hv
  exact Option.map_eq_some_iff.mp hv

/-- **The arena view after the name-word store of a name node** (and any `setDecl`: the nodes, the F_RES bits and
the capacity are `st`'s). -/
theorem ArenaOK.setNW {st : Store} {ws : List (BitVec 64)} (hwf : st.WF) (har : ArenaOK st ws) {n : Handle}
    {v : NodeN} (hn : st.node? n = some (.n v)) (o : Nat) (n' : Handle) (d : Nat) :
    ArenaOK (st.setDecl n' d) (setNW ws n o) := by
  obtain ⟨en, hen, hen'⟩ := entry_of_node? hn
  have hw3 : 3 ≤ en.node.words := by
    rw [hen']; cases v <;> first | exact Nat.le_refl 3 | exact Nat.le_succ 3
  refine ⟨by rw [setNW_length]; exact har.len, ?_⟩
  intro j ej hj
  have hj' : st.nodes[j]? = some ej := hj
  obtain ⟨hH, hF⟩ := har.node j ej hj'
  have hres : (st.setDecl n' d).resBit j = st.resBit j := rfl
  rw [hres]
  have hj2 : n + 2 ≠ j := start_not_inside hwf hj' hen (m := n + 2) (Nat.lt_add_of_pos_right (by decide)) (Nat.add_lt_add_left (by omega : 2 < en.node.words) n)
  refine ⟨by rw [setNW_getD_ne hj2]; exact hH, ?_⟩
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
theorem StoreImgOK.setNW {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {n : Handle} {v : NodeN}
    (hn : st.node? n = some (.n v)) (o : Nat) (n' : Handle) (d : Nat) :
    StoreImgOK (st.setDecl n' d) (nameImg img n o) :=
  { wf := ConLecheX86.Link.setDecl_WF hok.wf n' d
    arena := ArenaOK.setNW hok.wf hok.arena hn o n' d
    top := hok.top
    limit := hok.limit
    tapp := HotOK.setDecl hok.tapp n' d
    tlam := HotOK.setDecl hok.tlam n' d
    tpi := HotOK.setDecl hok.tpi n' d }

/-! ## The view after an install -/

/-- **The ENV image after an install** of a CREC of `size` words at `et`: the new words, `S_ENV_TOP` at
`et + size`, the CREC's word offset appended to the ghost offsets. -/
def installImg (e : EnvImg) (ews1 : List (BitVec 64)) (size : Nat) : EnvImg :=
  { e with ews := ews1, et := e.et + size, off := e.off ++ [e.et] }

/-- `filterMap` of two functions that agree on the list's members. -/
theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
      filterMap_congr_mem (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))]

/-- The lookup by handle at a table, by its name word's number. -/
theorem findH_succ {st : Store} {E : EnvT} {n : Handle} {k : Nat} (hd : st.declOf n = k + 1) :
    E.findH st n = E.consts[k]? := by
  delta EnvT.findH
  rw [hd]

/-- **An install keeps the view** (`installH`'s first half, `E.pushConst st c`): from the view of `E` with no
overlay, the store image, the name `c.cv.name` a name node that `E` does not declare, the room, new ENV words
`ews1` that agree with the old below `et`, the new CREC decoding to `c` at `et` below `et + size` with size word
`size` and no projection table (`c5 = 0`): the store image and the view of `E.pushConst st c`, with the name word
of `c.cv.name` set to `et`. -/
theorem EnvRep.install {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg} {e : EnvImg} {c : CInfoH}
    {v : NodeN} {ews1 : List (BitVec 64)} {size : Nat}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (hok : StoreImgOK st img)
    (hnode : st.node? c.cv.name = some (.n v)) (hfresh : E.declared st c.cv.name = false)
    (hroom : e.et + size ≤ e.ews.length) (hlen : ews1.length = e.ews.length)
    (hbelow : AgreeBelow e.ews ews1 e.et) (hcrec : CRecOK ews1 (e.et + size) e.et c)
    (hsize : crecSize ews1 e.et = size) (hc5 : c5Of ews1 e.et = 0)
    (hlaid : Laid.LaidOut ews1 e.et c) (hthm : kindOf ews1 e.et = 3 → u32At ews1 (e.et + 2) 1 = 0) :
    StoreImgOK (E.pushConst st c).1 (nameImg img c.cv.name e.et) ∧
      EnvRep (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) (nameImg img c.cv.name e.et)
        (installImg e ews1 size) := by
  show StoreImgOK (st.setDecl c.cv.name (E.consts.size + 1)) (nameImg img c.cv.name e.et) ∧
    EnvRep (st.setDecl c.cv.name (E.consts.size + 1)) (EnvV.ofT { E with consts := E.consts.push c } wk)
      (nameImg img c.cv.name e.et) (installImg e ews1 size)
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
      have hf : E.findH st c.cv.name = E.consts[k]? := findH_succ hd
      have : E.declared st c.cv.name = true := by
        show (E.findH st c.cv.name).isSome = true
        rw [hf, Array.getElem?_eq_getElem hk]; rfl
      rw [this] at hfresh; cases hfresh
  have hn2 : c.cv.name + 2 < img.ws.length := name_word_lt hok hnode
  have hsz6 : 6 ≤ size := by have := hcrec.1; omega
  have het32 : e.et < 2 ^ 32 := by have := hR.ews_cap; omega
  have hnwS : nw (setNW img.ws c.cv.name e.et) c.cv.name = e.et := nw_setNW_self hn2 het32
  have hnwO : ∀ h, h ≠ c.cv.name → nw (setNW img.ws c.cv.name e.et) h = nw img.ws h :=
    fun h hh => nw_setNW_ne hh
  have hdecl := declOf_setDecl st c.cv.name (E.consts.size + 1)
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
  refine ⟨StoreImgOK.setNW hok hnode e.et c.cv.name (E.consts.size + 1), ?_⟩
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
        show e.mws = mapAt (installImg e ews1 size) e.n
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
    show ((st.setDecl c.cv.name (E.consts.size + 1)).declOf h = 0 ↔ nw (setNW img.ws c.cv.name e.et) h = 0) ∧
      ∀ k, (st.setDecl c.cv.name (E.consts.size + 1)).declOf h = k + 1 →
        (e.off ++ [e.et])[k]? = some (nw (setNW img.ws c.cv.name e.et) h)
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
    show nw (setNW img.ws c.cv.name e.et) c'.cv.name = o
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
    apply filterMap_congr_mem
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
    show Laid.LaidOut ews1 o c'
    rcases Nat.lt_trichotomy k E.consts.size with hlt | heq | hgt
    · rw [hcP k hlt] at hk; rw [hoP k hlt] at ho
      exact Laid.laid_frame hR hbelow hk ho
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

/-- The words of a CREC with no tail but its level-parameter list of `p` names: 6 header words and the list. -/
def cvSize (p : Nat) : Nat := 6 + listWords p

/-- **The CREC of `env_install_cv` stands for `c`**: `c1 = name | (o + 6) << 32`, `c2`'s low half the type, the
u32 list at word `o + 6` the level parameters (count, then the handles), and the kind's words (`KindAt`). -/
theorem crecOK_cv {ws : List (BitVec 64)} {o : Nat} {c : CInfoH}
    (hn : c.cv.name < 2 ^ 32) (ho : o + 6 < 2 ^ 32)
    (h1 : ws.getD (o + 1) 0 = pack c.cv.name (o + 6))
    (h2 : fld (ws.getD (o + 2) 0) 0 32 = c.cv.type)
    (hl0 : u32At ws (o + 6) 0 = c.cv.lps.length)
    (hl : ∀ i (hi : i < c.cv.lps.length), u32At ws (o + 6) (i + 1) = c.cv.lps[i])
    (hk : KindAt ws (o + cvSize c.cv.lps.length) o c) :
    CRecOK ws (o + cvSize c.cv.lps.length) o c := by
  have hlo : fld (ws.getD (o + 1) 0) 0 32 = c.cv.name := by rw [h1]; exact fld_pack_lo hn ho
  have hhi : fld (ws.getD (o + 1) 0) 32 32 = o + 6 := by rw [h1]; exact fld_pack_hi hn ho
  have hb : o + 6 + listWords c.cv.lps.length ≤ o + cvSize c.cv.lps.length := by
    show o + 6 + listWords c.cv.lps.length ≤ o + (6 + listWords c.cv.lps.length); omega
  refine ⟨by omega, hlo, ?_, h2, hk⟩
  rw [hhi]
  exact ⟨hb, hl0, hl⟩

/-- The size word of a CREC whose `c0` is `k | size << 32`. -/
theorem crecSize_pack {ws : List (BitVec 64)} {o k s : Nat} (h0 : ws.getD o 0 = pack k s) (hk : k < 2 ^ 32)
    (hs : s < 2 ^ 32) : crecSize ws o = s := by
  show fld (ws.getD o 0) 32 32 = s
  rw [h0]; exact fld_pack_hi hk hs

/-- `c5` of a CREC whose word `o + 5` is 0. -/
theorem c5Of_zero {ws : List (BitVec 64)} {o : Nat} (h5 : ws.getD (o + 5) 0 = 0#64) : c5Of ws o = 0 := by
  show fld (ws.getD (o + 5) 0) 0 32 = 0
  rw [h5]; rfl

/-- The kind byte of `c0 = k | s << 32`. -/
theorem fld_pack_kind {k s : Nat} (hk : k < 2 ^ 32) (hs : s < 2 ^ 32) : fld (pack k s) 0 8 = k % 256 := by
  show (pack k s).toNat / 2 ^ 0 % 2 ^ 8 = k % 256
  rw [pack_toNat hk hs]; omega

/-- Bits 8..15 of `c0 = k | s << 32` (a DEFN's hint). -/
theorem fld_pack_hint {k s : Nat} (hk : k < 2 ^ 32) (hs : s < 2 ^ 32) : fld (pack k s) 8 8 = k / 256 % 256 := by
  show (pack k s).toNat / 2 ^ 8 % 2 ^ 8 = k / 256 % 256
  rw [pack_toNat hk hs]; omega

/-- An AXIOM CREC (also `opaqueDecl`'s record and `Quot.sound`): kind byte 1. -/
theorem kindAt_axiom {ws : List (BitVec 64)} {lim o k s : Nat} (v : CValH) (h0 : ws.getD o 0 = pack k s)
    (hk : k < 2 ^ 32) (hs : s < 2 ^ 32) (hkind : k % 256 = 1) : KindAt ws lim o (.axiomInfo v) := by
  show fld (ws.getD o 0) 0 8 = 1
  rw [h0, fld_pack_kind hk hs, hkind]

/-- A THM CREC: kind byte 3. -/
theorem kindAt_thm {ws : List (BitVec 64)} {lim o k s : Nat} (v : CValH) (h0 : ws.getD o 0 = pack k s)
    (hk : k < 2 ^ 32) (hs : s < 2 ^ 32) (hkind : k % 256 = 3) : KindAt ws lim o (.thmInfo v) := by
  show fld (ws.getD o 0) 0 8 = 3
  rw [h0, fld_pack_kind hk hs, hkind]

/-- The hint code of a DEFN CREC (c0 bits 8..15). -/
def hintCode : ReducibilityHint → Nat
  | .opaque => 0
  | .abbrev => 1
  | .regular _ => 2

/-- A DEFN CREC: kind byte 2, the hint code in bits 8..15, the value in `c2`'s high half, the height in `c3`
(read only for a regular hint). -/
theorem kindAt_defn {ws : List (BitVec 64)} {lim o k s ty x : Nat} (v : CValH) (value : Handle)
    (hint : ReducibilityHint) (h0 : ws.getD o 0 = pack k s) (h2 : ws.getD (o + 2) 0 = pack ty x)
    (hk : k < 2 ^ 32) (hs : s < 2 ^ 32) (hty : ty < 2 ^ 32) (hx : x < 2 ^ 32)
    (hkind : k % 256 = 2) (hhint : k / 256 % 256 = hintCode hint) (hval : x = value)
    (hh : ∀ h, hint = .regular h → (ws.getD (o + 3) 0).toNat = h) :
    KindAt ws lim o (.defnInfo v value hint) := by
  have hint8 : fld (ws.getD o 0) 8 8 = hintCode hint := by rw [h0, fld_pack_hint hk hs, hhint]
  show fld (ws.getD o 0) 0 8 = 2 ∧ fld (ws.getD (o + 2) 0) 32 32 = value ∧
    HintAt (ws.getD o 0) (ws.getD (o + 3) 0) hint
  refine ⟨by rw [h0, fld_pack_kind hk hs, hkind], by rw [h2, fld_pack_hi hty hx, hval], ?_⟩
  cases hint
  · exact hint8
  · exact hint8
  · exact ⟨hint8, hh _ rfl⟩

/-- A CTOR CREC (`Quot.mk`): kind byte 5, the inductive's name in `c2`'s high half, `c3` = `np | nf << 32`. -/
theorem kindAt_ctor {ws : List (BitVec 64)} {lim o k s ty x : Nat} (v : CValH) (np nf : Nat) (ind : Handle)
    (h0 : ws.getD o 0 = pack k s) (h2 : ws.getD (o + 2) 0 = pack ty x) (h3 : ws.getD (o + 3) 0 = pack np nf)
    (hk : k < 2 ^ 32) (hs : s < 2 ^ 32) (hty : ty < 2 ^ 32) (hx : x < 2 ^ 32) (hnp : np < 2 ^ 32)
    (hnf : nf < 2 ^ 32) (hkind : k % 256 = 5) (hind : x = ind) :
    KindAt ws lim o (.ctorInfo v np nf ind) := by
  show fld (ws.getD o 0) 0 8 = 5 ∧ fld (ws.getD (o + 2) 0) 32 32 = ind ∧
    fld (ws.getD (o + 3) 0) 0 32 = np ∧ fld (ws.getD (o + 3) 0) 32 32 = nf
  exact ⟨by rw [h0, fld_pack_kind hk hs, hkind], by rw [h2, fld_pack_hi hty hx, hind],
    by rw [h3, fld_pack_lo hnp hnf], by rw [h3, fld_pack_hi hnp hnf]⟩

end ConLecheX86.Prove.Env

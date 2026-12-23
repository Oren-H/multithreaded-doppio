import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.Prove.View.Laws.PutLaws

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.F2.Compose.Bridge.Kept (PutWords StorePut)
open ConLecheX86.F2.Prove.Kept.Fresh (FreshW)
open ConLecheX86.Prove.View (put_nodes put_top put_cap put_decl put_node? put_ext put_entry_of_node?
  put_bvarOK put_genOK put_genVar_e_off put_two_lt_words_e put_two_lt_words_n)

namespace ConLecheX86.F2.Prove.View

variable [XHost]

/-- **`WF2.apart` as a fact about natural numbers**, in units. -/
theorem put_apart {st : Store} (hwf : st.WF2) {a b : Nat} {ea eb : Entry}
    (ha : st.nodes[a]? = some ea) (hb : st.nodes[b]? = some eb) (hab : a < b) :
    a + ea.node.units ≤ b :=
  hwf.apart a ea b eb ha hb hab

/-! ## Footprints in units -/

theorem put_units_of_small {v : Node} (hs : v.small = false) : v.units = 2 * v.words := by
  unfold Node.units; simp [hs]

theorem put_five_lt_units_e {n : NodeE} (hs : (Node.e n).small = false) : 5 < (Node.e n).units := by
  rw [put_units_of_small hs]; have := put_two_lt_words_e n; omega

theorem put_five_lt_units_n (v : NodeN) : 5 < (Node.n v).units := by
  rw [put_units_of_small (by simp [Node.small])]; have := put_two_lt_words_n v; omega

theorem put_small_of_genFixed {v : Node} (hf : genFixed v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genFixed, Node.small]

theorem put_small_of_genVar {v : Node} (hf : genVar v = true) : v.small = false := by
  rcases v with ((_|_|_|_|_|_|_|_|_|_|_)|_|_|_|_) <;> simp_all [genVar, Node.small]

/-- An expression node that `smallAt` calls not 12 bytes. -/
theorem put_small_of_smallAt {st : Store} {h : Handle} {n : NodeE} (hn : st.node? h = some (.e n))
    (hs : st.smallAt h = false) : (Node.e n).small = false := by
  unfold Store.smallAt at hs; rw [hn] at hs; exact hs

/-- A 64-bit word of the units is unchanged when its two units are. -/
theorem put_u64At {us us' : List (BitVec 32)} {j : Nat} (h0 : us'.getD j 0 = us.getD j 0)
    (h1 : us'.getD (j + 1) 0 = us.getD (j + 1) 0) : u64At us' j = u64At us j := by
  unfold u64At; rw [h0, h1]

/-! ## The one unit fact -/

/-- **A unit strictly inside a live node is unchanged by a put**, except units 4 and 5 of an expression node (its
T1 / T2, which the put may write). Neither change case of `PutWords` can reach such a unit: no other node starts
inside a live node, and `h + w = h' + 4` or `h' + 5` with `h'` an expression node of at least 6 units forces
`h' = h`. -/
theorem put_old_word {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hpw : PutWords st img.us img'.us) {h w : Nat} {ent : Entry}
    (hn : st.nodes[h]? = some ent) (hw0 : 0 < w) (hw : w < ent.node.units)
    (hne : w = 4 ∨ w = 5 → ∀ n : NodeE, ent.node ≠ .e n) :
    img'.us.getD (h + w) 0#32 = img.us.getD (h + w) 0#32 := by
  rcases hpw.2 (h + w) with hsame | hstart | ⟨h2, hj, hE, hsm⟩
  · exact hsame
  · exfalso
    rcases hv2 : st.node? (h + w) with _ | v2
    · rw [hv2] at hstart; simp at hstart
    · obtain ⟨ent2, hent2, -⟩ := put_entry_of_node? hv2
      have hap := put_apart hok.wf2 hn hent2 (by omega)
      omega
  · exfalso
    obtain ⟨n2, hn2⟩ := hE
    obtain ⟨ent2, hent2, hnode2⟩ := put_entry_of_node? hn2
    have h6 : 5 < ent2.node.units := by
      rw [hnode2]; exact put_five_lt_units_e (put_small_of_smallAt hn2 hsm)
    rcases Nat.lt_trichotomy h h2 with hlt | heq | hgt
    · have hap := put_apart hok.wf2 hn hent2 hlt
      omega
    · subst heq
      have hw45 : w = 4 ∨ w = 5 := by omega
      have hee : ent = ent2 := by rw [hn] at hent2; exact Option.some.inj hent2
      exact hne hw45 n2 (by rw [hee, hnode2])
    · have hap := put_apart hok.wf2 hent2 hn hgt
      omega

/-- **The two units of word `k` of a live node are unchanged by a put** (`0 < k`, inside the footprint, and not
the T1 / T2 word of an expression node). -/
theorem put_old_u64 {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hpw : PutWords st img.us img'.us) {h k : Nat} {ent : Entry}
    (hn : st.nodes[h]? = some ent) (hk0 : 0 < k) (hk : 2 * k + 1 < ent.node.units)
    (hne : k = 2 → ∀ n : NodeE, ent.node ≠ .e n) :
    u64At img'.us (h + 2 * k) = u64At img.us (h + 2 * k) := by
  apply put_u64At
  · exact put_old_word hok hpw hn (by omega) (by omega) (fun hc => hne (by omega))
  · rw [Nat.add_assoc]
    exact put_old_word hok hpw hn (by omega) (by omega) (fun hc => hne (by omega))

/-! ## The header unit -/

theorem put_div_mod_of_testBit {a b : Nat} (i : Nat) (h : a.testBit i = b.testBit i) :
    a / 2 ^ i % 2 ^ 1 = b / 2 ^ i % 2 ^ 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h
  have ha := Nat.mod_two_eq_zero_or_one (a / 2 ^ i)
  have hb := Nat.mod_two_eq_zero_or_one (b / 2 ^ i)
  simp only [Nat.pow_one]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all

/-- Clearing bit 10 of a header unit keeps bit 11 (F_BIGNAT) of the header word. -/
theorem fld_hdr_mark (u : BitVec 32) :
    ConLecheX86.Prove.Store.fld ((u &&& ~~~1024#32).setWidth 64) 11 1 =
      ConLecheX86.Prove.Store.fld (u.setWidth 64) 11 1 := by
  unfold ConLecheX86.Prove.Store.fld
  have h1 : (u &&& ~~~1024#32).toNat < 2 ^ 64 := by have := (u &&& ~~~1024#32).isLt; omega
  have h2 : u.toNat < 2 ^ 64 := by have := u.isLt; omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  apply put_div_mod_of_testBit
  have e : (~~~1024#32 : BitVec 32).toNat = 4294966271 := by decide
  rw [BitVec.toNat_and, Nat.testBit_and, e]
  have : Nat.testBit 4294966271 11 = true := by decide
  rw [this, Bool.and_true]

theorem put_natBitOK_mark {u : BitVec 32} {v : Node} (hb : NatBitOK (u.setWidth 64) v) :
    NatBitOK ((u &&& ~~~1024#32).setWidth 64) v := by
  rcases v with ((_|_|_|_|_|_|_|_|m|_|_)|_|_|_|_) <;> simp only [NatBitOK] at hb ⊢ <;>
    first | trivial | (rw [fld_hdr_mark]; exact hb)

/-! ## The store's other tables -/

/-- **The payload units carry**, given the header clause (`natBit2`) for the new image. -/
theorem put_payload {st st' : Store} {img img' : StoreImg2} (hpay : PayloadOK2 st img.us)
    (hok : StoreImgOK2 st img) (hp : StorePut st st' img img')
    (hnat : ∀ (g : Handle) (v : Node), st.node? g = some v → NatBitOK (hdrAt img'.us g) v) :
    PayloadOK2 st' img'.us := by
  have hnode := put_node? hp.1
  have hpw := hp.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro g v hv hf
    rw [hnode] at hv
    obtain ⟨ent, hent, hen⟩ := put_entry_of_node? hv
    obtain ⟨h1, h3⟩ := hpay.fixW2 g v hv hf
    have hge2 : 2 ≤ v.words := gen_two_le_words v
    have hu : v.units = 2 * v.words := put_units_of_small (put_small_of_genFixed hf)
    refine ⟨?_, fun hk => ?_⟩
    · have e := put_old_u64 hok hpw hent (k := 1) (by omega) (by rw [hen, hu]; omega)
        (fun hc => absurd hc (by omega))
      rw [e]; exact h1
    · have h4 : v.words = 4 := gen_key3_words hk
      have e := put_old_u64 hok hpw hent (k := 3) (by omega) (by rw [hen, hu]; omega)
        (fun hc => absurd hc (by omega))
      rw [e]; exact h3 hk
  ·
    intro g v hv hvar j hj
    rw [hnode] at hv
    obtain ⟨ent, hent, hen⟩ := put_entry_of_node? hv
    have hc := gen_chunk_span hvar
    have hu : v.units = 2 * v.words := put_units_of_small (put_small_of_genVar hvar)
    have hkey := hpay.key2 g v hv hvar j hj
    rw [put_old_u64 hok hpw hent (k := genOff v + 1 + j) (by omega) (by rw [hen, hu]; omega) ?_]
    · exact hkey
    · intro hc2 n hen2
      have hve : v = .e n := by rw [← hen]; exact hen2
      rw [hve] at hvar
      have := put_genVar_e_off hvar
      rw [hve] at hc2
      omega
  ·
    intro g n hv hbig
    rw [hnode] at hv
    obtain ⟨ent, hent, hen⟩ := put_entry_of_node? hv
    obtain ⟨h1, h3⟩ := hpay.bigLink2 g n hv hbig
    have hw5 : (Node.e (.natLit n)).words = 5 + limbs n := by
      show (if n < 2 ^ 64 then 3 else 5 + limbs n) = 5 + limbs n
      split <;> omega
    have hu : (Node.e (.natLit n)).units = 2 * (5 + limbs n) := by
      rw [put_units_of_small (by simp [Node.small]), hw5]
    refine ⟨?_, ?_⟩
    · have e := put_old_u64 hok hpw hent (k := 1) (by omega) (by rw [hen, hu]; omega)
        (fun hc => absurd hc (by omega))
      rw [e]; exact h1
    · have e := put_old_u64 hok hpw hent (k := 3) (by omega) (by rw [hen, hu]; omega)
        (fun hc => absurd hc (by omega))
      rw [e]; exact h3
  ·
    intro g v hv
    rw [hnode] at hv
    exact hnat g v hv

/-- **The header clause from `kr_fresh`'s own unit relation**: clearing bit 10 keeps bit 11 (`fld_hdr_mark`). -/
theorem put_natBit_of_freshW {st : Store} {us us' : List (BitVec 32)} (hpay : PayloadOK2 st us)
    (hf : FreshW st us us') (g : Handle) (v : Node) (hv : st.node? g = some v) :
    NatBitOK (hdrAt us' g) v := by
  have hb : NatBitOK ((us.getD g 0#32).setWidth 64) v := hpay.natBit2 g v hv
  show NatBitOK ((us'.getD g 0#32).setWidth 64) v
  rcases hf.2 g with heq | ⟨-, heq⟩
  · rw [heq]; exact hb
  · rw [heq]; exact put_natBitOK_mark hb

/-- **The header clause from `PutWords` itself**: its header case is `kr_fresh`'s own, bit 10 cleared and every
other bit kept, so bit 11 (`F_BIGNAT`) survives (`fld_hdr_mark`). The third case cannot reach a node's header:
unit `h2 + 4` or `h2 + 5` of a node at `h2` of at least 6 units is not a node start, by `WF2.apart`. -/
theorem put_natBit_of_putWords {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hpay : PayloadOK2 st img.us) (hpw : PutWords st img.us img'.us) (g : Handle) (v : Node)
    (hv : st.node? g = some v) : NatBitOK (hdrAt img'.us g) v := by
  have hb : NatBitOK ((img.us.getD g 0#32).setWidth 64) v := hpay.natBit2 g v hv
  obtain ⟨entg, hentg, -⟩ := put_entry_of_node? hv
  show NatBitOK ((img'.us.getD g 0#32).setWidth 64) v
  rcases hpw.2 g with heq | ⟨-, heq⟩ | ⟨h2, hj, hE, hsm⟩
  · rw [heq]; exact hb
  · rw [heq]; exact put_natBitOK_mark hb
  · exfalso
    obtain ⟨n2, hn2⟩ := hE
    obtain ⟨ent2, hent2, hnode2⟩ := put_entry_of_node? hn2
    have h6 : 5 < ent2.node.units := by
      rw [hnode2]; exact put_five_lt_units_e (put_small_of_smallAt hn2 hsm)
    have hap := put_apart hok.wf2 hent2 hentg (by omega)
    omega

/-! ## The environment's view -/

/-- A name node's DECLARATION WORD (the low half of `u64At us (h + 4)`) is unchanged by a put. -/
theorem put_nw {st : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hpw : PutWords st img.us img'.us) {g : Handle} {v : NodeN} (hv : st.node? g = some (.n v)) :
    ConLecheX86.F2.Prove.Env.nw img'.us g = ConLecheX86.F2.Prove.Env.nw img.us g := by
  obtain ⟨ent, hent, hen⟩ := put_entry_of_node? hv
  have hu := put_five_lt_units_n v
  unfold ConLecheX86.F2.Prove.Env.nw
  rw [put_old_u64 hok hpw hent (k := 2) (by omega) (by rw [hen]; omega) (fun _ n => by rw [hen]; simp)]

/-- **The environment relation carries over a put.** -/
theorem put_envRep {fe : EnvV} {st st' : Store} {img img' : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) (hok : StoreImgOK2 st img)
    (hp : StorePut st st' img img') : ConLecheX86.F2.Prove.Env.EnvRep st' fe img' e := by
  have hnode := put_node? hp.1
  have hdec := ConLecheX86.Prove.Env.declOf_eq (put_decl hp.1)
  have hpw := hp.2.2
  refine
    { et_pos := hr.et_pos, et_le := hr.et_le, ews_cap := hr.ews_cap, rt_le := hr.rt_le,
      eb_geom := hr.eb_geom, rb_geom := hr.rb_geom, ob_geom := hr.ob_geom, rb_eb := hr.rb_eb,
      ows_len := hr.ows_len, mws_len := hr.mws_len, rws_len := hr.rws_len,
      off_len := hr.off_len, off_pos := hr.off_pos, off_mono := hr.off_mono, crec := hr.crec,
      word := ?_, decl_name := ?_, own_decl := ?_, name := ?_, tile := hr.tile, own := ?_,
      tables := hr.tables, tables_in := hr.tables_in, n_le := hr.n_le, ovl_len := hr.ovl_len,
      ovl := hr.ovl, map := hr.map, probe := hr.probe, fresh := ?_,
      laid := hr.laid, w0 := hr.w0, thm0 := hr.thm0 }
  · intro g v hn
    rw [hnode] at hn
    rw [hdec, put_nw hok hpw hn]
    exact hr.word g v hn
  · intro g hne
    rw [hdec] at hne
    obtain ⟨v, hv⟩ := hr.decl_name g hne
    exact ⟨v, by rw [hnode]; exact hv⟩
  · intro k c hc
    rw [hdec]; exact hr.own_decl k c hc
  · intro g v k c hn hk hc
    rw [hnode] at hn
    rw [hdec] at hk
    exact hr.name g v k c hn hk hc
  · intro k c o hc ho
    obtain ⟨w, hw⟩ := hr.decl_name c.cv.name (by rw [hr.own_decl k c hc]; omega)
    rw [put_nw hok hpw hw]
    exact hr.own k c o hc ho
  · intro j hj
    obtain ⟨h1, h2, v, hv⟩ := hr.fresh j hj
    exact ⟨h1, by rw [put_nw hok hpw hv]; exact h2, v, by rw [hnode]; exact hv⟩

/-! ## The two laws -/

/-- **`t_put`, with the header clause as a hypothesis**: the store's other tables are kept by a put whose new
image satisfies `PayloadOK2`'s header clause. -/
theorem law_t_put_of_natBit {st st' : Store} {img img' : StoreImg2} {tv : StoreTImg}
    (h : wT.ok st img tv) (hok : StoreImgOK2 st img) (hok' : StoreImgOK2 st' img')
    (hp : StorePut st st' img img')
    (hnat : ∀ (g : Handle) (v : Node), st.node? g = some v → NatBitOK (hdrAt img'.us g) v) :
    wT.ok st' img' tv :=
  ⟨put_bvarOK h.1 hp.1, GenOKx.congr h.2.1 (fun g => by rw [hp.1]; rfl), put_payload h.2.2 hok hp hnat⟩

/-- **`t_put`, the field of `PutLaws`**: the store's other tables are kept by a kept put. -/
theorem law_t_put {st st' : Store} {img img' : StoreImg2} {tv : StoreTImg}
    (h : wT.ok st img tv) (hok : StoreImgOK2 st img) (hok' : StoreImgOK2 st' img')
    (hp : StorePut st st' img img') : wT.ok st' img' tv :=
  law_t_put_of_natBit h hok hok' hp (put_natBit_of_putWords hok h.2.2 hp.2.2)

/-- **`t_put` under `kr_fresh`'s own unit relation** (`FreshW` in place of `PutWords`). -/
theorem law_t_put_of_freshW {st st' : Store} {img img' : StoreImg2} {tv : StoreTImg}
    (h : wT.ok st img tv) (hok : StoreImgOK2 st img) (hok' : StoreImgOK2 st' img')
    (hp : StorePut st st' img img')
    (hf : FreshW st img.us img'.us) : wT.ok st' img' tv :=
  law_t_put_of_natBit h hok hok' hp (put_natBit_of_freshW h.2.2 hf)

/-- A put keeps word 2 (units 4 and 5) of a name node. -/
theorem put_w2 {st st' : Store} {img img' : StoreImg2} (hok : StoreImgOK2 st img)
    (hp : StorePut st st' img img') {n : Handle} {v : NodeN}
    (hv : st.node? n = some (.n v)) : u64At img'.us (n + 4) = u64At img.us (n + 4) := by
  obtain ⟨ent, hent, hen⟩ := put_entry_of_node? hv
  have hu := put_five_lt_units_n v
  exact put_old_u64 hok hp.2.2 hent (k := 2) (by omega) (by rw [hen]; omega)
    (fun _ n2 hc => by rw [hen] at hc; exact absurd hc (by simp))

/-- **The name flags are kept by a put**: a put changes only node HEADERS (bit 10 cleared) and units 4-5 of
EXPRESSION nodes, and units 4-5 of a NAME node are neither. -/
theorem put_nameFlags {st st' : Store} {img img' : StoreImg2} {wk : Wk} (hok : StoreImgOK2 st img)
    (hp : StorePut st st' img img')
    (hf : ConLecheX86.F2.Prove.F7.NameFlagsOK st wk img.us) :
    ConLecheX86.F2.Prove.F7.NameFlagsOK st' wk img'.us := by
  intro n v hv
  rw [put_node? hp.1] at hv
  rw [put_w2 hok hp hv]
  exact hf n v hv

theorem law_env_put {fe : EnvV} {st st' : Store} {img img' : StoreImg2} {en : ConLecheX86.Prove.Env.EnvImg}
    (h : wEnvOK fe st img en) (hok : StoreImgOK2 st img) (hok' : StoreImgOK2 st' img')
    (hp : StorePut st st' img img') : wEnvOK fe st' img' en where
  rep := put_envRep h.rep hok hp
  names := h.names.of_step (put_ext hp.1) (put_decl hp.1)
  types := h.types.of_step (put_ext hp.1) (put_decl hp.1)
  tctors := h.tctors.of_step (put_ext hp.1) (put_decl hp.1)
  lives := h.lives.of_step (put_ext hp.1) (put_decl hp.1)
  tbodies := h.tbodies.of_step (put_ext hp.1) (put_decl hp.1)
  decs := h.decs.of_step (put_ext hp.1) (put_decl hp.1)
  flags := put_nameFlags hok hp h.flags
  wkN := h.wkN.ext (put_ext hp.1)
  envDec := h.envDec.of_step (put_ext hp.1)
  decls := ConLecheX86.F2.Prove.Store.DeclWordOK.of_words h.decls hok.wf2 h.rep.decl_name (put_ext hp.1)
    (put_decl hp.1) (fun _ v hv => put_w2 hok hp hv)
    (fun _ _ hn hn0 => by rw [put_node? hp.1, hn0] at hn; cases hn)
  flagsX := ConLecheX86.F2.Prove.F7.NameFlagsX.of_words h.flagsX h.wkN (put_ext hp.1)
    (fun _ v hv => put_w2 hok hp hv) (fun _ _ hn hn0 => by rw [put_node? hp.1, hn0] at hn; cases hn)
  ovlDec := h.ovlDec.of_ext (put_ext hp.1)

end ConLecheX86.F2.Prove.View

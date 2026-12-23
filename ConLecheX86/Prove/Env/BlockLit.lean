import ConLecheX86.Prove.Env.BlockView
import ConLecheX86.Prove.Env.Base

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Env.LitRes (litWord litSlots hsl isLit litByte natB byteB strB dcl)

namespace ConLecheX86.Prove.Env.Block

/-! ## Name words -/

theorem nw_setNW_self {ws : List (BitVec 64)} {h v : Nat} (hl : h + 2 < ws.length) (hv : v < 2 ^ 32) :
    nw (setNW ws h v) h = v := by
  unfold nw setNW
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hl, Option.getD_some]
  unfold ConLecheX86.Prove.Store.fld
  rw [toNat_putW _ _ _ _ (by decide)]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add, Nat.div_one,
    BitVec.toNat_ofNat]
  show (v % 2 ^ 32 + (ws.getD (h + 2) 0#64).toNat / 2 ^ (8 * (0 + 4)) * 2 ^ (8 * (0 + 4))) % 2 ^ 32 = v
  rw [Nat.mod_eq_of_lt hv]
  omega

theorem nw_setNW_ne {ws : List (BitVec 64)} {h h' v : Nat} (hne : h' ≠ h) : nw (setNW ws h v) h' = nw ws h' := by
  unfold nw setNW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show h + 2 ≠ h' + 2 by omega)]

/-! ## The store after a push -/

theorem declOf_setDecl (st : Store) (n d h : Nat) :
    (st.setDecl n d).declOf h = if n = h then d else st.declOf h := by
  unfold Store.declOf Store.setDecl
  rw [Std.HashMap.getD_insert]
  by_cases hnh : n = h
  · simp [hnh]
  · simp [hnh]

theorem node?_setDecl (st : Store) (n d h : Nat) : (st.setDecl n d).node? h = st.node? h := rfl
theorem node?_setLitRes (st : Store) (a : Bool) (b : Bool × Bool) (h : Nat) : (st.setLitRes a b).node? h = st.node? h := rfl
theorem declOf_setLitRes (st : Store) (a : Bool) (b : Bool × Bool) (h : Nat) : (st.setLitRes a b).declOf h = st.declOf h := rfl

theorem instStep_node? (wk : Wk) (p : Store × EnvT) (c : CInfoH) (h : Nat) :
    (instStep wk p c).1.node? h = p.1.node? h := by
  unfold instStep; split <;> rfl

theorem instAll_node? (wk : Wk) (L : List CInfoH) (p : Store × EnvT) (h : Nat) :
    (instAll wk L p).1.node? h = p.1.node? h := by
  induction L generalizing p with
  | nil => rfl
  | cons c L ih => exact (ih _).trans (instStep_node? wk p c h)

/-! ## The invariant of the walk -/

/-- A name node is found iff its name word is not 0; every declaration number names a constant of the table. -/
structure LitInv (st : Store) (E : EnvT) (ws : List (BitVec 64)) : Prop where
  found : ∀ (h : Nat) (v : NodeN), st.node? h = some (.n v) → ((E.findH st h).isSome ↔ nw ws h ≠ 0)
  lt : ∀ (h : Nat) (v : NodeN) (k : Nat), st.node? h = some (.n v) → st.declOf h = k + 1 → k < E.consts.size

theorem findH_isSome {st : Store} {E : EnvT} {h : Nat} (hlt : ∀ k, st.declOf h = k + 1 → k < E.consts.size) :
    (E.findH st h).isSome ↔ st.declOf h ≠ 0 := by
  unfold EnvT.findH
  cases hd : st.declOf h with
  | zero => simp
  | succ k =>
    have := hlt k hd
    simp [Array.getElem?_eq_getElem this]

/-- The invariant at the entry, from the view of the prefix. -/
theorem litInv_entry {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg} {e : EnvImg}
    (hR : EnvRep st (EnvV.ofT E wk) img e) : LitInv st E img.ws := by
  have hlt : ∀ (h : Nat) (v : NodeN) (k : Nat), st.node? h = some (.n v) → st.declOf h = k + 1 →
      k < E.consts.size := by
    intro h v k hn hd
    have h1 := (hR.word h v hn).2 k hd
    have h2 : k < e.off.length := by
      rcases Nat.lt_or_ge k e.off.length with hk | hk
      · exact hk
      · rw [List.getElem?_eq_none hk] at h1; simp at h1
    have := hR.off_len
    simp only [EnvV.ofT] at this
    omega
  refine ⟨fun h v hn => ?_, hlt⟩
  rw [findH_isSome (hlt h v · hn)]
  exact not_congr (hR.word h v hn).1

/-- **One install keeps the invariant**: the name's word := the CREC's offset (not 0, below `2^32`), its
declaration number := the next. -/
theorem litInv_step {st : Store} {E : EnvT} {ws : List (BitVec 64)} {c : CInfoH} {o : Nat}
    (hI : LitInv st E ws) (ho0 : 0 < o) (ho32 : o < 2 ^ 32) (hl : c.cv.name + 2 < ws.length) :
    LitInv (E.pushConst st c).1 (E.pushConst st c).2 (setNW ws c.cv.name o) := by
  simp only [EnvT.pushConst]
  have hlt : ∀ (h : Nat) (v : NodeN) (k : Nat), (st.setDecl c.cv.name (E.consts.size + 1)).node? h = some (.n v) →
      (st.setDecl c.cv.name (E.consts.size + 1)).declOf h = k + 1 → k < (E.consts.push c).size := by
    intro h v k hn hd
    rw [node?_setDecl] at hn
    rw [declOf_setDecl] at hd
    rw [Array.size_push]
    split at hd
    · omega
    · have := hI.lt h v k hn hd; omega
  refine ⟨fun h v hn => ?_, hlt⟩
  rw [findH_isSome (hlt h v · hn), declOf_setDecl]
  rw [node?_setDecl] at hn
  by_cases hnh : c.cv.name = h
  · subst hnh
    rw [if_pos rfl, nw_setNW_self hl ho32]
    omega
  · rw [if_neg hnh, nw_setNW_ne (Ne.symm hnh), ← findH_isSome (hI.lt h v · hn)]
    exact hI.found h v hn

/-! ## The literal byte of one install -/

/-- The H slot of a well-known name is its handle. -/
theorem hsl_wk {hs : List (BitVec 32)} {wk : Wk} (hW : WkSlots hs wk) (k : WkN) : hsl hs k.idx = wk.get k := hW k

/-- The text's literal-name test is the model's (`litNameH`, in its order). -/
theorem isLit_eq {hs : List (BitVec 32)} {wk : Wk} (hW : WkSlots hs wk) (n : Nat) : isLit hs n = litNameH wk n := by
  unfold isLit litSlots litNameH nameIs
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [show (3 : Nat) = WkN.natName.idx from rfl,
    show (4 : Nat) = WkN.natZeroName.idx from rfl,
    show (5 : Nat) = WkN.natSuccName.idx from rfl,
    show (94 : Nat) = WkN.byteArrayName.idx from rfl,
    show (95 : Nat) = WkN.byteArrayMkName.idx from rfl,
    show (96 : Nat) = WkN.arrayName.idx from rfl,
    show (97 : Nat) = WkN.arrayMkName.idx from rfl,
    show (98 : Nat) = WkN.uint8Name.idx from rfl,
    show (99 : Nat) = WkN.uint8OfNatName.idx from rfl,
    show (18 : Nat) = WkN.listName.idx from rfl,
    show (19 : Nat) = WkN.listNilName.idx from rfl,
    show (20 : Nat) = WkN.listConsName.idx from rfl,
    show (16 : Nat) = WkN.stringName.idx from rfl,
    show (100 : Nat) = WkN.stringOfByteArrayName.idx from rfl,
    show (22 : Nat) = WkN.charOfNatName.idx from rfl]
  have hc : ∀ a b : Nat, (a == b) = (b == a) := fun a b => by
    by_cases hab : a = b
    · subst hab; rfl
    · rw [beq_false_of_ne hab, beq_false_of_ne (Ne.symm hab)]
  simp only [hsl_wk hW]
  rw [hc (wk.get WkN.natName) n,
    hc (wk.get WkN.natZeroName) n,
    hc (wk.get WkN.natSuccName) n,
    hc (wk.get WkN.byteArrayName) n,
    hc (wk.get WkN.byteArrayMkName) n,
    hc (wk.get WkN.arrayName) n,
    hc (wk.get WkN.arrayMkName) n,
    hc (wk.get WkN.uint8Name) n,
    hc (wk.get WkN.uint8OfNatName) n,
    hc (wk.get WkN.listName) n,
    hc (wk.get WkN.listNilName) n,
    hc (wk.get WkN.listConsName) n,
    hc (wk.get WkN.stringName) n,
    hc (wk.get WkN.stringOfByteArrayName) n,
    hc (wk.get WkN.charOfNatName) n]
  simp only [Bool.or_assoc]

/-- A well-known literal name's slot: `dcl` is the model's lookup at the table. -/
theorem dcl_eq {st : Store} {E : EnvT} {ws : List (BitVec 64)} {hs : List (BitVec 32)} {wk : Wk}
    (hI : LitInv st E ws) (hW : WkSlots hs wk) (k : WkN) (hn : ∃ v, st.node? (wk.get k) = some (.n v)) :
    dcl ws hs k.idx = ((EnvV.ofT E wk).findV st (wk.get k)).isSome := by
  obtain ⟨v, hv⟩ := hn
  unfold dcl
  rw [hsl_wk hW]
  have := hI.found _ v hv
  simp only [EnvV.findV, EnvV.ofT, List.find?_nil]
  cases hb : (E.findH st (wk.get k)).isSome
  · rw [hb] at this; simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
    simp [this]
  · rw [hb] at this; simp only [true_iff] at this
    simp [this]

theorem litInv_setLitRes {st : Store} {E : EnvT} {ws : List (BitVec 64)} (a : Bool) (b : Bool × Bool) (h : LitInv st E ws) :
    LitInv (st.setLitRes a b) E ws := ⟨h.found, h.lt⟩

theorem litInv_instStep {st : Store} {E : EnvT} {ws : List (BitVec 64)} {wk : Wk} {c : CInfoH}
    (h : LitInv (E.pushConst st c).1 (E.pushConst st c).2 ws) :
    LitInv (instStep wk (st, E) c).1 (instStep wk (st, E) c).2 ws := by
  unfold instStep
  split
  · exact litInv_setLitRes _ _ h
  · exact h

theorem wkLitNames_instStep {st : Store} {E : EnvT} {wk : Wk} {c : CInfoH} (h : WkLitNames st wk) :
    WkLitNames (instStep wk (st, E) c).1 wk := by
  intro i hi k hk
  rw [instStep_node?]
  exact h i hi k hk

/-- The byte `putW lr 0 .W8 v` is `v`. -/
theorem putW8_mod (lr : BitVec 64) (v : BitVec 8) : (putW lr 0 .W8 v).toNat % 2 ^ 8 = v.toNat := by
  rw [toNat_putW _ _ _ _ (by decide)]
  have hv := v.isLt
  show (lr.toNat % 2 ^ (8 * 0) + v.toNat * 2 ^ (8 * 0) + lr.toNat / 2 ^ (8 * (0 + 1)) * 2 ^ (8 * (0 + 1))) % 2 ^ 8 =
    v.toNat
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]
  omega

/-- **One install's literal byte**: `env_lit_res` after the name word is M4a's `setLitRes` after the push. -/
theorem lit_step {st : Store} {E : EnvT} {wk : Wk} {ws : List (BitVec 64)} {hs : List (BitVec 32)}
    {lr : BitVec 64} {c : CInfoH} {o : Nat}
    (hI1 : LitInv (E.pushConst st c).1 (E.pushConst st c).2 (setNW ws c.cv.name o))
    (hW : WkSlots hs wk) (hWn : WkLitNames st wk) (hL : LitView st lr) :
    LitView (instStep wk (st, E) c).1 (litWord lr (setNW ws c.cv.name o) hs c.cv.name) := by
  have hWn1 : ∀ (k : WkN), k.idx ∈ litSlots → ∃ v, (E.pushConst st c).1.node? (wk.get k) = some (.n v) :=
    fun k hk => hWn _ hk k rfl
  unfold instStep litWord
  rw [isLit_eq hW]
  by_cases hln : litNameH wk c.cv.name = true
  · rw [if_pos hln, if_pos hln]
    unfold LitView
    rw [putW8_mod, BitVec.toNat_ofNat]
    simp only [Store.setLitRes]
    have hd := fun k hk => dcl_eq (ws := setNW ws c.cv.name o) (hs := hs) hI1 hW k (hWn1 k hk)
    have e3 := hd .natName (by decide)
    have e4 := hd .natZeroName (by decide)
    have e5 := hd .natSuccName (by decide)
    have e94 := hd .byteArrayName (by decide)
    have e95 := hd .byteArrayMkName (by decide)
    have e96 := hd .arrayName (by decide)
    have e97 := hd .arrayMkName (by decide)
    have e98 := hd .uint8Name (by decide)
    have e99 := hd .uint8OfNatName (by decide)
    have e18 := hd .listName (by decide)
    have e19 := hd .listNilName (by decide)
    have e20 := hd .listConsName (by decide)
    have e16 := hd .stringName (by decide)
    have e100 := hd .stringOfByteArrayName (by decide)
    have e22 := hd .charOfNatName (by decide)
    simp only [WkN.idx] at e3 e4 e5 e94 e95 e96 e97 e98 e99 e18 e19 e20 e16 e100 e22
    have hnat : natB (setNW ws c.cv.name o) hs = natLitH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk := by
      unfold natB natLitH; rw [e3, e4, e5]
    have hbyt : byteB (setNW ws c.cv.name o) hs = byteLitH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk := by
      unfold byteB byteLitH; rw [hnat, e94, e95, e96, e97, e98, e99, e18, e19, e20]
    have hstr : strB (setNW ws c.cv.name o) hs = strLitH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk := by
      unfold strB strLitH; rw [hbyt, e16, e100, e22]
    unfold litByte
    rw [hnat, hbyt, hstr]
    simp only [litFlagsH]
    have h1 := (natLitH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk).toNat_le
    have h2 := (strLitH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk).toNat_le
    have h3 := (byteLitH (E.pushConst st c).1 (EnvV.ofT (E.pushConst st c).2 wk) wk).toNat_le
    omega
  · rw [if_neg hln, if_neg hln]
    exact hL

/-- The chain's offsets are at least its start. -/
theorem chainOffs_ge (ews : List (BitVec 64)) (j0 n : Nat) : ∀ o ∈ chainOffs ews j0 n, j0 ≤ o := by
  induction n generalizing j0 with
  | zero => intro o ho; simp [chainOffs] at ho
  | succ n ih =>
    intro o ho
    rw [chainOffs_succ, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact Nat.le_refl _
    · have := ih _ o ho; omega

/-- **The walk**: the literal byte stands for the store's bits after every prefix of the block. -/
theorem blockLit_go (wk : Wk) (hs : List (BitVec 32)) (ews : List (BitVec 64)) (hW : WkSlots hs wk) :
    ∀ (L : List CInfoH) (j0 : Nat) (st : Store) (E : EnvT) (ws : List (BitVec 64)) (lr : BitVec 64),
    LitInv st E ws → LitView st lr → WkLitNames st wk →
    (∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → (chainOffs ews j0 L.length)[i]? = some o →
      nameAt ews o = c.cv.name ∧ 0 < o ∧ o < 2 ^ 32 ∧ c.cv.name + 2 < ws.length) →
    LitView (instAll wk L (st, E)).1 (foldM ews hs ws lr (chainOffs ews j0 L.length)).2 := by
  intro L
  induction L with
  | nil => intro j0 st E ws lr _ hL _ _; exact hL
  | cons c L ih =>
    intro j0 st E ws lr hI hL hWn hC
    obtain ⟨hn, ho0, ho32, hl⟩ := hC 0 c j0 rfl rfl
    have hI1 := litInv_step (c := c) hI ho0 ho32 hl
    show LitView (instAll wk L (instStep wk (st, E) c)).1
      (foldM ews hs (setNW ws (nameAt ews j0) j0) (litWord lr (setNW ws (nameAt ews j0) j0) hs (nameAt ews j0))
        (chainOffs ews (j0 + crecSize ews j0) L.length)).2
    rw [hn]
    refine ih _ _ _ _ _ (litInv_instStep hI1) (lit_step hI1 hW hWn hL) (wkLitNames_instStep hWn) ?_
    intro i c' o hc ho
    have := hC (i + 1) c' o (by simpa using hc) (by rw [List.length_cons, chainOffs_succ]; simpa using ho)
    rw [setNW_length]
    exact this

/-- **The literal byte after the block.** -/
theorem blockLit {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg} {e : EnvImg} {L : List CInfoH} {j0 : Nat}
    {hs : List (BitVec 32)} {lr : BitVec 64}
    (hok : StoreImgOK st img) (hR : EnvRep st (EnvV.ofT E wk) img { e with et := j0 })
    (het : e.et ≤ e.ews.length) (hB : BlockAt e.ews e.et j0 L) (hF : Fresh st L)
    (hW : WkSlots hs wk) (hWn : WkLitNames st wk) (hL : LitView st lr) :
    LitView (instAll wk L (st, E)).1 (foldM e.ews hs img.ws lr (chainOffs e.ews j0 L.length)).2 := by
  refine blockLit_go wk hs e.ews hW L j0 st E img.ws lr (litInv_entry hR) hL hWn ?_
  intro i c o hc ho
  have hcr := hB.crec i c o hc ho
  have hmem : o ∈ chainOffs e.ews j0 L.length := List.mem_of_getElem? ho
  have hge := chainOffs_ge e.ews j0 L.length o hmem
  have hpos := hR.et_pos
  have hcap := hR.ews_cap
  simp only at hpos hcap
  obtain ⟨v, hv⟩ := hF.names c (List.mem_of_getElem? hc)
  exact ⟨hcr.2.1, by omega, by have := hcr.1; omega, name_word_lt hok hv⟩

end ConLecheX86.Prove.Env.Block

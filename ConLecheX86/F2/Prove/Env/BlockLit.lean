import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.BlockLit

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Env.LitRes (litSlots hsl isLit)
open ConLecheX86.F2.Prove.Env.LitRes (litWord litByte natB byteB strB dcl)

namespace ConLecheX86.F2.Prove.Env.Block
open_if_ns ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-! ## Name words -/

theorem nw_setNW_self {ws : List (BitVec 32)} {h v : Nat} (hl : h + 4 < ws.length) (hv : v < 2 ^ 32) :
    nw (setNW ws h v) h = v := by
  show (ConLecheX86.Prove.Store.u64At (setNW ws h v) (h + 4)).toNat / 2 ^ 0 % 2 ^ 32 = v
  rw [Nat.pow_zero, Nat.div_one, ConLecheX86.Prove.Store.u64At_low, setNW,
    ConLecheX86.Prove.Store.getD_set_self2 hl, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hv

theorem nw_setNW_ne {ws : List (BitVec 32)} {h h' v : Nat} (hne : h' ≠ h) : nw (setNW ws h v) h' = nw ws h' := by
  show (ConLecheX86.Prove.Store.u64At (setNW ws h v) (h' + 4)).toNat / 2 ^ 0 % 2 ^ 32 =
    (ConLecheX86.Prove.Store.u64At ws (h' + 4)).toNat / 2 ^ 0 % 2 ^ 32
  rw [Nat.pow_zero, Nat.div_one, Nat.div_one, ConLecheX86.Prove.Store.u64At_low, ConLecheX86.Prove.Store.u64At_low,
    setNW, ConLecheX86.Prove.Store.getD_set_ne2 (show h + 4 ≠ h' + 4 by omega)]

/-! ## The store after a push -/

/-! ## The invariant of the walk -/

/-- A name node is found iff its name word is not 0; every declaration number names a constant of the table. -/
structure LitInv (st : Store) (E : EnvT) (ws : List (BitVec 32)) : Prop where
  found : ∀ (h : Nat) (v : NodeN), st.node? h = some (.n v) → ((E.findH st h).isSome ↔ nw ws h ≠ 0)
  lt : ∀ (h : Nat) (v : NodeN) (k : Nat), st.node? h = some (.n v) → st.declOf h = k + 1 → k < E.consts.size

/-- The invariant at the entry, from the view of the prefix. -/
theorem litInv_entry {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg}
    (hR : EnvRep st (EnvV.ofT E wk) img e) : LitInv st E img.us := by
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
  rw [ConLecheX86.Prove.Env.Block.findH_isSome (hlt h v · hn)]
  exact not_congr (hR.word h v hn).1

/-- **One install keeps the invariant**: the name's word := the CREC's offset (not 0, below `2^32`), its
declaration number := the next. -/
theorem litInv_step {st : Store} {E : EnvT} {ws : List (BitVec 32)} {c : CInfoH} {o : Nat}
    (hI : LitInv st E ws) (ho0 : 0 < o) (ho32 : o < 2 ^ 32) (hl : c.cv.name + 4 < ws.length) :
    LitInv (E.pushConst st c).1 (E.pushConst st c).2 (setNW ws c.cv.name o) := by
  simp only [EnvT.pushConst]
  have hlt : ∀ (h : Nat) (v : NodeN) (k : Nat), (st.setDecl c.cv.name (E.consts.size + 1)).node? h = some (.n v) →
      (st.setDecl c.cv.name (E.consts.size + 1)).declOf h = k + 1 → k < (E.consts.push c).size := by
    intro h v k hn hd
    rw [ConLecheX86.Prove.Env.Block.node?_setDecl] at hn
    rw [ConLecheX86.Prove.Env.Block.declOf_setDecl] at hd
    rw [Array.size_push]
    split at hd
    · omega
    · have := hI.lt h v k hn hd; omega
  refine ⟨fun h v hn => ?_, hlt⟩
  rw [ConLecheX86.Prove.Env.Block.findH_isSome (hlt h v · hn), ConLecheX86.Prove.Env.Block.declOf_setDecl]
  rw [ConLecheX86.Prove.Env.Block.node?_setDecl] at hn
  by_cases hnh : c.cv.name = h
  · subst hnh
    rw [if_pos rfl, nw_setNW_self hl ho32]
    omega
  · rw [if_neg hnh, nw_setNW_ne (Ne.symm hnh), ← ConLecheX86.Prove.Env.Block.findH_isSome (hI.lt h v · hn)]
    exact hI.found h v hn

/-! ## The literal byte of one install -/

/-- A well-known literal name's slot: `dcl` is the model's lookup at the table. -/
theorem dcl_eq {st : Store} {E : EnvT} {ws : List (BitVec 32)} {hs : List (BitVec 32)} {wk : Wk}
    (hI : LitInv st E ws) (hW : WkSlots hs wk) (k : WkN) (hn : ∃ v, st.node? (wk.get k) = some (.n v)) :
    dcl ws hs k.idx = ((EnvV.ofT E wk).findV st (wk.get k)).isSome := by
  obtain ⟨v, hv⟩ := hn
  unfold dcl
  rw [ConLecheX86.Prove.Env.Block.hsl_wk hW]
  have := hI.found _ v hv
  simp only [EnvV.findV, EnvV.ofT, List.find?_nil]
  cases hb : (E.findH st (wk.get k)).isSome
  · rw [hb] at this; simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
    simp [this]
  · rw [hb] at this; simp only [true_iff] at this
    simp [this]

theorem litInv_setLitRes {st : Store} {E : EnvT} {ws : List (BitVec 32)} (a : Bool) (b : Bool × Bool) (h : LitInv st E ws) :
    LitInv (st.setLitRes a b) E ws := ⟨h.found, h.lt⟩

theorem litInv_instStep {st : Store} {E : EnvT} {ws : List (BitVec 32)} {wk : Wk} {c : CInfoH}
    (h : LitInv (E.pushConst st c).1 (E.pushConst st c).2 ws) :
    LitInv (instStep wk (st, E) c).1 (instStep wk (st, E) c).2 ws := by
  unfold instStep
  split
  · exact litInv_setLitRes _ _ h
  · exact h

/-- **One install's literal byte**: `env_lit_res` after the name word is M4a's `setLitRes` after the push. -/
theorem lit_step {st : Store} {E : EnvT} {wk : Wk} {ws : List (BitVec 32)} {hs : List (BitVec 32)}
    {lr : BitVec 64} {c : CInfoH} {o : Nat}
    (hI1 : LitInv (E.pushConst st c).1 (E.pushConst st c).2 (setNW ws c.cv.name o))
    (hW : WkSlots hs wk) (hWn : WkLitNames st wk) (hL : LitView st lr) :
    LitView (instStep wk (st, E) c).1 (litWord lr (setNW ws c.cv.name o) hs c.cv.name) := by
  have hWn1 : ∀ (k : WkN), k.idx ∈ litSlots → ∃ v, (E.pushConst st c).1.node? (wk.get k) = some (.n v) :=
    fun k hk => hWn _ hk k rfl
  unfold instStep litWord
  rw [ConLecheX86.Prove.Env.Block.isLit_eq hW]
  by_cases hln : litNameH wk c.cv.name = true
  · rw [if_pos hln, if_pos hln]
    unfold LitView
    rw [ConLecheX86.Prove.Env.Block.putW8_mod, BitVec.toNat_ofNat]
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

/-- **The walk**: the literal byte stands for the store's bits after every prefix of the block. -/
theorem blockLit_go (wk : Wk) (hs : List (BitVec 32)) (ews : List (BitVec 64)) (hW : WkSlots hs wk) :
    ∀ (L : List CInfoH) (j0 : Nat) (st : Store) (E : EnvT) (ws : List (BitVec 32)) (lr : BitVec 64),
    LitInv st E ws → LitView st lr → WkLitNames st wk →
    (∀ (i : Nat) (c : CInfoH) (o : Nat), L[i]? = some c → (chainOffs ews j0 L.length)[i]? = some o →
      nameAt ews o = c.cv.name ∧ 0 < o ∧ o < 2 ^ 32 ∧ c.cv.name + 4 < ws.length) →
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
    refine ih _ _ _ _ _ (litInv_instStep hI1) (lit_step hI1 hW hWn hL) (ConLecheX86.Prove.Env.Block.wkLitNames_instStep hWn) ?_
    intro i c' o hc ho
    have := hC (i + 1) c' o (by simpa using hc) (by rw [List.length_cons, chainOffs_succ]; simpa using ho)
    rw [setNW_length]
    exact this

/-- **The literal byte after the block.** -/
theorem blockLit {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {L : List CInfoH} {j0 : Nat}
    {hs : List (BitVec 32)} {lr : BitVec 64}
    (hok : StoreImgOK2 st img) (hR : EnvRep st (EnvV.ofT E wk) img { e with et := j0 })
    (het : e.et ≤ e.ews.length) (hB : BlockAt e.ews e.et j0 L) (hF : Fresh st L)
    (hW : WkSlots hs wk) (hWn : WkLitNames st wk) (hL : LitView st lr) :
    LitView (instAll wk L (st, E)).1 (foldM e.ews hs img.us lr (chainOffs e.ews j0 L.length)).2 := by
  refine blockLit_go wk hs e.ews hW L j0 st E img.us lr (litInv_entry hR) hL hWn ?_
  intro i c o hc ho
  have hcr := hB.crec i c o hc ho
  have hmem : o ∈ chainOffs e.ews j0 L.length := List.mem_of_getElem? ho
  have hge := ConLecheX86.Prove.Env.Block.chainOffs_ge e.ews j0 L.length o hmem
  have hpos := hR.et_pos
  have hcap := hR.ews_cap
  simp only at hpos hcap
  obtain ⟨v, hv⟩ := hF.names c (List.mem_of_getElem? hc)
  exact ⟨hcr.2.1, by omega, by have := hcr.1; omega, Nat.lt_of_succ_lt (name_word_lt hok hv)⟩

end ConLecheX86.F2.Prove.Env.Block

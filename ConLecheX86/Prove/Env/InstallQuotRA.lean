import ConLecheX86.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Store.MakerTail
import X86WP.Mech.Conseq

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Exit

namespace ConLecheX86.Prove.Env.InstallQuot

open ConLecheX86.Prove.Env.QuotAt

/-! ## The slot code -/

/-- The 32-bit compare of `esi` with `n` that succeeds gives the slot code. -/
theorem ra_code {r : BitVec 64} {q : QuotKind} (h : r.toNat = F1.Decl.quotCode q) {n : Nat} (hn : n < 2 ^ 32)
    (he : BitVec.setWidth 32 r = BitVec.ofNat 32 n) : F1.Decl.quotCode q = n := by
  have h1 := congrArg BitVec.toNat he
  have h5 : F1.Decl.quotCode q < 5 := by cases q <;> decide
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

theorem ra_q0 {q : QuotKind} (h : F1.Decl.quotCode q = 0) : q = .type := by
  cases q <;> first | rfl | exact absurd h (by decide)
theorem ra_q1 {q : QuotKind} (h : F1.Decl.quotCode q = 1) : q = .ctor := by
  cases q <;> first | rfl | exact absurd h (by decide)
theorem ra_q2 {q : QuotKind} (h : F1.Decl.quotCode q = 2) : q = .lift := by
  cases q <;> first | rfl | exact absurd h (by decide)
theorem ra_q3 {q : QuotKind} (h : F1.Decl.quotCode q = 3) : q = .ind := by
  cases q <;> first | rfl | exact absurd h (by decide)
theorem ra_q4 {q : QuotKind} (h : F1.Decl.quotCode q = 4) : q = .sound := by
  cases q <;> first | rfl | exact absurd h (by decide)

theorem ra_meas0 : (2 : Nat) ^ 190 < 2 ^ 200 := Nat.pow_lt_pow_right (by decide) (by decide)

/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem ra_any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

variable [XHost]

/-! ## The entry: the dispatch on the slot code -/

omit [XHost] in
/-- A handle that decodes as a name is a name node. -/
theorem ra_name_node {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have := ConLecheX86.Link.decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN this⟩
  | str p y => obtain ⟨ph, xh, hv, -⟩ := this; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p y => obtain ⟨ph, hv, -⟩ := this; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

omit [XHost] in
/-- A live handle is below `2^32`. -/
theorem ra_live_lt {st : Store} (hwf : st.WF) {h : Handle} (hn : (st.nodes[h]?).isSome = true) : h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  exact Nat.lt_of_lt_of_le (lt_top_of_nodes hwf hent) (Nat.le_trans hwf.top_le hwf.cap_le)

omit [XHost] in
/-- A word list is its first `n` words and the rest at `a + 8n`. -/
theorem ra_split (a : BitVec 64) (ws : List (BitVec 64)) (n : Nat) (hn : n ≤ ws.length) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take n) ∗ ((a + BitVec.ofNat 64 (8 * n)) ↦₆₄* ws.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ws]
  rw [WordList.words_append, List.length_take, Nat.min_eq_left hn]

omit [XHost] in
/-- A fact kept out of the stepper's sight: `omega` and `assumption` do not look inside it. -/
structure ra_Keep (p : Prop) : Prop where
  intro ::
  get : p

omit [XHost] in
/-- A word list is its first `n` words and a list at `a + 8n`. -/
theorem ra_split_app (a : BitVec 64) (ws L : List (BitVec 64)) (n : Nat) (hn : n ≤ ws.length) :
    (a ↦₆₄* (ws.take n ++ L)) = (a ↦₆₄* ws.take n) ∗ ((a + BitVec.ofNat 64 (8 * n)) ↦₆₄* L) := by
  rw [WordList.words_append, List.length_take, Nat.min_eq_left hn]

omit [XHost] in
theorem ra_gs_eq' {α : Type} {l : List α} {i j : Nat} {v d : α} (hij : i = j) (h : i < l.length) :
    (l.set i v).getD j d = v := by
  subst hij; rw [List.getD_eq_getElem?_getD, List.getElem?_set]; simp [h]

omit [XHost] in
theorem ra_gs_ne {α : Type} {l : List α} {i j : Nat} {v d : α} (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]; simp [h]

omit [XHost] in
theorem ra_gd_app {α : Type} {l L : List α} {n i : Nat} {d : α} (hl : l.length = n) (hi : n ≤ i) :
    (l ++ L).getD i d = L.getD (i - n) d := by
  subst hl; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

omit [XHost] in
/-- The words below `n` of `take n ws ++ L` are those of `ws`. -/
theorem ra_agree (ws L : List (BitVec 64)) (n : Nat) (hn : n ≤ ws.length) : AgreeBelow ws (ws.take n ++ L) n := by
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take_of_lt hj]

omit [XHost] in
/-- A word made by `hi << 32 | lo` is `pack lo hi`. -/
theorem ra_or_pack (u v : BitVec 64) (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hu : u.toNat = a)
    (hv : v.toNat = b) : u <<< 32 ||| v = pack b a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hu, hv, pack, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : a * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * a := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt hb]
  omega

omit [XHost] in
def ra_lm (ews : List (BitVec 64)) (et p nm : Nat) (v2 : BitVec 64) : List (BitVec 64) :=
  ((((((((ews.drop et).set 0 (BitVec.ofNat 64 ((p + 2) / 2 + 8) <<< 32 ||| 4#64)).set 1
    ((BitVec.ofNat 64 et + 6#64) <<< 32 ||| BitVec.ofNat 64 nm)).set 2 v2).set 3 0#64).set 4
    (BitVec.ofNat 64 et + BitVec.ofNat 64 ((p + 2) / 2) + 6#64 |||
      (BitVec.ofNat 64 et + BitVec.ofNat 64 ((p + 2) / 2) + 7#64) <<< 32)).set 5 0#64).set
    ((p + 2) / 2 + 6) 0#64).set ((p + 2) / 2 + 7) 0#64

omit [XHost] in
theorem ra_lm_length (ews : List (BitVec 64)) (et p nm : Nat) (v2 : BitVec 64) :
    (ra_lm ews et p nm v2).length = ews.length - et := by
  simp only [ra_lm, List.length_set, List.length_drop]

omit [XHost] in
theorem ra_typewords (ews : List (BitVec 64)) (et p nm ty : Nat) (v2 : BitVec 64)
    (hroom : et + 6 + (p + 2) / 2 + 2 ≤ ews.length) (hcap : ews.length ≤ 2 ^ 32) (hnm : nm < 2 ^ 32)
    (hp : p < 2 ^ 32) (hv2 : v2 = BitVec.ofNat 64 ty) :
    TypeWords (ews.take et ++ ra_lm ews et p nm v2) et p nm ty := by
  have hd : (ews.drop et).length = ews.length - et := List.length_drop
  have ht : (ews.take et).length = et := by rw [List.length_take]; omega
  have hc0 : BitVec.ofNat 64 ((p + 2) / 2 + 8) <<< 32 ||| 4#64 = pack 4 ((p + 2) / 2 + 2 + 6) :=
    ra_or_pack _ _ _ _ (by omega) (by omega) (by rw [BitVec.toNat_ofNat]; omega) rfl
  have hc1 : (BitVec.ofNat 64 et + 6#64) <<< 32 ||| BitVec.ofNat 64 nm = pack nm (et + 6) :=
    ra_or_pack _ _ _ _ (by omega) hnm (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat]; omega)
  have hc4 : BitVec.ofNat 64 et + BitVec.ofNat 64 ((p + 2) / 2) + 6#64 |||
      (BitVec.ofNat 64 et + BitVec.ofNat 64 ((p + 2) / 2) + 7#64) <<< 32 =
      pack (et + 6 + (p + 2) / 2) (et + 6 + (p + 2) / 2 + 1) := by
    rw [BitVec.or_comm]
    exact ra_or_pack _ _ _ _ (by omega) (by omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  dsimp only [TypeWords, ra_lm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := ((try simp only [List.length_set, hd, ht]); omega)) only
    [ra_gd_app ht, ra_gs_eq', ra_gs_ne]
  · exact hc0
  · exact hc1
  · exact hv2
  · exact hc4

end ConLecheX86.Prove.Env.InstallQuot

namespace ConLecheX86.Prove.Env.InstallQuot

open ConLecheX86.Prove.Env.QuotAt SepProp

theorem ra_fld (w : BitVec 64) (lo n : Nat) : Store.fld w lo n = w.toNat / 2 ^ lo % 2 ^ n := rfl
theorem ra_fldH (w : BitVec 64) (lo n : Nat) : Store.fld w lo n = Heap.fld w.toNat lo n := rfl
theorem ra_u32 (ws : List (BitVec 64)) (p m : Nat) :
    Env.u32At ws p m = Store.fld (ws.getD (p + m / 2) 0) (32 * (m % 2)) 32 := rfl
theorem ra_du32 (ws : List (BitVec 64)) (o j : Nat) :
    F1.Decl.u32At ws o j = (ws.getD (o + j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 := rfl
theorem ra_listAt (ws : List (BitVec 64)) (lim p : Nat) (hs : List Nat) :
    ListAt ws lim p hs ↔ p + (hs.length + 2) / 2 ≤ lim ∧ Env.u32At ws p 0 = hs.length ∧
      ∀ i (hi : i < hs.length), Env.u32At ws p (i + 1) = hs[i] := Iff.rfl
theorem ra_crecOK (ws : List (BitVec 64)) (lim o : Nat) (c : CInfoH) :
    CRecOK ws lim o c ↔ o + 6 ≤ lim ∧ Store.fld (ws.getD (o + 1) 0) 0 32 = c.cv.name ∧
      ListAt ws lim (Store.fld (ws.getD (o + 1) 0) 32 32) c.cv.lps ∧
      Store.fld (ws.getD (o + 2) 0) 0 32 = c.cv.type ∧ KindAt ws lim o c := Iff.rfl
theorem ra_crecSize (ws : List (BitVec 64)) (o : Nat) : crecSize ws o = Store.fld (ws.getD o 0) 32 32 := rfl
theorem ra_c5Of (ws : List (BitVec 64)) (o : Nat) : c5Of ws o = Store.fld (ws.getD (o + 5) 0) 0 32 := rfl

/-! ## Words -/

theorem ra_pk_lo {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Store.fld (pack a b) 0 32 = a := by
  rw [ra_fld, pack_toNat ha hb]; simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at *; omega

theorem ra_pk_hi {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Store.fld (pack a b) 32 32 = b := by
  rw [ra_fld, pack_toNat ha hb]; simp only [Nat.reducePow] at *; omega

theorem ra_pk_kind {a b : Nat} (ha : a < 256) (hb : b < 2 ^ 32) : Store.fld (pack a b) 0 8 = a := by
  rw [ra_fld, pack_toNat (by omega) hb]; simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at *; omega

theorem ra_ofNat_lo {a : Nat} (ha : a < 2 ^ 32) : Store.fld (BitVec.ofNat 64 a) 0 32 = a := by
  rw [ra_fld, BitVec.toNat_ofNat]; simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at *; omega

/-! ## Lists -/

theorem ra_getD_drop (l : List (BitVec 64)) (n j : Nat) : (l.drop n).getD j 0#64 = l.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A word list split at word `n`, the second part's base named `b`. -/
theorem ra_rsplit (a b : BitVec 64) (ws : List (BitVec 64)) (n : Nat) (hn : n ≤ ws.length)
    (hb : b = a + BitVec.ofNat 64 (8 * n)) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take n) ∗ (b ↦₆₄* ws.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ws]
  rw [WordList.words_append, List.length_take, Nat.min_eq_left hn, hb]

/-- One u32 store at u32 index `i` of the list at word `q` (`movl %ecx, 48(%rax,%r9,4)` with `q = et + 6`). -/
def ra_put (ws : List (BitVec 64)) (q i : Nat) (v : BitVec 32) : List (BitVec 64) :=
  ws.set (q + i / 2) (putW (ws.getD (q + i / 2) 0#64) (4 * (i % 2)) .W32 v)

theorem ra_put_len (ws : List (BitVec 64)) (q i : Nat) (v : BitVec 32) : (ra_put ws q i v).length = ws.length :=
  List.length_set ..

theorem ra_put_other {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} {j : Nat} (h : j ≠ q + i / 2) :
    (ra_put ws q i v).getD j 0 = ws.getD j 0 := by
  unfold ra_put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem ra_put_word {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} (h : q + i / 2 < ws.length) :
    (ra_put ws q i v).getD (q + i / 2) 0 = putW (ws.getD (q + i / 2) 0#64) (4 * (i % 2)) .W32 v := by
  unfold ra_put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem ra_put_same {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} (h : q + i / 2 < ws.length) :
    Env.u32At (ra_put ws q i v) q i = v.toNat := by
  rw [ra_u32, ra_put_word h, ra_fldH, show 32 * (i % 2) = 8 * (4 * (i % 2)) + 0 by omega,
    fld_putW_in _ v (by show 4 * (i % 2) + 4 ≤ 8; omega) (by show 0 + 32 ≤ 32; omega), fld_zero_lo]
  exact Nat.mod_eq_of_lt v.isLt

theorem ra_put_keep {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} (h : q + i / 2 < ws.length) {m : Nat}
    (hm : m ≠ i) : Env.u32At (ra_put ws q i v) q m = Env.u32At ws q m := by
  rw [ra_u32, ra_u32]
  by_cases hmi : m / 2 = i / 2
  · rw [hmi, ra_put_word h, ra_fldH, ra_fldH]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have hm1 : m % 2 = 1 := by omega
      rw [hm1, hi]
      exact fld_putW_above _ v (by show 4 * 0 + 4 ≤ 8; omega) (by show 8 * (4 * 0 + 4) ≤ 32 * 1; omega)
    · have hm0 : m % 2 = 0 := by omega
      rw [hm0, hi]
      exact fld_putW_below _ v (by show 4 * 1 + 4 ≤ 8; omega) (by show 32 * 0 + 32 ≤ 8 * (4 * 1); omega)
  · rw [ra_put_other (by omega)]

theorem ra_put_take {ws : List (BitVec 64)} {o i : Nat} {v : BitVec 32} :
    (ra_put ws (o + 6) i v).take o = ws.take o := List.take_set_of_le (by omega)

theorem ra_drop_put (ws : List (BitVec 64)) (o i : Nat) (v : BitVec 32) :
    (ws.drop o).set (6 + i / 2) (putW (ws.getD (o + (6 + i / 2)) 0#64) (4 * (i % 2)) .W32 v) =
      (ra_put ws (o + 6) i v).drop o := by
  unfold ra_put
  rw [show o + 6 + i / 2 = o + (6 + i / 2) by omega, List.drop_set, ite_cond_eq_false _ _ (by simp), Nat.add_sub_cancel_left]

/-! ## The copy's facts -/

theorem ra_copied_step {bw ws : List (BitVec 64)} {lo o i : Nat} {v : BitVec 32}
    (hc : Copied bw ws lo o i) (hlt : o + 6 + i / 2 < ws.length) (hv : v.toNat = F1.Decl.u32At bw lo i) :
    Copied bw (ra_put ws (o + 6) i v) lo o (i + 1) := by
  intro m hm
  by_cases hmi : m = i
  · subst hmi; rw [ra_put_same hlt, hv]
  · rw [ra_put_keep hlt hmi]; exact hc m (by omega)

theorem ra_copied_pad {bw ws : List (BitVec 64)} {lo o n : Nat} {v : BitVec 32}
    (hc : Copied bw ws lo o n) (hlt : o + 6 + n / 2 < ws.length) : Copied bw (ra_put ws (o + 6) n v) lo o n := by
  intro m hm
  rw [ra_put_keep hlt (by omega)]; exact hc m hm

/-! ## Registers and bytes -/

theorem ra_and1 (b : BitVec 64) : (BitVec.setWidth 8 b &&& 1#8).toNat = b.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (1#8 : BitVec 8).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

theorem ra_even {b : BitVec 64} (h : BitVec.setWidth 8 b &&& 1#8 = 0#8) : b.toNat % 2 = 0 := by
  have := congrArg BitVec.toNat h
  rw [ra_and1] at this
  exact this

theorem ra_odd {b : BitVec 64} (h : (BitVec.setWidth 8 b &&& 1#8 == 0#8) = false) : b.toNat % 2 = 1 := by
  have h' : BitVec.setWidth 8 b &&& 1#8 ≠ 0#8 := by simpa using h
  have : (BitVec.setWidth 8 b &&& 1#8).toNat ≠ 0 := fun e => h' (BitVec.eq_of_toNat_eq e)
  rw [ra_and1] at this
  omega

theorem ra_ne {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro e
  rw [BitVec.eq_of_toNat_eq e] at h
  simp at h

theorem ra_succ {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) : (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem ra_mul4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) : (a * 4#64).toNat = 4 * a.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem ra_rdi (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

/-- The u32 `movl (%rsi,%r9,4), %ecx` reads: the half `i % 2` of BLOCK word `lo + i / 2`. -/
def ra_v (bw : List (BitVec 64)) (lo i : Nat) : BitVec 32 :=
  BitVec.setWidth 32 (bw.getD (lo + i / 2) 0#64 >>> (8 * (4 * (i % 2))))

theorem ra_v_toNat (bw : List (BitVec 64)) (lo i : Nat) : (ra_v bw lo i).toNat = F1.Decl.u32At bw lo i := by
  rw [ra_v, toNat_shr_setWidth, ra_du32, show 8 * (4 * (i % 2)) = 32 * (i % 2) by omega]
  rfl

/-! ## The frame at the tail jump -/

/-! ## The post -/

/-! ## The CREC of `Quot` (k = 0) -/

theorem ra_cv_ind (cv : CValH) (caps : IndCapsH) : (CInfoH.indInfo cv caps).cv = cv := rfl

theorem ra_kindAt_ind (ws : List (BitVec 64)) (lim o : Nat) (cv : CValH) :
    KindAt ws lim o (.indInfo cv quotCapsH) ↔ Store.fld (ws.getD o 0) 0 8 = 4 ∧
      Store.fld (ws.getD o 0) 16 1 = 0 ∧ Store.fld (ws.getD o 0) 17 1 = 0 ∧ Store.fld (ws.getD o 0) 18 1 = 0 ∧
      Store.fld (ws.getD (o + 3) 0) 0 32 = 0 ∧ Store.fld (ws.getD (o + 3) 0) 32 32 = 0 ∧
      ListAt ws lim (Store.fld (ws.getD (o + 4) 0) 0 32) [] ∧
      ListAt ws lim (Store.fld (ws.getD (o + 4) 0) 32 32) [] := Iff.rfl

theorem ra_pk_b16 {b : Nat} (hb : b < 2 ^ 32) : Store.fld (pack 4 b) 16 1 = 0 := by
  rw [ra_fld, pack_toNat (by decide) hb]; simp only [Nat.reducePow] at *; omega

theorem ra_pk_b17 {b : Nat} (hb : b < 2 ^ 32) : Store.fld (pack 4 b) 17 1 = 0 := by
  rw [ra_fld, pack_toNat (by decide) hb]; simp only [Nat.reducePow] at *; omega

theorem ra_pk_b18 {b : Nat} (hb : b < 2 ^ 32) : Store.fld (pack 4 b) 18 1 = 0 := by
  rw [ra_fld, pack_toNat (by decide) hb]; simp only [Nat.reducePow] at *; omega

/-- `TypeWords` holds after stores that keep its words (all but the list's words `o + 6 ..`). -/
theorem ra_tw_keep {ws ws' : List (BitVec 64)} {o p name ty : Nat}
    (h : TypeWords ws o p name ty)
    (hk : ∀ q, (q < o + 6 ∨ o + 6 + (p + 2) / 2 ≤ q) → ws'.getD q 0 = ws.getD q 0) :
    TypeWords ws' o p name ty := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hk o (by omega)]; exact h0, by rw [hk (o + 1) (by omega)]; exact h1,
    by rw [hk (o + 2) (by omega)]; exact h2, by rw [hk (o + 3) (by omega)]; exact h3,
    by rw [hk (o + 4) (by omega)]; exact h4, by rw [hk (o + 5) (by omega)]; exact h5,
    by rw [hk (o + 6 + (p + 2) / 2) (by omega)]; exact h6,
    by rw [hk (o + 6 + (p + 2) / 2 + 1) (by omega)]; exact h7⟩

theorem ra_crec {ws bw : List (BitVec 64)} {o p lo top : Nat} {cv : CValH}
    (htw : TypeWords ws o p cv.name cv.type) (hcop : Copied bw ws lo o (p + 1))
    (hlps : F1.Decl.LpsAt bw top lo cv.lps) (hp : cv.lps.length = p)
    (hname : cv.name < 2 ^ 32) (hty32 : cv.type < 2 ^ 32) (ho : 1 ≤ o)
    (hlim : o + 6 + (p + 2) / 2 + 2 ≤ 2 ^ 32) :
    CRecOK ws (o + 6 + (p + 2) / 2 + 2) o (.indInfo cv quotCapsH) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := htw
  obtain ⟨-, hl0, hli⟩ := hlps
  have e1 : Store.fld (ws.getD (o + 1) 0) 32 32 = o + 6 := by rw [h1]; exact ra_pk_hi hname (by omega)
  have e4l : Store.fld (ws.getD (o + 4) 0) 0 32 = o + 6 + (p + 2) / 2 := by
    rw [h4]; exact ra_pk_lo (by omega) (by omega)
  have e4h : Store.fld (ws.getD (o + 4) 0) 32 32 = o + 6 + (p + 2) / 2 + 1 := by
    rw [h4]; exact ra_pk_hi (by omega) (by omega)
  rw [ra_crecOK, ra_cv_ind, e1, ra_kindAt_ind, e4l, e4h]
  refine ⟨by omega, by rw [h1]; exact ra_pk_lo (b := o + 6) hname (by omega), ?_,
    by rw [h2]; exact ra_ofNat_lo hty32, by rw [h0]; exact ra_pk_kind (by decide) (by omega),
    by rw [h0]; exact ra_pk_b16 (by omega), by rw [h0]; exact ra_pk_b17 (by omega),
    by rw [h0]; exact ra_pk_b18 (by omega), by rw [h3]; rfl, by rw [h3]; rfl, ?_, ?_⟩
  · rw [ra_listAt]
    refine ⟨by rw [hp]; omega, by rw [hcop 0 (by omega)]; exact hl0, fun i hi => ?_⟩
    rw [hcop (i + 1) (by omega)]; exact hli i hi
  · rw [ra_listAt]
    refine ⟨by simp only [List.length_nil]; omega, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    rw [ra_u32, Nat.zero_div, Nat.add_zero, h6]; rfl
  · rw [ra_listAt]
    refine ⟨by simp only [List.length_nil]; omega, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    rw [ra_u32, Nat.zero_div, Nat.add_zero, h7]; rfl

theorem ra_laid {ws : List (BitVec 64)} {o name ty : Nat} {cv : CValH}
    (htw : TypeWords ws o cv.lps.length name ty) (hname : name < 2 ^ 32) (ho : 1 ≤ o)
    (hlim : o + 6 + (cv.lps.length + 2) / 2 + 2 ≤ 2 ^ 32) :
    Laid.LaidOut ws o (.indInfo cv quotCapsH) := by
  obtain ⟨h0, h1, -, -, h4, h5, -, -⟩ := htw
  have hlw : Env.listWords cv.lps.length = (cv.lps.length + 2) / 2 := rfl
  have hlwa : Env.listWords quotCapsH.all.length = 1 := rfl
  have hlwc : Env.listWords quotCapsH.ctors.length = 1 := rfl
  have hsz : crecSize ws o = (cv.lps.length + 2) / 2 + 2 + 6 := by
    rw [ra_crecSize, h0]; exact ra_pk_hi (by decide) (by omega)
  have e1 : Store.fld (ws.getD (o + 1) 0) 32 32 = o + 6 := by rw [h1]; exact ra_pk_hi hname (by omega)
  have e4l : Store.fld (ws.getD (o + 4) 0) 0 32 = o + 6 + (cv.lps.length + 2) / 2 := by
    rw [h4]; exact ra_pk_lo (by omega) (by omega)
  have e4h : Store.fld (ws.getD (o + 4) 0) 32 32 = o + 6 + (cv.lps.length + 2) / 2 + 1 := by
    rw [h4]; exact ra_pk_hi (by omega) (by omega)
  have hc5 : c5Of ws o = 0 := by rw [ra_c5Of, h5]; rfl
  have hk4 : Store.fld (ws.getD o 0) 0 8 = 4 := by rw [h0]; exact ra_pk_kind (by decide) (by omega)
  have hk6 : Env.kindOf ws o ≠ 6 := by rw [show Env.kindOf ws o = 4 from hk4]; decide
  refine ⟨⟨by rw [hsz]; omega, ?_, ⟨?_, ?_, fun h => absurd hc5 h⟩, ?_⟩,
    Laid.fireAtW_of_kind hk6, Laid.fireNamed_of_kind hk6⟩
  · show Laid.InTile ws o (Store.fld (ws.getD (o + 1) 0) 32 32) (Env.listWords cv.lps.length)
    exact Or.inr (Or.inr ⟨Nat.le_of_eq e1.symm, by rw [e1, hlw, hsz]; omega⟩)
  · show Laid.InTile ws o (Store.fld (ws.getD (o + 4) 0) 0 32) (Env.listWords quotCapsH.all.length)
    exact Or.inr (Or.inr ⟨by rw [e4l]; omega, by rw [e4l, hlwa, hsz]; omega⟩)
  · show Laid.InTile ws o (Store.fld (ws.getD (o + 4) 0) 32 32) (Env.listWords quotCapsH.ctors.length)
    exact Or.inr (Or.inr ⟨by rw [e4h]; omega, by rw [e4h, hlwc, hsz]; omega⟩)
  · have apartLe : ∀ {a b : Laid.TRun}, a.p + a.n ≤ b.p → Laid.RunsApart a b := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have apartB0 : ∀ {a b : Laid.TRun}, b.p = 0 → Laid.RunsApart a b := fun h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons (fun b hb => by cases hb) List.Pairwise.nil)))
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · refine apartLe ?_
        show Store.fld (ws.getD (o + 1) 0) 32 32 + Env.listWords cv.lps.length ≤
          Store.fld (ws.getD (o + 4) 0) 0 32
        exact Nat.le_of_eq (by rw [e1, hlw, e4l])
      rcases List.mem_cons.1 hb with rfl | hb
      · refine apartLe ?_
        show Store.fld (ws.getD (o + 1) 0) 32 32 + Env.listWords cv.lps.length ≤
          Store.fld (ws.getD (o + 4) 0) 32 32
        rw [e1, hlw, e4h]; omega
      rcases List.mem_cons.1 hb with rfl | hb
      · exact apartB0 hc5
      cases hb
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · refine apartLe ?_
        show Store.fld (ws.getD (o + 4) 0) 0 32 + Env.listWords quotCapsH.all.length ≤
          Store.fld (ws.getD (o + 4) 0) 32 32
        exact Nat.le_of_eq (by rw [e4l, hlwa, e4h])
      rcases List.mem_cons.1 hb with rfl | hb
      · exact apartB0 hc5
      cases hb
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact apartB0 hc5
      cases hb

variable [XHost]

end ConLecheX86.Prove.Env.InstallQuot

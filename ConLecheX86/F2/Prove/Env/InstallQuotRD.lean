import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.F1.ValBase
import ConLecheX86.Prove.Store.MakerTail
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Roots.SetNW
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.InstallQuotLem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot
open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.Env.InstallQuot (D topAddr Copied RecWords envWith thm0_of_crec rz_of_rec words_region)

open_if_ns ConLecheX86.Prove.Env.QuotAt

/-! ## Local views of other modules' definitions (by `rfl`) -/

theorem rd_fld (w : BitVec 64) (lo n : Nat) : Store.fld w lo n = w.toNat / 2 ^ lo % 2 ^ n := rfl
theorem rd_fldH (w : BitVec 64) (lo n : Nat) : Store.fld w lo n = Heap.fld w.toNat lo n := rfl
theorem rd_u32 (ws : List (BitVec 64)) (p m : Nat) :
    Env.u32At ws p m = Store.fld (ws.getD (p + m / 2) 0) (32 * (m % 2)) 32 := rfl
theorem rd_du32 (ws : List (BitVec 64)) (o j : Nat) :
    F1.Decl.u32At ws o j = (ws.getD (o + j / 2) 0#64).toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32 := rfl
theorem rd_listAt (ws : List (BitVec 64)) (lim p : Nat) (hs : List Nat) :
    ListAt ws lim p hs ↔ p + (hs.length + 2) / 2 ≤ lim ∧ Env.u32At ws p 0 = hs.length ∧
      ∀ i (hi : i < hs.length), Env.u32At ws p (i + 1) = hs[i] := Iff.rfl
theorem rd_fireAt (ws : List (BitVec 64)) (lim f : Nat) (lvls : List Nat) :
    FireAt ws lim f (.levels lvls) ↔ 0 < f ∧ f + 1 + (lvls.length + 1) / 2 ≤ lim ∧
      Store.fld (ws.getD f 0) 0 8 = 2 ∧ Store.fld (ws.getD f 0) 32 32 = lvls.length ∧
      ∀ i (hi : i < lvls.length), Env.u32At ws (f + 1) i = lvls[i] := Iff.rfl
theorem rd_ruleAt (ws : List (BitVec 64)) (lim r : Nat) (rl : RecRuleH) :
    RuleAt ws lim r rl ↔ r + 2 ≤ lim ∧ Store.fld (ws.getD r 0) 0 32 = rl.ctor ∧
      Store.fld (ws.getD r 0) 32 32 = rl.nfields ∧ Store.fld (ws.getD (r + 1) 0) 0 32 = rl.rhs ∧
      FireAt ws lim (Store.fld (ws.getD (r + 1) 0) 32 32) rl.fire := Iff.rfl
theorem rd_kindAt (ws : List (BitVec 64)) (lim o : Nat) (cv : CValH) (mI rP : Nat) (isK : Bool)
    (rules : List RecRuleH) :
    KindAt ws lim o (.recInfo cv mI rP isK rules) ↔ Store.fld (ws.getD o 0) 0 8 = 6 ∧
      Store.fld (ws.getD o 0) 8 1 = isK.toNat ∧
      Store.fld (ws.getD (o + 3) 0) 0 32 = mI ∧ Store.fld (ws.getD (o + 3) 0) 32 32 = rP ∧
      Store.fld (ws.getD (o + 4) 0) 0 32 = rules.length ∧
      ∀ i (hi : i < rules.length), RuleAt ws lim (Store.fld (ws.getD (o + 4) 0) 32 32 + 2 * i) rules[i] :=
  Iff.rfl
theorem rd_crecOK (ws : List (BitVec 64)) (lim o : Nat) (c : CInfoH) :
    CRecOK ws lim o c ↔ o + 6 ≤ lim ∧ Store.fld (ws.getD (o + 1) 0) 0 32 = c.cv.name ∧
      ListAt ws lim (Store.fld (ws.getD (o + 1) 0) 32 32) c.cv.lps ∧
      Store.fld (ws.getD (o + 2) 0) 0 32 = c.cv.type ∧ KindAt ws lim o c := Iff.rfl
theorem rd_cv_rec (cv : CValH) (a b : Nat) (k : Bool) (rs : List RecRuleH) :
    (CInfoH.recInfo cv a b k rs).cv = cv := rfl
theorem rd_crecSize (ws : List (BitVec 64)) (o : Nat) : crecSize ws o = Store.fld (ws.getD o 0) 32 32 := rfl
theorem rd_c5Of (ws : List (BitVec 64)) (o : Nat) : c5Of ws o = Store.fld (ws.getD (o + 5) 0) 0 32 := rfl
theorem rd_recCI (k : QuotKind) (cv : CValH) (qmk lp r : Handle) :
    recCI k cv qmk lp r = .recInfo cv (recN k) (recN k) false [⟨qmk, 1, .levels [lp], r⟩] := rfl

/-! ## Words -/

theorem rd_pk_lo {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Store.fld (pack a b) 0 32 = a := by
  rw [rd_fld, pack_toNat ha hb]; simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at *; lia

theorem rd_pk_hi {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Store.fld (pack a b) 32 32 = b := by
  rw [rd_fld, pack_toNat ha hb]; simp only [Nat.reducePow] at *; lia

theorem rd_pk_kind {a b : Nat} (ha : a < 256) (hb : b < 2 ^ 32) : Store.fld (pack a b) 0 8 = a := by
  rw [rd_fld, pack_toNat (by lia) hb]; simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at *; lia

theorem rd_pk_bit8 {b : Nat} (hb : b < 2 ^ 32) : Store.fld (pack 6 b) 8 1 = 0 := by
  rw [rd_fld, pack_toNat (by decide) hb]; simp only [Nat.reducePow] at *; lia

theorem rd_ofNat_lo {a : Nat} (ha : a < 2 ^ 32) : Store.fld (BitVec.ofNat 64 a) 0 32 = a := by
  rw [rd_fld, BitVec.toNat_ofNat]; simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at *; lia

/-! ## Lists -/

theorem rd_getD_drop (l : List (BitVec 64)) (n j : Nat) : (l.drop n).getD j 0#64 = l.getD (n + j) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A word list split at word `n`, the second part's base named `b`. -/
theorem rd_split (a b : BitVec 64) (ws : List (BitVec 64)) (n : Nat) (hn : n ≤ ws.length)
    (hb : b = a + BitVec.ofNat 64 (8 * n)) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take n) ∗ (b ↦₆₄* ws.drop n) := by
  conv => lhs; rw [← List.take_append_drop n ws]
  rw [WordList.words_append, List.length_take, Nat.min_eq_left hn, hb]

/-- One u32 store at u32 index `i` of the list at word `q` (`movl %ecx, 48(%rax,%r9,4)` with `q = et + 6`). -/
def rd_put (ws : List (BitVec 64)) (q i : Nat) (v : BitVec 32) : List (BitVec 64) :=
  ws.set (q + i / 2) (putW (ws.getD (q + i / 2) 0#64) (4 * (i % 2)) .W32 v)

theorem rd_put_len (ws : List (BitVec 64)) (q i : Nat) (v : BitVec 32) : (rd_put ws q i v).length = ws.length :=
  List.length_set ..

theorem rd_put_other {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} {j : Nat} (h : j ≠ q + i / 2) :
    (rd_put ws q i v).getD j 0 = ws.getD j 0 := by
  unfold rd_put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem rd_put_word {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} (h : q + i / 2 < ws.length) :
    (rd_put ws q i v).getD (q + i / 2) 0 = putW (ws.getD (q + i / 2) 0#64) (4 * (i % 2)) .W32 v := by
  unfold rd_put
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem rd_put_same {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} (h : q + i / 2 < ws.length) :
    Env.u32At (rd_put ws q i v) q i = v.toNat := by
  rw [rd_u32, rd_put_word h, rd_fldH, show 32 * (i % 2) = 8 * (4 * (i % 2)) + 0 by lia,
    fld_putW_in _ v (by show 4 * (i % 2) + 4 ≤ 8; lia) (by show 0 + 32 ≤ 32; lia), fld_zero_lo]
  exact Nat.mod_eq_of_lt v.isLt

theorem rd_put_keep {ws : List (BitVec 64)} {q i : Nat} {v : BitVec 32} (h : q + i / 2 < ws.length) {m : Nat}
    (hm : m ≠ i) : Env.u32At (rd_put ws q i v) q m = Env.u32At ws q m := by
  rw [rd_u32, rd_u32]
  by_cases hmi : m / 2 = i / 2
  · rw [hmi, rd_put_word h, rd_fldH, rd_fldH]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have hm1 : m % 2 = 1 := by lia
      rw [hm1, hi]
      exact fld_putW_above _ v (by show 4 * 0 + 4 ≤ 8; lia) (by show 8 * (4 * 0 + 4) ≤ 32 * 1; lia)
    · have hm0 : m % 2 = 0 := by lia
      rw [hm0, hi]
      exact fld_putW_below _ v (by show 4 * 1 + 4 ≤ 8; lia) (by show 32 * 0 + 32 ≤ 8 * (4 * 1); lia)
  · rw [rd_put_other (by lia)]

theorem rd_put_take {ws : List (BitVec 64)} {o i : Nat} {v : BitVec 32} :
    (rd_put ws (o + 6) i v).take o = ws.take o := List.take_set_of_le (by lia)

theorem rd_drop_put (ws : List (BitVec 64)) (o i : Nat) (v : BitVec 32) :
    (ws.drop o).set (6 + i / 2) (putW (ws.getD (o + (6 + i / 2)) 0#64) (4 * (i % 2)) .W32 v) =
      (rd_put ws (o + 6) i v).drop o := by
  unfold rd_put
  rw [show o + 6 + i / 2 = o + (6 + i / 2) by lia, List.drop_set, ite_cond_eq_false _ _ (by simp), Nat.add_sub_cancel_left]

/-! ## The copy's facts -/

theorem rd_copied_step {bw ws : List (BitVec 64)} {lo o i : Nat} {v : BitVec 32}
    (hc : Copied bw ws lo o i) (hlt : o + 6 + i / 2 < ws.length) (hv : v.toNat = F1.Decl.u32At bw lo i) :
    Copied bw (rd_put ws (o + 6) i v) lo o (i + 1) := by
  intro m hm
  by_cases hmi : m = i
  · subst hmi; rw [rd_put_same hlt, hv]
  · rw [rd_put_keep hlt hmi]; exact hc m (by lia)

theorem rd_copied_pad {bw ws : List (BitVec 64)} {lo o n : Nat} {v : BitVec 32}
    (hc : Copied bw ws lo o n) (hlt : o + 6 + n / 2 < ws.length) : Copied bw (rd_put ws (o + 6) n v) lo o n := by
  intro m hm
  rw [rd_put_keep hlt (by lia)]; exact hc m hm

theorem rd_recWords_keep {ws ws' : List (BitVec 64)} {o p name ty n qmk rhs lp : Nat}
    (h : RecWords ws o p name ty n qmk rhs lp)
    (hk : ∀ q, (q < o + 6 ∨ o + 6 + (p + 2) / 2 ≤ q) → ws'.getD q 0 = ws.getD q 0) :
    RecWords ws' o p name ty n qmk rhs lp := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨by rw [hk o (by lia)]; exact h0, by rw [hk (o + 1) (by lia)]; exact h1,
    by rw [hk (o + 2) (by lia)]; exact h2, by rw [hk (o + 3) (by lia)]; exact h3,
    by rw [hk (o + 4) (by lia)]; exact h4, by rw [hk (o + 5) (by lia)]; exact h5,
    by rw [hk (o + 6 + (p + 2) / 2) (by lia)]; exact h6,
    by rw [hk (o + 6 + (p + 2) / 2 + 1) (by lia)]; exact h7,
    by rw [hk (o + 6 + (p + 2) / 2 + 2) (by lia)]; exact h8,
    by rw [hk (o + 6 + (p + 2) / 2 + 3) (by lia)]; exact h9⟩

theorem rd_crec {ws bw : List (BitVec 64)} {o p ty n qmk rhs lp lo top : Nat} {cv : CValH}
    (hrw : RecWords ws o p cv.name ty n qmk rhs lp) (hcop : Copied bw ws lo o (p + 1))
    (hlps : F1.Decl.LpsAt bw top lo cv.lps) (hp : cv.lps.length = p) (hty : cv.type = ty)
    (hname : cv.name < 2 ^ 32) (hty32 : ty < 2 ^ 32) (hn : n < 2 ^ 32) (hq : qmk < 2 ^ 32)
    (hrhs : rhs < 2 ^ 32) (hlp : lp < 2 ^ 32) (ho : 1 ≤ o) (hlim : o + 6 + (p + 2) / 2 + 4 ≤ 2 ^ 32) :
    CRecOK ws (o + 6 + (p + 2) / 2 + 4) o (.recInfo cv n n false [⟨qmk, 1, .levels [lp], rhs⟩]) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hrw
  obtain ⟨-, hl0, hli⟩ := hlps
  have e1 : Store.fld (ws.getD (o + 1) 0) 32 32 = o + 6 := by rw [h1]; exact rd_pk_hi hname (by lia)
  have e4 : Store.fld (ws.getD (o + 4) 0) 32 32 = o + 6 + (p + 2) / 2 := by
    rw [h4]; exact rd_pk_hi (by lia) (by lia)
  have e7 : Store.fld (ws.getD (o + 6 + (p + 2) / 2 + 1) 0) 32 32 = o + 6 + (p + 2) / 2 + 2 := by
    rw [h7]; exact rd_pk_hi hrhs (by lia)
  rw [rd_crecOK, rd_cv_rec, e1, rd_kindAt, e4]
  refine ⟨by lia, by rw [h1]; exact rd_pk_lo (b := o + 6) hname (by lia), ?_,
    by rw [h2, hty]; exact rd_ofNat_lo hty32,
    by rw [h0]; exact rd_pk_kind (by decide) (by lia), by rw [h0]; exact rd_pk_bit8 (by lia),
    by rw [h3]; exact rd_pk_lo hn hn, by rw [h3]; exact rd_pk_hi hn hn,
    by rw [h4]; exact rd_pk_lo (by decide) (by lia), ?_⟩
  · rw [rd_listAt]
    refine ⟨by rw [hp]; lia, by rw [hcop 0 (by lia)]; exact hl0, fun i hi => ?_⟩
    rw [hcop (i + 1) (by lia)]; exact hli i hi
  · intro i hi
    have hi0 : i = 0 := by simp only [List.length_singleton] at hi; lia
    subst hi0
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero]
    rw [rd_ruleAt, e7, rd_fireAt]
    refine ⟨by lia, by rw [h6]; exact rd_pk_lo hq (by decide), by rw [h6]; exact rd_pk_hi hq (by decide),
      by rw [h7]; exact rd_pk_lo hrhs (by lia), by lia, by simp only [List.length_singleton]; lia,
      by rw [h8]; exact rd_pk_kind (by decide) (by decide), by rw [h8]; exact rd_pk_hi (by decide) (by decide),
      fun j hj => ?_⟩
    have hj0 : j = 0 := by simp only [List.length_singleton] at hj; lia
    subst hj0
    rw [rd_u32, List.getElem_cons_zero, show o + 6 + (p + 2) / 2 + 2 + 1 + 0 / 2 = o + 6 + (p + 2) / 2 + 3 by lia,
      h9]
    exact rd_ofNat_lo hlp

/-! ## Registers and bytes -/

theorem rd_and1 (b : BitVec 64) : (BitVec.setWidth 8 b &&& 1#8).toNat = b.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (1#8 : BitVec 8).toNat = 1 from rfl, Nat.and_one_is_mod]
  lia

theorem rd_even {b : BitVec 64} (h : BitVec.setWidth 8 b &&& 1#8 = 0#8) : b.toNat % 2 = 0 := by
  have := congrArg BitVec.toNat h
  rw [rd_and1] at this
  exact this

theorem rd_odd {b : BitVec 64} (h : (BitVec.setWidth 8 b &&& 1#8 == 0#8) = false) : b.toNat % 2 = 1 := by
  have h' : BitVec.setWidth 8 b &&& 1#8 ≠ 0#8 := by simpa using h
  have : (BitVec.setWidth 8 b &&& 1#8).toNat ≠ 0 := fun e => h' (BitVec.eq_of_toNat_eq e)
  rw [rd_and1] at this
  lia

theorem rd_ne {a b : BitVec 64} (h : (a == b) = false) : a.toNat ≠ b.toNat := by
  intro e
  rw [BitVec.eq_of_toNat_eq e] at h
  simp at h

theorem rd_succ {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) : (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

theorem rd_mul4 {a : BitVec 64} (h : 4 * a.toNat < 2 ^ 64) : (a * 4#64).toNat = 4 * a.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

theorem rd_rdi (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  lia

/-- The u32 `movl (%rsi,%r9,4), %ecx` reads: the half `i % 2` of BLOCK word `lo + i / 2`. -/
def rd_v (bw : List (BitVec 64)) (lo i : Nat) : BitVec 32 :=
  BitVec.setWidth 32 (bw.getD (lo + i / 2) 0#64 >>> (8 * (4 * (i % 2))))

theorem rd_v_toNat (bw : List (BitVec 64)) (lo i : Nat) : (rd_v bw lo i).toNat = F1.Decl.u32At bw lo i := by
  rw [rd_v, toNat_shr_setWidth, rd_du32, show 8 * (4 * (i % 2)) = 32 * (i % 2) by lia]
  rfl

/-! ## Names in the arena -/

theorem rd_node_of_viewN {st : Store} {h : Handle} {v : NodeN} (hv : st.viewN? h = some v) :
    st.node? h = some (.n v) := by
  unfold Store.viewN? at hv
  split at hv
  · rename_i w hw
    simp only [Option.some.injEq] at hv
    subst hv
    exact hw
  · simp at hv

theorem rd_decodeN_node {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have := ConLecheX86.Link.decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, rd_node_of_viewN this⟩
  | str p x => obtain ⟨ph, xh, hv, -⟩ := this; exact ⟨_, rd_node_of_viewN hv⟩
  | num p k => obtain ⟨ph, hv, -⟩ := this; exact ⟨_, rd_node_of_viewN hv⟩

/-! ## The stack at the tail jump -/

/-- The grant of 96 bytes below the entry `rsp` (`r + 88`, `r` the loop's `rsp`): the call slot, the seven slots,
the four pushed words. -/
theorem rd_grant (r : BitVec 64) :
    memRegion (r + 88#64 - BitVec.ofNat 64 96) 96 =
      memRegion (r - 8#64) 8 ∗ (memRegion r 56 ∗ (memRegion (r + 56#64) 8 ∗ (memRegion (r + 64#64) 8 ∗
        (memRegion (r + 72#64) 8 ∗ memRegion (r + 80#64) 8)))) := by
  have e0 : r + 88#64 - BitVec.ofNat 64 96 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  calc memRegion (r + 88#64 - BitVec.ofNat 64 96) 96
      = memRegion (r - 8#64) (8 + 88) := by rw [e0]
    _ = memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 + BitVec.ofNat 64 8) (56 + 32) :=
        memRegion_split _ 8 88 (by decide)
    _ = memRegion (r - 8#64) 8 ∗ memRegion r (56 + 32) := by
        rw [show r - 8#64 + BitVec.ofNat 64 8 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    _ = memRegion (r - 8#64) 8 ∗ (memRegion r 56 ∗ memRegion (r + 56#64) (8 + 24)) := by
        rw [memRegion_split r 56 32 (by decide)]
    _ = memRegion (r - 8#64) 8 ∗ (memRegion r 56 ∗ (memRegion (r + 56#64) 8 ∗ memRegion (r + 64#64) (8 + 16))) := by
        rw [memRegion_split (r + 56#64) 8 24 (by decide), show r + 56#64 + BitVec.ofNat 64 8 = r + 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    _ = memRegion (r - 8#64) 8 ∗ (memRegion r 56 ∗ (memRegion (r + 56#64) 8 ∗ (memRegion (r + 64#64) 8 ∗
          memRegion (r + 72#64) (8 + 8)))) := by
        rw [memRegion_split (r + 64#64) 8 16 (by decide), show r + 64#64 + BitVec.ofNat 64 8 = r + 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    _ = _ := by
        rw [memRegion_split (r + 72#64) 8 8 (by decide), show r + 72#64 + BitVec.ofNat 64 8 = r + 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem rd_stack (r : BitVec 64) {sl : List (BitVec 64)} (hsl : sl.length = 7) (a b c d : BitVec 64) (F : SepProp) :
    ((r + 80#64) ↦₆₄ a) ∗ ((r + 72#64) ↦₆₄ b) ∗ ((r + 64#64) ↦₆₄ c) ∗ ((r + 56#64) ↦₆₄ d) ∗ (r ↦₆₄* sl) ∗
      memRegion (r - 8#64) 8 ∗ F ⊢ memRegion (r + 88#64 - BitVec.ofNat 64 96) 96 ∗ F := by
  have hw : (r ↦₆₄* sl) ⊢ memRegion r 56 := by
    have := words_region r sl (by rw [hsl]; decide)
    rw [hsl] at this
    exact this
  rw [rd_grant r]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono hw (entails_refl _)))))) ?_
  xent

/-- The frame handed to `env_lit_res`: the store's cells but its arena, the other tables, ENV, DECL, the
caller's frame. -/
def rd_frame (V : Tables2) (x : Args V) (S : BitVec 64) (img : StoreImg2) (vi : V.Img) (e : EnvImg) (R : SepProp) :
    SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗ HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi ∗ V.cells S vi ∗ EnvCells S e ∗ F1.Decl.DeclCells S x.d ∗ R

/-! ## The post -/

/-- `QPost` from its witnesses and the cells. -/
theorem rd_qpost {V : Tables2} {x : Args V} {B S : BitVec 64} (c : CInfoH) (st1 : Store) (img1 : StoreImg2)
    (vi1 : V.Img) (img2 : StoreImg2) (e2 : EnvImg)
    (hp : quotAtHF2 x.st x.q x.cv = some (c, st1) ∧ StoreImgOK2 st1 img1 ∧ V.ok st1 img1 vi1 ∧ V.acc S vi1 ∧
      Grow2 x.img img1 ∧ x.E.declared st1 c.cv.name = false ∧ EnvRep st1 (EnvV.ofT x.E x.wk) img1 x.e)
    (hpush : PushOK img1 x.e c img2 e2) :
    (V.cells S vi1 ∗ F1.Decl.DeclCells S x.d ∗ (StoreCells2 B S img2 ∗ EnvCells S e2 ∗
      ((S + 704#64) ↦₆₄ ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr img2.us x.hs c.cv.name) ∗
        X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs)) ⊢ QPost V x B S := by
  unfold QPost
  refine entails_trans ?_ (sepExists_intro c)
  refine entails_trans ?_ (sepExists_intro st1)
  refine entails_trans ?_ (sepExists_intro img1)
  refine entails_trans ?_ (sepExists_intro vi1)
  refine entails_trans ?_ (pure_intro hp)
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold installPostL
  refine entails_trans ?_ (sepExists_intro img2)
  refine entails_trans ?_ (sepExists_intro e2)
  exact pure_intro hpush

theorem rd_laidOut (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) :
    Laid.LaidOut ws o c ↔ Laid.TailsIn ws o c ∧ Laid.FireAtW ws o ∧ Laid.FireNamed ws o := Iff.rfl

theorem rd_fireWalked (ws : List (BitVec 64)) (o : Nat) :
    Laid.FireWalked ws o ↔
      Store.fld (ws.getD (o + 4) 0) 32 32 ≠ 0 ∧ Laid.fireBase ws o < o + crecSize ws o := Iff.rfl

theorem rd_fireNamed (ws : List (BitVec 64)) (o : Nat) :
    Laid.FireNamed ws o ↔ (kindOf ws o = 6 → Laid.FireWalked ws o →
      ¬ (Store.fld (ws.getD (Laid.fireBase ws o) 0) 0 8 = 1 ∨
          Store.fld (ws.getD (Laid.fireBase ws o) 0) 0 8 = 2) ∨
      (∃ i, i < (Laid.rulesExtent ws o).2 / 2 ∧
        Store.fld (ws.getD ((Laid.rulesExtent ws o).1 + 2 * i + 1) 0) 32 32 = Laid.fireBase ws o) ∨
      (Laid.rulesExtent ws o).2 = 0) := Iff.rfl

theorem rd_tailsIn (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) :
    Laid.TailsIn ws o c ↔ 6 ≤ crecSize ws o ∧
      Laid.InTile ws o (Store.fld (ws.getD (o + 1) 0) 32 32) (listWords c.cv.lps.length) ∧
      Laid.KTails ws o c ∧ Laid.TailsApart ws o c := Iff.rfl

theorem rd_inTile (ws : List (BitVec 64)) (o p n : Nat) :
    Laid.InTile ws o p n ↔ n = 0 ∨ (p = 0 ∧ n ≤ 1) ∨ (o + 6 ≤ p ∧ p + n ≤ o + crecSize ws o) := Iff.rfl

theorem rd_listWords (len : Nat) : listWords len = (len + 2) / 2 := rfl

theorem rd_fireBase (ws : List (BitVec 64)) (o : Nat) :
    Laid.fireBase ws o =
      Store.fld (ws.getD (o + 4) 0) 32 32 + 2 * Store.fld (ws.getD (o + 4) 0) 0 32 := rfl

theorem rd_fireExtent_fst (ws : List (BitVec 64)) (o : Nat) :
    (Laid.fireExtent ws o).1 = Laid.fireBase ws o := rfl

theorem rd_fireKind (ws : List (BitVec 64)) (o : Nat) :
    Laid.fireKind ws o = Store.fld (ws.getD (Laid.fireBase ws o) 0) 0 8 := rfl

theorem rd_fireLv (ws : List (BitVec 64)) (o : Nat) :
    Laid.fireLv ws o = Store.fld (ws.getD (Laid.fireBase ws o) 0) 32 32 := rfl

theorem rd_rulesExtent_fst (ws : List (BitVec 64)) (o : Nat) :
    (Laid.rulesExtent ws o).1 = Store.fld (ws.getD (o + 4) 0) 32 32 := rfl

theorem rd_rulesExtent_snd (ws : List (BitVec 64)) (o : Nat) :
    (Laid.rulesExtent ws o).2 = 2 * Store.fld (ws.getD (o + 4) 0) 0 32 := rfl

theorem rd_fireWords_levels (lv : List Handle) :
    Laid.fireWords (.levels lv) = 1 + (lv.length + 1) / 2 := rfl

theorem rd_ktails_rec (ws : List (BitVec 64)) (o : Nat) (cv : CValH) (a b : Nat) (k : Bool)
    (rules : List RecRuleH) :
    Laid.KTails ws o (.recInfo cv a b k rules) ↔
      Laid.InTile ws o (Store.fld (ws.getD (o + 4) 0) 32 32) (2 * rules.length) ∧
      (∀ i (hi : i < rules.length),
        Laid.InTile ws o
          (Store.fld (ws.getD (Store.fld (ws.getD (o + 4) 0) 32 32 + 2 * i + 1) 0) 32 32)
          (Laid.fireWords rules[i].fire)) ∧
      (Laid.FireWalked ws o → Laid.InTile ws o (Laid.fireExtent ws o).1 (Laid.fireExtent ws o).2) ∧
      (Store.fld (ws.getD (o + 4) 0) 32 32 ≠ 0 →
        Store.fld (ws.getD (o + 4) 0) 32 32 ≤ o + crecSize ws o) := Iff.rfl

theorem rd_tailRuns_rec (ws : List (BitVec 64)) (o : Nat) (cv : CValH) (a b : Nat) (k : Bool)
    (rules : List RecRuleH) :
    Laid.tailRuns ws o (.recInfo cv a b k rules) =
      [Laid.listRun (Store.fld (ws.getD (o + 1) 0) 32 32) cv.lps.length,
        ⟨Store.fld (ws.getD (o + 4) 0) 32 32, 2 * rules.length, decide (rules.length ≠ 0)⟩,
        if Laid.FireWalked ws o then ⟨(Laid.fireExtent ws o).1, (Laid.fireExtent ws o).2, true⟩
        else ⟨0, 0, false⟩] := rfl

theorem rd_tailsApart (ws : List (BitVec 64)) (o : Nat) (c : CInfoH) :
    Laid.TailsApart ws o c ↔ (Laid.tailRuns ws o c).Pairwise Laid.RunsApart := Iff.rfl

theorem rd_runsApart (x y : Laid.TRun) :
    Laid.RunsApart x y ↔ (x.w = false ∧ y.w = false) ∨ x.n = 0 ∨ y.n = 0 ∨ x.p = 0 ∨ y.p = 0 ∨
      x.p + x.n ≤ y.p ∨ y.p + y.n ≤ x.p := Iff.rfl

/-! ## The recursor's record -/

theorem rd_fire_named_wit {ws : List (BitVec 64)} {o p ty n qmk rhs lp : Nat} {cv : CValH}
    (hrw : RecWords ws o p cv.name ty n qmk rhs lp) (hrhs : rhs < 2 ^ 32)
    (hlim : o + 6 + (p + 2) / 2 + 4 ≤ 2 ^ 32) :
    ∃ i, i < (Laid.rulesExtent ws o).2 / 2 ∧
      Store.fld (ws.getD ((Laid.rulesExtent ws o).1 + 2 * i + 1) 0) 32 32 = Laid.fireBase ws o := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hrw
  have e4h : Store.fld (ws.getD (o + 4) 0) 32 32 = o + 6 + (p + 2) / 2 := by
    rw [h4]; exact rd_pk_hi (by decide) (by lia)
  have e4l : Store.fld (ws.getD (o + 4) 0) 0 32 = 1 := by rw [h4]; exact rd_pk_lo (by decide) (by lia)
  have e7 : Store.fld (ws.getD (o + 6 + (p + 2) / 2 + 1) 0) 32 32 = o + 6 + (p + 2) / 2 + 2 := by
    rw [h7]; exact rd_pk_hi hrhs (by lia)
  have hr1 : (Laid.rulesExtent ws o).1 = o + 6 + (p + 2) / 2 := by rw [rd_rulesExtent_fst]; lia
  have hr2 : (Laid.rulesExtent ws o).2 = 2 := by rw [rd_rulesExtent_snd]; lia
  have hfb : Laid.fireBase ws o = o + 6 + (p + 2) / 2 + 2 := by rw [rd_fireBase]; lia
  refine ⟨0, by lia, ?_⟩
  rw [hr1, hfb, show o + 6 + (p + 2) / 2 + 2 * 0 + 1 = o + 6 + (p + 2) / 2 + 1 by lia, e7]

theorem rd_laid {ws : List (BitVec 64)} {o p ty n qmk rhs lp : Nat} {cv : CValH}
    (hrw : RecWords ws o p cv.name ty n qmk rhs lp) (hp : cv.lps.length = p)
    (hname : cv.name < 2 ^ 32) (hrhs : rhs < 2 ^ 32) (ho : 1 ≤ o)
    (hlim : o + 6 + (p + 2) / 2 + 4 ≤ 2 ^ 32) :
    Laid.LaidOut ws o (.recInfo cv n n false [⟨qmk, 1, .levels [lp], rhs⟩]) := by
  have hrwc := hrw
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hrw
  have hsz : crecSize ws o = (p + 2) / 2 + 4 + 6 := by
    rw [rd_crecSize, h0]; exact rd_pk_hi (by decide) (by lia)
  have hlw : listWords cv.lps.length = (p + 2) / 2 := by rw [rd_listWords, hp]
  have e1 : Store.fld (ws.getD (o + 1) 0) 32 32 = o + 6 := by rw [h1]; exact rd_pk_hi hname (by lia)
  have e4h : Store.fld (ws.getD (o + 4) 0) 32 32 = o + 6 + (p + 2) / 2 := by
    rw [h4]; exact rd_pk_hi (by decide) (by lia)
  have e4l : Store.fld (ws.getD (o + 4) 0) 0 32 = 1 := by rw [h4]; exact rd_pk_lo (by decide) (by lia)
  have e7 : Store.fld (ws.getD (o + 6 + (p + 2) / 2 + 1) 0) 32 32 = o + 6 + (p + 2) / 2 + 2 := by
    rw [h7]; exact rd_pk_hi hrhs (by lia)
  have hfb : Laid.fireBase ws o = o + 6 + (p + 2) / 2 + 2 := by rw [rd_fireBase]; lia
  have hfe1 : (Laid.fireExtent ws o).1 = o + 6 + (p + 2) / 2 + 2 := by rw [rd_fireExtent_fst]; lia
  have hkind : Laid.fireKind ws o = 2 := by
    rw [rd_fireKind, hfb, h8]; exact rd_pk_kind (by decide) (by decide)
  have hlv : Laid.fireLv ws o = 1 := by
    rw [rd_fireLv, hfb, h8]; exact rd_pk_hi (by decide) (by decide)
  have hfx : (Laid.fireExtent ws o).2 = 2 := by rw [Laid.fireExtent_two hkind, hlv]
  have hwk : Laid.FireWalked ws o := by rw [rd_fireWalked]; exact ⟨by lia, by lia⟩
  rw [rd_laidOut, rd_tailsIn, rd_cv_rec]
  refine ⟨⟨by lia, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [rd_inTile, e1]
    exact Or.inr (Or.inr ⟨by lia, by lia⟩)
  · rw [rd_ktails_rec]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_singleton]
      rw [rd_inTile, e4h]
      exact Or.inr (Or.inr ⟨by lia, by lia⟩)
    · intro i hi
      have hi0 : i = 0 := by simp only [List.length_singleton] at hi; lia
      subst hi0
      simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero, rd_fireWords_levels,
        List.length_singleton]
      rw [rd_inTile, e4h, e7]
      exact Or.inr (Or.inr ⟨by lia, by lia⟩)
    · intro _
      rw [rd_inTile, hfe1]
      exact Or.inr (Or.inr ⟨by lia, by lia⟩)
    · intro _
      lia
  · rw [rd_tailsApart, rd_tailRuns_rec, if_pos hwk, e1, e4h, hfe1]
    simp only [List.length_singleton]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil))
    · intro y hy
      rw [rd_runsApart]
      rcases List.mem_cons.1 hy with rfl | hy'
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        show o + 6 + listWords cv.lps.length ≤ o + 6 + (p + 2) / 2
        lia
      · rw [List.mem_singleton.1 hy']
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
        show o + 6 + listWords cv.lps.length ≤ o + 6 + (p + 2) / 2 + 2
        lia
    · intro y hy
      rw [List.mem_singleton.1 hy, rd_runsApart]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      show o + 6 + (p + 2) / 2 + 2 * 1 ≤ o + 6 + (p + 2) / 2 + 2
      lia
  · intro _ i hi
    have hr2 : (Laid.rulesExtent ws o).2 = 2 := by rw [rd_rulesExtent_snd]; lia
    have hi0 : i = 0 := by lia
    subst hi0
    refine Or.inr ?_
    have hr1 : (Laid.rulesExtent ws o).1 = o + 6 + (p + 2) / 2 := by rw [rd_rulesExtent_fst]; lia
    rw [hr1, hfe1, show o + 6 + (p + 2) / 2 + 2 * 0 + 1 = o + 6 + (p + 2) / 2 + 1 by lia, e7]
  · rw [rd_fireNamed]
    intro _ _
    exact Or.inr (Or.inl (rd_fire_named_wit hrwc hrhs hlim))

theorem rd_push {V : Tables2} {x : Args V} {c : CInfoH} {img7 : StoreImg2} {ewsf : List (BitVec 64)} {rhs lp : Nat}
    (hccv : c.cv = x.cv) (hc : c = recCI x.q x.cv (x.wk.get .quotMkName) lp rhs)
    (hrhs : rhs < 2 ^ 32) (hlp : lp < 2 ^ 32)
    (hroom : x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4 ≤ x.e.ews.length)
    (hlen : ewsf.length = x.e.ews.length) (hagr : AgreeBelow x.e.ews ewsf x.e.et)
    (hrw : RecWords ewsf x.e.et x.cv.lps.length x.cv.name x.cv.type (recN x.q) (x.wk.get .quotMkName) rhs lp)
    (hcop : Copied x.d.bw ewsf (lpsOff V x) x.e.et (x.cv.lps.length + 1))
    (hlps : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps)
    (hname : x.cv.name < 2 ^ 32) (hty : x.cv.type < 2 ^ 32) (hn : recN x.q < 2 ^ 32)
    (hq : x.wk.get .quotMkName < 2 ^ 32) (het : 1 ≤ x.e.et) (hcap : x.e.ews.length ≤ 2 ^ 32) :
    PushOK img7 x.e c { img7 with us := setNW img7.us x.cv.name x.e.et }
      (envWith x.e ewsf (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4)) := by
  have hrw' := hrw
  obtain ⟨h0, -, -, -, -, h5, -⟩ := hrw'
  have hsz : crecSize ewsf x.e.et = (x.cv.lps.length + 2) / 2 + 4 + 6 := by
    rw [rd_crecSize, h0]; exact rd_pk_hi (by decide) (by lia)
  refine ⟨by rw [hccv], rfl, hlen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hagr, ?_, hroom, ?_, ?_, ?_⟩
  · show x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4 = x.e.et + crecSize ewsf x.e.et
    rw [hsz]; lia
  · rw [hc, rd_recCI]
    exact rd_crec hrw hcop hlps rfl rfl hname hty hn hq hrhs hlp het (by lia)
  · show c5Of ewsf x.e.et = 0
    rw [rd_c5Of, h5]
    rfl
  · show Laid.LaidOut ewsf x.e.et c ∧ (kindOf ewsf x.e.et = 3 → u32At ewsf (x.e.et + 2) 1 = 0) ∧
      (kindOf ewsf x.e.et = 6 → (Laid.rulesExtent ewsf x.e.et).2 ≠ 0)
    rw [hc, rd_recCI]
    exact ⟨rd_laid hrw rfl hname hrhs het (by lia),
      thm0_of_crec (rd_crec hrw hcop hlps rfl rfl hname hty hn hq hrhs hlp het (by lia)) (by simp [ckOf]),
      rz_of_rec (rd_crec hrw hcop hlps rfl rfl hname hty hn hq hrhs hlp het (by lia)) (List.cons_ne_nil _ _)⟩

variable [XHost]

/-- **The tail jump's outcomes**: a return of `env_lit_res` entered at `u` (the entry's stack, callee-saved
registers and machine constants) is a return of `env_install_quot` entered at `t`, when the callee's post with
the frame gives `QPost`. -/
theorem rd_tail {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t u : MachineData} {st : MachineState}
    {y : ConLecheX86.F2.Prove.Env.LitRes.Args} {R' : SepProp} (hsp : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsaved : Kraken.X64.SysV.SavedRegs t u)
    (hkept : Kept t u)
    (hE : ∀ v : MachineData, ConLecheX86.F2.Prove.Env.LitRes.litResC.post y u.noMem v ∗ R' ⊢
      QPost V x t.regs.r15.toBitVec t.regs.r14.toBitVec ∗ R)
    (h : ConLecheX86.F2.Prove.Env.LitRes.litResC.Outcome D y R' ra u st) : (installQuotC V).Outcome D x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨he, -⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, trivial⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [← hsp]
      exact Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Satisfies.mono (hE _) h) h) hm
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · exact False.elim he

/-- **The tail jump to `env_lit_res`** (`hlr`, used with the room of 96 bytes): from the frame as the epilogue
leaves it (`LowMem` at the loop's `rsp`, with the CREC written), every run reaches an outcome of the contract. -/
theorem rd_exit (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t s u : MachineData} {sl : List (BitVec 64)}
    {c : CInfoH} {st7 : Store} {img7 : StoreImg2} {vi7 : V.Img} {e2 : EnvImg}
    (hsl : sl.length = 7) (hr : u.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64)
    (hsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 88#64) (hal : s.regs.rsp.toBitVec.toNat % 16 = 0)
    (hdf : u.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t u) (hkept : Kept t u)
    (hdi : u.regs.rdi.toBitVec.toNat = x.cv.name) (hn32 : x.cv.name < 2 ^ 32)
    (hstk : StackAt D t.regs.rsp.toBitVec) (hst : Stat V x)
    (hacc : AccOK V x t.regs.r15.toBitVec t.regs.r14.toBitVec)
    (hq : quotAtHF2 x.st x.q x.cv = some (c, st7)) (hccv : c.cv = x.cv) (hok7 : StoreImgOK2 st7 img7)
    (hvok7 : V.ok st7 img7 vi7) (hacc7 : V.acc t.regs.r14.toBitVec vi7) (hg7 : Grow2 x.img img7)
    (hrep7 : EnvRep st7 (EnvV.ofT x.E x.wk) img7 x.e) (hdec7 : x.E.declared st7 x.cv.name = false)
    (hpush : PushOK img7 x.e c { img7 with us := setNW img7.us x.cv.name x.e.et } e2)
    (hm : u.dmem ⊨ LowMem V x R ra t s sl { img7 with us := setNW img7.us x.cv.name x.e.et } vi7 e2) :
    Runs (Kraken.Labels.label! "env_lit_res") u ((installQuotC V).Outcome D x R ra t) := by
  obtain ⟨hokx, -, -, hwk, hhok, -, -, -, -, -, -, -⟩ := hst
  obtain ⟨⟨hS, hB, -, -, -⟩, -, -, -, hH⟩ := hacc
  have h14 : u.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  have h15 : u.regs.r15 = t.regs.r15 := hsaved.2.2.2.2.2
  have hlen2 : (setNW img7.us x.cv.name x.e.et).length = x.img.us.length := by
    rw [rd_setNW, List.length_set, hg7.len]
  have hslot : ∀ k : WkN, (x.hs.getD k.idx 0#32).toNat + 5 ≤ (setNW img7.us x.cv.name x.e.et).length := by
    intro k
    rw [(hhok k).2, hlen2]
    obtain ⟨v, hv⟩ := rd_decodeN_node (hwk k)
    exact Nat.le_of_lt (ConLecheX86.F2.Prove.Env.name_word_lt hokx hv)
  have h101 : 101 ≤ x.hs.length := (hhok .stringOfByteArrayName).1
  have hlits : ∀ i ∈ LitRes.litSlots, LitRes.hsl x.hs i + 5 ≤ (setNW img7.us x.cv.name x.e.et).length := by
    intro i hi
    simp only [LitRes.litSlots, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hslot .natName
    · exact hslot .natZeroName
    · exact hslot .natSuccName
    · exact hslot .byteArrayName
    · exact hslot .byteArrayMkName
    · exact hslot .arrayName
    · exact hslot .arrayMkName
    · exact hslot .uint8Name
    · exact hslot .uint8OfNatName
    · exact hslot .listName
    · exact hslot .listNilName
    · exact hslot .listConsName
    · exact hslot .stringName
    · exact hslot .stringOfByteArrayName
    · exact hslot .charOfNatName
  have hu : u.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hr, hsp]
  refine Contract.Meets.use (Contract.Meets.mono_room hlr (d' := 96) (by decide) (by decide))
    (x := ⟨setNW img7.us x.cv.name x.e.et, x.hs, x.lr, x.cv.name⟩)
    (R := rd_frame V x t.regs.r14.toBitVec { img7 with us := setNW img7.us x.cv.name x.e.et } vi7 e2 R)
    (ra := ra) ⟨?_, hdf, ?_⟩ ⟨hdi, hn32, h101, hlits⟩ ?_ ?_ ?_
  · show u.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · have hm3 : u.dmem ⊨ (u.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (u.regs.rsp.toBitVec - BitVec.ofNat 64 96) 96 ∗
        ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (setNW img7.us x.cv.name x.e.et) ∗
          X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs ∗ ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) ∗
          rd_frame V x t.regs.r14.toBitVec { img7 with us := setNW img7.us x.cv.name x.e.et } vi7 e2 R) := by
      rw [hr]
      unfold LowMem at hm
      refine Satisfies.mono (entails_trans (sepConj_mono_right (rd_stack _ hsl _ _ _ _ _))
        (sepConj_mono_right (sepConj_mono_right ?_))) hm
      unfold CellsAt StoreCells2 rd_frame
      dsimp only
      xent
    have e : ConLecheX86.F2.Prove.Env.LitRes.litResC.pre ⟨setNW img7.us x.cv.name x.e.et, x.hs, x.lr, x.cv.name⟩ u.noMem =
        (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec (setNW img7.us x.cv.name x.e.et) ∗ X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs ∗
          ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr)) := by
      rw [ConLecheX86.F2.Prove.Env.LitRes.litResC_pre]
      rw [show u.noMem.regs = u.regs from rfl, h14, h15]
    rw [e]
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h)
      (sat_split_retCell hm3)
  · show RdOK u.regs.r15.toBitVec (4 * (setNW img7.us x.cv.name x.e.et).length) ∧
      RdOK (u.regs.r14.toBitVec + 8192#64) (4 * x.hs.length) ∧ WrOK (u.regs.r14.toBitVec + 704#64) 8
    rw [h14, h15, hlen2]
    exact ⟨hB, hH, hS.sub 704 8 (by lia)⟩
  · show StackAt 96 u.regs.rsp.toBitVec
    rw [hr, ← hsp]
    exact hstk
  · intro st hst
    refine Eventually.done _ (rd_tail hu hsaved hkept (fun v => ?_) hst)
    show (X86WP.Heap.pointsToWords32 u.regs.r15.toBitVec (setNW img7.us x.cv.name x.e.et) ∗ X86WP.Heap.pointsToWords32 (u.regs.r14.toBitVec + 8192#64) x.hs ∗
        ((u.regs.r14.toBitVec + 704#64) ↦₆₄ ConLecheX86.F2.Prove.Env.LitRes.litWord x.lr (setNW img7.us x.cv.name x.e.et) x.hs x.cv.name)) ∗
        rd_frame V x t.regs.r14.toBitVec { img7 with us := setNW img7.us x.cv.name x.e.et } vi7 e2 R ⊢ _
    rw [h14, h15]
    refine entails_trans ?_ (sepConj_mono_left (rd_qpost (B := t.regs.r15.toBitVec) c st7 img7 vi7 _ e2
      ⟨hq, hok7, hvok7, hacc7, hg7, by rw [hccv]; exact hdec7, hrep7⟩ hpush))
    rw [hccv]
    unfold StoreCells2 rd_frame
    dsimp only
    xent

/-! ## The region -/

set_option maxHeartbeats 4000000 in
/-- **The region of `rcopy`**: the copy loop's round back to `rcopy`, or the pad, the
epilogue and the tail jump to `env_lit_res` (its contract `hlr`). -/
theorem r_rcopy {k : Nat} (hk : XInfixAt code k)
    (hlr : ConLecheX86.F2.Prove.Env.LitRes.litResC.Meets 0 (Kraken.Labels.label! "env_lit_res"))
    (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData)
    (sl : List (BitVec 64)) (c : CInfoH) (st7 : Store) (img7 : StoreImg2) (vi7 : V.Img) (ews : List (BitVec 64)) :
    (ConLecheX86.F2.Prove.Env.InstallQuot.cuts V x R ra t).Region ((installQuotC V).Outcome D x R ra t) (.rcopy sl c st7 img7 vi7 ews) := by
  xenter hk
  obtain ⟨hlow, hsl, hq, hccv, hok7, hvok7, hacc7, hg7, hrep7, hdec7, rhs, lp, hc, hrhs, hlp, hroom, hcr⟩ := hpre
  have hlow0 := hlow
  obtain ⟨hrsi, hrax, hr8, hr9, hlen, hagr, hrw, hfit, hcop⟩ := hcr
  obtain ⟨hsp, ⟨h14, h15, hdf, hkept⟩, hal, hstk, hst, hacc, hqk, hr, hr12, hr13⟩ := hlow
  have hst0 := hst
  have hacc0 := hacc
  obtain ⟨hokx, -, -, -, hhok, hrcd, -, hhit, hjlt, -, htop, hbcap⟩ := hst
  obtain ⟨⟨hS, hB, -, -, -⟩, -, ⟨he1, -, -, -⟩, ⟨-, hd2, hd3⟩, hH⟩ := hacc
  rw [hr] at hrcd
  obtain ⟨-, ⟨hname, hlps, hty⟩, -⟩ := hrcd
  have het := hrep7.et_pos
  have hcap := (Nat.le_of_lt hrep7.ews_cap)
  have hbl : lpsOff V x + (x.cv.lps.length + 2) / 2 ≤ x.d.top := hlps.1
  have hlps' : F1.Decl.LpsAt x.d.bw x.d.top (lpsOff V x) x.cv.lps := hlps
  have hn32 : x.cv.name < 2 ^ 32 := by rw [← hname]; exact Nat.mod_lt _ (by decide)
  have hty32 : x.cv.type < 2 ^ 32 := by
    obtain ⟨_, _, _, _, _, ht⟩ := hit_parts hokx.wf hhit
    obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp
      (ConLecheX86.Link.isSome_nodes_of_decodeE (st := x.st) (by rw [ht]; rfl))
    exact Nat.lt_of_lt_of_le (lt_top_of_nodes hokx.wf hent) (Nat.le_trans hokx.wf2.top_le hokx.wf2.cap_le)
  have hqm : x.wk.get .quotMkName < 2 ^ 32 := by rw [← (hhok .quotMkName).2]; exact BitVec.isLt _
  have hn : recN x.q < 2 ^ 32 := by rcases hqk with h | h <;> rw [h] <;> decide
  obtain ⟨i, hi⟩ : ∃ i, s.regs.r9.toBitVec.toNat = i := ⟨_, rfl⟩
  rw [hi] at hr9 hcop
  have hm4 : (s.regs.r9.toBitVec * 4#64).toNat = 4 * i := by rw [rd_mul4 (by lia), hi]
  have hs1 : (s.regs.r9.toBitVec + 1#64).toNat = i + 1 := by rw [rd_succ (by lia), hi]
  have hvv := rd_v_toNat x.d.bw (lpsOff V x) i
  have hdl1 : (x.d.bw.drop (lpsOff V x)).length = x.d.bw.length - lpsOff V x := List.length_drop ..
  have hel : (ews.drop x.e.et).length = ews.length - x.e.et := List.length_drop ..
  have hdl : (x.d.dw.drop (4 * x.j)).length = x.d.dw.length - 4 * x.j := List.length_drop ..
  have hwsi : RdOK s.regs.rsi.toBitVec (8 * (x.d.bw.length - lpsOff V x)) := by
    rw [hrsi]; exact hd3.sub _ _ (by lia)
  have hwax : WrOK s.regs.rax.toBitVec (8 * (ews.length - x.e.et)) := by
    rw [hrax]; exact he1.sub _ _ (by lia)
  have hw12 : RdOK s.regs.r12.toBitVec (8 * (x.d.dw.length - 4 * x.j)) := by
    rw [hr12, show 32 * x.j = 8 * (4 * x.j) by lia]; exact hd2.sub _ _ (by lia)
  have hsr : RdOK (s.regs.rsp.toBitVec - 8#64) 104 := by
    have := hstk.1; rw [hsp] at this
    rwa [show s.regs.rsp.toBitVec + 88#64 - BitVec.ofNat 64 D = s.regs.rsp.toBitVec - 8#64 by
      simp only [D]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  simp only [LowMem, CellsAt, F1.Decl.DeclCells, EnvCells, envWith]
  rw [rd_split x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by lia) hrsi,
    rd_split x.e.eb s.regs.rax.toBitVec ews x.e.et (by lia) hrax,
    rd_split x.d.db s.regs.r12.toBitVec x.d.dw (4 * x.j) (by lia)
      (by rw [hr12, show 32 * x.j = 8 * (4 * x.j) by lia])]
  xrun hk
  ·
    rename_i hne
    have hne' := rd_ne hne
    have hlt : i + 1 < x.cv.lps.length + 1 := by lia
    xcut (.rcopy sl c st7 img7 vi7 (rd_put ews (x.e.et + 6) i (rd_v x.d.bw (lpsOff V x) i)))
    · refine ⟨hlow0, hsl, hq, hccv, hok7, hvok7, hacc7, hg7, hrep7, hdec7, rhs, lp, hc, hrhs, hlp, hroom, hrsi,
        hrax, hr8, ?_, by rw [rd_put_len]; exact hlen, fun j hj => ?_,
        rd_recWords_keep hrw (fun q hq => rd_put_other (by lia)), hfit, ?_⟩
      · rw [hs1]; exact hlt
      · rw [rd_put_other (by lia)]; exact hagr j hj
      · rw [hs1]; exact rd_copied_step hcop (by lia) hvv
    · rw [hm4, show (4 * i + 48) / 8 = 6 + i / 2 by lia, show (4 * i + 48) % 8 = 4 * (i % 2) by lia,
        show 4 * i / 8 = i / 2 by lia, show 4 * i % 8 = 4 * (i % 2) by lia] at hm
      simp only [rd_getD_drop] at hm
      rw [rd_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
        rd_v x.d.bw (lpsOff V x) i from rfl] at hm
      simp only [LowMem, CellsAt, F1.Decl.DeclCells, EnvCells, envWith]
      rw [rd_split x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by lia) hrsi,
        rd_split x.e.eb s.regs.rax.toBitVec (rd_put ews (x.e.et + 6) i (rd_v x.d.bw (lpsOff V x) i)) x.e.et
          (by rw [rd_put_len]; lia) hrax,
        rd_split x.d.db s.regs.r12.toBitVec x.d.dw (4 * x.j) (by lia)
          (by rw [hr12, show 32 * x.j = 8 * (4 * x.j) by lia]),
        rd_put_take, rd_put_len]
      xsep hm
    · rw [hs1, hi]; lia
  ·
    have heq : s.regs.r9.toBitVec + 1#64 = s.regs.r8.toBitVec := by assumption
    have hev : BitVec.setWidth 8 (s.regs.r9.toBitVec + 1#64) &&& 1#8 = 0#8 := by assumption
    have heq' : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat := by rw [heq]
    have hip : i = x.cv.lps.length := by lia
    have hpar : (i + 1) % 2 = 0 := by have := rd_even hev; rw [hs1] at this; exact this
    refine exit_runs (fun m hm => ?_)
    rw [hm4, show (4 * i + 48) / 8 = 6 + i / 2 by lia, show (4 * i + 48) % 8 = 4 * (i % 2) by lia,
      show 4 * i / 8 = i / 2 by lia, show 4 * i % 8 = 4 * (i % 2) by lia] at hm
    simp only [rd_getD_drop] at hm
    rw [rd_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
      rd_v x.d.bw (lpsOff V x) i from rfl] at hm
    have hm2 : m ⊨ LowMem V x R ra t s sl { img7 with us := setNW img7.us x.cv.name x.e.et } vi7
        (envWith x.e (rd_put ews (x.e.et + 6) i (rd_v x.d.bw (lpsOff V x) i))
          (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4)) := by
      simp only [LowMem, CellsAt, F1.Decl.DeclCells, EnvCells, envWith]
      rw [rd_split x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by lia) hrsi,
        rd_split x.e.eb s.regs.rax.toBitVec (rd_put ews (x.e.et + 6) i (rd_v x.d.bw (lpsOff V x) i)) x.e.et
          (by rw [rd_put_len]; lia) hrax,
        rd_split x.d.db s.regs.r12.toBitVec x.d.dw (4 * x.j) (by lia)
          (by rw [hr12, show 32 * x.j = 8 * (4 * x.j) by lia]),
        rd_put_take, rd_put_len]
      xsep hm
    refine Runs.mono (post := (installQuotC V).Outcome D x R ra t) ?_ (fun _ h => Or.inl h)
    refine rd_exit hlr hsl rfl hsp hal hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ hn32 hstk hst0 hacc0 hq hccv
      hok7 hvok7 hacc7 hg7 hrep7 hdec7 ?_ hm2
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (4 * x.j) x.d.dw).getD 1 0#64))).toNat = _
      rw [rd_rdi, rd_getD_drop]; exact hname
    · exact rd_push hccv hc hrhs hlp hroom (by rw [rd_put_len]; exact hlen)
        (fun j hj => by rw [rd_put_other (by lia)]; exact hagr j hj)
        (rd_recWords_keep hrw (fun q hq => rd_put_other (by lia)))
        (by rw [show x.cv.lps.length + 1 = i + 1 by lia]; exact rd_copied_step hcop (by lia) hvv)
        hlps' hn32 hty32 hn hqm het hcap
  ·
    have heq : s.regs.r9.toBitVec + 1#64 = s.regs.r8.toBitVec := by assumption
    have hod : (BitVec.setWidth 8 (s.regs.r9.toBitVec + 1#64) &&& 1#8 == 0#8) = false := by assumption
    have heq' : (s.regs.r9.toBitVec + 1#64).toNat = s.regs.r8.toBitVec.toNat := by rw [heq]
    have hip : i = x.cv.lps.length := by lia
    have hpar : (i + 1) % 2 = 1 := by have := rd_odd hod; rw [hs1] at this; exact this
    have hm4' : ((s.regs.r9.toBitVec + 1#64) * 4#64).toNat = 4 * (i + 1) := by rw [rd_mul4 (by lia), hs1]
    refine exit_runs (fun m hm => ?_)
    rw [hm4', hm4, show (4 * (i + 1) + 48) / 8 = 6 + (i + 1) / 2 by lia,
      show (4 * (i + 1) + 48) % 8 = 4 * ((i + 1) % 2) by lia,
      show (4 * i + 48) / 8 = 6 + i / 2 by lia, show (4 * i + 48) % 8 = 4 * (i % 2) by lia,
      show 4 * i / 8 = i / 2 by lia, show 4 * i % 8 = 4 * (i % 2) by lia] at hm
    simp only [rd_getD_drop] at hm
    rw [rd_drop_put] at hm
    simp only [rd_getD_drop] at hm
    rw [rd_drop_put, show BitVec.setWidth 32 (x.d.bw.getD (lpsOff V x + i / 2) 0#64 >>> (8 * (4 * (i % 2)))) =
      rd_v x.d.bw (lpsOff V x) i from rfl] at hm
    have hm2 : m ⊨ LowMem V x R ra t s sl { img7 with us := setNW img7.us x.cv.name x.e.et } vi7
        (envWith x.e (rd_put (rd_put ews (x.e.et + 6) i (rd_v x.d.bw (lpsOff V x) i)) (x.e.et + 6) (i + 1) 0#32)
          (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4)) := by
      simp only [LowMem, CellsAt, F1.Decl.DeclCells, EnvCells, envWith]
      rw [rd_split x.d.bb s.regs.rsi.toBitVec x.d.bw (lpsOff V x) (by lia) hrsi,
        rd_split x.e.eb s.regs.rax.toBitVec
          (rd_put (rd_put ews (x.e.et + 6) i (rd_v x.d.bw (lpsOff V x) i)) (x.e.et + 6) (i + 1) 0#32) x.e.et
          (by rw [rd_put_len, rd_put_len]; lia) hrax,
        rd_split x.d.db s.regs.r12.toBitVec x.d.dw (4 * x.j) (by lia)
          (by rw [hr12, show 32 * x.j = 8 * (4 * x.j) by lia]),
        rd_put_take, rd_put_take, rd_put_len, rd_put_len]
      xsep hm
    refine Runs.mono (post := (installQuotC V).Outcome D x R ra t) ?_ (fun _ h => Or.inl h)
    refine rd_exit hlr hsl rfl hsp hal hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept ?_ hn32 hstk hst0 hacc0 hq hccv
      hok7 hvok7 hacc7 hg7 hrep7 hdec7 ?_ hm2
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (4 * x.j) x.d.dw).getD 1 0#64))).toNat = _
      rw [rd_rdi, rd_getD_drop]; exact hname
    · exact rd_push hccv hc hrhs hlp hroom (by rw [rd_put_len, rd_put_len]; exact hlen)
        (fun j hj => by rw [rd_put_other (by lia), rd_put_other (by lia)]; exact hagr j hj)
        (rd_recWords_keep (rd_recWords_keep hrw (fun q hq => rd_put_other (by lia)))
          (fun q hq => rd_put_other (by lia)))
        (by
          rw [show x.cv.lps.length + 1 = i + 1 by lia]
          exact rd_copied_pad (rd_copied_step hcop (by lia) hvv) (by rw [rd_put_len]; lia))
        hlps' hn32 hty32 hn hqm het hcap

end ConLecheX86.F2.Prove.Env.InstallQuot

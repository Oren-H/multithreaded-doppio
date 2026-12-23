import ConLecheX86.F2.Prove.Env.InstallQuotLem
import ConLecheX86.Prove.F1.ValBase
import X86WP.Heap.FldSimp
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.F7.LitOk
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Roots.SetNW
import ConLecheX86.F2.Roots.Prove.Env.InstallQuotRE
import ConLecheX86.F2.Prove.Env.FindLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.InstallQuot
open_if_ns ConLecheX86.Prove
open ConLecheX86.Prove.Env.InstallQuot (b0 b4 b5 b6 b7 b8 b11 b12 D RecWords)

open ConLecheX86.Prove.Env.QuotAt (spineDoms recN recCI hit_parts)
open ConLecheX86.F2.Prove.Env.QuotAt (lamsM quotRuleM)

/-! ## Pure lemmas: the store side -/

/-- `Grow` composes. -/
theorem rc_grow_trans {a b c : StoreImg2} (h1 : Grow2 a b) (h2 : Grow2 b c) : Grow2 a c := by
  obtain ⟨l1, o1, t1, ⟨a1, a2, a3, a4, a5, a6⟩⟩ := h1
  obtain ⟨l2, o2, t2, ⟨b1, b2, b3, b4, b5, b6⟩⟩ := h2
  exact ⟨l2.trans l1, fun j hj => (o2 j (Nat.lt_of_lt_of_le hj t1)).trans (o1 j hj), Nat.le_trans t1 t2,
    b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-- A successful intern leaves the node at the handle, in a well-formed result store. -/
theorem rc_intern_node {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    (hwf : st'.WF) : st'.node? h = some v := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact (hwf.index v h).mp hidx
  · exact ConLecheX86.Link.addNode2_node_place st v

/-- An expression node of a well-formed store decodes. -/
theorem rc_dec_of_node {st : Store} (hwf : st.WF) {h : Handle} {w : NodeE} (hn : st.node? h = some (.e w)) :
    (st.decodeE h).isSome :=
  hwf.decodes_node hn

/-- The two children of a forallE node of a well-formed store decode. -/
theorem rc_forall_kids {st : Store} (hwf : st.WF) {h d b : Handle} (hv : st.viewE? h = some (.forallE d b)) :
    (st.decodeE d).isSome ∧ (st.decodeE b).isSome := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_view_lt hv (hwf.kids_lt hn), ConLecheX86.Link.opt2_isSome] at hd
  simpa using hd

/-! Local unfolding lemmas (`rfl`): no equation lemma of another module's definition is made here. -/

theorem rc_spineDoms_zero (st : Store) (h : Handle) : spineDoms st 0 h = some [] := rfl

theorem rc_spineDoms_succ (st : Store) (n : Nat) (h : Handle) :
    spineDoms st (n + 1) h = match st.viewE? h with
      | some (.forallE d b) => (spineDoms st n b).map (d :: ·)
      | _ => none := rfl

theorem rc_lamsM_nil (st : Store) (b : Handle) : lamsM st [] b = some (b, st) := rfl

theorem rc_lamsM_cons_eq (st : Store) (d : Handle) (ds : List Handle) (b : Handle) :
    lamsM st (d :: ds) b = (do
      let (b', st') ← lamsM st ds b
      st'.mkLam2 d b') := rfl

theorem rc_quotHeadM_def (st : Store) (p0 : Handle) (n : Nat) : quotHeadM st p0 n = (do
    let (lp, st1) ← st.mkLParam2 p0
    let (b1, st2) ← st1.mkBVar2 (n - 1)
    let (b3, st3) ← st2.mkBVar2 (n - 3)
    let (b0, st4) ← st3.mkBVar2 0
    let (ap, st5) ← st4.mkApp2 b3 b0
    let (l, st6) ← st5.mkLam2 b1 ap
    pure (lp, l, st6)) := rfl

theorem rc_quotRuleM_def (st : Store) (p0 : Handle) (n : Nat) (ds : List Handle) : quotRuleM st p0 n ds = (do
    let (lp, st1) ← st.mkLParam2 p0
    let (b1, st2) ← st1.mkBVar2 (n - 1)
    let (b3, st3) ← st2.mkBVar2 (n - 3)
    let (b0, st4) ← st3.mkBVar2 0
    let (ap, st5) ← st4.mkApp2 b3 b0
    let (l, st6) ← st5.mkLam2 b1 ap
    let (r, st7) ← lamsM st6 ds l
    pure (lp, r, st7)) := rfl

/-- The domains `spineDoms` reads decode (in a well-formed store), and there are `n` of them. -/
theorem rc_spine_dec {st : Store} (hwf : st.WF) :
    ∀ (n : Nat) (h : Handle) (ds : List Handle), spineDoms st n h = some ds →
      ds.length = n ∧ ∀ i, i < n → (st.decodeE (ds.getD i 0)).isSome
  | 0, h, ds, hs => by
    rw [rc_spineDoms_zero, Option.some.injEq] at hs
    subst hs
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, h, ds, hs => by
    rw [rc_spineDoms_succ] at hs
    split at hs
    · rename_i d b hv
      obtain ⟨ds', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨hl, hdec⟩ := rc_spine_dec hwf n b ds' hs'
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => exact (rc_forall_kids hwf hv).1
      | succ i =>
        simp only [List.getD_cons_succ]
        exact hdec i (by omega)
    · cases hs

/-- The inner lambda of `quotHeadM` is a mkLam result. -/
theorem rc_head_lam {st : Store} {p0 : Handle} {n : Nat} {lp l : Handle} {st6 : Store}
    (hh : quotHeadM st p0 n = some (lp, l, st6)) : ∃ (st5 : Store) (b ap : Handle), st5.mkLam2 b ap = some (l, st6) := by
  rw [rc_quotHeadM_def] at hh
  rcases h1 : st.mkLParam2 p0 with _ | ⟨a1, s1⟩ <;> simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h2 : s1.mkBVar2 (n - 1) with _ | ⟨a2, s2⟩ <;> simp only [h2, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h3 : s2.mkBVar2 (n - 3) with _ | ⟨a3, s3⟩ <;> simp only [h3, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h4 : s3.mkBVar2 0 with _ | ⟨a4, s4⟩ <;> simp only [h4, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h5 : s4.mkApp2 a3 a4 with _ | ⟨a5, s5⟩ <;> simp only [h5, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h6 : s5.mkLam2 a2 a5 with _ | ⟨a6, s6⟩ <;> simp only [h6, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨-, rfl, rfl⟩ := hh
  exact ⟨s5, a2, a5, h6⟩

/-- `quotRuleM` is `quotHeadM`, then the lams. -/
theorem rc_quotRuleM {st : Store} {p0 : Handle} {n : Nat} {ds : List Handle} {lp l r : Handle} {st6 st7 : Store}
    (hh : quotHeadM st p0 n = some (lp, l, st6)) (hl : lamsM st6 ds l = some (r, st7)) :
    quotRuleM st p0 n ds = some (lp, r, st7) := by
  rw [rc_quotHeadM_def] at hh
  rw [rc_quotRuleM_def]
  rcases h1 : st.mkLParam2 p0 with _ | ⟨a1, s1⟩ <;> simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh ⊢
  rcases h2 : s1.mkBVar2 (n - 1) with _ | ⟨a2, s2⟩ <;> simp only [h2, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh ⊢
  rcases h3 : s2.mkBVar2 (n - 3) with _ | ⟨a3, s3⟩ <;> simp only [h3, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh ⊢
  rcases h4 : s3.mkBVar2 0 with _ | ⟨a4, s4⟩ <;> simp only [h4, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh ⊢
  rcases h5 : s4.mkApp2 a3 a4 with _ | ⟨a5, s5⟩ <;> simp only [h5, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh ⊢
  rcases h6 : s5.mkLam2 a2 a5 with _ | ⟨a6, s6⟩ <;> simp only [h6, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh ⊢
  simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  simp only [hl, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq, Option.pure_def]

/-- One more lam, outward: `lamsM` over `d :: ds` is `lamsM` over `ds`, then `mkLam d`. -/
theorem rc_lamsM_cons {st st' st'' : Store} {d b r r' : Handle} {ds : List Handle}
    (hl : lamsM st ds b = some (r, st')) (hm : st'.mkLam2 d r = some (r', st'')) :
    lamsM st (d :: ds) b = some (r', st'') := by
  rw [rc_lamsM_cons_eq]
  simp only [hl, hm, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq]

/-- A list from index `i` is its element `i`, then the list from `i + 1`. -/
theorem rc_drop_cons {ds : List Handle} {i : Nat} (hi : i < ds.length) : ds.drop i = ds.getD i 0 :: ds.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The result of `lamsM` is a node of a well-formed result store: the body, or a made lam. -/
theorem rc_lamsM_dec {st st' : Store} {ds : List Handle} {b r : Handle} (hl : lamsM st ds b = some (r, st'))
    (hwf : st'.WF) (hb : st' = st → r = b → (st'.decodeE b).isSome) : (st'.decodeE r).isSome := by
  cases ds with
  | nil =>
    rw [rc_lamsM_nil, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact hb rfl rfl
  | cons d ds =>
    rw [rc_lamsM_cons_eq] at hl
    rcases h1 : lamsM st ds b with _ | ⟨b', s'⟩ <;> simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hl
    exact rc_dec_of_node hwf (rc_intern_node hl hwf)

/-- A node's handle of a well-formed store is below `2^32`. -/
theorem rc_node_lt {st : Store} (hwf : st.WF) {h : Nat} {v : Node} (hn : st.node? h = some v) : h < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hn
  have h1 : h < st.top := lt_top_of_nodes hwf hent
  have h2 := hwf.top_le
  have h3 := hwf.cap_le
  omega

/-- A successful intern's handle is below `2^32`. -/
theorem rc_intern_lt {st st' : Store} (hwf : st.WF) {v : Node} {h : Nat} (hi : st.intern2 v = some (h, st')) :
    h < 2 ^ 32 := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, -⟩ | ⟨-, -, hroom, rfl, -⟩
  · exact rc_node_lt hwf ((hwf.index v h).mp hidx)
  · have h2 := hwf.cap_le
    have h3 := Node.units_pos v
    omega

/-- The fire level of `quotHeadM` is a `mkLParam` result. -/
theorem rc_head_lp {st : Store} {p0 : Handle} {n : Nat} {lp l : Handle} {st6 : Store}
    (hh : quotHeadM st p0 n = some (lp, l, st6)) : ∃ st1 : Store, st.mkLParam2 p0 = some (lp, st1) := by
  rw [rc_quotHeadM_def] at hh
  rcases h1 : st.mkLParam2 p0 with _ | ⟨a1, s1⟩ <;> simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h2 : s1.mkBVar2 (n - 1) with _ | ⟨a2, s2⟩ <;> simp only [h2, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h3 : s2.mkBVar2 (n - 3) with _ | ⟨a3, s3⟩ <;> simp only [h3, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h4 : s3.mkBVar2 0 with _ | ⟨a4, s4⟩ <;> simp only [h4, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h5 : s4.mkApp2 a3 a4 with _ | ⟨a5, s5⟩ <;> simp only [h5, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  rcases h6 : s5.mkLam2 a2 a5 with _ | ⟨a6, s6⟩ <;> simp only [h6, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at hh
  simp only [Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, -, -⟩ := hh
  exact ⟨s1, rfl⟩

/-- A handle that decodes as a name is a name node. -/
theorem rc_name_node {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have := ConLecheX86.Link.decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, ConLecheX86.Link.node?_of_viewN this⟩
  | str p y => obtain ⟨ph, xh, hv, -⟩ := this; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩
  | num p y => obtain ⟨ph, hv, -⟩ := this; exact ⟨_, ConLecheX86.Link.node?_of_viewN hv⟩

/-- Name word 0: the name is not declared. -/
theorem rc_undeclared {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {h : Handle} {v : NodeN}
    (hr : EnvRep st (EnvV.ofT E wk) img e) (hn : st.node? h = some (.n v)) (h0 : nw img.us h = 0) :
    E.declared st h = false := by
  have hd : st.declOf h = 0 := ((hr.word h v hn).1).2 h0
  show (EnvT.findH st E h).isSome = false
  unfold EnvT.findH
  rw [hd]
  rfl

theorem rc_nw0 {us : List (BitVec 32)} {n : Nat} (hn : n < 2 ^ 32)
    (h : us.getD ((BitVec.ofNat 64 n).toNat + 4) 0#32 = 0#32) : nw us n = 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  exact re_nw0 h

/-- The list's count, read from BLOCK (`movl (%rsi), %r11d`). -/
theorem rc_cnt {bw : List (BitVec 64)} {lo p : Nat} (hlo : lo < 2 ^ 32) (h : (bw.getD lo 0#64).toNat % 2 ^ 32 = p) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (bw.getD ((BitVec.ofNat 64 (8 * lo)).toNat / 8) 0#64)) =
      BitVec.ofNat 64 p := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- `addq $2; shrq $1`: the words of the list, `(p + 2) / 2`. -/
theorem rc_half {p : Nat} (hp : p < 2 ^ 32) : (BitVec.ofNat 64 p + 2#64) >>> 1 = BitVec.ofNat 64 ((p + 2) / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The free words of ENV: `(limit - top) >> 3`. -/
theorem rc_room {a b : Nat} (hab : b ≤ a) (ha : 8 * a < 2 ^ 64) :
    (BitVec.ofNat 64 (8 * a) - BitVec.ofNat 64 (8 * b)) >>> 3 = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem rc_shr1 {n : Nat} (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem rc_shr3 {e : Nat} (h : 8 * e < 2 ^ 64) : BitVec.ofNat 64 (8 * e) >>> 3 = BitVec.ofNat 64 e := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-! ## Pure lemmas: the CREC's words and addresses -/

theorem rc_mod8 (n c : Nat) : ((BitVec.ofNat 64 (8 * n)).toNat + c) % 8 = c % 8 := by
  rw [BitVec.toNat_ofNat]; omega

theorem rc_getD_set_ne {α : Type} {l : List α} {i j : Nat} {v d : α} (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem rc_getD_set_eq {α : Type} {l : List α} {i : Nat} {v d : α} (h : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

theorem rc_ix8 (b : BitVec 64) (o w c : Nat) (h : 8 * o + 8 * w + c < 2 ^ 64) :
    (b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 w * 8#64 + BitVec.ofNat 64 c - b).toNat / 8 = o + w + c / 8 := by
  have e : b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 w * 8#64 + BitVec.ofNat 64 c - b =
      BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 w * 8#64 + BitVec.ofNat 64 c := by bv_omega
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem rc_setNW (us : List (BitVec 32)) (n o : Nat) :
    us.set (n + 4) (BitVec.ofNat 32 o) = setNW us n o := (rd_setNW us n o).symm

theorem rc_j (o len e c : Nat) (hl : o ≤ len) (hb : 0 < e ∧ e + 8 * len ≤ 2 ^ 64) :
    ((BitVec.ofNat 64 (8 * o)).toNat + c) / 8 = o + c / 8 := by
  rw [BitVec.toNat_ofNat]; omega

theorem rc_j0 (o len e : Nat) (hl : o ≤ len) (hb : 0 < e ∧ e + 8 * len ≤ 2 ^ 64) :
    (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by
  rw [BitVec.toNat_ofNat]; omega

theorem rc_r (b : BitVec 64) (o p len c : Nat) (hr : (p + 2) / 2 + 10 ≤ len - o) (hl : o ≤ len)
    (hb : 0 < b.toNat ∧ b.toNat + 8 * len ≤ 2 ^ 64) (hc : 48 ≤ c ∧ c ≤ 72) :
    (b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 ((p + 2) / 2) * 8#64 + BitVec.ofNat 64 c - b).toNat / 8 =
      o + 6 + (p + 2) / 2 + (c - 48) / 8 := by
  rw [rc_ix8 b o ((p + 2) / 2) c (by omega)]; omega

theorem rc_v0 (p : Nat) (hp : p < 2 ^ 32) :
    BitVec.ofNat 64 ((p + 2) / 2 + 10) <<< 32 ||| 6#64 = pack 6 ((p + 2) / 2 + 4 + 6) :=
  key_regs rfl (by rw [BitVec.toNat_ofNat]; omega) (by decide) (by omega)

theorem rc_v1 (o p len n : Nat) (hr : (p + 2) / 2 + 10 ≤ len - o) (hl : o ≤ len) (hc : len ≤ 2 ^ 32)
    (hn : n < 2 ^ 32) : (BitVec.ofNat 64 o + 6#64) <<< 32 ||| BitVec.ofNat 64 n = pack n (o + 6) :=
  key_regs (by rw [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hn
    (by omega)

theorem rc_v3 (r : BitVec 64) (n : Nat) (h : r.toNat = n) (hn : n ≤ 5) : r <<< 32 ||| r = pack n n :=
  key_regs h h (by omega) (by omega)

theorem rc_v4 (o p len : Nat) (hr : (p + 2) / 2 + 10 ≤ len - o) (hl : o ≤ len) (hc : len ≤ 2 ^ 32) :
    (BitVec.ofNat 64 o + BitVec.ofNat 64 ((p + 2) / 2) + 6#64) <<< 32 ||| 1#64 = pack 1 (o + 6 + (p + 2) / 2) :=
  key_regs rfl (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by decide) (by omega)

theorem rc_v6 (v : BitVec 32) (q : Nat) (h : v.toNat = q) : 4294967296#64 ||| BitVec.setWidth 64 v = pack q 1 := by
  have hq : v.toNat < 2 ^ 32 := v.isLt
  exact key_regs (x := BitVec.setWidth 64 v) (y := 1#64) (by rw [BitVec.toNat_setWidth, ← h]; omega) rfl
    (by omega) (by decide)

theorem rc_v7 (o p len rhs : Nat) (b : BitVec 64) (hb : b.toNat = rhs) (hrhs : rhs < 2 ^ 32)
    (hr : (p + 2) / 2 + 10 ≤ len - o) (hl : o ≤ len) (hc : len ≤ 2 ^ 32) :
    (BitVec.ofNat 64 o + BitVec.ofNat 64 ((p + 2) / 2) + 8#64) <<< 32 ||| BitVec.setWidth 64 (BitVec.setWidth 32 b) =
      pack rhs (o + 6 + (p + 2) / 2 + 2) :=
  key_regs (by simp only [BitVec.toNat_setWidth]; omega) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    hrhs (by omega)

theorem rc_v8 : (4294967298#64 : BitVec 64) = pack 2 1 := rfl

theorem rc_v9 (w : BitVec 64) (lp : Nat) (h : w = BitVec.ofNat 64 lp) (hlp : lp < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 lp := by
  rw [h]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem rc_top (b : BitVec 64) (o w : Nat) :
    b + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (w + 10) * 8#64 = b + BitVec.ofNat 64 (8 * (o + 6 + w + 4)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem rc_nT (n : Nat) (h : n < 2 ^ 32) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega

theorem rc_s32 (e : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 e) = BitVec.ofNat 32 e := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- The ENV words after the CREC's first six stores (words `o .. o + 5`). -/
def rcEws6 (ews : List (BitVec 64)) (o wl name ty n : Nat) : List (BitVec 64) :=
  (((((ews.set o (pack 6 (wl + 4 + 6))).set (o + 1) (pack name (o + 6))).set (o + 2) (BitVec.ofNat 64 ty)).set
    (o + 3) (pack n n)).set (o + 4) (pack 1 (o + 6 + wl))).set (o + 5) 0#64

def rcEws (ews : List (BitVec 64)) (o wl name ty n qmk rhs lp : Nat) : List (BitVec 64) :=
  ((((rcEws6 ews o wl name ty n).set (o + 6 + wl) (pack qmk 1)).set (o + 6 + wl + 1) (pack rhs (o + 6 + wl + 2))).set
    (o + 6 + wl + 2) (pack 2 1)).set (o + 6 + wl + 3) (BitVec.ofNat 64 lp)

theorem rc_ews6_len (ews : List (BitVec 64)) (o wl name ty n : Nat) :
    (rcEws6 ews o wl name ty n).length = ews.length := by
  simp only [rcEws6, List.length_set]

theorem rc_ews_len (ews : List (BitVec 64)) (o wl name ty n qmk rhs lp : Nat) :
    (rcEws ews o wl name ty n qmk rhs lp).length = ews.length := by
  simp only [rcEws, rcEws6, List.length_set]

theorem rc_ews_agree (ews : List (BitVec 64)) (o wl name ty n qmk rhs lp : Nat) :
    AgreeBelow ews (rcEws ews o wl name ty n qmk rhs lp) o := by
  intro j hj
  simp (disch := omega) only [rcEws, rcEws6, rc_getD_set_ne]

theorem rc_ews_rec (ews : List (BitVec 64)) (o p name ty n qmk rhs lp : Nat)
    (h : o + 6 + (p + 2) / 2 + 4 ≤ ews.length) :
    RecWords (rcEws ews o ((p + 2) / 2) name ty n qmk rhs lp) o p name ty n qmk rhs lp := by
  unfold RecWords rcEws rcEws6
  simp (disch := first | omega | (simp only [List.length_set]; omega)) only [rc_getD_set_ne, rc_getD_set_eq,
    and_self, and_true, true_and]

/-! ## Machine-level helpers -/

variable [XHost]

theorem rc_stk_addr (r : BitVec 64) : r + 88#64 - BitVec.ofNat 64 D = r - 8#64 := by
  show r + 88#64 - BitVec.ofNat 64 96 = r - 8#64
  bv_omega

omit [XHost] in
/-- At a give-up: any heap, the caller's frame `R` kept. -/
theorem rc_any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A give-up end of `env_install_quot`. -/
theorem rc_out_end {V : Tables2} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (ha : GiveUp a) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false)
    (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) : (installQuotC V).Outcome D x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

omit [XHost] in
/-- The memory after a call whose post opens two ghost values under a pure fact. -/
theorem rc_sat_open2 {α β : Type} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F)) : ∃ a b, φ a b ∧ m ⊨ A ∗ B ∗ (C a b ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [SepProp.sepExists_sepConj, SepProp.sepConj_sepExists] at hh
  obtain ⟨a, b, hh⟩ := hh
  simp only [] at hh
  rw [SepProp.sepConj_assoc (⌜φ a b⌝), X86WP.Heap.sepConj_pure_left_comm, X86WP.Heap.sepConj_pure_left_comm,
    SepProp.pure_sepConj] at hh
  exact ⟨a, b, hh.1, h, hh.2, hk⟩

/-- `rc_sat_open2` under a WP judgement. -/
theorem rc_wpS_open2 {α β : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → Prop} {C : α → β → SepProp}
    (h : ∀ a b, φ a b → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a b ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ⌜φ a b⌝ ∗ C a b) ∗ F))) :=
  fun m hm => let ⟨a, b, hφ, hm'⟩ := rc_sat_open2 hm; h a b hφ m hm'

theorem rc_lowMem (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t s : MachineData) (sl : List (BitVec 64))
    (img : StoreImg2) (vi : V.Img) (e : EnvImg) : LowMem V x R ra t s sl img vi e =
    (((s.regs.rsp.toBitVec + 88#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* sl) ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec vi ∗
      EnvCells t.regs.r14.toBitVec e ∗ ((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lr) ∗
      X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 8192#64) x.hs ∗ F1.Decl.DeclCells t.regs.r14.toBitVec x.d) ∗
      R)) := rfl

theorem rc_lamC_pre (y : ConLecheX86.F2.Prove.Store.MkApp.Args) (u : MachineData) :
    ConLecheX86.F2.Prove.Store.mkLamC.pre y u = StoreCells2 u.regs.r15.toBitVec u.regs.r14.toBitVec y.img := rfl

theorem rc_lamC_post (y : ConLecheX86.F2.Prove.Store.MkApp.Args) (u v : MachineData) :
    ConLecheX86.F2.Prove.Store.mkLamC.post y u v = (∃∗ st' : Store, ∃∗ img' : StoreImg2,
      ⌜Store.mkLam2 y.st y.f y.a = some (v.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 y.img img'⌝ ∗
      StoreCells2 u.regs.r15.toBitVec u.regs.r14.toBitVec img') := rfl

/-- The rest of block b10 from `movq %rax, %r10` (after the room test). -/
def rcPB : Program := ⸨prog|
      movq %rax, %r10
      subq 1248(%r14), %r10
      shrq $3, %r10
      movq %r9, %rcx
      shlq $32, %rcx
      orq $6, %rcx
      movq %rcx, 0(%rax)
      leaq 6(%r10), %rcx
      shlq $32, %rcx
      movl 8(%r12), %edx
      orq %rdx, %rcx
      movq %rcx, 8(%rax)
      movl 16(%r12), %ecx
      movq %rcx, 16(%rax)
      movq %r13, %rcx
      shlq $32, %rcx
      orq %r13, %rcx
      movq %rcx, 24(%rax)
      leaq 6(%r10,%r11), %rdx
      movq %rdx, %rcx
      shlq $32, %rcx
      orq $1, %rcx
      movq %rcx, 32(%rax)
      movq $0, 40(%rax)
      leaq (%rax,%r11,8), %r8
      movl $1, %ecx
      shlq $32, %rcx
      movl 8240(%r14), %edi
      orq %rdi, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      leaq 2(%rdx), %rcx
      shlq $32, %rcx
      movl %ebx, %edi
      orq %rdi, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      movl $1, %ecx
      shlq $32, %rcx
      orq $2, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      movl 40(%rsp), %ecx
      movq %rcx, 48(%r8)
      leaq (%rax,%r9,8), %rcx
      movq %rcx, 1256(%r14)
      movl 8(%r12), %edx
      movl %r10d, 16(%r15,%rdx,4)
      movl (%rsi), %r8d
      addq $1, %r8
      xorl %r9d, %r9d⸩

/-- The rest of block b10 from `leaq (%rax,%r11,8), %r8` (after the CREC words 0-5). -/
def rcPC : Program := ⸨prog|
      leaq (%rax,%r11,8), %r8
      movl $1, %ecx
      shlq $32, %rcx
      movl 8240(%r14), %edi
      orq %rdi, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      leaq 2(%rdx), %rcx
      shlq $32, %rcx
      movl %ebx, %edi
      orq %rdi, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      movl $1, %ecx
      shlq $32, %rcx
      orq $2, %rcx
      movq %rcx, 48(%r8)
      addq $8, %r8
      movl 40(%rsp), %ecx
      movq %rcx, 48(%r8)
      leaq (%rax,%r9,8), %rcx
      movq %rcx, 1256(%r14)
      movl 8(%r12), %edx
      movl %r10d, 16(%r15,%rdx,4)
      movl (%rsi), %r8d
      addq $1, %r8
      xorl %r9d, %r9d⸩

/-- The rest of block b10 from `movl (%rsi), %r8d` (after the name word). -/
def rcPD : Program := ⸨prog|
      movl (%rsi), %r8d
      addq $1, %r8
      xorl %r9d, %r9d⸩

/-- `p ++ q` from `p` with the WP of `q` as its fall-through. -/
theorem rc_wpS_append {a b : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} (h : wpS a (fun s' => Program.wpC b Q E s') E s M) :
    wpS (a ++ b) Q E s M := by
  intro m hm k hk
  refine eventually_trans _ _ _ _ (h m hm k (infix_append_left hk)) ?_
  rintro ⟨d, pc⟩ hst
  rcases hst with ⟨hpc, hb⟩ | he
  · obtain rfl : pc = Host.addrOf (k + a.length) := hpc
    refine eventually_weaken _ _ _ _ ?_ (hb (k + a.length) (infix_append_right hk))
    intro st hst
    rcases hst with ⟨hpc', hq⟩ | he'
    · left; refine ⟨?_, hq⟩; rw [hpc', List.length_append, Nat.add_assoc]
    · right; exact he'
  · exact Eventually.done _ (Or.inr he)

/-- The memory of the tail: the stack frame, the store, the tables, ENV with the words `ws` and the top `top`,
the name table, DECL and BLOCK, the caller's frame. -/
def rcMem (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (sp S B : BitVec 64)
    (sl : List (BitVec 64)) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 64)) (top : BitVec 64) : SepProp :=
  memRegion (sp - 8#64) 8 ∗ StoreCells2 B S img ∗ ((sp + 88#64) ↦₆₄ ra.toBitVec) ∗
    ((sp + 80#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((sp + 72#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((sp + 64#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((sp + 56#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (sp ↦₆₄* sl) ∗
    ((V.cells S vi ∗ (((S + 1248#64) ↦₆₄ x.e.eb) ∗ ((S + 1256#64) ↦₆₄ top) ∗
      ((S + 1264#64) ↦₆₄ (x.e.eb + BitVec.ofNat 64 (8 * x.e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ ((S + 544#64) ↦₆₄ (x.e.rb + BitVec.ofNat 64 (8 * x.e.rt))) ∗
      ((S + 1392#64) ↦₆₄ x.e.rb) ∗ ((S + 1400#64) ↦₆₄ x.e.ob) ∗ ((S + 1448#64) ↦₆₄ x.e.mb) ∗
      (x.e.eb ↦₆₄* ws) ∗ (x.e.ob ↦₆₄* x.e.ows) ∗ (x.e.mb ↦₆₄* x.e.mws) ∗ (x.e.rb ↦₆₄* x.e.rws)) ∗
      ((S + 704#64) ↦₆₄ x.lr) ∗ X86WP.Heap.pointsToWords32 (S + 8192#64) x.hs ∗ F1.Decl.DeclCells S x.d) ∗ R)

/-- The facts the tests of t1 establish, used by the later parts. -/
structure RcFacts (V : Tables2) (x : Args V) (st' : Store) (img' : StoreImg2) : Prop where
  decl : x.E.declared st' x.cv.name = false
  room : (x.cv.lps.length + 2) / 2 + 10 ≤ x.e.ews.length - x.e.et
  p32 : x.cv.lps.length < 2 ^ 32
  nm32 : @LT.lt Nat _ x.cv.name (2 ^ 32)
  wA : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 1) 0#64)) = BitVec.ofNat 64 x.cv.name
  wB : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * x.j + 2) 0#64)) = BitVec.ofNat 64 x.cv.type
  nwl : @LT.lt Nat _ (x.cv.name + 5) img'.us.length
  cnt : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.bw.getD ((BitVec.ofNat 64 (8 * lpsOff V x)).toNat / 8) 0#64)) =
    BitVec.ofNat 64 x.cv.lps.length
  lob : lpsOff V x + (x.cv.lps.length + 2) / 2 ≤ x.d.bw.length
  lo32 : lpsOff V x < 2 ^ 32

/-- **Obligation of t2** (from `movq %rax, %r10`): `rax` = ENV top, `rsi` = the list's BLOCK address,
`r9` = the CREC's size, `r11` = the list's words; memory as at the tail's entry. -/
def rcObB (k : Nat) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (M : Nat)
    (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2) (vic : V.Img) (u : MachineData) : Prop :=
  RcFacts V x st' img' → ∀ (vcx vdx vdi v8 v10 : UInt64) (f : StatusFlags) (dm : DataMem),
    wpS rcPB
      (fun s' => Runs
        (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 +
          List.length b5 + List.length b6 + List.length b7 + List.length b8 + List.length b9 + List.length b10))
        s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      (fun a s' => Runs a s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      { regs :=
          { rax := ⟨x.e.eb + BitVec.ofNat 64 (8 * x.e.et)⟩, rbx := u.regs.rbx, rcx := vcx,
            rdx := vdx,
            rsi := ⟨x.d.bb + BitVec.ofNat 64 (8 * lpsOff V x)⟩, rdi := vdi, rsp := u.regs.rsp, rbp := u.regs.rbp,
            r8 := v8, r9 := ⟨BitVec.ofNat 64 ((x.cv.lps.length + 2) / 2 + 10)⟩, r10 := v10,
            r11 := ⟨BitVec.ofNat 64 ((x.cv.lps.length + 2) / 2)⟩, r12 := u.regs.r12, r13 := u.regs.r13,
            r14 := u.regs.r14, r15 := u.regs.r15 },
        zmms := u.zmms, status := f, df := u.df, dmem := dm }
      (SepProp.Satisfies (rcMem V x R ra t u.regs.rsp.toBitVec u.regs.r14.toBitVec u.regs.r15.toBitVec sl
        img' vic
        x.e.ews
        (x.e.eb + BitVec.ofNat 64 (8 * x.e.et))))

/-- **Obligation of t3** (from `leaq (%rax,%r11,8), %r8`): also `rdx` = A = top + 6 + W_L, `r10` = top; ENV words
0-5 of the CREC stored (`rcEws6`). -/
def rcObC (k : Nat) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (M : Nat)
    (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2) (vic : V.Img) (u : MachineData) : Prop :=
  RcFacts V x st' img' → ∀ (vcx vdi v8 : UInt64) (f : StatusFlags) (dm : DataMem),
    wpS rcPC
      (fun s' => Runs
        (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 +
          List.length b5 + List.length b6 + List.length b7 + List.length b8 + List.length b9 + List.length b10))
        s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      (fun a s' => Runs a s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      { regs :=
          { rax := ⟨x.e.eb + BitVec.ofNat 64 (8 * x.e.et)⟩, rbx := u.regs.rbx, rcx := vcx,
            rdx := ⟨BitVec.ofNat 64 x.e.et + BitVec.ofNat 64 ((x.cv.lps.length + 2) / 2) + 6#64⟩,
            rsi := ⟨x.d.bb + BitVec.ofNat 64 (8 * lpsOff V x)⟩, rdi := vdi, rsp := u.regs.rsp, rbp := u.regs.rbp,
            r8 := v8, r9 := ⟨BitVec.ofNat 64 ((x.cv.lps.length + 2) / 2 + 10)⟩, r10 := ⟨BitVec.ofNat 64 x.e.et⟩,
            r11 := ⟨BitVec.ofNat 64 ((x.cv.lps.length + 2) / 2)⟩, r12 := u.regs.r12, r13 := u.regs.r13,
            r14 := u.regs.r14, r15 := u.regs.r15 },
        zmms := u.zmms, status := f, df := u.df, dmem := dm }
      (SepProp.Satisfies (rcMem V x R ra t u.regs.rsp.toBitVec u.regs.r14.toBitVec u.regs.r15.toBitVec sl
        img' vic
        (rcEws6 x.e.ews x.e.et ((x.cv.lps.length + 2) / 2) x.cv.name x.cv.type (recN x.q))
        (x.e.eb + BitVec.ofNat 64 (8 * x.e.et))))

def rcObD (k : Nat) (V : Tables2) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (M : Nat)
    (sl : List (BitVec 64)) (lp rhs : Nat) (st' : Store) (img' : StoreImg2) (vic : V.Img) (u : MachineData) : Prop :=
  RcFacts V x st' img' → ∀ (vcx vdx vdi v8 v9 v10 v11 : UInt64) (f : StatusFlags) (dm : DataMem),
    wpS rcPD
      (fun s' => Runs
        (Host.addrOf (k + List.length b0 + List.length b1 + List.length b2 + List.length b3 + List.length b4 +
          List.length b5 + List.length b6 + List.length b7 + List.length b8 + List.length b9 + List.length b10))
        s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      (fun a s' => Runs a s' ((cuts V x R ra t).Tgt ((installQuotC V).Outcome D x R ra t) M))
      { regs :=
          { rax := ⟨x.e.eb + BitVec.ofNat 64 (8 * x.e.et)⟩, rbx := u.regs.rbx, rcx := vcx,
            rdx := vdx,
            rsi := ⟨x.d.bb + BitVec.ofNat 64 (8 * lpsOff V x)⟩, rdi := vdi, rsp := u.regs.rsp, rbp := u.regs.rbp,
            r8 := v8, r9 := v9, r10 := v10,
            r11 := v11, r12 := u.regs.r12, r13 := u.regs.r13,
            r14 := u.regs.r14, r15 := u.regs.r15 },
        zmms := u.zmms, status := f, df := u.df, dmem := dm }
      (SepProp.Satisfies (rcMem V x R ra t u.regs.rsp.toBitVec u.regs.r14.toBitVec u.regs.r15.toBitVec sl
        { img' with us := setNW img'.us x.cv.name x.e.et } vic
        (rcEws x.e.ews x.e.et ((x.cv.lps.length + 2) / 2) x.cv.name x.cv.type (recN x.q) (x.wk.get .quotMkName) rhs
          lp)
        (x.e.eb + BitVec.ofNat 64 (8 * (x.e.et + 6 + (x.cv.lps.length + 2) / 2 + 4)))))

end ConLecheX86.F2.Prove.Env.InstallQuot

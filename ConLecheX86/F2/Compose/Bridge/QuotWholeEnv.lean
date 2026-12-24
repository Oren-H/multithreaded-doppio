import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.Prove.Env.InstallV
import ConLecheX86.Prove.Env.TableLemmas
import ConLecheX86.F2.Prove.Env.TableLemmas
import ConLecheX86.F2.Prove.Env.InstallV
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuotCode
import ConLecheX86.Prove.Env.Laid
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Push
import ConLecheX86.F2.Prove.Env.PushLemmas
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Views2

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Compose.Bridge.QuotWhole
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.QuotWhole

def envAfter (e e2 : EnvImg) : EnvImg := { e2 with off := e.off ++ [e.et] }

theorem ge_node_of_viewN {st : Store} {h : Handle} {w : NodeN} (hv : st.viewN? h = some w) :
    st.node? h = some (.n w) := by
  unfold ConLecheX86.Model.Store.viewN? at hv
  split at hv
  · rename_i v hn
    cases hv
    exact hn
  · cases hv

theorem ge_viewN_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    ∃ w, st.viewN? h = some w := by
  cases hv : st.viewN? h with
  | none =>
    have h0 : st.decodeN h = none := by rw [ConLecheX86.Model.Store.decodeN.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w => exact ⟨w, rfl⟩

/-- A name handle that decodes is a name node. -/
theorem ge_liveN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) : IsNameN st h := by
  obtain ⟨w, hw⟩ := ge_viewN_of_decodeN hd
  exact ⟨w, ge_node_of_viewN hw⟩

theorem ge_decCV_parts {st : Store} {cv : CValH} {y : ConstantVal} (h : st.decCV cv = some y) :
    (st.decodeN cv.name).isSome = true ∧ (∀ p ∈ cv.lps, (st.decodeN p).isSome = true) ∧
      (st.decodeE cv.type).isSome = true := by
  simp only [ConLecheX86.Model.Store.decCV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, d, hd, -⟩ := h
  refine ⟨by rw [ha]; rfl, fun p hp => ?_, by rw [hd]; rfl⟩
  exact ConLecheX86.Link.EnvGrow.mapM_some_isSome (hb : cv.lps.mapM st.decodeN = some b) hp

theorem ge_fireLive {st : Store} {f : RecRuleFireH} {y : RecRuleFire} (h : st.decFire f = some y) :
    FireLive st f := by
  cases f with
  | plain => trivial
  | nested lv ps =>
    simp only [ConLecheX86.Model.Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    exact ⟨fun l hl => ConLecheX86.Link.EnvGrow.mapM_some_isSome (ha : lv.mapM st.decodeL = some a) hl,
      fun p hp => ConLecheX86.Link.EnvGrow.mapM_some_isSome (hb : ps.mapM st.decodeE = some b) hp⟩
  | levels lv =>
    simp only [ConLecheX86.Model.Store.decFire, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, -⟩ := h
    exact fun l hl => ConLecheX86.Link.EnvGrow.mapM_some_isSome (ha : lv.mapM st.decodeL = some a) hl

/-- A rule that decodes: its constructor name decodes and its fire data decode. -/
theorem ge_decRule_parts {st : Store} {rl : RecRuleH} (h : (st.decRule rl).isSome = true) :
    (st.decodeN rl.ctor).isSome = true ∧ FireLive st rl.fire := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  simp only [ConLecheX86.Model.Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hy
  obtain ⟨n, hn, f, hf, r, hr, -⟩ := hy
  exact ⟨by rw [hn]; rfl, ge_fireLive hf⟩

/-- NAMES of a record that decodes. -/
theorem ge_cnames {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) : CNames st c := by
  cases c with
  | ctorInfo v nP nF T =>
    simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    exact ge_liveN (by rw [hb]; rfl)
  | recInfo v mI rP isK rs =>
    simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    intro rl hrl
    exact ge_liveN (ge_decRule_parts (ConLecheX86.Link.EnvGrow.mapM_some_isSome hb hrl)).1
  | indInfo v caps =>
    simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    simp only [ConLecheX86.Model.Store.decCaps, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨x, hx, y, hy, -⟩ := hb
    exact ⟨fun n hn => ge_liveN (ConLecheX86.Link.EnvGrow.mapM_some_isSome
        (hy : caps.ctors.mapM st.decodeN = some y) hn),
      fun n hn => ge_liveN (ConLecheX86.Link.EnvGrow.mapM_some_isSome
        (hx : caps.all.mapM st.decodeN = some x) hn)⟩
  | axiomInfo _ => trivial
  | defnInfo _ _ _ => trivial
  | thmInfo _ => trivial

/-- LIVES of a record that decodes. -/
theorem ge_constLive {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    ConstLive st c := by
  obtain ⟨h1, h2, -⟩ := ge_decCV_parts (ConLecheX86.Link.EnvGrow.decCI_cv h)
  refine ⟨ge_liveN h1, fun p hp => ge_liveN (h2 p hp), ?_⟩
  cases c with
  | recInfo v mI rP isK rs =>
    simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    intro rl hrl
    exact (ge_decRule_parts (ConLecheX86.Link.EnvGrow.mapM_some_isSome hb hrl)).2
  | _ => trivial

/-- DECODES of a record that decodes. -/
theorem ge_constDecs {st : Store} {c : CInfoH} {ci : ConstantInfo} (h : st.decCI c = some ci) :
    ConstDecs st c := by
  obtain ⟨h1, h2, -⟩ := ge_decCV_parts (ConLecheX86.Link.EnvGrow.decCI_cv h)
  refine ⟨h1, h2, fun cv v hint hc => ?_, fun cv mI rP isK rules hc rl hrl => ?_⟩
  · subst hc
    simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    rw [hb]; rfl
  · subst hc
    simp only [ConLecheX86.Model.Store.decCI, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, -⟩ := h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.EnvGrow.mapM_some_isSome hb hrl)
    simp only [ConLecheX86.Model.Store.decRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hy
    obtain ⟨n, hn, f, hf, r, hr, -⟩ := hy
    rw [hr]; rfl

/-! ## The store and the table after the install -/

section Step
variable (wk : Wk) (st : Store) (E : EnvT) (c : CInfoH)

theorem ge_st2_decl :
    (Block.instStep wk (st, E) c).1.decl = (st.setDecl c.cv.name (E.consts.size + 1)).decl := by
  unfold Block.instStep
  dsimp only
  split <;> rfl

theorem ge_st2_nodes : (Block.instStep wk (st, E) c).1.nodes = st.nodes := by
  unfold Block.instStep
  dsimp only
  split <;> rfl

theorem ge_st2_top : (Block.instStep wk (st, E) c).1.top = st.top := by
  unfold Block.instStep
  dsimp only
  split <;> rfl

theorem ge_st2_cap : (Block.instStep wk (st, E) c).1.cap = st.cap := by
  unfold Block.instStep
  dsimp only
  split <;> rfl

theorem ge_st2_ctx : (Block.instStep wk (st, E) c).1.ctx = st.ctx := by
  unfold Block.instStep
  dsimp only
  split <;> rfl

theorem ge_st2_ext : st.Ext (Block.instStep wk (st, E) c).1 :=
  ⟨fun h ent he => by rw [ge_st2_nodes]; exact he, Nat.le_of_eq (ge_st2_top wk st E c).symm,
    ge_st2_cap wk st E c, ge_st2_ctx wk st E c⟩

theorem ge_st2_node? (g : Handle) : (Block.instStep wk (st, E) c).1.node? g = st.node? g := by
  show ((Block.instStep wk (st, E) c).1.nodes[g]?).map Entry.node = (st.nodes[g]?).map Entry.node
  rw [ge_st2_nodes]

theorem ge_declOf2 (m : Handle) :
    (Block.instStep wk (st, E) c).1.declOf m = if m = c.cv.name then E.consts.size + 1 else st.declOf m := by
  rw [declOf_eq (ge_st2_decl wk st E c) m]
  exact declOf_setDecl st c.cv.name (E.consts.size + 1) m

end Step

/-- A declaration number of the table's view names one of its constants. -/
theorem ge_declLt {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg}
    (hR : EnvRep st (EnvV.ofT E wk) img e) : ∀ h k, st.declOf h = k + 1 → k < E.consts.size := by
  intro h k hd
  obtain ⟨v, hv⟩ := hR.decl_name h (by omega)
  have ho := (hR.word h v hv).2 k hd
  have hoff_len : e.off.length = E.consts.size := hR.off_len
  have := (List.getElem?_eq_some_iff.mp ho).1
  omega

/-- The new name is not declared before the install. -/
theorem ge_declOf_zero {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {n : Handle}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (hfresh : E.declared st n = false) : st.declOf n = 0 := by
  cases hd : st.declOf n with
  | zero => rfl
  | succ k =>
    exfalso
    have hk := ge_declLt hR n k hd
    have hT : E.declared st n = true := by
      show (E.findH st n).isSome = true
      rw [findH_succ hd, Array.getElem?_eq_getElem hk]; rfl
    rw [hT] at hfresh
    cases hfresh

theorem ge_findV {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (n : Handle) :
    (EnvV.ofT (Block.instStep wk (st, E) c).2 wk).findV (Block.instStep wk (st, E) c).1 n =
      if n = c.cv.name then some c else (EnvV.ofT E wk).findV st n := by
  have hlt := ge_declLt hR
  show EnvT.findH (Block.instStep wk (st, E) c).1 { E with consts := E.consts.push c } n =
    if n = c.cv.name then some c else E.findH st n
  unfold EnvT.findH
  rw [ge_declOf2 wk st E c n]
  by_cases hn : n = c.cv.name
  · rw [ite_eq_left hn, ite_eq_left hn]
    show (E.consts.push c)[E.consts.size]? = some c
    rw [Array.getElem?_push, ite_eq_left rfl]
  · rw [ite_eq_right hn, ite_eq_right hn]
    cases hd : st.declOf n with
    | zero => rfl
    | succ k =>
      show (E.consts.push c)[k]? = E.consts[k]?
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (hlt n k hd))]

theorem ge_findTableV {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (h0 : ConLecheX86.F2.Prove.Env.nw img.us c.cv.name = 0) (T : Handle) :
    (EnvV.ofT (Block.instStep wk (st, E) c).2 wk).findTableV (Block.instStep wk (st, E) c).1 T =
      if T = c.cv.name then none else (EnvV.ofT E wk).findTableV st T := by
  unfold EnvV.findTableV
  rw [ge_findV hR]
  by_cases hT : T = c.cv.name
  · rw [ite_eq_left hT, ite_eq_left hT]
    show (if (some c).isSome = true then E.tables.toList.reverse.find? (·.structName == T) else none) = none
    rw [ite_eq_left (show (some c).isSome = true from rfl), List.find?_eq_none]
    intro t ht hp
    have ht' : t ∈ (EnvV.ofT E wk).base.tables.toList := List.mem_reverse.mp ht
    obtain ⟨k, c', o, -, -, -, -, hw, ho⟩ := ConLecheX86.F2.Prove.Env.EnvRep.table_mem hR ht'
    have hn : t.structName = T := by simpa using hp
    rw [hn, hT, h0] at hw
    omega
  · rw [ite_eq_right hT, ite_eq_right hT]
    rfl

theorem ge_found {P : Store → CInfoH → Prop} {st : Store} {E : EnvT} {wk : Wk} {img : StoreImg2} {e : EnvImg}
    {c : CInfoH} (hR : EnvRep st (EnvV.ofT E wk) img e)
    (hext : ∀ c', P st c' → P (Block.instStep wk (st, E) c).1 c')
    (hold : ∀ n c', (EnvV.ofT E wk).findV st n = some c' → P st c') (hnew : P st c) :
    ∀ n c', (EnvV.ofT (Block.instStep wk (st, E) c).2 wk).findV (Block.instStep wk (st, E) c).1 n = some c' →
      P (Block.instStep wk (st, E) c).1 c' := by
  intro n c' hf
  rw [ge_findV hR] at hf
  by_cases hn : n = c.cv.name
  · rw [ite_eq_left hn] at hf
    have hc : c' = c := (Option.some.inj hf).symm
    rw [hc]
    exact hext c hnew
  · rw [ite_eq_right hn] at hf
    exact hext c' (hold n c' hf)

/-! ## Words of the image -/

/-- The high half of `u64At us i` is unit `i + 1`. -/
theorem ge_u64At_div (us : List (BitVec 32)) (i : Nat) : (u64At us i).toNat / 2 ^ 32 = (us.getD (i + 1) 0).toNat := by
  unfold u64At
  have hb : (us.getD i 0).toNat < 2 ^ 32 := (us.getD i 0).isLt
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, Nat.add_comm,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]

theorem ge_u64At_div_setNW (us : List (BitVec 32)) (h v i : Nat) (hi : i + 1 ≠ h + 4) :
    (u64At (setNW us h v) i).toNat / 2 ^ 32 = (u64At us i).toNat / 2 ^ 32 := by
  rw [ge_u64At_div, ge_u64At_div, ConLecheX86.F2.Prove.Env.setNW_getD_ne (Ne.symm hi)]

theorem ge_flagNumW_setNW (us : List (BitVec 32)) (h v i : Nat) (hi : i + 1 ≠ h + 4) :
    flagNumW (u64At (setNW us h v) i) = flagNumW (u64At us i) := by
  unfold flagNumW
  rw [ge_u64At_div_setNW us h v i hi]

theorem ge_shr_flag (w : BitVec 64) : (w >>> 32).toNat % 32 = flagNumW w := by
  unfold flagNumW
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ge_shr_setNW (us : List (BitVec 32)) (h v i : Nat) (hi : i + 1 ≠ h + 4) :
    ((u64At (setNW us h v) i) >>> 32).toNat % 32 = ((u64At us i) >>> 32).toNat % 32 := by
  rw [ge_shr_flag, ge_shr_flag]
  exact ge_flagNumW_setNW us h v i hi

theorem ge_name_apart {st : Store} (hwf : st.WF2) {g n0 : Handle} {v w : NodeN} (hg : st.node? g = some (.n v))
    (hn : st.node? n0 = some (.n w)) : g + 4 + 1 ≠ n0 + 4 := by
  have hg' : (st.nodes[g]?).map Entry.node = some (.n v) := hg
  have hn' : (st.nodes[n0]?).map Entry.node = some (.n w) := hn
  rw [Option.map_eq_some_iff] at hg' hn'
  obtain ⟨eg, heg, hvg⟩ := hg'
  obtain ⟨en, hen, hvn⟩ := hn'
  have p1 := hwf.parity g eg heg (by rw [hvg]; rfl)
  have p2 := hwf.parity n0 en hen (by rw [hvn]; rfl)
  simp only [Handle] at *
  omega

/-- NAME FLAGS after a name-word store at a name node `n0`, over a store with the same nodes. -/
theorem ge_flags {st st' : Store} {wk : Wk} {us : List (BitVec 32)} {n0 o : Nat}
    (h : NameFlagsOK st wk us) (hnode : ∀ g, st'.node? g = st.node? g) (hwf : st.WF2) {w : NodeN}
    (hn0 : st.node? n0 = some (.n w)) :
    NameFlagsOK st' wk (setNW us n0 o) := by
  intro g v hg
  rw [hnode] at hg
  have hf := h g v hg
  unfold NFlagW at hf ⊢
  rw [ge_flagNumW_setNW us n0 o (g + 4) (ge_name_apart hwf hg hn0)]
  exact hf

/-- EXACT OPERATION FLAGS after a name-word store at a name node `n0`, over a store with the same nodes and a view
with the same well-known names. -/
theorem ge_flagsX {st st' : Store} {fe fe' : EnvV} {us : List (BitVec 32)} {n0 o : Nat}
    (h : NameFlagsX st fe us) (hnode : ∀ g, st'.node? g = st.node? g) (hw : fe'.wk = fe.wk) (hwf : st.WF2)
    {w : NodeN} (hn0 : st.node? n0 = some (.n w)) :
    NameFlagsX st' fe' (setNW us n0 o) := by
  intro g v hg op
  rw [hnode] at hg
  rw [natBinOpOfH?_wk hw g, ge_shr_setNW us n0 o (g + 4) (ge_name_apart hwf hg hn0)]
  exact h g v hg op

theorem ge_decls {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hR : EnvRep st V img e) :
    DeclWordOK2 st img.us := by
  intro h hd
  obtain ⟨v, hv⟩ := ge_liveN hd
  have hw := (hR.word h v hv).1
  have e1 : (u64At img.us (h + 4)).toNat % 2 ^ 32 = nw img.us h := by
    show _ = (u64At img.us (h + 4)).toNat / 2 ^ 0 % 2 ^ 32
    rw [Nat.pow_zero, Nat.div_one]
  show (u64At img.us (h + 4)).toNat % 2 ^ 32 = 0 ↔ st.declOf h = 0
  rw [e1]
  exact hw.symm

/-! ## THE TABLE DECODES -/

theorem ge_mapM_isSome_iff {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.mapM f).isSome = true ↔ ∀ a ∈ l, (f a).isSome = true
  | [] => by simp
  | a :: l => by
    have ih := ge_mapM_isSome_iff f l
    simp only [List.mapM_cons, List.mem_cons, forall_eq_or_imp]
    cases h : f a <;> cases h2 : l.mapM f <;> simp_all

theorem ge_decode_isSome_of {st : Store} {E : EnvT} (hc : ∀ c ∈ E.consts.toList, (st.decCI c).isSome = true)
    (ht : ∀ t ∈ E.tables.toList, (st.decPT t).isSome = true) : (E.decode st).isSome = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((ge_mapM_isSome_iff st.decCI _).2 hc)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((ge_mapM_isSome_iff st.decPT _).2 ht)
  simp [EnvT.decode, ha, hb]

theorem ge_decode_parts {st : Store} {E : EnvT} (h : (E.decode st).isSome = true) :
    (∀ c ∈ E.consts.toList, (st.decCI c).isSome = true) ∧ ∀ t ∈ E.tables.toList, (st.decPT t).isSome = true := by
  unfold EnvT.decode at h
  cases ha : E.consts.toList.mapM st.decCI with
  | none => simp [ha] at h
  | some a =>
    cases hb : E.tables.toList.mapM st.decPT with
    | none => simp [ha, hb] at h
    | some b =>
      exact ⟨(ge_mapM_isSome_iff _ _).1 (by rw [ha]; rfl), (ge_mapM_isSome_iff _ _).1 (by rw [hb]; rfl)⟩

/-- THE TABLE DECODES after the push of a record that decodes. -/
theorem ge_envDec {st st' : Store} {E : EnvT} {wk wk' : Wk} {c : CInfoH} {ci : ConstantInfo}
    (h : EnvDec st (EnvV.ofT E wk)) (hx : st.Ext st') (hdec : st.decCI c = some ci) :
    EnvDec st' (EnvV.ofT { E with consts := E.consts.push c } wk') := by
  have h' : EnvDec st' (EnvV.ofT E wk) := h.of_step hx
  have hp : (E.decode st').isSome = true := h'
  obtain ⟨h1, h2⟩ := ge_decode_parts hp
  have hc' : st'.decCI c = some ci := ConLecheX86.Link.decCI_ext hx hdec
  show (EnvT.decode st' { E with consts := E.consts.push c }).isSome = true
  apply ge_decode_isSome_of
  · intro c' hc
    have hc2 : c' ∈ E.consts.toList ++ [c] := by
      have h3 : c' ∈ (E.consts.push c).toList := hc
      rwa [Array.toList_push] at h3
    rcases List.mem_append.mp hc2 with h4 | h4
    · exact h1 c' h4
    · rw [List.mem_singleton.mp h4, hc']; rfl
  · intro t ht
    exact h2 t ht

theorem ge_rep {st : Store} {E : EnvT} {wk : Wk} {img img2 : StoreImg2} {e e2 : EnvImg} {c : CInfoH} {v : NodeN}
    (hR : EnvRep st (EnvV.ofT E wk) img e) (hok : StoreImgOK2 st img)
    (hnode : st.node? c.cv.name = some (.n v)) (hfresh : E.declared st c.cv.name = false)
    (hpush : ConLecheX86.F2.Prove.Env.InstallQuot.PushOK img e c img2 e2) :
    StoreImgOK2 (Block.instStep wk (st, E) c).1 img2 ∧
      EnvRep (Block.instStep wk (st, E) c).1 (EnvV.ofT (Block.instStep wk (st, E) c).2 wk) img2
        (envAfter e e2) := by
  obtain ⟨hpimg, heb, hlen, hoff, hob, hows, hn, hmb, hmws, hrb, hrws, hrt, hbelow, het, hetle, hcrec, hc5, hL⟩ := hpush
  have hroom : e.et + crecSize e2.ews e.et ≤ e.ews.length := by rw [← het]; exact hetle
  rw [het] at hcrec
  have henv : envAfter e e2 = installImg e e2.ews (crecSize e2.ews e.et) := by
    unfold envAfter installImg
    rw [← het, heb, hob, hows, hn, hmb, hmws, hrb, hrws, hrt]
  obtain ⟨hok1, hR1⟩ :=
    ConLecheX86.F2.Prove.Env.EnvRep.install hR hok hnode hfresh hroom hlen hbelow hcrec rfl hc5 hL.1 hL.2.1
  subst hpimg
  rw [henv]
  refine ⟨?_, ?_⟩
  · unfold Block.instStep
    dsimp only
    split
    · exact ConLecheX86.F2.Prove.Env.InstallV.storeImgOK_setLitRes hok1 _ _
    · exact hok1
  · unfold Block.instStep
    dsimp only
    split
    · exact ConLecheX86.F2.Prove.Env.InstallV.envRep_setLitRes hR1 _ _
    · exact hR1

/-! ## The theorem -/

theorem envOKW_install {st : Store} {E : EnvT} {wk : Wk} {img img2 : StoreImg2} {e e2 : EnvImg} {c : CInfoH}
    {ci : ConstantInfo}
    (hE : ConLecheX86.F2.Prove.F7.EnvOKW (EnvV.ofT E wk) st img e) (hok : StoreImgOK2 st img)
    (hdec : st.decCI c = some ci) (hfresh : E.declared st c.cv.name = false)
    (hpush : ConLecheX86.F2.Prove.Env.InstallQuot.PushOK img e c img2 e2) :
    StoreImgOK2 (Block.instStep wk (st, E) c).1 img2 ∧
      ConLecheX86.F2.Prove.F7.EnvOKW (EnvV.ofT (Block.instStep wk (st, E) c).2 wk) (Block.instStep wk (st, E) c).1
        img2 (envAfter e e2) := by
  have hR := hE.rep
  have hx := ge_st2_ext wk st E c
  have hnd := ge_st2_node? wk st E c
  have hcv := ge_decCV_parts (ConLecheX86.Link.EnvGrow.decCI_cv hdec)
  obtain ⟨v, hnode⟩ := ge_liveN hcv.1
  have hd0 : st.declOf c.cv.name = 0 := ge_declOf_zero hR hfresh
  have h0 : ConLecheX86.F2.Prove.Env.nw img.us c.cv.name = 0 := ((hR.word c.cv.name v hnode).1).mp hd0
  have hws := congrArg StoreImg2.us hpush.1
  obtain ⟨hok2, hR2⟩ := ge_rep hR hok hnode hfresh hpush
  refine ⟨hok2, ?_⟩
  exact
    { rep := hR2
      names := ge_found (P := CNames) hR (fun c' h => CNames.ext hx h) hE.names (ge_cnames hdec)
      types := ge_found (P := fun s x => (s.decodeE x.cv.type).isSome = true) hR
        (fun c' h => isSome_decodeE_of_ext hx h) hE.types hcv.2.2
      tctors := by
        intro T tb hf
        rw [ge_findTableV hR h0] at hf
        by_cases hT : T = c.cv.name
        · rw [ite_eq_left hT] at hf; cases hf
        · rw [ite_eq_right hT] at hf; exact IsNameN.ext hx (hE.tctors T tb hf)
      lives := ge_found (P := ConstLive) hR (fun c' h => ConstLive.ext hx h) hE.lives (ge_constLive hdec)
      tbodies := by
        intro T tb hf b hb
        rw [ge_findTableV hR h0] at hf
        by_cases hT : T = c.cv.name
        · rw [ite_eq_left hT] at hf; cases hf
        · rw [ite_eq_right hT] at hf; exact isSome_decodeE_of_ext hx (hE.tbodies T tb hf b hb)
      decs := ge_found (P := ConstDecs) hR (fun c' h => ConstDecs.ext hx h) hE.decs (ge_constDecs hdec)
      flags := by
        rw [hws]
        exact ge_flags hE.flags hnd hok.wf2 hnode
      wkN := WkNames.ext hx hE.wkN
      envDec := ge_envDec hE.envDec hx hdec
      decls := ge_decls hR2
      flagsX := by
        rw [hws]
        exact ge_flagsX hE.flagsX hnd rfl hok.wf2 hnode
      ovlDec := ConLecheX86.Prove.F7.OvlDec.ofT }

end ConLecheX86.F2.Compose.Bridge.QuotWhole

/-! Axiom guards: every theorem of this file on the three standard axioms. -/

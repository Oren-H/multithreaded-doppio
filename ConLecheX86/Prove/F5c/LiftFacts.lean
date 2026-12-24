import ConLecheX86.Compose.LinkF8.Ct
import ConLecheX86.Prove.F5c.CtAtC
import ConLecheX86.Prove.F5c.ConstAtC
import ConLecheX86.Prove.Env.Push
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.M3a.LevelInstLink
import ConLecheX86.Prove.F7.KFacts
import ConLecheX86.Prove.View.LitView

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore FreshW NameOK)

namespace ConLecheX86.Prove.F5c.Lift.Facts

/-! ## Spans -/

theorem entry_of_node {st : Store} {h : Handle} {v : Node} (hv : st.node? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = v := by
  change st.nodes[h]?.map Entry.node = some v at hv
  exact Option.map_eq_some_iff.mp hv

/-! ## What the put does to the words -/

/-! ## Word counts -/

theorem words_e (v : NodeE) : 3 ≤ (Node.e v).words := by
  cases v <;> simp only [Node.words] <;> (try split) <;> lia

theorem words_n (v : NodeN) : 3 ≤ (Node.n v).words := by
  cases v <;> simp only [Node.words] <;> lia

/-! ## Bit 11 after bit 10 is cleared -/

/-! ## The store image after the write of a half of word `k + 3` -/

/-! ## The other tables of the store -/

theorem BvarOK.res {st : Store} {b : BvarImg} (hb : BvarOK st b) (r : HSet) : BvarOK { st with res := r } b :=
  ⟨hb.len, hb.sound, hb.complete⟩

/-! ## The environment -/

/-- NAMES does not read the R set. -/
theorem NamesOK.res {st : Store} {fe : EnvV} (h : F7.NamesOK st fe) (r : HSet) : F7.NamesOK { st with res := r } fe :=
  fun n c hf => by
    have hc := h n c hf
    cases c <;> exact hc

/-! ## The kept tables besides T8 / T9 -/

theorem XRel.congr {s s' : RState} {t : XImg} (hr : XRel s t) (hx : s'.xrec = s.xrec) (hl : s'.xLog = s.xLog)
    (hq : s'.xRecLim = s.xRecLim := by first | rfl | assumption) (h2 : s'.xrec2 = s.xrec2 := by first | rfl | assumption)
    (h3 : s'.x2Off = s.x2Off := by first | rfl | assumption) : XRel s' t := by
  refine ⟨hr.ok, hr.inv, ?_, ?_, hr.top, ?_, ?_, ?_, ?_, by rw [h2]; exact hr.two, hr.twoNe, hr.off.trans h3.symm⟩
  · rw [hl]; exact hr.lg
  · rw [hl]; exact hr.limit
  · rw [hq]; exact hr.rlim
  · rw [hx]; exact hr.size
  · intro h hh; rw [hx]; exact hr.map h hh
  · intro h hh; rw [hx]; exact hr.big h hh

theorem PairRel.congr {s s' : RState} {p : PairImg} {h : ConLecheX86.F2.Prove.Kept.PairHome.HImg} (hr : PairRel s p h) (h1 : s'.pairTab = s.pairTab) (h2 : s'.lgen = s.lgen)
    (h3 : s'.pairLog = s.pairLog) : PairRel s' p h := ConLecheX86.Prove.Kept.PairRel.congr hr h1 h2 h3

theorem SideRel.congr {s s' : RState} {r q : DImg} (hr : View.SideRel s r q) (h1 : s'.sideLog = s.sideLog)
    (h2 : s'.ruleC = s.ruleC) (h3 : s'.leqvC = s.leqvC) (h4 : s'.spareC = s.spareC := by rfl) : View.SideRel s' r q := by
  refine ⟨by rw [h1]; exact hr.rlg, by rw [h1]; exact hr.qlg, hr.rshape, hr.qshape, fun i => ?_, fun i => ?_, hr.spare.1, fun i hi => by rw [h4]; exact hr.spare.2 i hi⟩
  · rw [h2]; exact hr.rule i
  · rw [h3]; exact hr.leqv i

/-- The store with its R set changed has grown (M1's `Ext`: the node map, the top and the capacity are the same). -/
theorem ext_res (st : Store) (r : HSet) : st.Ext { st with res := r } := ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩

/-! ## The model's runs -/

/-- The model's refresh at a put site changes only the store. -/
theorem freshFor_shape {s s1 : RState} {fe : EnvV} {k : Handle} (h : s.freshFor fe k = some s1) :
    s1 = { s with store := s1.store } := by
  rw [M.freshFor_def] at h
  split at h
  · cases h; rfl
  · rw [fresh_eq] at h
    cases hm : freshStore s.store fe k with
    | none => rw [hm] at h; cases h
    | some p => rw [hm] at h; cases h; rfl

theorem ctPutS_live (s : RState) (k v : Handle) :
    ∃ m, ConLecheX86.Compose.LinkF8.ctPutS s k v = { s with constTy := m } ∧
      ∀ h w, m.get? h = some w → s.constTy.get? h = some w ∨ w = v := by
  unfold ConLecheX86.Compose.LinkF8.ctPutS
  split
  · refine ⟨_, rfl, fun h w hw => ?_⟩
    rcases Memo.get?_put hw with ⟨-, hv⟩ | ho
    · exact Or.inr hv.symm
    · exact Or.inl ho
  · exact ⟨s.constTy, rfl, fun _ _ hw => Or.inl hw⟩

theorem cvPutS_live (s : RState) (k v : Handle) :
    ∃ m, ConLecheX86.Compose.LinkF8.cvPutS s k v = { s with constVal := m } ∧
      ∀ h w, m.get? h = some w → s.constVal.get? h = some w ∨ w = v := by
  unfold ConLecheX86.Compose.LinkF8.cvPutS
  split
  · refine ⟨_, rfl, fun h w hw => ?_⟩
    rcases Memo.get?_put hw with ⟨-, hv⟩ | ho
    · exact Or.inr hv.symm
    · exact Or.inl ho
  · exact ⟨s.constVal, rfl, fun _ _ hw => Or.inl hw⟩

/-- No node is kept where the value is none or the mark. -/
theorem constTy_filter_none {o : Option Handle} (h : ∀ v, o = some v → v ≤ 1) : (o.filter fun i => decide (1 < i)) = none := by
  cases o with
  | none => rfl
  | some v => exact Option.filter_some_neg (by have := h v rfl; simp; lia)

theorem constTyAtFH_hit {fe : EnvV} {compute : Handle → RM Handle} {k v : Handle} {σ : RState}
    (h : σ.constTy.get? k = some v) (h1 : 1 < v) : constTyAtFH fe compute k σ = .ok (v, σ) := by
  have hf : ((some v).filter fun i => decide (1 < i)) = some v := Option.filter_some_pos (by simp [h1])
  simp only [constTyAtFH, probeConstTyAt, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure, h, hf]

/-- **A hit of T9.** -/
theorem constValAtFH_hit {fe : EnvV} {compute : Handle → RM Handle} {k v : Handle} {σ : RState}
    (h : σ.constVal.get? k = some v) : constValAtFH fe compute k σ = .ok (v, σ) := by
  simp only [constValAtFH, probeConstVal, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, Except.bind, Except.pure, h]

/-- The level list of a const node that decodes decodes. -/
theorem levels_decode {st : Store} (hwf : st.WF) {k n us : Handle} (hk : st.viewE? k = some (.const n us))
    (hd : (st.decodeE k).isSome) {usL : List Handle} (hl : st.viewLs? us = some usL) :
    ∃ Us, st.decodeLList usL = some Us := by
  rw [ConLecheX86.Link.decodeE_of_view hwf hk] at hd
  simp only [] at hd
  cases hls : st.decodeLs us with
  | none =>
    rw [hls] at hd
    cases st.decodeN n <;> simp [opt2] at hd
  | some US =>
    obtain ⟨hs, hv, -, hl'⟩ := ConLecheX86.Link.decodeLs_inv hls
    rw [hl] at hv; cases hv
    exact ⟨US, hl'⟩

/-! ## What the put leaves -/

theorem viewE_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) : (st.viewE? c).isSome := by
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

/-! ## The store's R set is not read by the views -/

end ConLecheX86.Prove.F5c.Lift.Facts

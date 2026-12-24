module

public import ConLecheX86.F2.Models.Head.LinkRun

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

/-- The laws do not name the rank either. -/
theorem FnsLink.ranked {P env : Env} {w : WmP} (h : FnsLink P env w) (r : Nat) : FnsLink P env { w with rank := r } :=
  ⟨h.knot, h.envwf, h.natk, h.link, h.cvLen, h.force, h.inst, h.lv, h.lr, h.iota, h.iotaRec, h.seenBy, h.askRaw, h.enter, h.leave, h.num, h.opKind, h.opRec, h.tabLv, h.tabSucc,
    h.numOp, h.head, h.apps, h.keepHead⟩

theorem decodeList_getElem {st : Store} : ∀ {xs : List Handle} {Xs : List Expr}, st.decodeList xs = some Xs → ∀ j (h1 : j < xs.length) (h2 : j < Xs.length),
    st.decodeE xs[j] = some Xs[j]
  | [], _, _, j, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | x :: xs, Xs, h, j, h1, h2 => by
    obtain ⟨b, bs, hb, hbs, rfl⟩ := rd_mapM_cons h
    cases j with
    | zero => exact hb
    | succ j => exact decodeList_getElem (xs := xs) hbs j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- The handles that `wm_core` writes, from the top down: the first `i` arguments, the last of them first; then the others, the last first. -/
def coreSlots (args : List Handle) (i : Nat) : List Handle := (args.take i).reverse ++ (args.drop i).reverse

section Start

variable {st : Store} {d i : Nat} {env : Env} {A : Area} {args : List Handle} {As : List Expr}

theorem coreSlots_length : (coreSlots args i).length = args.length := by
  unfold coreSlots; simp only [List.length_append, List.length_reverse, List.length_take, List.length_drop]; omega

theorem coreSlots_lt (hi : i ≤ args.length) : ∀ {m : Nat} (h : m < (coreSlots args i).length) (hm : m < i), (coreSlots args i)[m] = args[i - 1 - m]'(by omega) := by
  unfold coreSlots
  intro m h hm
  have hlv : (args.take i).length = i := by rw [List.length_take]; omega
  rw [List.getElem_append_left (by rw [List.length_reverse, hlv]; exact hm), List.getElem_reverse, List.getElem_take]
  congr 1
  rw [hlv]

theorem coreSlots_ge (hi : i ≤ args.length) : ∀ {j : Nat} (hj : i + j < args.length) (h : args.length - 1 - j < (coreSlots args i).length),
    (coreSlots args i)[args.length - 1 - j] = args[i + j] := by
  unfold coreSlots
  intro j hj h
  have hlv : (args.take i).length = i := by rw [List.length_take]; omega
  rw [List.getElem_append_right (by rw [List.length_reverse, hlv]; omega), List.getElem_reverse, List.getElem_drop]
  congr 1
  rw [List.length_drop, List.length_reverse, hlv]; omega

/-- **The arguments stand in the last slots.** -/
theorem start_slots (hwf : st.WF) (hw : A.Wf) (hd : st.decodeList args = some As) (hg : ∀ a ∈ As, GdL d 0 a) (hl : args.length ≤ Area.nSlots) (hi : i ≤ As.length) :
    let A' : Area := { A.fillDown Area.nSlots (coreSlots args i) with nx := Area.recLo }
    A'.Wf ∧ (∀ lo bt hi', EnvR (GdL d) (LvE env) st A' lo bt hi' Area.nSlots (As.take i).reverse ∨ Area.nSlots < i + lo) ∧
      ∀ lo bt hi', ArgsR (GdL d) (LvE env) st A' lo bt hi' (Area.nSlots - i) (Area.nSlots - args.length) (As.drop i) := by
  have hlen : As.length = args.length := rd_mapM_length hd
  have hnode : ∀ x ∈ coreSlots args i, x < 2 ^ 32 := fun x hx => by
    have hx : x ∈ args := by
      unfold coreSlots at hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_of_mem_take (List.mem_reverse.mp h)
      · exact List.mem_of_mem_drop (List.mem_reverse.mp h)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact dec_lt hwf (decodeList_getElem hd j hj (by omega))
  have hf := Area.filled (coreSlots args i) hw (i := Area.nSlots) (by rw [coreSlots_length]; exact hl) (Nat.le_refl _) hnode
  dsimp only
  have node : ∀ {lo bt hi' k j : Nat} (hk : k < Area.nSlots) (hj : j < As.length), (A.fillDown Area.nSlots (coreSlots args i)).h k = args[j]'(by omega) →
      SlotR (GdL d) (LvE env) st { A.fillDown Area.nSlots (coreSlots args i) with nx := Area.recLo } lo bt hi' k As[j] := fun {lo bt hi' k j} hk hj he => by
    have hdj := decodeList_getElem hd j (by omega) hj
    refine .node hk ?_ ?_ (hg _ (List.getElem_mem hj))
    · show (A.fillDown Area.nSlots (coreSlots args i)).h k ≠ 0
      rw [he]; exact (dec_bounds hwf hdj).1
    · show st.decodeE ((A.fillDown Area.nSlots (coreSlots args i)).h k) = _
      rw [he]; exact hdj
  refine ⟨⟨hf.wf.hp, hf.wf.rc, Nat.le_refl _, by show Area.recLo ≤ Area.recHi + 16; decide, by show Area.recLo % 16 = 0; decide⟩, fun lo bt hi' => ?_, fun lo bt hi' => ?_⟩
  · by_cases hlo : Area.nSlots < i + lo
    · exact .inr hlo
    refine .inl (EnvR.of_slots _ (by rw [List.length_reverse, List.length_take]; omega) fun j hj => ?_)
    have hj' : j < i := by rw [List.length_reverse, List.length_take] at hj; omega
    have e1 : (As.take i).reverse[j] = As[i - 1 - j]'(by omega) := by
      rw [List.getElem_reverse, List.getElem_take]
      congr 1
      rw [List.length_take]; omega
    rw [e1]
    refine node (by omega) (by omega) ?_
    rw [hf.h j (by rw [coreSlots_length]; omega)]
    exact coreSlots_lt (by omega) _ hj'
  · refine ArgsR.of_slots _ (by rw [List.length_drop]; omega) fun j hj => ?_
    have hj' : i + j < As.length := by rw [List.length_drop] at hj; omega
    rw [List.getElem_drop]
    refine node (by omega) hj' ?_
    have hm : args.length - 1 - j < (coreSlots args i).length := by rw [coreSlots_length]; omega
    have := hf.h _ hm
    rw [show Area.nSlots - 1 - (args.length - 1 - j) = Area.nSlots - args.length + j by omega] at this
    rw [this]
    exact coreSlots_ge (by omega) (by omega) hm

end Start

/-- **`wm_core`** over any words in its area: `b` stands for `T'` (its levels from `L`) under the first `i` arguments, applied to the others. An answer is
con-leche's cheap normal form of that term, or stands behind at most 4096 unfoldings more, each at a definition above the rank. -/
theorem wmCoreG_link {P env : Env} {w : WmP} {σ : RState} (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) (hwant : w.want = false) {A : Area} (hA : A.Wf) {b L : Handle}
    {args : List Handle} {i : Nat} {T T' : Expr} {As : List Expr} (hb : σ.store.decodeE b = some T) (hL : LvR σ.store env L T T') (ha : σ.store.decodeList args = some As)
    (hi : i ≤ As.length) (hg : Good w.d i T') (hgA : ∀ a ∈ As, Good w.d 0 a) (h0 : ∀ a ∈ args, σ.store.lbr a < satLbr) :
    Runs P env w.fe σ (wmCoreG w A b L args i) (fun st o => ∀ v, o = some v → ∃ j W, j ≤ 4096 ∧
      CoreChain .verified w.eager env true w.d (Above env w.rank) j (Expr.mkAppN (T'.instantiateList (As.take i).reverse) (As.drop i)) W ∧
      st.decodeE v = some W ∧ W.WScoped w.d) := by
  have hwf := hk.wf
  have hlen : As.length = args.length := rd_mapM_length ha
  unfold wmCoreG
  refine runs_ite (fun _ => Runs.pure' hk fun _ h => nomatch h) fun hn => Runs.bind_read (fun a s₁ h => by rw [lbrM_at] at h; cases h; rfl) fun n hn' => ?_
  rw [lbrM_at] at hn'
  refine runs_ite (fun _ => Runs.pure' hk fun _ h => nomatch h) fun hs => ?_
  have hs : σ.store.lbr b < satLbr := by cases hn'; exact Nat.lt_of_le_of_ne (lbr_spec hwf hb).1 hs
  refine Runs.bind (hF.enter hk) fun c σ₁ _ hk₁ hx₁ _ => runs_ite (fun _ => Runs.pure' hk₁ fun _ h => nomatch h) fun _ => ?_
  have hgA' : ∀ a ∈ As, GdL w.d 0 a := fun a h => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
    exact ⟨hgA _ h, (noSat_iff hwf (decodeList_getElem ha j (by omega) hj)).mp (h0 _ (List.getElem_mem (by omega)))⟩
  have hnT : NoSat T' := hL.noSat.mpr ((noSat_iff hwf hb).mp hs)
  have hns : args.length ≤ Area.nSlots := Nat.le_trans (Nat.le_of_not_lt hn) (by decide)
  have hb₁ := decodeE_ext hx₁ hb
  obtain ⟨hwA, hE, hAr⟩ := start_slots (env := env) (i := i) hk₁.wf hA (rd_decodeList_ext hx₁ ha) hgA' hns hi
  let q : LkP := ⟨P, env, true, Expr.mkAppN (T'.instantiateList (As.take i).reverse) (As.drop i), .anonymous, σ₁.store⟩
  have hH : HeadAt env w.d σ₁.store (Area.nSlots - i) L (wmCoreStart A b L args i) q.X0 :=
    ⟨T, ⟨T', (As.take i).reverse, As.drop i⟩, hb₁, by show σ₁.store.lbr b < _; rw [lbr_ext hx₁ hb]; exact hs, hL.ext hx₁,
      by dsimp only; rw [List.length_reverse, List.length_take, Nat.min_eq_left hi]; exact ⟨hg, hnT⟩, (hE _ _ _).resolve_right (by omega), hAr _ _ _, rfl⟩
  have hPr : Prog env w.eager w.d w.rank true q.X0 σ₁.store (wmCoreStart A b L args i).A 1 (Area.nSlots - i) (wmCoreStart A b L args i).n (wmCoreStart A b L args i).paid q.X0 :=
    .core (j := 0) rfl (fun _ _ h => h) (by show 8 * 0 + (8 * 4096 + 0 + 9) ≤ 32777; omega)
  have h : Lk w q (if L = 0 then .disp else .ldisp) (wmCoreStart A b L args i) σ₁ := by
    refine ⟨hk₁, hwA, Nat.sub_le _ _, by show Area.nSlots - args.length ≤ Area.nSlots - i; omega, slotOff_lt (Nat.le_refl _), fun _ => ⟨rfl, rfl⟩, fun _ => hwant, Store.Ext.refl _,
      fun h => absurd (hwant.symm.trans h) (by decide), (fun h => nomatch h), fun _ h0 => absurd rfl h0, ?_⟩
    by_cases hL0 : L = 0
    · rw [ite_eq_left hL0]
      subst hL0
      exact ⟨_, hH, hPr⟩
    · rw [ite_eq_right hL0]
      exact ⟨hL0, _, hH, hPr⟩
  have hrun : Runs P env w.fe σ₁ (wmLoop w (if L = 0 then .disp else .ldisp) (wmCoreStart A b L args i)) (fun st v => Ans w q st v) := fun v σ₂ hr =>
    runs_link.1 _ _ _ _ _ _ hr q hF h
  refine Runs.bind hrun fun v σ₂ _ hk₂ hx₂ hv => Runs.bind (hF.leave hk₂) fun _ σ₃ _ hk₃ hx₃ _ => Runs.pure' hk₃ fun v' he => ?_
  obtain ⟨v, f⟩ := v
  cases he
  cases f with
  | true => exact absurd (show true = false from hv.1) (by decide)
  | false =>
    obtain ⟨V, g1, g2, j, g3, g4⟩ := hv
    exact ⟨j, V, g3, g4, decodeE_ext hx₃ g1, g2⟩

/-- A chain with a weaker test. -/
theorem chain_weaken {mode : CheckMode} {eager : Bool} {env : Env} {c : Bool} {d : Nat} {P Q : Expr → Prop} (h : ∀ x, P x → Q x) {j : Nat} {X W : Expr}
    (hc : CoreChain mode eager env c d P j X W) : CoreChain mode eager env c d Q j X W := by
  induction hc with
  | done h1 => exact .done h1
  | next h1 h2 h3 _ ih => exact .next h1 (h _ h2) h3 ih

/-- **`wm_core` for the lazy unfoldings**: its rank a limit's word, `Q` what the limit says of a definition's application (`hQ`). -/
theorem wmCoreH_link {P env : Env} {w : WmP} {σ : RState} (hF : FnsLink P env w) (hk : KOKL P env w.fe σ) (hwant : w.want = false) {Q : Expr → Prop}
    (hQ : ∀ x, Above env w.rank x → Q x) {b L : Handle} {args : List Handle} {i : Nat} {T T' : Expr} {As : List Expr} (hb : σ.store.decodeE b = some T)
    (hL : LvR σ.store env L T T') (ha : σ.store.decodeList args = some As) (hi : i ≤ As.length) (hg : Good w.d i T') (hgA : ∀ a ∈ As, Good w.d 0 a)
    (h0 : ∀ a ∈ args, σ.store.lbr a = 0) :
    Runs P env w.fe σ (wmCoreH w b L args i) (fun st o => ∀ v, o = some v → ∃ j W, j ≤ 4096 ∧
      CoreChain .verified w.eager env true w.d Q j (Expr.mkAppN (T'.instantiateList (As.take i).reverse) (As.drop i)) W ∧ st.decodeE v = some W ∧ W.WScoped w.d) :=
  (wmCoreG_link hF hk hwant area_zero_wf hb hL ha hi hg hgA fun a h => by rw [h0 a h]; decide).mono fun st o _ h v hv => by
    obtain ⟨j, W, g1, g2, g3⟩ := h v hv
    exact ⟨j, W, g1, chain_weaken hQ g2, g3⟩

end ConLecheX86.Link.Head

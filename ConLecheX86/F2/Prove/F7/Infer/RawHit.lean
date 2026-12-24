import ConLecheX86.F2.Prove.Walk.LrStays
import ConLecheX86.F2.Prove.F7.DomMatchLv.Contract
import ConLecheX86.F2.Prove.F7.InstLrC
import ConLecheX86.Hand.Prove.F7.Infer.MissHit

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.Hand.Lx (Replays TabR walk_replays walk_tab_indep)
open ConLecheX86.F2.Prove.Walk.Lr (go lpGo revEnter kid kid_free kid_closed kid_open go_app_inv go_lam_inv go_pi_inv topF revTop twoTop idle)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (instRevGo_hit instRevRangeW_hit)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

variable {st : Store} {ks us : List Handle} {args : Array Handle} {n k : Nat}

/-! ## The levels -/

/-- The levels put into a level that matches. -/
theorem lvl_hit (hwf : st.WF2) : ∀ (u v : Handle), lvlMatch st ks us u v = true → substLWF2 st ks us u = some (v, st) := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro v hm
  rw [lvlMatch] at hm
  rw [substLWF2.eq_def]
  by_cases hc : (!st.hasLP u) = true
  · rw [ite_eq_left hc] at hm ⊢
    rw [beq_iff_eq.mp hm]
  rw [ite_eq_right hc] at hm ⊢
  cases hv : st.viewL? u with
  | none => simp only [hv] at hm; cases hm
  | some w =>
    simp only [hv] at hm ⊢
    cases w with
    | zero => cases hm
    | param m => simp only at hm ⊢; rw [beq_iff_eq.mp hm]
    | succ a =>
      simp only at hm ⊢
      split at hm
      · rename_i ha
        split at hm
        · rename_i a' hv'
          rw [dite_eq_left ha, ih a ha a' hm]
          exact ConLecheX86.F2.Prove.Walk.intern2_hitW hwf.toWF (node?_of_viewL hv')
        · cases hm
      · cases hm
    | max a b =>
      simp only at hm ⊢
      split at hm
      · rename_i ha
        split at hm
        · rename_i hb
          split at hm
          · rename_i a' b' hv'
            rw [Bool.and_eq_true] at hm
            rw [dite_eq_left ha, dite_eq_left hb, ih a ha a' hm.1]
            simp only
            rw [ih b hb b' hm.2]
            exact ConLecheX86.F2.Prove.Walk.intern2_hitW hwf.toWF (node?_of_viewL hv')
          · cases hm
        · cases hm
      · cases hm
    | imax a b =>
      simp only at hm ⊢
      split at hm
      · rename_i ha
        split at hm
        · rename_i hb
          split at hm
          · rename_i a' b' hv'
            rw [Bool.and_eq_true] at hm
            rw [dite_eq_left ha, dite_eq_left hb, ih a ha a' hm.1]
            simp only
            rw [ih b hb b' hm.2]
            exact ConLecheX86.F2.Prove.Walk.intern2_hitW hwf.toWF (node?_of_viewL hv')
          · cases hm
        · cases hm
      · cases hm

/-- The same for a list, one by one. -/
theorem lvls_hit (hwf : st.WF2) : ∀ (l l' : List Handle), lvlsMatch st ks us l l' = true → substLsWF2 ks us st l = some (l', st)
  | [], [], _ => ConLecheX86.F2.Prove.F5c.substLsW_nil st
  | u :: l, v :: l', hm => by
    simp only [lvlsMatch, Bool.and_eq_true] at hm
    rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons, lvl_hit hwf u v hm.1]
    simp only
    rw [lvls_hit hwf l l' hm.2]
  | [], _ :: _, hm => by simp [lvlsMatch] at hm
  | _ :: _, [], hm => by simp [lvlsMatch] at hm

/-- Levels without names match themselves alone. -/
theorem lvls_self : ∀ (l l' : List Handle), (∀ u ∈ l, st.hasLP u = false) → lvlsMatch st ks us l l' = true → l' = l
  | [], [], _, _ => rfl
  | u :: l, v :: l', h, hm => by
    simp only [lvlsMatch, Bool.and_eq_true] at hm
    have h1 := hm.1
    rw [lvlMatch, ite_eq_left (by rw [h u (by simp)]; rfl)] at h1
    rw [← beq_iff_eq.mp h1, lvls_self l l' (fun w hw => h w (by simp [hw])) hm.2]
  | [], _ :: _, _, hm => by simp [lvlsMatch] at hm
  | _ :: _, [], _, hm => by simp [lvlsMatch] at hm

/-- The levels put into a list node that matches. -/
theorem lsnode_hit (hwf : st.WF2) {vs vs' : Handle} {l l' : List Handle} (hv : st.viewLs? vs = some l) (hv' : st.viewLs? vs' = some l')
    (hm : lvlsMatch st ks us l l' = true) : substLsNodeWMkF2 st ks us vs = some (vs', st) := by
  have h1 : st.index[Node.ls l]? = some vs := (hwf.index _ _).mpr (node?_of_viewLs hv)
  have h2 : st.index[Node.ls l']? = some vs' := (hwf.index _ _).mpr (node?_of_viewLs hv')
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def]
  by_cases hc : (!st.hasLP vs) = true
  · rw [ite_eq_left hc]
    have h3 := congrArg Hdr.lp (hdrD_of_viewLs hwf.toWF hv)
    have h4 : st.hasLP vs = false := by simpa using hc
    have h5 : ∀ u ∈ l, st.hasLP u = false := by
      intro u hu
      have h6 : l.any (fun u => (st.hdrD u).lp) = false := h3.symm.trans h4
      rw [List.any_eq_false] at h6
      exact Bool.eq_false_iff.mpr (h6 u hu)
    rw [lvls_self l l' h5 hm, h1] at h2
    rw [Option.some.inj h2]
  · rw [ite_eq_right hc]
    simp only [hv]
    rw [lvls_hit hwf l l' hm]
    exact internC2_ls_hit h2

/-! ## The cut of a node's parts -/

theorem cut_app (hwf : st.WF) {h f a : Handle} {d : Nat} (hv : st.viewE? h = some (.app f a)) (hc : lbrCut st h d = true) :
    lbrCut st f d = true ∧ lbrCut st a d = true := by
  have h1 : st.lbr h = max (st.lbr f) (st.lbr a) := congrArg Hdr.lbr (hdrD_of_viewE hwf hv)
  simp only [lbrCut, h1, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  omega

theorem cut_bind (hwf : st.WF) {h ty b : Handle} {d : Nat} (hv : st.viewE? h = some (.lam ty b) ∨ st.viewE? h = some (.forallE ty b))
    (hc : lbrCut st h d = true) : lbrCut st ty d = true ∧ lbrCut st b (d + 1) = true := by
  have h1 : st.lbr h = max (st.lbr ty) (lbrPred (st.lbr b)) := by
    rcases hv with hv | hv <;> exact congrArg Hdr.lbr (hdrD_of_viewE hwf hv)
  simp only [lbrCut, h1, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  unfold lbrPred at hc
  split at hc <;> omega

/-! ## A closed term at its levels -/

/-- **The levels put into a closed term that matches.** -/
theorem lp_hit (hwf : st.WF2) (hl : LvOK ks us st = true) : ∀ (h d : Nat) (t : Handle), domMatchLv st ks us args n k h d t = true →
    lbrCut st h d = true → st.hasLP h = true → Replays ks us st h t := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d t hm hc hlp
  have child : ∀ c, c < h → ∀ (d : Nat) (t : Handle), domMatchLv st ks us args n k c d t = true → lbrCut st c d = true →
      ∀ tab, TabR ks us st tab → ∃ tab', instLPEnterTF2 ks us c { st := st, tab := tab } = some (t, { st := st, tab := tab' }) ∧ TabR ks us st tab' := by
    intro c hch d t hm hc tab htab
    cases hp : st.hasLP c with
    | false =>
      rw [domMatchLv, ite_eq_left (by rw [hp]; rfl), domMatchGo, ite_eq_left hc] at hm
      rw [← beq_iff_eq.mp hm]
      exact ⟨tab, ConLecheX86.F2.Prove.F5c.enter_cut hp, htab⟩
    | true =>
      obtain ⟨t0, hw⟩ := ih c hch d t hm hc hp
      obtain ⟨t2, hw2⟩ := walk_tab_indep hwf hl (TabR.empty ks us st) htab hw
      exact ⟨t2, (ConLecheX86.F2.Prove.F5c.enter_go hp).trans hw2, (walk_replays hwf hl htab hw2).2⟩
  have h0 : ({ st := st } : ILPS).hit h = none := ConLecheX86.Hand.Lx.empty_miss st h
  have make : ∀ {w : NodeE} {tab : Nat → Option (Handle × Handle)}, st.viewE? t = some w →
      ({ st := st, tab := tab } : ILPS).internF2 w = some (t, { st := st, tab := tab }) := fun hw =>
    ConLecheX86.F2.Prove.F5c.internF2_of (ConLecheX86.F2.Prove.Walk.intern2_hitW hwf.toWF (node?_of_viewE hw))
  rw [domMatchLv, ite_eq_right (by simp [hlp])] at hm
  cases hv : st.viewE? h with
  | none => simp only [hv] at hm; cases hm
  | some w =>
    simp only [hv] at hm
    cases w with
    | sort u =>
      simp only at hm
      split at hm
      · rename_i v hvt
        exact ⟨_, ConLecheX86.F2.Prove.F5c.go_sort_run h0 hv (lvl_hit hwf u v hm) (make hvt)⟩
      · cases hm
    | const c l =>
      simp only at hm
      split at hm
      · rename_i c' l' hvt
        rw [Bool.and_eq_true] at hm
        obtain ⟨hcc, hm⟩ := hm
        obtain rfl := beq_iff_eq.mp hcc
        split at hm
        · rename_i a b ha hb
          exact ⟨_, ConLecheX86.F2.Prove.F5c.go_const_run h0 hv (lsnode_hit hwf ha hb hm) (make hvt)⟩
        · cases hm
      · cases hm
    | app f a =>
      simp only at hm
      split at hm
      · rename_i hf
        split at hm
        · rename_i ha
          split at hm
          · rename_i f' a' hvt
            rw [Bool.and_eq_true] at hm
            obtain ⟨c1, c2⟩ := cut_app hwf.toWF hv hc
            obtain ⟨t1, e1, q1⟩ := child f hf d f' hm.2 c1 _ (TabR.empty ks us st)
            obtain ⟨t2, e2, q2⟩ := child a ha d a' hm.1 c2 t1 q1
            exact ⟨_, ConLecheX86.F2.Prove.F5c.go_app_run h0 hv hf ha e1 e2 (make hvt)⟩
          · cases hm
        · cases hm
      · cases hm
    | lam ty b =>
      simp only at hm
      split at hm
      · rename_i ht
        split at hm
        · rename_i hb
          split at hm
          · rename_i ty' b' hvt
            rw [Bool.and_eq_true, Bool.and_eq_true] at hm
            obtain ⟨c1, c2⟩ := cut_bind hwf.toWF (Or.inl hv) hc
            obtain ⟨t1, e1, q1⟩ := child ty ht d ty' hm.1.1 c1 _ (TabR.empty ks us st)
            obtain ⟨t2, e2, q2⟩ := child b hb (d + 1) b' hm.2 c2 t1 q1
            exact ⟨_, ConLecheX86.F2.Prove.F5c.go_lam_run h0 hv ht hb e1 e2 (make hvt)⟩
          · cases hm
        · cases hm
      · cases hm
    | forallE ty b =>
      simp only at hm
      split at hm
      · rename_i ht
        split at hm
        · rename_i hb
          split at hm
          · rename_i ty' b' hvt
            rw [Bool.and_eq_true, Bool.and_eq_true] at hm
            obtain ⟨c1, c2⟩ := cut_bind hwf.toWF (Or.inr hv) hc
            obtain ⟨t1, e1, q1⟩ := child ty ht d ty' hm.1.1 c1 _ (TabR.empty ks us st)
            obtain ⟨t2, e2, q2⟩ := child b hb (d + 1) b' hm.2 c2 t1 q1
            exact ⟨_, ConLecheX86.F2.Prove.F5c.go_forallE_run h0 hv ht hb e1 e2 (make hvt)⟩
          · cases hm
        · cases hm
      · cases hm
    | _ => cases hm

/-! ## An open term: levels and values in one walk -/

/-- A child that matches, on each of its three ways. -/
theorem kid_hit (hwf : st.WF2) (hl : LvOK ks us st = true) {c : Handle}
    (hgo : ∀ (d : Nat) (t : Handle), d < satLbr → domMatchLv st ks us args n k c d t = true → st.hasLP c = true → lbrCut st c d = false →
      ∀ r st', go ks us args n k c d st = some (r, st') → r = t ∧ st' = st)
    {d : Nat} {t : Handle} (hd : d < satLbr) (hm : domMatchLv st ks us args n k c d t = true) {r : Handle} {st' : Store}
    (hrun : kid ks us args n k c d st = some (r, st')) : r = t ∧ st' = st := by
  cases hp : st.hasLP c with
  | false =>
    rw [kid_free hp] at hrun
    rw [domMatchLv, ite_eq_left (by rw [hp]; rfl)] at hm
    unfold revEnter at hrun
    split at hrun
    · rename_i r0 s hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact instRevGo_hit hwf args n k c d t { st := st } hd rfl hm r0 s hs
    · cases hrun
  | true =>
    cases hc : lbrCut st c d with
    | true =>
      rw [kid_closed hp hc] at hrun
      obtain ⟨tb, hw⟩ := lp_hit hwf hl c d t hm hc hp
      unfold lpGo at hrun
      rw [hw] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      exact ⟨hrun.1.symm, hrun.2.symm⟩
    | false =>
      rw [kid_open hp hc] at hrun
      exact hgo d t hd hm hp hc r st' hrun

/-- **The one walk over a term that matches.** -/
theorem go_hit (hwf : st.WF2) (hl : LvOK ks us st = true) : ∀ (h d : Nat) (t : Handle), d < satLbr → domMatchLv st ks us args n k h d t = true →
    st.hasLP h = true → ∀ r st', go ks us args n k h d st = some (r, st') → r = t ∧ st' = st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro d t hd hm hlp r st' hrun
  have child : ∀ c, c < h → ∀ {d : Nat} {t : Handle}, d < satLbr → domMatchLv st ks us args n k c d t = true →
      ∀ {r st'}, kid ks us args n k c d st = some (r, st') → r = t ∧ st' = st := fun c hch _ _ hd hm _ _ h =>
    kid_hit hwf hl (fun d t hd hm hp _ => ih c hch d t hd hm hp) hd hm h
  have make : ∀ {w : NodeE} {r st'}, st.viewE? t = some w → st.internE2 w = some (r, st') → r = t ∧ st' = st := by
    intro w r st' hw h
    have h1 : st.internE2 w = some (t, st) := ConLecheX86.F2.Prove.Walk.intern2_hitW hwf.toWF (node?_of_viewE hw)
    rw [h1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  rw [domMatchLv, ite_eq_right (by simp [hlp])] at hm
  cases hv : st.viewE? h with
  | none => simp only [hv] at hm; cases hm
  | some w =>
    simp only [hv] at hm
    cases w with
    | app f a =>
      simp only at hm
      split at hm
      · rename_i hf
        split at hm
        · rename_i ha
          split at hm
          · rename_i f' a' hvt
            rw [Bool.and_eq_true] at hm
            obtain ⟨f1, st1, a1, st2, h1, h2, h3⟩ := go_app_inv hv hf ha hrun
            obtain ⟨rfl, rfl⟩ := child f hf hd hm.2 h1
            obtain ⟨rfl, rfl⟩ := child a ha hd hm.1 h2
            exact make hvt h3
          · cases hm
        · cases hm
      · cases hm
    | lam ty b =>
      simp only at hm
      split at hm
      · rename_i ht
        split at hm
        · rename_i hb
          split at hm
          · rename_i ty' b' hvt
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨f1, st1, a1, st2, h1, h2, h3⟩ := go_lam_inv hv ht hb hrun
            obtain ⟨rfl, rfl⟩ := child ty ht hd hm.1.1 h1
            obtain ⟨rfl, rfl⟩ := child b hb hm.1.2 hm.2 h2
            exact make hvt h3
          · cases hm
        · cases hm
      · cases hm
    | forallE ty b =>
      simp only at hm
      split at hm
      · rename_i ht
        split at hm
        · rename_i hb
          split at hm
          · rename_i ty' b' hvt
            rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
            obtain ⟨f1, st1, a1, st2, h1, h2, h3⟩ := go_pi_inv hv ht hb hrun
            obtain ⟨rfl, rfl⟩ := child ty ht hd hm.1.1 h1
            obtain ⟨rfl, rfl⟩ := child b hb hm.1.2 hm.2 h2
            exact make hvt h3
          · cases hm
        · cases hm
      · cases hm
    | sort u => rw [go.eq_def] at hrun; simp only [hv] at hrun; cases hrun
    | const c l => rw [go.eq_def] at hrun; simp only [hv] at hrun; cases hrun
    | _ => cases hm

/-! ## At the top -/

/-- The two readings of 'the names stand for themselves'. -/
theorem idPairs_idle {st : Store} : ∀ (ks us : List Handle), lpIdPairs st ks us = idle ks us st
  | [], us => by cases us <;> simp [lpIdPairs, idle]
  | k :: ks, [] => by simp [lpIdPairs, idle]
  | k :: ks, u :: us => by
    have ih := idPairs_idle (st := st) ks us
    unfold lpIdPairs
    unfold idle at ih ⊢
    simp only [List.zip_cons_cons, List.all_cons]
    cases hv : st.viewL? u with
    | none => simp
    | some l =>
      cases l with
      | param n => by_cases h : n = k <;> simp [ih, h]
      | _ => simp

/-- **`inst_lr` on a term that matches**, at its one walk. -/
theorem topF_hit (hwf : st.WF2) (hl : LvOK ks us st = true) {h t : Handle} (hsz : args.size ≤ 65534) (hks : ks ≠ []) (hid : idle ks us st = false)
    (h0 : lbrCut st h 0 = false → 0 < args.size) (hrg : lbrCut st h 0 = false → lbrCut st h args.size = true) (hm : domMatchLv st ks us args args.size args.size h 0 t = true) {r : Handle} {st' : Store}
    (hrun : topF false ks us args h st = some (r, st')) : r = t ∧ st' = st := by
  have h1 : lbrCut st h 0 = false → ¬ (false = true ∨ 65534 < args.size ∨ lbrCut st h args.size = false ∨ ks = []) := by
    rintro hc (h | h | h | h)
    · cases h
    · omega
    · rw [hrg hc] at h; cases h
    · exact hks h
  unfold topF at hrun
  cases hp : st.hasLP h with
  | false =>
    rw [ite_eq_left hp] at hrun
    rw [domMatchLv, ite_eq_left (by rw [hp]; rfl)] at hm
    refine instRevRangeW_hit (s := 0) (n := args.size) (d := 0) hwf ?_ hrun
    unfold domMatchRange
    simp only [Nat.min_self, Nat.sub_zero, show (0 : Nat) < satLbr by decide, ↓reduceIte]
    cases hc : lbrCut st h 0 with
    | true =>
      rw [domMatchGo, ite_eq_left hc] at hm
      simp only [hm, ↓reduceIte, ite_self]
    | false =>
      rw [ite_eq_right (by have := h0 hc; omega)]
      simpa using hm
  | true =>
    rw [ite_eq_right (by simp [hp])] at hrun
    cases hc : lbrCut st h 0 with
    | true =>
      rw [ite_eq_left hc] at hrun
      obtain ⟨tb, hw⟩ := lp_hit hwf hl h 0 t hm hc hp
      have e : instLPWTF2 memoAlways st ks us h = some (t, st) := by
        have h2 : lpIdPairs st ks us = false := (idPairs_idle ks us).trans hid
        show (if (!st.hasLP h) = true then some (h, st) else if lpIdPairs st ks us = true then some (h, st) else
          match instLPGoTF2 ks us h { st := st } with | some (r, w) => some (r, w.st) | none => none) = _
        rw [ite_eq_right (by simp [hp]), ite_eq_right (by simp [h2]), hw]
      rw [e] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      exact ⟨hrun.1.symm, hrun.2.symm⟩
    | false =>
      rw [ite_eq_right (by simp [hc]), ite_eq_right (h1 hc), ite_eq_right (by simp [hid])] at hrun
      exact go_hit hwf hl h 0 t (by decide) hm hp r st' hrun

end ConLecheX86.F2.Prove.F7.DomMatchLv

import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.Compose.LinkF8.Cross11
import ConLecheX86.Compose.LinkF8.CtCross
import ConLecheX86.Prove.Kept.ModelGrow

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.LinkF8

/-- **T11 through a step that keeps it**. -/
theorem T11Rel.grow {s s' : RState} {us us' : List (BitVec 32)}
    (hr : ConLecheX86.F2.Prove.View.T11Rel s us) (h1 : s'.lsimp = s.lsimp) (h2 : s'.lnz = s.lnz)
    (hext : s.store ≤ s'.store)
    (hold : ∀ h, ConLecheX86.Prove.View.IsLevelN s.store h → us'.getD (h + 4) 0#32 = us.getD (h + 4) 0#32)
    (hnew : ∀ h, ConLecheX86.Prove.View.IsLevelN s'.store h → ¬ ConLecheX86.Prove.View.IsLevelN s.store h →
      us'.getD (h + 4) 0#32 = 0#32) :
    ConLecheX86.F2.Prove.View.T11Rel s' us' := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hL'
    rw [h1]
    by_cases hL : ConLecheX86.Prove.View.IsLevelN s.store h
    · rw [hold h hL]; exact hr.simp h hL
    · rw [hnew h hL' hL]
      cases hg : s.lsimp.get? h with
      | none => rfl
      | some _ => exact absurd (hr.dom h (by rw [hg]; rfl)) hL
  · intro h hs; rw [h1] at hs; exact ConLecheX86.Compose.LinkF8.IsLevelN.ext hext (hr.dom h hs)
  · intro h; rw [h2]; exact hr.lnz h

/-- **T8/T9 through a step that keeps them**. -/
theorem T89Rel.grow {s s' : RState} {us us' : List (BitVec 32)}
    (hr : ConLecheX86.F2.Prove.View.T89Rel s us) (h1 : s'.constTy = s.constTy) (h2 : s'.constVal = s.constVal)
    (hext : s.store ≤ s'.store)
    (hold : ∀ h, ConLecheX86.Prove.View.IsConstN s.store h →
      us'.getD (h + 6) 0#32 = us.getD (h + 6) 0#32 ∧ us'.getD (h + 7) 0#32 = us.getD (h + 7) 0#32)
    (hnew : ∀ h, ConLecheX86.Prove.View.IsConstN s'.store h → ¬ ConLecheX86.Prove.View.IsConstN s.store h →
      us'.getD (h + 6) 0#32 = 0#32 ∧ us'.getD (h + 7) 0#32 = 0#32) :
    ConLecheX86.F2.Prove.View.T89Rel s' us' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hC'
    rw [h1]
    by_cases hC : ConLecheX86.Prove.View.IsConstN s.store h
    · rw [(hold h hC).1]; exact hr.ty h hC
    · rw [(hnew h hC' hC).1]
      cases hg : s.constTy.get? h with
      | none => rfl
      | some _ => exact absurd (hr.tydom h (by rw [hg]; rfl)) hC
  · intro h hC'
    rw [h2]
    by_cases hC : ConLecheX86.Prove.View.IsConstN s.store h
    · rw [(hold h hC).2]; exact hr.val h hC
    · rw [(hnew h hC' hC).2]
      cases hg : s.constVal.get? h with
      | none => rfl
      | some _ => exact absurd (hr.valdom h (by rw [hg]; rfl)) hC
  · intro h hs; rw [h1] at hs; exact ConLecheX86.Compose.LinkF8.IsConstN.ext hext (hr.tydom h hs)
  · intro h hs; rw [h2] at hs; exact ConLecheX86.Compose.LinkF8.IsConstN.ext hext (hr.valdom h hs)

end ConLecheX86.F2.Compose.LinkF8

namespace ConLecheX86.F2.Prove.Kept

/-- A node of a store is a node of every larger store (`Store.Ext.nodes`, through `node?`). -/
theorem node?_grow {st st' : Store} (hext : st ≤ st') {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st'.node? h = some v := by
  change st.nodes[h]?.map Entry.node = some v at hv
  show st'.nodes[h]?.map Entry.node = some v
  cases he : st.nodes[h]? with
  | none => rw [he] at hv; cases hv
  | some ent => rw [hext.nodes h ent he]; rw [he] at hv; exact hv

/-- An old node keeps its `smallAt` in a larger store. -/
theorem smallAt_grow {st st' : Store} (hext : st ≤ st') {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st'.smallAt h = st.smallAt h := by
  unfold Store.smallAt
  rw [node?_grow hext hv, hv]

/-- The probe of a side table answers only at an occupied slot of its own key, inside the table. -/
theorem sideFindAux_some {t : SideImg} {h : Nat} :
    ∀ {fuel d i : Nat}, t.findAux h fuel d = some i → i < t.n ∧ t.slot i ≠ 0 ∧ t.key i = h := by
  intro fuel
  induction fuel with
  | zero => intro d i hf; simp [SideImg.findAux] at hf
  | succ fuel ih =>
    intro d i hf
    simp only [SideImg.findAux] at hf
    split at hf
    · cases hf
    · rename_i hs
      split at hf
      · rename_i hk
        cases hf
        exact ⟨ConLecheX86.Prove.Kept.Path.place_lt _ _ _ _, hs, hk⟩
      · exact ih hf

theorem SideView.grow {st st' : Store} {m : Handle → Option Handle} {t : SideImg} (hv : SideView st m t)
    (hext : st ≤ st') (hdom : ∀ h, (m h).isSome → (st.node? h).isSome) : SideView st' m t := by
  refine ⟨hv.ok, ?_, ?_, hv.uniq⟩
  · intro i hi hs
    obtain ⟨v, hv1, hv2⟩ := hv.small i hi hs
    exact ⟨v, node?_grow hext hv1, hv2⟩
  · intro h v hv' hsm
    cases hn : st.node? h with
    | some v0 =>
      rw [node?_grow hext hn] at hv'
      cases hv'
      exact hv.get h _ hn hsm
    | none =>
      left
      refine ⟨?_, ?_⟩
      · show (match t.find h with | some i => t.val i | none => 0) = 0
        cases hf : t.find h with
        | none => rfl
        | some i =>
          obtain ⟨hi, hs, hk⟩ := sideFindAux_some hf
          obtain ⟨w, hw, _⟩ := hv.small i hi hs
          rw [hk, hn] at hw
          cases hw
      · cases hm : m h with
        | none => rfl
        | some _ =>
          have := hdom h (by rw [hm]; rfl)
          rw [hn] at this
          cases this

theorem T12Rel.grow {L2 : Lim2} {s s' : RState} {us us' : List (BitVec 32)}
    {t1m t2m : SideImg} (hr : ConLecheX86.F2.Prove.Kept.T12Rel L2 s us t1m t2m)
    (h1 : s'.t1 = s.t1) (h2 : s'.t2 = s.t2) (hc1 : s'.cnt1 = s.cnt1) (hc2 : s'.cnt2 = s.cnt2)
    (hext : s.store ≤ s'.store)
    (hold : ∀ h, ConLecheX86.Prove.Kept.IsE s.store h → s.store.smallAt h = false →
      us'.getD (h + 4) 0#32 = us.getD (h + 4) 0#32 ∧ us'.getD (h + 5) 0#32 = us.getD (h + 5) 0#32)
    (hnew : ∀ h, ConLecheX86.Prove.Kept.IsE s'.store h → ¬ ConLecheX86.Prove.Kept.IsE s.store h →
      s'.store.smallAt h = false → us'.getD (h + 4) 0#32 = 0#32 ∧ us'.getD (h + 5) 0#32 = 0#32)
    (ho : s'.opened = s.opened := by first | rfl | assumption) :
    ConLecheX86.F2.Prove.Kept.T12Rel L2 s' us' t1m t2m := by
  have hsm : ∀ h, ConLecheX86.Prove.Kept.IsE s.store h → s'.store.smallAt h = s.store.smallAt h := by
    intro h hE
    obtain ⟨n, hn⟩ := (ConLecheX86.Prove.Kept.IsE_def s.store h).mp hE
    exact smallAt_grow hext hn
  have hdom : ∀ (m : Memo Handle Handle), (∀ h, (m.get? h).isSome → ConLecheX86.Prove.Kept.IsE s.store h) →
      ∀ h, ((fun h => m.get? h) h).isSome → (s.store.node? h).isSome := by
    intro m hm h hs
    obtain ⟨n, hn⟩ := (ConLecheX86.Prove.Kept.IsE_def s.store h).mp (hm h hs)
    rw [hn]; rfl
  refine ⟨?_, ?_, ConLecheX86.F2.Prove.Kept.pl_congr hr.pl ho fun v hv => ?_, ?_, ?_, ?_, ?_, hr.lim1, hr.lim2, ?_, ?_, hr.t1ok, hr.sh2⟩
  · intro h hE' hs'
    rw [h1]
    by_cases hE : ConLecheX86.Prove.Kept.IsE s.store h
    · have hs : s.store.smallAt h = false := by rw [← hsm h hE]; exact hs'
      rw [(hold h hE hs).1]; exact hr.t1 h hE hs
    · rw [(hnew h hE' hE hs').1]
      cases hg : s.t1.get? h with
      | none => rfl
      | some _ => exact absurd (hr.t1dom h (by rw [hg]; rfl)) hE
  · intro h hE' hs'
    rw [h2]
    by_cases hE : ConLecheX86.Prove.Kept.IsE s.store h
    · have hs : s.store.smallAt h = false := by rw [← hsm h hE]; exact hs'
      have hnh : s'.store.node? h = s.store.node? h := by
        obtain ⟨n, hn⟩ := (ConLecheX86.Prove.Kept.IsE_def s.store h).mp hE
        rw [hn]; exact hext.node? hn
      rw [ConLecheX86.F2.Prove.Kept.w2hi_congr hnh (fun _ => (hold h hE hs).2)]; exact hr.t2 h hE hs
    · rw [ConLecheX86.F2.Prove.Kept.w2hi_zero (hnew h hE' hE hs').2]
      cases hg : s.t2.get? h with
      | none => rfl
      | some _ => exact absurd (hr.t2dom h (by rw [hg]; rfl)) hE
  · obtain ⟨hE, hs⟩ := ConLecheX86.F2.Prove.Kept.isE_of_isFv hv
    obtain ⟨n, hn⟩ := (ConLecheX86.Prove.Kept.IsE_def s.store v).mp hE
    exact ⟨(ConLecheX86.F2.Prove.Kept.isFv_congr (by rw [hn]; exact hext.node? hn)).trans hv, (hold v hE hs).2⟩
  · rw [h1]; exact SideView.grow hr.side1 hext (hdom s.t1 hr.t1dom)
  · rw [h2]; exact SideView.grow hr.side2 hext (hdom s.t2 hr.t2dom)
  · rw [hc1]; exact hr.cnt1
  · rw [hc2]; exact hr.cnt2
  · intro h hs; rw [h1] at hs; exact ConLecheX86.Prove.Kept.IsE.ext hext (hr.t1dom h hs)
  · intro h hs; rw [h2] at hs; exact ConLecheX86.Prove.Kept.IsE.ext hext (hr.t2dom h hs)

theorem KRel.grow {L2 : Lim2} {s s' : RState} {us us' : List (BitVec 32)}
    {t1m t2m : SideImg} {t : ConLecheX86.Prove.Kept.XImg} {p : ConLecheX86.Prove.Kept.PairImg} {hh : ConLecheX86.F2.Prove.Kept.PairHome.HImg}
    (hr : ConLecheX86.F2.Prove.Kept.KRel L2 s us t1m t2m t p hh)
    (h1 : s'.t1 = s.t1) (h2 : s'.t2 = s.t2) (hc1 : s'.cnt1 = s.cnt1) (hc2 : s'.cnt2 = s.cnt2)
    (hx : s'.xrec = s.xrec) (hxl : s'.xLog = s.xLog) (hp : s'.pairTab = s.pairTab) (hpl : s'.pairLog = s.pairLog)
    (hext : s.store ≤ s'.store)
    (hold : ∀ h, ConLecheX86.Prove.Kept.IsE s.store h → s.store.smallAt h = false →
      us'.getD (h + 4) 0#32 = us.getD (h + 4) 0#32 ∧ us'.getD (h + 5) 0#32 = us.getD (h + 5) 0#32)
    (hnew : ∀ h, ConLecheX86.Prove.Kept.IsE s'.store h → ¬ ConLecheX86.Prove.Kept.IsE s.store h →
      s'.store.smallAt h = false → us'.getD (h + 4) 0#32 = 0#32 ∧ us'.getD (h + 5) 0#32 = 0#32)
    (hxr : s'.xRecLim = s.xRecLim := by first | rfl | assumption)
    (ho : s'.opened = s.opened := by first | rfl | assumption) (hg : s'.lgen = s.lgen := by first | rfl | assumption)
    (hx2 : s'.xrec2 = s.xrec2 := by first | rfl | assumption) (ho2 : s'.x2Off = s.x2Off := by first | rfl | assumption) :
    ConLecheX86.F2.Prove.Kept.KRel L2 s' us' t1m t2m t p hh :=
  ⟨T12Rel.grow hr.t12 h1 h2 hc1 hc2 hext hold hnew ho, ConLecheX86.Prove.Kept.XRel.congr hr.x hx hxl hxr hx2 ho2,
    ConLecheX86.Prove.Kept.PairRel.congr hr.pair hp hg hpl⟩

end ConLecheX86.F2.Prove.Kept

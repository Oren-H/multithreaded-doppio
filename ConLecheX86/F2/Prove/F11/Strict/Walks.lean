import ConLecheX86.F2.Flush.Below.Intern2Flags
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Spine

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.EnvKeepRead ConLecheX86.F2.Prove.F11.EnvKeepRead

namespace ConLecheX86.F2.Prove.F11.Strict.Walks

theorem ws_internX {s : WS} {v : NodeE} {r : Handle} {s' : WS} (h : s.internF2 v = some (r, s')) :
    DeclFlags s.st s'.st := by
  unfold WS.internF2 at h
  split at h
  · rename_i h1 st1 hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact intern_flags2 (v := .e _) hi
  · cases h

theorem ws_rebuildX {s : WS} {h : Handle} {o n : NodeE} {r : Handle} {s' : WS}
    (hr : s.rebuildF2 h o n = some (r, s')) : DeclFlags s.st s'.st := by
  unfold WS.rebuildF2 at hr
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact DeclFlags.refl' _
  · exact ws_internX hr

theorem inst1Go_ext (v : Handle) : ∀ (h d : Nat) (s : WS) (r : Handle) (s' : WS),
    inst1GoF2 v h d s = some (r, s') → DeclFlags s.st s'.st := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  intro d s r s' hg
  rw [inst1GoF2] at hg
  repeat' split at hg
  all_goals
    fwd [ih _ (by assumption) _ _ _ _, ws_rebuildX, ws_internX]
  all_goals wclose hg

theorem inst1W_ext {st st' : Store} {e v r : Handle} {d : Nat} (hg : inst1WF2 st e v d = some (r, st')) :
    DeclFlags st st' := by
  unfold inst1WF2 at hg
  split at hg
  · rename_i r1 s1 h1
    have := inst1Go_ext v e d { st := st } r1 s1 h1
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨-, rfl⟩ := hg
    exact this
  · cases hg

theorem instListEnter_ofX {u : MemoPolicy} {args : Array Handle} {k c : Nat}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS), instListGoF2 u args k c d s = some (r, s') →
      DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instListEnterF2 u args k c d s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [instListEnterF2] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

theorem instListGo_ext (u : MemoPolicy) (args : Array Handle) :
    ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instListGoF2 u args k h d s = some (r, s') → DeclFlags s.st s'.st := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  intro d s r s' hg
  rw [instListGoF2] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ihk _ (by assumption) _ _ _ _ _, ws_internX,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instListEnter_ofX (ihh _ (by assumption)), ws_internX]
        all_goals wclose hk)]
  all_goals wclose hg

theorem instListW_ext {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {d : Nat} (hg : instListWF2 u st e args d = some (r, st')) : DeclFlags st st' := by
  unfold instListWF2 at hg
  repeat' split at hg
  all_goals fwd [instListGo_ext u args _ _ _ _ _ _]
  all_goals wclose hg

theorem intern_keeps (v : Node) :
    ∀ (st : Store) (h : Handle) (st' : Store), st.intern2 v = some (h, st') → DeclFlags st st' :=
  fun _ _ _ hi => intern_flags2 hi

theorem instRevEnter_of {u : MemoPolicy} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGoF2 u args n k c d s = some (r, s') → DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS} (he : instRevEnterF2 u args n k c d s = some (r, s')) :
    DeclFlags s.st s'.st := by
  rw [instRevEnterF2] at he
  split at he
  · wclose he
  · exact hgo _ _ _ _ he

theorem instRevBody_of {u : MemoPolicy} {args : Array Handle} {n k : Nat} {c : Handle}
    (hgo : ∀ (d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGoF2 u args n k c d s = some (r, s') → DeclFlags s.st s'.st)
    {d : Nat} {s : WS} {r : Handle} {s' : WS}
    (he : (if d < satLbr then instRevEnterF2 u args n k c (d + 1) s else some (c, s)) = some (r, s')) :
    DeclFlags s.st s'.st := by
  split at he
  · exact instRevEnter_of hgo he
  · wclose he

theorem instRevGo_decl (u : MemoPolicy) (args : Array Handle) (n : Nat) :
    ∀ (k h d : Nat) (s : WS) (r : Handle) (s' : WS),
      instRevGoF2 u args n k h d s = some (r, s') → DeclFlags s.st s'.st := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro h
  induction h using Nat.strongRecOn with
  | ind h ihh =>
  intro d s r s' hg
  rw [instRevGoF2] at hg
  simp only [] at hg
  repeat' split at hg
  all_goals
    fwd [ihk _ (by assumption) _ _ _ _ _, ws_internX,
      ws_withMemo (fun _ _ hk => by
        repeat' split at hk
        all_goals fwd [instRevEnter_of (ihh _ (by assumption)), instRevBody_of (ihh _ (by assumption)), ws_internX]
        all_goals wclose hk)]
  all_goals wclose hg

theorem instRevRangeW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {s n d : Nat} (hg : instRevRangeWF2 u st e args s n d = some (r, st')) : DeclFlags st st' := by
  unfold instRevRangeWF2 at hg
  by_cases h1 : min n args.size - s = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hg; wclose hg
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hg
    by_cases h2 : lbrCut st e d
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hg; wclose hg
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hg
      by_cases h3 : d < satLbr
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hg
        cases hgo : instRevGoF2 u args (min n args.size) (min n args.size - s) e d { st := st } with
        | none => rw [hgo] at hg; exact nomatch hg
        | some p =>
          obtain ⟨r1, w1⟩ := p
          rw [hgo] at hg
          have hd := instRevGo_decl u args (min n args.size) (min n args.size - s) e d
            { st := st } r1 w1 hgo
          wclose hg
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hg; exact nomatch hg

theorem instRevW_decl {u : MemoPolicy} {st st' : Store} {e r : Handle} {args : Array Handle}
    {d : Nat} (hg : instRevWF2 u st e args d = some (r, st')) : DeclFlags st st' := by
  unfold instRevWF2 at hg
  exact instRevRangeW_decl hg

theorem sI {st st' : Store} {v : Node} {h : Handle} {D : Store}
    (hr : st.internC2 v = some (h, st')) (hD : DeclFlags D st) : DeclFlags D st' :=
  DeclFlags.trans' hD (internC2_declFlags hr)

theorem sI2 {st st' : Store} {v : Node} {h : Handle} {D : Store}
    (hr : st.intern2 v = some (h, st')) (hD : DeclFlags D st) : DeclFlags D st' :=
  DeclFlags.trans' hD (intern_flags2 hr)

theorem sLs {st st' : Store} {u h : Handle} {D : Store}
    (hr : st.mkLSucc2 u = some (h, st')) (hD : DeclFlags D st) : DeclFlags D st' := sI2 hr hD

theorem sLm {st st' : Store} {u v h : Handle} {D : Store}
    (hr : st.mkLMax2 u v = some (h, st')) (hD : DeclFlags D st) : DeclFlags D st' := sI2 hr hD

theorem sLi {st st' : Store} {u v h : Handle} {D : Store}
    (hr : st.mkLIMax2 u v = some (h, st')) (hD : DeclFlags D st) : DeclFlags D st' := sI2 hr hD

theorem sLl {st st' : Store} {us : List Handle} {h : Handle} {D : Store}
    (hr : st.internLsC2 us = some (h, st')) (hD : DeclFlags D st) : DeclFlags D st' := sI hr hD

theorem wI {s s' : WS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.internF2 v = some (h, s')) (hD : DeclFlags D s.st) : DeclFlags D s'.st := by
  unfold WS.internF2 at hr
  cases hi : s.st.internE2 v with
  | none => rw [hi] at hr; cases hr
  | some q =>
    rw [hi] at hr
    obtain ⟨h1, st1⟩ := q
    cases hr
    exact sI2 (v := .e _) hi hD

theorem wB {s s' : WS} {h : Handle} {o n : NodeE} {r : Handle} {D : Store}
    (hr : s.rebuildF2 h o n = some (r, s')) (hD : DeclFlags D s.st) : DeclFlags D s'.st := by
  unfold WS.rebuildF2 at hr
  split at hr
  · cases hr; exact hD
  · exact wI hr hD

theorem wIlps {s s' : ILPS} {v : NodeE} {h : Handle} {D : Store}
    (hr : s.internF2 v = some (h, s')) (hD : DeclFlags D s.st) : DeclFlags D s'.st := by
  unfold ILPS.internF2 at hr
  split at hr
  · rename_i h1 st1 hi
    cases hr
    first | exact sI2 hi hD | exact sI hi hD
  · cases hr

theorem wOut {h : Handle} {x : Option (Handle × ILPS)} {r : Handle} {s' : ILPS} {D : Store}
    (hr : ilpOut h x = some (r, s')) (hd : ∀ r1 s1, x = some (r1, s1) → DeclFlags D s1.st) :
    DeclFlags D s'.st := by
  cases x with
  | none => cases hr
  | some q =>
    obtain ⟨r1, s1⟩ := q
    cases hr
    exact hd r s1 rfl

theorem substLW_extD (ks us : List Handle) : ∀ (h : Handle) (st : Store) (r : Handle) (st' : Store)
    (D : Store), substLWF2 st ks us h = some (r, st') → DeclFlags D st → DeclFlags D st' := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m st r st' D}, substLWF2 st ks us m = some (r, st') → m < h → DeclFlags D st → DeclFlags D st' :=
    fun hr hm hD => ih _ hm _ _ _ _ hr hD
  intro st r st' D hr hD
  rw [substLWF2] at hr
  repeat' (first
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wI, wB, sI, sI2, sLs, sLm, sLi, sLl])

theorem substLsW_extD (ks us : List Handle) : ∀ (l : List Handle) (st : Store) (r : List Handle)
    (st' : Store) (D : Store), substLsWF2 ks us st l = some (r, st') → DeclFlags D st → DeclFlags D st' := by
  intro l
  induction l with
  | nil => intro st r st' D hr hD; rw [substLsWF2] at hr; cases hr; exact hD
  | cons v vs ih =>
    have ih' : ∀ {st r st' D}, substLsWF2 ks us st vs = some (r, st') → DeclFlags D st → DeclFlags D st' :=
      fun hr hD => ih _ _ _ _ hr hD
    have hv : ∀ {h st r st' D}, substLWF2 st ks us h = some (r, st') → DeclFlags D st → DeclFlags D st' :=
      fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
    intro st r st' D hr hD
    rw [substLsWF2] at hr
    repeat' (first
      | (cases hr; done)
      | (split at hr))
    all_goals (try cases hr)
    all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wI, wB, sI, sI2, sLs, sLm, sLi, sLl])

theorem substLsNodeW_extD {st st' : Store} {ks us : List Handle} {ush r : Handle} {D : Store}
    (hr : substLsNodeWMkF2 st ks us ush = some (r, st')) (hD : DeclFlags D st) : DeclFlags D st' := by
  have hl : ∀ {st r st' D} {l : List Handle}, substLsWF2 ks us st l = some (r, st') → DeclFlags D st →
      DeclFlags D st' :=
    fun hr hD => substLsW_extD ks us _ _ _ _ _ hr hD
  unfold substLsNodeWMkF2 at hr
  repeat' (first
    | (refine wOut hr ?_; intro _ _ hr; try dsimp only at hr)
    | (cases hr; done)
    | (split at hr))
  all_goals (try cases hr)
  all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wIlps, wI, sI, sI2, sLs, sLm, sLi, sLl])

theorem instLP_extD (ks us : List Handle) : ∀ (h : Handle),
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoTF2 ks us h s = some (r, s') → DeclFlags D s.st → DeclFlags D s'.st) ∧
    (∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPEnterTF2 ks us h s = some (r, s') → DeclFlags D s.st → DeclFlags D s'.st) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
  have ih' : ∀ {m s r s' D}, instLPEnterTF2 ks us m s = some (r, s') → m < h → DeclFlags D s.st →
      DeclFlags D s'.st :=
    fun hr hm hD => (ih _ hm).2 _ _ _ _ hr hD
  have hl : ∀ {h st r st' D}, substLWF2 st ks us h = some (r, st') → DeclFlags D st → DeclFlags D st' :=
    fun hr hD => substLW_extD ks us _ _ _ _ _ hr hD
  have hn : ∀ {ush st r st' D}, substLsNodeWMkF2 st ks us ush = some (r, st') → DeclFlags D st →
      DeclFlags D st' :=
    fun hr hD => substLsNodeW_extD hr hD
  have hgo : ∀ (s : ILPS) (r : Handle) (s' : ILPS) (D : Store),
      instLPGoTF2 ks us h s = some (r, s') → DeclFlags D s.st → DeclFlags D s'.st := by
    intro s r s' D hr hD
    rw [instLPGoTF2] at hr
    repeat' (first
      | (refine wOut hr ?_; intro _ _ hr; try dsimp only at hr)
      | (cases hr; done)
      | (split at hr))
    all_goals (try cases hr)
    all_goals (first | assumption | solve_by_elim (maxDepth := 24) only [*, wIlps, wI, sI, sI2, sLs, sLm, sLi, sLl])
  refine ⟨hgo, ?_⟩
  intro s r s' D hr hD
  rw [instLPEnterTF2] at hr
  split at hr
  · cases hr; exact hD
  · exact hgo _ _ _ _ hr hD

theorem instLPW_ext {p : MemoPolicy} {st st' : Store} {ks us : List Handle} {e r : Handle}
    (hr : instLPWTF2 p st ks us e = some (r, st')) : DeclFlags st st' := by
  unfold instLPWTF2 at hr
  repeat' (first | (cases hr; done) | (split at hr))
  all_goals (try cases hr)
  all_goals (first | exact DeclFlags.refl' _ |
    exact (instLP_extD ks us e).1 _ _ _ _ (by assumption) (DeclFlags.refl' _))

theorem substLW_ext {ks us : List Handle} {st st' : Store} {h r : Handle}
    (hr : substLWF2 st ks us h = some (r, st')) : DeclFlags st st' :=
  substLW_extD ks us h st r st' st hr (DeclFlags.refl' st)

theorem substLsW_ext {ks us : List Handle} {st st' : Store} {l r : List Handle}
    (hr : substLsWF2 ks us st l = some (r, st')) : DeclFlags st st' :=
  substLsW_extD ks us l st r st' st hr (DeclFlags.refl' st)

theorem internName_decl : ∀ (n : ConLeche.Name) (st : Store) (h : Handle) (st' : Store),
    Red.internNameF2 st n = some (h, st') → DeclFlags st st' := by
  intro n
  induction n with
  | anonymous => intro st h st' hr; exact intern_flags2 hr
  | str p s ih =>
    intro st h st' hr
    rw [Red.internNameF2] at hr
    obtain ⟨⟨hp, st1⟩, h1, hr1⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨⟨hs, st2⟩, h2, hr2⟩ := Option.bind_eq_some_iff.mp hr1
    exact ((ih st hp st1 h1).trans' (intern_flags2 (v := .s _) h2)).trans' (intern_flags2 hr2)
  | num p k ih =>
    intro st h st' hr
    rw [Red.internNameF2] at hr
    obtain ⟨⟨hp, st1⟩, h1, hr1⟩ := Option.bind_eq_some_iff.mp hr
    exact (ih st hp st1 h1).trans' (intern_flags2 hr1)

theorem instSpineChainW_decl : ∀ (as : List Handle) (st : Store) (t : Nat) (e r : Handle)
    (st' : Store), instSpineChainWF2 st as t e = some (r, st') → DeclFlags st st' := by
  intro as
  induction as with
  | nil =>
    intro st t e r st' hr
    rw [instSpineChainWF2] at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact DeclFlags.refl' _
  | cons a as ih =>
    intro st t e r st' hr
    rw [instSpineChainWF2] at hr
    cases h1 : inst1WF2 st e a t with
    | none => rw [h1] at hr; cases hr
    | some q =>
      obtain ⟨e', st1⟩ := q
      rw [h1] at hr
      exact (inst1W_ext h1).trans' (ih st1 (t - 1) e' r st' hr)

theorem instSpineW_decl {u : MemoPolicy} {st st' : Store} {args : List Handle} {t : Nat}
    {e r : Handle} (hr : instSpineWF2 u st args t e = some (r, st')) : DeclFlags st st' := by
  unfold instSpineWF2 at hr
  split at hr
  · exact instRevW_decl hr
  · exact instSpineChainW_decl args st t e r st' hr

theorem instListAccW_decl {u : MemoPolicy} {st st' : Store} {acc : List Handle} {e r : Handle}
    (hr : instListAccWF2 u st e acc = some (r, st')) : DeclFlags st st' := by
  unfold instListAccWF2 at hr
  exact instRevW_decl hr

theorem piResidualAccW_decl (u : MemoPolicy) : ∀ (as acc : List Handle) (st : Store) (e : Handle)
    (r : Option Handle) (st' : Store), piResidualAccWF2 u st acc e as = some (r, st') →
    DeclFlags st st' := by
  intro as
  induction as with
  | nil =>
    intro acc st e r st' hr
    unfold piResidualAccWF2 at hr
    cases h1 : instListAccWF2 u st e acc with
    | none => rw [h1] at hr; cases hr
    | some q =>
      obtain ⟨r', st1⟩ := q
      rw [h1] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact instListAccW_decl h1
  | cons a as ih =>
    have base : ∀ (st : Store) (e : Handle) (r : Option Handle) (st' : Store),
        piResidualAccWF2 u st [] e (a :: as) = some (r, st') → DeclFlags st st' := by
      intro st e r st' hr
      unfold piResidualAccWF2 at hr
      split at hr
      · cases hr
      · exact ih (a :: []) st _ r st' hr
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact DeclFlags.refl' _
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact DeclFlags.refl' _
    intro acc
    induction acc with
    | nil => exact base
    | cons hd tl _ =>
      intro st e r st' hr
      unfold piResidualAccWF2 at hr
      split at hr
      · cases hr
      · exact ih (a :: hd :: tl) st _ r st' hr
      · cases h1 : instListAccWF2 u st e (hd :: tl) with
        | none => simp only [h1] at hr; cases hr
        | some q =>
          obtain ⟨e', st1⟩ := q
          simp only [h1] at hr
          exact (instListAccW_decl h1).trans' (base st1 e' r st' hr)
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        exact DeclFlags.refl' _

theorem piResidualW_decl {u : MemoPolicy} {st st' : Store} {e : Handle} {args : List Handle}
    {r : Option Handle} (hr : piResidualWF2 u st e args = some (r, st')) : DeclFlags st st' := by
  unfold piResidualWF2 at hr
  exact piResidualAccW_decl u args [] st e r st' hr

end ConLecheX86.F2.Prove.F11.Strict.Walks

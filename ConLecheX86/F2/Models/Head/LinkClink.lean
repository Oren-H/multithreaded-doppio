module

public import ConLecheX86.F2.Models.Head.LinkKept

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLecheX86.Link.RoundBudget (ownRounds hitRounds)
open ConLeche ConLeche.Cached ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Link.M3c ConLecheX86.Link.M3c.WhnfL

variable {w : WmP} {q : LkP} {σ : RState}

/-- The decode of a level list has its length. -/
theorem lsLen_run {us : Handle} {US : List Level} (h : σ.store.decodeLs us = some US) : Red.lsLen us σ = .ok (US.length, σ) :=
  Red.readS_ok.mpr ⟨lsLen_spec h, rfl⟩

/-- **R5: the constant's record chooses.** -/
theorem clink_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .clink s σ) :
    Goes w q σ (rClink w s) := by
  subst hqP; subst hqE
  obtain ⟨⟨n, us, hv⟩, -, X, hH, hPr, hNat⟩ := h.at'
  obtain ⟨N, US, Xs, ht, hN, hUS, hA, hX⟩ := hH.const hv
  have hrn : N ≠ natSuccName → reduceNat (pureFns .verified w.eager q.env) q.env w.d (Expr.mkAppN (.const N US) Xs) = .ok none := fun h0 => by
    rw [← hX]; exact hNat N US ht h0
  have hh : Lk w q .hand s σ := h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr⟩
  have toStop : Fin q.env w.eager w.d s.mode X → Goes w q σ (pure (.stop, s)) := fun hf =>
    Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr, hf⟩)
  unfold rClink
  refine Goes.run (view_run hv) ?_
  dsimp only
  refine Goes.run (linkC_at w.fe n σ) ?_
  cases hl : w.fe.base.findH σ.store n with
  | none => exact Goes.pure hh
  | some c =>
    obtain ⟨ci, hci, hf, hfv, hfP⟩ := link_rec hF h.kok hN hl
    have hd := rd_decCI hci
    cases c with
    | defnInfo cv x hint =>
      obtain ⟨CV, val, hcv, hx, rfl⟩ := hd
      have h0 := natk_defn hF.natk hfP
      have hlen := rd_mapM_length (rd_decCV hcv).2.1
      dsimp only
      unfold rDefn
      refine Goes.run (lsLen_run hUS) (Goes.ite (fun hne => ?_) fun hne => ?_)
      · refine toStop ?_
        rw [hX]
        refine fin_const (not_rec hf (by intros; intro h; cases h)) (fun cv' v' h' hf' => ?_) (hrn h0)
        rw [hf] at hf'; cases hf'
        rw [hlen]; exact hne
      · have hlv : US.length = CV.levelParams.length := by rw [hlen]; exact Decidable.of_not_not hne
        refine Goes.ite (fun hu => Goes.pure ?_) fun hu => ?_
        · exact h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨hu, ⟨N, US, CV, val, hint, ht, hf⟩, X, hH, hPr⟩
        · have h1 : s.mode ≠ 1 := fun h1 => hu (h.core h1).1
          have hP' : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n ({ s with u := s.u - 1 } : MS).paid
              (Expr.mkAppN (val.instantiateLevelParams CV.levelParams US) Xs) := by
            have hPr' := hPr
            rw [paid_u hu, hX] at hPr'
            exact delta_prog hf hlv h1 (hrn h0) hPr'
          have hb : Lk w q .hand { s with u := s.u - 1 } σ :=
            h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr.less (by unfold MS.paid; dsimp only; omega)⟩ (fun h1' => absurd h1' h1)
          dsimp only
          refine Goes.run (keptVal_run s.t σ) ?_
          cases hkv : σ.constVal.get? s.t with
          | some v =>
            obtain ⟨N', US', cv', val', hint', g1, -, g2, g3, -⟩ := h.kok.constVal s.t v hkv
            rw [ht] at g1; cases g1
            rw [hf] at g2; cases g2
            exact defnV_goes hb hP' hA g3 (value_ws hF.envwf hf US w.d)
          | none => exact defnX_goes hF rfl rfl hb ht hf hlv hx hP' hA
    | recInfo cv mI rP isK rules =>
      exact Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨⟨n, us, hv⟩, (fun hh => nomatch hh), X, hH, hPr, hNat⟩)
    | ctorInfo cv nP nF T =>
      obtain ⟨CV, TN, hcv, hT, rfl⟩ := hd
      have hr := not_rec hf (by intros; intro h; cases h)
      have hdf : ∀ cv value hint, q.env.find? N = some (.defnInfo cv value hint) → US.length ≠ cv.levelParams.length := fun _ _ _ h' => by
        rw [hf] at h'; cases h'
      dsimp only
      have hz : wkIs w.fe n .natSuccName = (N == natSuccName) := nameIs_iff h.kok.wf h.kok.view.wk hN _
      refine Goes.ite (fun hs => ?_) fun hs => ?_
      · rw [hz] at hs
        obtain rfl := eq_of_beq hs
        refine Goes.ite (fun _ => Goes.pure hh) fun h1 => toStop ?_
        rw [hX]
        have hAl := hA.slots.1
        exact fin_const hr hdf (reduceNat_args (fun h' => by omega) (fun _ => by simp [natBinNames]; decide))
      · have h0 : N ≠ natSuccName := by
          rintro rfl
          rw [hz] at hs; exact hs (beq_self_eq_true _)
        refine Goes.ite (fun hm => Goes.pure ?_) fun _ => toStop (by rw [hX]; exact fin_const hr hdf (hrn h0))
        refine h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨⟨n, us, hv⟩, fun _ => ?_, X, hH, hPr, hNat⟩
        have hw1 : s.mode = 1 → w.want = false := fun h1 => by rw [h1] at hPr; exact h.want hPr.mode1
        rcases hm with hm | hm
        · exact ⟨by omega, fun h => by omega, N, US, CV, nP, nF, TN, ht, h0, hf⟩
        · exact ⟨fun h1 => (by rw [hw1 h1] at hm; exact Bool.noConfusion hm), fun _ => hm, N, US, CV, nP, nF, TN, ht, h0, hf⟩
    | axiomInfo cv =>
      obtain ⟨CV, hcv, rfl⟩ := hd
      have h0 : N ≠ natSuccName := by rintro rfl; obtain ⟨_, _, _, _, h⟩ := hF.natk.2.2 _ hfP; cases h
      exact toStop (by rw [hX]; exact fin_const (not_rec hf (by intros; intro h; cases h)) (fun _ _ _ h' => by rw [hf] at h'; cases h') (hrn h0))
    | thmInfo cv =>
      obtain ⟨CV, hcv, rfl⟩ := hd
      have h0 : N ≠ natSuccName := by rintro rfl; obtain ⟨_, _, _, _, h⟩ := hF.natk.2.2 _ hfP; cases h
      exact toStop (by rw [hX]; exact fin_const (not_rec hf (by intros; intro h; cases h)) (fun _ _ _ h' => by rw [hf] at h'; cases h') (hrn h0))
    | indInfo cv caps =>
      obtain ⟨CV, cs, hcv, hcs, rfl⟩ := hd
      have h0 : N ≠ natSuccName := by rintro rfl; obtain ⟨_, _, _, _, h⟩ := hF.natk.2.2 _ hfP; cases h
      exact toStop (by rw [hX]; exact fin_const (not_rec hf (by intros; intro h; cases h)) (fun _ _ _ h' => by rw [hf] at h'; cases h') (hrn h0))

/-- **R6: no unfolding left.** -/
theorem lim_goes {P env : Env} (hF : FnsLink P env w) (hqP : q.P = P) (hqE : q.env = env) {s : MS} (h : Lk w q .lim s σ) : Goes w q σ (rLim w s) := by
  subst hqP; subst hqE
  obtain ⟨hu, ⟨N, US, CV, val, hint, ht, hf⟩, X, hH, hPr⟩ := h.at'
  obtain ⟨n, us, hv, -, -, hN, hUS⟩ := decodeE_const_inv ht
  obtain ⟨N', US', Xs, ht', -, -, hA, hX⟩ := hH.const hv
  rw [ht] at ht'; cases ht'
  have hh : Lk w q .hand s σ := h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr⟩
  unfold rLim
  refine Goes.run (view_run hv) ?_
  dsimp only
  refine Goes.ite (fun _ => Goes.pure hh) fun hm => ?_
  have hm1 : s.mode = 1 := Decidable.of_not_not hm
  have toStop : Goes w q σ (pure (.stop, s)) := by
    refine Goes.pure (h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr, ?_⟩)
    unfold Fin
    rw [ite_eq_left hm1, hX]
    exact whnfCore_const Xs (not_rec hf (by intros; intro h; cases h))
  refine Goes.ite (fun _ => toStop) fun ha => Goes.ite (fun _ => toStop) fun hnum => ?_
  refine Goes.run (linkC_at w.fe n σ) ?_
  cases hl : w.fe.base.findH σ.store n with
  | none => exact Goes.pure hh
  | some c =>
    obtain ⟨ci, hci, hf', hfv, hfP⟩ := link_rec hF h.kok hN hl
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    have hd := rd_decCI hci
    cases c with
    | defnInfo cv x hint' =>
      obtain ⟨CV', val', hcv, hx, heq⟩ := hd
      cases heq
      dsimp only
      have h0 := natk_defn hF.natk hfP
      have hlen := rd_mapM_length (rd_decCV hcv).2.1
      refine Goes.ite (fun _ => toStop) fun hr => Goes.run (lsLen_run hUS) (Goes.ite (fun _ => toStop) fun hne => Goes.ite (fun _ => Goes.pure hh) fun hc => ?_)
      have hlv : US.length = CV.levelParams.length := by rw [hlen]; exact Decidable.of_not_not hne
      have hXs : Xs ≠ [] := by rintro rfl; have := hA.slots.1; simp at this; exact ha this
      obtain ⟨hno1, hno2⟩ := hF.num h.kok hN (.inl (by omega))
      have hP' : Prog q.env w.eager w.d w.rank q.cc q.X0 σ.store s.A s.mode s.sb s.n ({ s with c := s.c - 1 } : MS).paid
          (Expr.mkAppN (val.instantiateLevelParams CV.levelParams US) Xs) := by
        have hPr' := hPr
        rw [paid_c hc, hX, hm1] at hPr'
        rw [hm1]
        exact chain_prog hf hlv hXs ⟨h0, hno1, hno2⟩ (by omega) hPr'
      have hb : Lk w q .hand { s with c := s.c - 1 } σ :=
        h.next h.kok (Store.Ext.refl _) h.wf h.sb h.a h.e ⟨X, hH.low, hPr.less (by unfold MS.paid; dsimp only; omega)⟩
      refine Goes.run (keptVal_run s.t σ) ?_
      cases hkv : σ.constVal.get? s.t with
      | some v =>
        obtain ⟨N', US', cv', val', hint', g1, -, g2, g3, -⟩ := h.kok.constVal s.t v hkv
        rw [ht] at g1; cases g1
        rw [hf] at g2; cases g2
        exact defnV_goes hb hP' hA g3 (value_ws hF.envwf hf US w.d)
      | none => exact defnX_goes hF rfl rfl hb ht hf hlv hx hP' hA
    | _ => exact Goes.pure hh

end ConLecheX86.Link.Head

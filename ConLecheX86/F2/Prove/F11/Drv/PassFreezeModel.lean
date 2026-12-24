import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Drv.PassFreezeModel

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Drv.PassFreezeModel
open_if_ns ConLecheX86.Prove.F11.Drv.PassFreezeModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv

variable {σ : Type} [IndCtx σ]

set_option linter.unusedSectionVars false

/-! ## (1) The positivity context -/

theorem nestCtx_of_run {p : BlockShape} {s s' : σ} {ctx : NestCtx} {holes : List Handle}
    (h : blockNestCtxMkF2 p s = .ok ((ctx, holes), s')) :
    ctx.nP = p.nP ∧ ctx.names = p.memberNames ∧ ctx.lps = p.lps ∧ ctx.nIdxs = p.nIdxs ∧
      ctx.formers = p.formers ∧ ctx.sort = p.resSort ∧ ctx.bound = p.boundedProp := by
  unfold blockNestCtxMkF2 at h
  cases hf : p.formers with
  | nil => simp only [hf] at h; exact nomatch h
  | cons c rest =>
    simp only [hf] at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨c1, _, hc, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    unfold BlockShape.nestCtxMkF2 at hc
    obtain ⟨_, _, -, hc⟩ := bind_ok hc
    simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    exact ⟨rfl, rfl, rfl, rfl, hf.symm ▸ rfl, rfl, rfl⟩

/-! ## (2) The classes -/

/-- `classMajorsF2` answers one major per key; the recursive copy by `rw`. -/
theorem classMajors_len {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {pfvs : List Handle} :
    ∀ {keys : List ClassKey} {s s' : σ} {ms : List TargetMajor},
      classMajorsF2 mode fe p pfvs keys s = .ok (ms, s') → ms.length = keys.length
  | [], s, s', ms, h => by
    rw [classMajorsF2] at h
    obtain ⟨h1, -⟩ := pure_ok h
    subst h1; rfl
  | k :: keys, s, s', ms, h => by
    rw [classMajorsF2] at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨ms', _, hr, h⟩ := bind_ok h
    obtain ⟨h1, -⟩ := pure_ok h
    subst h1
    simp only [List.length_cons, classMajors_len hr]

/-- `classReadRecCls`: one class per recursor, each a motive's ordinal. -/
theorem recCls_facts {nP : Nat} {motPos : List Nat} :
    ∀ {recs : List RecShape} {s s' : σ} {cs : List Nat},
      classReadRecClsF2 nP motPos recs s = .ok (some cs, s') → cs.length = recs.length ∧ ∀ c ∈ cs, c < motPos.length
  | [], s, s', cs, h => by
    rw [classReadRecClsF2] at h
    obtain ⟨h1, -⟩ := pure_ok h
    cases h1
    exact ⟨rfl, fun c hc => absurd hc List.not_mem_nil⟩
  | rc :: rest, s, s', cs, h => by
    rw [classReadRecClsF2] at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    obtain ⟨o, _, -, h⟩ := bind_ok h
    split at h
    · exact (none_ok h).elim
    · obtain ⟨fh, _, -, h⟩ := bind_ok h
      split at h
      · exact (none_ok h).elim
      · rename_i pv
        cases hc : classOfMotiveVar nP motPos pv with
        | none => simp only [hc] at h; exact (none_ok h).elim
        | some c =>
          simp only [hc] at h
          obtain ⟨r, _, hr, h⟩ := bind_ok h
          split at h
          · exact (none_ok h).elim
          · rename_i cs'
            obtain ⟨h1, -⟩ := pure_ok h
            cases h1
            obtain ⟨hl, hb⟩ := recCls_facts hr
            refine ⟨by simp only [List.length_cons, hl], fun c' hc' => ?_⟩
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact classOfMotiveVar_lt hc
            · exact hb c' hc'

/-- `classReadMinor` answers a minor slot whose inductive hypotheses' classes are motives of `motPos`. -/
theorem minor_ihs {nP : Nat} {motPos : List Nat} {d : Nat} {dom : Handle} {s s' : σ} {sl : ClassSlot}
    (h : classReadMinorF2 nP motPos d dom s = .ok (some sl, s')) :
    ∃ c C ihs, sl = .minor c C ihs ∧ ∀ q ∈ ihs, q.2 < motPos.length := by
  unfold classReadMinorF2 at h
  obtain ⟨bsx, _, -, h⟩ := bind_ok h
  obtain ⟨o, _, -, h⟩ := bind_ok h
  split at h
  · exact (none_ok h).elim
  · obtain ⟨fh, _, -, h⟩ := bind_ok h
    split at h
    · exact (none_ok h).elim
    · rename_i pv
      cases hc : classOfMotiveVar nP motPos pv with
      | none => simp only [hc] at h; exact (none_ok h).elim
      | some c =>
        simp only [hc] at h
        obtain ⟨args, _, -, h⟩ := bind_ok h
        cases hl : args.getLast? with
        | none => simp only [hl] at h; exact (none_ok h).elim
        | some last =>
          simp only [hl] at h
          obtain ⟨hd, _, -, h⟩ := bind_ok h
          obtain ⟨tg, _, -, h⟩ := bind_ok h
          split at h
          · obtain ⟨vc, _, -, h⟩ := bind_ok h
            split at h
            · exact (failE_ok h).elim
            · rename_i cn _
              obtain ⟨ihs, _, hihs, h⟩ := bind_ok h
              obtain ⟨h1, -⟩ := pure_ok h
              cases h1
              refine ⟨c, cn, ihs, rfl, filterMapM_ok (P := fun q => q.2 < motPos.length) ?_ hihs⟩
              intro x s1 s2 y hy
              obtain ⟨_, _, -, hy⟩ := bind_ok hy
              obtain ⟨_, _, -, hy⟩ := bind_ok hy
              obtain ⟨_, _, -, hy⟩ := bind_ok hy
              split at hy
              · exact (none_ok hy).elim
              · rename_i p2
                cases ht : classOfMotiveVar nP motPos p2 with
                | none => simp only [ht] at hy; exact (none_ok hy).elim
                | some t =>
                  simp only [ht] at hy
                  obtain ⟨rargs, _, -, hy⟩ := bind_ok hy
                  cases hla : rargs.getLast? with
                  | none => simp only [hla] at hy; exact (none_ok hy).elim
                  | some a =>
                    simp only [hla] at hy
                    obtain ⟨_, _, -, hy⟩ := bind_ok hy
                    split at hy
                    · exact (none_ok hy).elim
                    · rename_i f
                      by_cases hlow : f < 2 ^ 29
                      rotate_left
                      · rw [if_neg hlow] at hy; exact (fail_ok hy).elim
                      rw [if_pos hlow] at hy
                      obtain ⟨h1, -⟩ := pure_ok hy
                      by_cases hdf : d ≤ f
                      · simp only [hdf, ↓reduceIte, Option.some.injEq] at h1
                        subst h1
                        exact classOfMotiveVar_lt ht
                      · simp only [hdf, ↓reduceIte] at h1
                        cases h1
          · exact (none_ok h).elim

/-- `classReadSlot`'s minor slots: the inductive hypotheses' classes are motives of `motPos`. -/
theorem slot_minor {p : BlockShape} {fe : EnvV} {np : Nat} {motPos : List Nat} {d : Nat} {dom : Handle}
    {s s' : σ} {c : Nat} {C : Handle} {ihs : List (Nat × Nat)}
    (h : classReadSlotF2 p fe np motPos d dom s = .ok (some (ClassSlot.minor c C ihs), s')) :
    ∀ q ∈ ihs, q.2 < motPos.length := by
  unfold classReadSlotF2 at h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  obtain ⟨_, _, -, h⟩ := bind_ok h
  split at h
  · obtain ⟨bsx, _, -, h⟩ := bind_ok h
    cases hl : bsx.1.getLast? with
    | none =>
      simp only [hl] at h
      exact (none_ok h).elim
    | some mdom =>
      simp only [hl] at h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      obtain ⟨_, _, -, h⟩ := bind_ok h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_ok h
        split at h
        · exact (failE_ok h).elim
        · obtain ⟨_, _, -, h⟩ := bind_ok h
          obtain ⟨_, _, -, h⟩ := bind_ok h
          obtain ⟨h1, -⟩ := pure_ok h
          exact ClassSlot.noConfusion (Option.some.inj h1)
      · exact (none_ok h).elim
  · obtain ⟨c', C', ihs', heq, hall⟩ := minor_ihs h
    cases heq
    exact hall

theorem slots_facts (p : BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle) {s s' : σ} {sls : List ClassSlot},
      classReadSlotsF2 p fe np n motPos d e s = .ok (some sls, s') →
      sls.length = n ∧ ∀ c C ihs, ClassSlot.minor c C ihs ∈ sls →
        ∀ q ∈ ihs, q.2 < motPos.length + (ClassRead.classes sls).length
  | 0, motPos, d, e, s, s', sls, h => by
    rw [classReadSlotsF2] at h
    obtain ⟨h1, -⟩ := pure_ok h
    cases h1
    exact ⟨rfl, fun c C ihs hm => absurd hm List.not_mem_nil⟩
  | n + 1, motPos, d, e, s, s', sls, h => by
    rw [classReadSlotsF2] at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_ok h
      split at h
      · exact (failE_ok h).elim
      · obtain ⟨so, _, hso, h⟩ := bind_ok h
        split at h
        · exact (none_ok h).elim
        · rename_i slot
          obtain ⟨_, _, -, h⟩ := bind_ok h
          obtain ⟨b2, _, -, h⟩ := bind_ok h
          obtain ⟨r, _, hr, h⟩ := bind_ok h
          split at h
          · exact (none_ok h).elim
          · rename_i rest
            obtain ⟨h1, -⟩ := pure_ok h
            cases h1
            obtain ⟨hl, hb⟩ := slots_facts p fe np n _ (d + 1) b2 hr
            refine ⟨by simp only [List.length_cons, hl], ?_⟩
            intro c C ihs hm q hq
            cases slot with
            | motive k =>
              have hb' := fun c C ihs hm q hq => hb c C ihs hm q hq
              simp only [List.length_append, List.length_singleton] at hb'
              rcases List.mem_cons.mp hm with h0 | hm
              · exact ClassSlot.noConfusion h0
              · have := hb' c C ihs hm q hq
                simp only [ClassRead.classes, List.filterMap_cons, List.length_cons] at this ⊢
                omega
            | minor c0 C0 ihs0 =>
              rcases List.mem_cons.mp hm with h0 | hm
              · cases h0
                have := slot_minor hso q hq
                omega
              · have := hb c C ihs hm q hq
                simp only [ClassRead.classes, List.filterMap_cons] at this ⊢
                exact this
    · exact (none_ok h).elim

/-- **The pre-pass's answer**: the first recursor's `rP - nP` slots, one class per recursor, each a motive, the
inductive hypotheses' classes motives. -/
theorem classRead_facts {p : BlockShape} {fe : EnvV} {nP : Nat} {recs : List RecShape} {s s' : σ}
    {rd : ClassRead} (h : classReadF2 p fe nP recs s = .ok (some rd, s')) :
    ∃ rc0 rest, recs = rc0 :: rest ∧ rd.slots.length = rc0.rP - nP ∧ rd.recCls.length = recs.length ∧
      (∀ c ∈ rd.recCls, c < (ClassRead.classes rd.slots).length) ∧
      G4T.ClassesCtors.IhRange rd (ClassRead.classes rd.slots).length := by
  unfold classReadF2 at h
  cases recs with
  | nil => exact (none_ok h).elim
  | cons rc0 rest =>
    dsimp only at h
    obtain ⟨_, _, -, h⟩ := bind_ok h
    split at h
    · exact (none_ok h).elim
    · rename_i body
      obtain ⟨_, _, hsl, h⟩ := bind_ok h
      split at h
      · exact (none_ok h).elim
      · rename_i slots
        obtain ⟨_, _, hrc, h⟩ := bind_ok h
        split at h
        · exact (none_ok h).elim
        · rename_i recCls
          obtain ⟨h1, -⟩ := pure_ok h
          cases h1
          obtain ⟨hl, hb⟩ := slots_facts p fe nP _ [] nP body hsl
          obtain ⟨hl2, hb2⟩ := recCls_facts hrc
          refine ⟨rc0, rest, rfl, hl, hl2, fun c hc => Nat.lt_of_lt_of_eq (hb2 c hc) (motPos_len slots), ?_⟩
          intro c C ihs hm q hq
          have := hb c C ihs hm q hq
          simpa using this

theorem classes_facts {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {params : List Handle} {s s' : σ}
    {rd : ClassRead} {ms : List TargetMajor} (h : checkBlockClassesF2 mode fe p params s = .ok ((rd, ms), s')) :
    rd.recCls.length = p.recs.length ∧ (∀ c ∈ rd.recCls, c < ms.length) ∧
      G4T.ClassesCtors.IhRange rd ms.length ∧ ms.length = (ClassRead.classes rd.slots).length ∧
      ∃ rc0 rest, p.recs = rc0 :: rest ∧ rd.slots.length = rc0.rP - p.nP := by
  unfold checkBlockClassesF2 at h
  obtain ⟨_, _, hcr, h⟩ := bind_ok h
  split at h
  · exact (fail_ok h).elim
  · rename_i rd0
    obtain ⟨_, _, hk, h⟩ := bind_ok h
    obtain ⟨_, _, hm, h⟩ := bind_ok h
    split at h
    · obtain ⟨h1, -⟩ := pure_ok h
      cases h1
      have hlen : ms.length = (ClassRead.classes rd.slots).length := (classMajors_len hm).trans (mapM_len hk)
      obtain ⟨rc0, rest, hrecs, hsl, hrl, hrb, hih⟩ := classRead_facts hcr
      refine ⟨hrl, fun c hc => hlen ▸ hrb c hc, hlen ▸ hih, hlen, rc0, rest, hrecs, hsl⟩
    · exact (fail_ok h).elim

end ConLecheX86.F2.Prove.F11.Drv.PassFreezeModel

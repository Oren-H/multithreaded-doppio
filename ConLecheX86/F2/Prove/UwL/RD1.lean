import ConLecheX86.F2.Prove.UwL.RD0
import ConLecheX86.F2.Prove.F5c.CtFacts
import ConLecheX86.F2.Models.Head.LinkClink

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)
open ConLecheX86.F2.Prove.Head (CoA CoreOK wmCoreC coreP wpS_callQ)

namespace ConLecheX86.F2.Prove.UwL

/-- A list of nodes that decode, decoded. -/
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∃ r, l.mapM f = some r ∧ r.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (List.mem_cons_self ..))
    obtain ⟨r, hr, hl⟩ := mapM_some (l := l) fun c hc => h c (List.mem_cons_of_mem _ hc)
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr], by simp [hl]⟩

/-- A term whose expression is closed, with true ranges. -/
theorem clo_of_dec {st : Store} (hwf : st.WF) {h : Handle} {T : Expr} (hT : st.decodeE h = some T) (hG : GdS 0 T) : Clo st h := by
  refine ⟨⟨T, hT, hG⟩, ?_⟩
  rw [(lbr_spec hwf hT).2 ((noSat_iff hwf hT).mpr hG.2)]
  exact Nat.le_zero.mp (bounded_iff.mp hG.1)

/-- A node of range 0 is closed. -/
theorem clo_of_lbr {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) (h0 : st.lbr h = 0) : Clo st h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf hv)
  have hs : st.lbr h < satLbr := by rw [h0]; decide
  exact ⟨⟨T, hT, bounded_iff.mpr (by rw [← (lbr_spec hwf hT).2 hs, h0]; exact Nat.le_refl _), (noSat_iff hwf hT).mp hs⟩, h0⟩

theorem clo_app {st : Store} (hwf : st.WF) {h f a : Handle} (hc : Clo st h) (hv : st.viewE? h = some (.app f a)) : Clo st f ∧ Clo st a := by
  obtain ⟨⟨T, hT, hG⟩, -⟩ := hc
  have hd := hT
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  cases hf : st.decodeE f with
  | none => simp [hf, opt2] at hd
  | some F =>
    cases ha : st.decodeE a with
    | none => simp [hf, ha, opt2] at hd
    | some A =>
      simp only [hf, ha, opt2, Option.some.injEq] at hd
      subst hd
      obtain ⟨h1, h2⟩ := hG
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1
      exact ⟨clo_of_dec hwf hf ⟨h1.1, h2.1⟩, clo_of_dec hwf ha ⟨h1.2, h2.2⟩⟩

/-- The arguments of a closed term are closed. -/
theorem clo_args {st : Store} (hwf : st.WF) : ∀ (h : Handle) (acc r : List Handle), Red.appArgsAccS st h acc = some r → Clo st h → (∀ a ∈ acc, Clo st a) →
    ∀ a ∈ r, Clo st a := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc r hr hc hacc
    rw [Red.appArgsAccS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      cases v
      case app f a =>
        obtain ⟨hf, ha⟩ := clo_app hwf hc hv
        have hacc' : ∀ b ∈ a :: acc, Clo st b := fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ ha) (hacc b)
        by_cases hlt : f < h
        · simp only [hlt, dite_true] at hr
          exact ih f hlt _ _ hr hf hacc'
        · simp only [hlt, dite_false] at hr
          first | cases hr | exact absurd hr (by simp)
      all_goals (simp only [Option.some.injEq] at hr; subst hr; exact hacc)

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t : MachineData}

/-- **The constant whose levels are to come**, as `wm_core` asks for it. -/
theorem lvs_raw {g : St (KView.withEnv W)} (hrep : KRep (KView.withEnv W) x.fe g.x g.σ) {raw : Option Handle} {v : Handle} {T : Expr}
    (h : ∀ c, raw = some c → ∃ nm us cv hint, g.σ.store.viewE? c = some (.const nm us) ∧ x.fe.base.findH g.σ.store nm = some (.defnInfo cv v hint) ∧
      x.fe.findV g.σ.store nm = some (.defnInfo cv v hint) ∧ g.σ.store.lsLen? us = some cv.lps.length) :
    ∃ T', LvS x.fe g.σ.store (levOf raw) T T' ∧ ∀ i, GdS i T → GdS i T' := by
  cases raw with
  | none => exact ⟨T, .inl ⟨rfl, rfl⟩, fun _ h => h⟩
  | some c =>
    obtain ⟨nm, us, cv, hint, h1, h2, h3, h4⟩ := h c rfl
    have hwf := hrep.1.wf
    have henv := hrep.2.2.1
    obtain ⟨-, -, -, -, -, -, hus, hc32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hrep.1 h1
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp hus
    have hdec := henv.decs nm _ h3
    obtain ⟨ks, hks, hkl⟩ := mapM_some (f := g.σ.store.decodeN) (l := cv.lps) hdec.2.1
    have hc0 : c ≠ 0 := by
      have := (handle_bounds hwf (ConLecheX86.Link.node?_of_viewE h1)).1
      intro e; rw [e] at this; exact absurd this (by decide)
    have hfind : x.fe.base.consts.toList.find? (fun c => c.cv.name == nm) = some (.defnInfo cv v hint) := by
      unfold EnvT.findH at h2
      cases hd : g.σ.store.declOf nm with
      | zero => rw [hd] at h2; cases h2
      | succ j =>
        rw [hd] at h2
        obtain ⟨vn, hvn⟩ := henv.rep.decl_name nm (by rw [hd]; exact Nat.succ_ne_zero _)
        have hnm := henv.rep.name nm vn j _ hvn hd h2
        rw [List.find?_eq_some_iff_getElem]
        obtain ⟨hj, hjc⟩ := Array.getElem?_eq_some_iff.mp h2
        refine ⟨by simpa using hnm, j, by simpa using hj, by simpa using hjc, fun i hi => ?_⟩
        have hi' : i < x.fe.base.consts.size := Nat.lt_trans hi hj
        have hoi := henv.rep.own_decl i (x.fe.base.consts[i]) (Array.getElem?_eq_getElem hi')
        simp only [Array.getElem_toList, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
        intro he
        rw [he, hd] at hoi
        omega
    have hlen : ls.length = ks.length := by
      rw [hkl]
      have h5 := ConLecheX86.Link.Head.lsLen_run (σ := g.σ) hls
      have h6 := (ConLecheX86.Link.Red.lsLen_ok.mp h5).1
      rw [h4] at h6
      exact (Option.some.inj h6).symm
    refine ⟨T.instantiateLevelParams ks ls, .inr ⟨hc0, nm, us, cv, v, hint, ks, ls, h1, hfind, hks, hls, hlen, rfl⟩, fun i hG => ⟨?_, noSat_levels.mpr hG.2⟩⟩
    rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hG.1

/-- **What `wm_core`'s caller owes.** -/
theorem core_ok {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {v b : Handle} {args : List Handle} {raw : Option Handle} {i : Nat} {s : MachineData}
    (h : Body E x t g run v args raw s) (hA : At g v b i args.length) (h1 : g.σ.store.lbr x.a.i = 0) (h2 : g.σ.store.lbr v = 0) (he : LiveE g.σ.store x.a.i)
    (p : BitVec 64) (d rk : Nat) : CoreOK x.fe g.σ ⟨b, levOf raw, p, args, i, d, rk⟩ := by
  have hwf := h.way.rep.1.wf
  obtain ⟨T, hT, hG⟩ := hA.bnd h2
  obtain ⟨T', hL, hG'⟩ := lvs_raw (T := T) h.way.rep fun c hc => (h.raw_ c hc).2.2.2
  exact ⟨hA.i1, hA.ik, clo_args hwf _ _ _ h.args (clo_of_lbr hwf he h1) (by simp), T, T', hT, hL, hG' i hG⟩

end ConLecheX86.F2.Prove.UwL

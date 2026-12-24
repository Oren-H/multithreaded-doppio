import ConLecheX86.F2.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.DgenMajors
import ConLecheX86.Prove.F11.Drv.ClassReadRoom

open Kraken.X64

set_option autoImplicit false

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.ClassReadRoom

variable {σ : Type} [IndCtx σ] [IndLaw σ]

open ConLecheX86.Prove.F11.Drv.ClassReadRoom (decode_of_live)

/-- **An accepting slot walk of `n` binders from a decodable `e` needs `n` leading `∀` binders of its decode**,
and answers `n` slots. -/
theorem classReadSlots_spine_run (p : Ind.BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle) (eP : Expr) (s₀ s' : σ)
      (r : Option (List Ind.ClassSlot)), (∀ m ∈ motPos, np + m < 2 ^ 29) → np ≤ d → StateOK s₀ → Store.decodeE (IndCtx.store s₀) e = some eP →
      Ind.classReadSlotsF2 p fe np n motPos d e s₀ = .ok (r, s') →
      ∀ slots, r = some slots → n ≤ ConLecheX86.Prove.F11.Dgen.piSpine eP := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact Nat.zero_le _
  | succ n ih =>
    intro motPos d e eP s₀ s' r hm hnd hok hd hrun
    simp only [Ind.classReadSlotsF2] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_cr' h2
      rw [ho dom body hv] at h3
      obtain ⟨domP, bodyP, rfl, hdd, hbd⟩ := denote_forallE_inv_cr' hok.wf hv hd
      dsimp only at h3
      obtain ⟨os, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p4, -⟩ := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.classReadSlot_ok_w90 p fe np motPos d dom domP hm hok hdd h4
      cases os with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
        intro slots hs
        exact nomatch hs
      | some slot =>
      dsimp only at h5
      obtain ⟨fv, s₄, h6, h7⟩ := AM.bind_ok h5
      have hd29 := (internFVarE_invF2 h6).1
      obtain ⟨p6, hfv⟩ := internFVarE_run_cr'F2 p4.p.ok (decodeE_ext p4.p.ext hdd) h6
      obtain ⟨b2, s₅, h8, h9⟩ := AM.bind_ok h7
      have hb3 : Store.decodeE (IndCtx.store s₄) body = some bodyP :=
        decodeE_ext (p4.p.ext.trans p6.p.ext) hbd
      obtain ⟨p8, hb2⟩ := instantiate1Fast_run_cr'F2 p6.p.ok hb3 hfv h8
      obtain ⟨o2, s₆, h10, h11⟩ := AM.bind_ok h9
      have ho2 := ih _ (d + 1) b2 _ _ _ _ (by
        cases slot with
        | motive k => exact ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.motPos_low_w90 hm hnd hd29
        | minor c n ihs => exact hm) (by omega) p8.p.ok hb2 h10
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
        intro slots hs
        exact nomatch hs
      | some rest =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
      intro slots _
      have h12 := ho2 rest rfl
      rw [ConLecheX86.Prove.F11.Dgen.piSpine_inst_fvar] at h12
      simp only [ConLecheX86.Prove.F11.Dgen.piSpine]
      omega
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      intro slots hs
      exact nomatch hs

/-- **`classRead`'s run walked `nP + (rc0.rP - nP)` leading `∀` binders of the first recursor's decoded type.** -/
theorem classRead_spine_run {p : Ind.BlockShape} {fe : EnvV} {nP : Nat} {rc0 : Ind.RecShape}
    {rest : List Ind.RecShape} {rd : Ind.ClassRead} {s s' : σ} {E : Expr} (hok : StateOK s)
    (hd : Store.decodeE (IndCtx.store s) rc0.cvR.type = some E)
    (hrun : Ind.classReadF2 p fe nP (rc0 :: rest) s = .ok (some rd, s')) :
    nP + (rc0.rP - nP) ≤ ConLecheX86.Prove.F11.Dgen.piSpine E := by
  simp only [Ind.classReadF2] at hrun
  obtain ⟨oo, s1, h0, h1⟩ := AM.bind_ok hrun
  obtain ⟨p0, hop⟩ := openPisAtFvarsF_run_cr'F2 hok hd h0
  cases oo with
  | none => exact absurd (AM.pure_ok h1).1 (by simp)
  | some q =>
    obtain ⟨fvs, body⟩ := q
    obtain ⟨xs, x, hx, -, hbx⟩ := denoteOpen_some_inv_cr' hop
    have hsp := ConLecheX86.Prove.F11.Dgen.openPisAtFvars_spine nP E 0 hx
    dsimp only at h1
    obtain ⟨os, s2, h2, h3⟩ := AM.bind_ok h1
    cases os with
    | none => exact absurd (AM.pure_ok h3).1 (by simp)
    | some slots =>
      have := classReadSlots_spine_run p fe nP (rc0.rP - nP) [] nP body x s1 s2 (some slots) (fun _ h => nomatch h) (Nat.le_refl _) p0.p.ok hbx h2
        slots rfl
      omega

/-- **Form 2: `PassSlotsQ`'s body** (`∃ D₀, nP + |rd.slots| ≤ D₀ ∧ 3 * D₀ < 2^32`) from `classRead`'s run alone,
with no numeric hypothesis: `D₀` is the first recursor type's `∀` spine. -/
theorem classRead_slots_room_free {p : Ind.BlockShape} {fe : EnvV} {nP : Nat} {rc0 : Ind.RecShape}
    {rest : List Ind.RecShape} {rd : Ind.ClassRead} {s s' : σ} (hwf : (IndCtx.store s).WF) (hctx : (IndCtx.store s).ctx = [])
    (hlive : LiveE (IndCtx.store s) rc0.cvR.type)
    (hrun : Ind.classReadF2 p fe nP (rc0 :: rest) s = .ok (some rd, s')) :
    ∃ D₀, nP + rd.slots.length ≤ D₀ ∧ 3 * D₀ < 2 ^ 32 := by
  obtain ⟨E, hE⟩ := decode_of_live hwf hlive
  have h1 := classRead_spine_run ⟨hwf, hctx⟩ hE hrun
  have h2 := ConLecheX86.Prove.F11.Dgen.three_piSpine_lt hwf hE
  have h3 := ConLecheX86.F2.Prove.F11.Dgen.classRead_slots_le (recs := rc0 :: rest) rfl hrun
  exact ⟨ConLecheX86.Prove.F11.Dgen.piSpine E, by omega, h2⟩

theorem classRead_slots_room_free' {p : Ind.BlockShape} {fe : EnvV} {nP : Nat} {rc0 : Ind.RecShape}
    {recs : List Ind.RecShape} {rd : Ind.ClassRead} {s s' : σ} (hwf : (IndCtx.store s).WF) (hctx : (IndCtx.store s).ctx = [])
    (hlive : LiveE (IndCtx.store s) rc0.cvR.type) (hrecs : recs = rc0 :: recs.tail)
    (hrun : Ind.classReadF2 p fe nP recs s = .ok (some rd, s')) :
    ∃ D₀, nP + rd.slots.length ≤ D₀ ∧ 3 * D₀ < 2 ^ 32 := by
  rw [hrecs] at hrun
  exact classRead_slots_room_free hwf hctx hlive hrun

end ConLecheX86.F2.Prove.F11.Drv.ClassReadRoom

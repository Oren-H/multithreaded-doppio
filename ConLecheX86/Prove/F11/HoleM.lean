import ConLecheX86.Prove.F11.HoleMLib
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.F11.HoleMOut
import ConLecheX86.Prove.F11.HoleMDone

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.Prove.F11.Rfv.HoleM

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Replace ConLecheX86.Prove.F11.Rfv

/-! ## The records' copy is read-only -/

theorem roplain_w32 : ∀ (a : BitVec 64) (l : List (BitVec 32)), ROPlain (a ↦₃₂ᵣ* l)
  | _, [] => ROPlain.emp
  | a, v :: l => (ROPlain.pointsTo32RO a v).sepConj (roplain_w32 (a + 4#64) l)

variable [XHost]

theorem roplain_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roplain_w32 _ _)

theorem roplain_hole (H : BitVec 64) (hl : NestHole) : ROPlain (HoleRO H hl) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (roplain_hs _ _))

theorem roplain_holes : ∀ (H : BitVec 64) (prog : List NestHole), ROPlain (HolesRO H prog)
  | _, [] => ROPlain.emp
  | H, hl :: hs => (roplain_hole H hl).sepConj (roplain_holes (H + 32#64) hs)

theorem roplain_nctx (C : BitVec 64) (ctx : NestCtx) : ROPlain (NctxRO C ctx) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((roplain_hs _ _).sepConj (roplain_hs _ _)))

theorem roplain_fvro (M : BitVec 64) (ctx : NestCtx) (prog : List NestHole) (N : Nat) :
    ROPlain (FvRO M (.holeImg ctx prog N)) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((roplain_nctx _ _).sepConj (roplain_holes _ _)))

/-! ## Opening the copy -/

theorem nctx_open (C : BitVec 64) (ctx : NestCtx) :
    NctxRO C ctx ⊢ ∃∗ cw : List (BitVec 64), ∃∗ nvs : List (BitVec 32), ∃∗ pvs : List (BitVec 32),
      ⌜(cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
          ctx.params.length = ctx.nP ∧ (hi32 cw 7).toNat = ctx.lvls ∧ RdOK C 88) ∧
        (nvs.map BitVec.toNat = ctx.names ∧ RdOK (cw.getD 1 0#64) (4 * nvs.length)) ∧
        (pvs.map BitVec.toNat = ctx.params ∧ RdOK (cw.getD 4 0#64) (4 * pvs.length))⌝ ∗
      ((C ↦₆₄ᵣ* cw) ∗ ((cw.getD 1 0#64) ↦₃₂ᵣ* nvs) ∗ ((cw.getD 4 0#64) ↦₃₂ᵣ* pvs)) := by
  unfold NctxRO HsRO
  refine sepExists_elim fun cw => pure_elim fun h1 => ?_
  simp only [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun pvs => sepExists_elim fun nvs => ?_
  rw [sepConj_assoc, sepConj_pure_left_comm]
  refine pure_elim fun h2 => ?_
  rw [sepConj_pure_left_comm, sepConj_pure_left_comm]
  refine pure_elim fun h3 => ?_
  exact Entails.sepExists_right cw (Entails.sepExists_right nvs (Entails.sepExists_right pvs
    (Entails.pure_right ⟨h1, h2, h3⟩ (by xent))))

theorem fvro_open (M : BitVec 64) (ctx : NestCtx) (prog : List NestHole) (N : Nat) :
    FvRO M (.holeImg ctx prog N) ⊢ ∃∗ mw : List (BitVec 64), ∃∗ cw : List (BitVec 64),
      ∃∗ nvs : List (BitVec 32), ∃∗ pvs : List (BitVec 32),
      ⌜Recs ctx N M mw cw nvs pvs⌝ ∗ Mine M prog mw cw nvs pvs := by
  unfold FvRO
  refine sepExists_elim fun mw => pure_elim fun h1 => ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (nctx_open _ ctx))) ?_
  simp only [sepConj_sepExists, sepExists_sepConj]
  refine sepExists_elim fun cw => sepExists_elim fun nvs => sepExists_elim fun pvs => ?_
  rw [sepConj_assoc, sepConj_pure_left_comm]
  refine pure_elim fun h2 => ?_
  obtain ⟨hm1, hm2, hm3, hm4⟩ := h1
  obtain ⟨⟨hc1, hc2, hc3, hc4, hc5, hc6⟩, ⟨hn1, hn2⟩, ⟨hp1, hp2⟩⟩ := h2
  exact Entails.sepExists_right mw (Entails.sepExists_right cw (Entails.sepExists_right nvs
    (Entails.sepExists_right pvs (Entails.pure_right
      ⟨hm1, hm2, hm3, hm4, hc1, hc2, hc3, hc4, hc5, hc6, hn1, hn2, hp1, hp2⟩ (by simp only [Mine]; xent)))))

omit [XHost] in
theorem sat_open4 {α β γ δ : Sort _} {m : Mem 64} {A B P R : SepProp} {φ : α → β → γ → δ → Prop}
    {Q : α → β → γ → δ → SepProp} (hpo : P ⊢ ∃∗ a, ∃∗ b, ∃∗ c, ∃∗ d, ⌜φ a b c d⌝ ∗ Q a b c d)
    (hm : m ⊨ A ∗ B ∗ (P ∗ R)) : ∃ a b c d, φ a b c d ∧ m ⊨ A ∗ B ∗ (Q a b c d ∗ R) := by
  have h := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hpo))) hm
  simp only [sepExists_sepConj, sepConj_sepExists] at h
  obtain ⟨hh, ⟨a, b, c, d, hp⟩, hk⟩ := h
  dsimp only at hp
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hp
  exact ⟨a, b, c, d, hp.1, hh, hp.2, hk⟩

/-! ## The theorem -/

end ConLecheX86.Prove.F11.Rfv.HoleM

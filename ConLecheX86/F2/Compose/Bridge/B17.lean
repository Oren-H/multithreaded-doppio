import ConLecheX86.Compose.Bridge.B17
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.DreadRead
import ConLecheX86.Compose.Bridge.Room
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B17
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge ConLecheX86.Compose.Bridge.B17

/-! ## The model: the body of `stripPis` is a live node -/

section Model

open ConLecheX86.Prove.F11.WalkPureAux ConLecheX86.Prove.F11.Dread

variable {σ : Type} [I : IndCtx σ]

end Model

/-! ## The frame: the knot's cells, the knot's words and the room besides the arena and the top word -/

def frameS (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (rb rt rl : BitVec 64) : SepProp :=
  ((((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      HotCellsApp2 S x.img.tapp ∗
      HotCellsLam2 S x.img.tlam ∗
      HotCellsPi2 S x.img.tpi) ∗
    (V.T.cells S x.tv ∗ V.envCells S B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
      V.keptCells S B x.kept)) ∗ KnotWords S lim φ false ∗
    (((S + 936#64) ↦₆₄ rb) ∗ ((S + 952#64) ↦₆₄ rl) ∗ memRegion rt (rl.toNat - rt.toNat))

/-- The ibC pre is the G0 cells (arena, top word) and the stack area beside the frame. -/
theorem pre_split {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (rb rt rl : BitVec 64) (M : SepProp) :
    KCells V S B x ∗ KnotWords S lim φ false ∗ IbRoom S rb rt rl ∗ emp ∗ M ⊢
      (((X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ ((r14 + 944#64) ↦₆₄ rt)) ∗ M) ∗ frameS V S B x lim φ rb rt rl := by
  subst h14 h15
  rw [frameS, b17_ac]
  exact entails_refl _

/-- The G0 cells and the stack area beside the frame are the ibC post's cells (no record made: `rt' = rt`). -/
theorem post_join {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (rb rt rl : BitVec 64) (M : SepProp) :
    (((X86WP.Heap.pointsToWords32 r15 x.img.us) ∗ ((r14 + 944#64) ↦₆₄ rt)) ∗ M) ∗ frameS V S B x lim φ rb rt rl ⊢
      KCells V S B x ∗ KnotWords S lim φ false ∗ IbRoom S rb rt rl ∗ emp ∗
        memRegion rt (rt.toNat - rt.toNat) ∗ M := by
  subst h14 h15
  rw [Nat.sub_self, memRegion_zero, emp_sepConj, frameS, b17_ac]
  exact entails_refl _

/-! ## The bridge -/

variable [XHost]

/-- **The ibC form of a body strip** at the tier's context: `rax` = the body of `strip n e` (`0` for none), the state
as at the call. `stripPisBodyIC` and `stripLamsBodyIC` are it at `stripPis` and `stripLams`
(`rfl`). -/
def stripBodyIC (T : ConLecheX86.F2.Prove.F11.TierI) (strip : Nat → Handle → AM RState (Option (List Handle × Handle))) (nd : Nat) :
    Contract (IArgs T NE) :=
  ibC T { regs := fun σ x t => t.regs.rdi.toBitVec.toNat = x.n ∧ t.regs.rsi.toBitVec.toNat = x.e ∧
            LiveE σ.store x.e,
          res := resOH, need := nd }
    (fun x _ => do
      let r ← strip x.n x.e
      pure (r.map (·.2)))

theorem stripPisBodyIC_eq (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) :
    stripPisBodyIC T nd = stripBodyIC T (@stripPis RState T.I) nd := rfl

theorem stripLamsBodyIC_eq (T : ConLecheX86.F2.Prove.F11.TierI) (nd : Nat) :
    stripLamsBodyIC T nd = stripBodyIC T (@stripLams RState T.I) nd := rfl

theorem stripBodyIC_of_stripBodyC {T : ConLecheX86.F2.Prove.F11.TierI} {d nd : Nat} (hnd : d ≤ nd) {e : Int64}
    (strip : Nat → Handle → AM RState (Option (List Handle × Handle)))
    (hlv : ∀ (s : RState), (T.I.store s).WF → ∀ (n : Nat) (h : Handle) (r : List Handle × Handle)
      (s' : RState), LiveE (T.I.store s) h → (strip n h).run s = .ok (some r, s') →
        LiveE (T.I.store s) r.2 ∧ s' = s)
    (h : (@ConLecheX86.F2.Prove.F11.G0.stripBodyC _ RState T.I strip).Meets d e) :
    (stripBodyIC T strip nd).Meets 0 e := by
  refine ConLecheX86.Prove.F11.StreamClosedK.meets_refine_res (meets_area h) ?_
  intro y t m R hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hlive⟩, hrep, -, -, hneed, hroom⟩ := hargs
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hka, hra, -, harea⟩ := hacc
  have hst : T.I.store y.σ = y.σ.store := T.store_eq y.σ
  refine ⟨(⟨y.σ, y.x.img, y.rt⟩, y.lo), frameS T.V y.S y.B y.x y.lim y.φ y.rb y.rt y.rl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact pre_split h14 h15 y.x y.lim y.φ y.rb y.rt y.rl _
  ·
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show ConLecheX86.F2.Prove.F11.G0.ArenaR (T.I.store y.σ) y.x.img
      rw [hst]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
    · show ((T.I.store y.σ).viewE? t.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [hst, hrsi]; exact hlive
    · show y.lo.toNat + d ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_⟩, harea⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 944#64) 8
      rw [h14]; exact RdOK.of_wr hra.2.1
  ·
    intro s hr
    obtain ⟨r, hrun, hax⟩ := hr
    have hrun' : (strip y.a.n y.a.e).run y.σ = .ok (r, y.σ) := by
      rw [← hrdi, ← hrsi]; exact hrun
    have hm : ((do
        let q ← strip y.a.n y.a.e
        pure (q.map (·.2))) : RM (Option Handle)).run y.σ = .ok (r.map (·.2), y.σ) := by
      rw [StateT.run_bind, hrun']; rfl
    have hres : resOH (r.map (·.2)) y.σ s := by
      cases r with
      | none => exact hax
      | some p =>
        refine ⟨hax, ?_⟩
        have hwf : (T.I.store y.σ).WF := by rw [hst]; exact hrep.1.wf
        have hl : LiveE (T.I.store y.σ) y.a.e := by rw [hst]; exact hlive
        have := (hlv y.σ hwf y.a.n y.a.e p y.σ hl hrun').1
        rw [hst] at this
        exact this
    refine entails_trans (post_join h14 h15 y.x y.lim y.φ y.rb y.rt y.rl _) ?_
    exact Entails.sepExists_right (r.map (·.2)) (Entails.sepExists_right y.σ (Entails.sepExists_right y.x
      (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt (SepProp.pure_intro
        ⟨hm, hres, hrep, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.refl y.x), hka, Store.Ext.refl _,
          Nat.le_refl _, ConLecheX86.F2.Prove.F7.KPadsKept.refl _ _, Nat.le_refl _, hroom⟩)))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact False.elim he

theorem stripPisBodyIC_of_stripPisBodyC {T : ConLecheX86.F2.Prove.F11.TierI} {d nd : Nat} (hnd : d ≤ nd) {e : Int64}
    (h : (@ConLecheX86.F2.Prove.F11.G0.stripPisBodyC _ RState T.I).Meets d e) :
    (stripPisBodyIC T nd).Meets 0 e := by
  rw [stripPisBodyIC_eq]
  exact stripBodyIC_of_stripBodyC hnd (@stripPis RState T.I) (fun _ hwf => stripPis_live (I := T.I) hwf) h

theorem stripLamsBodyIC_of_stripLamsBodyC {T : ConLecheX86.F2.Prove.F11.TierI} {d nd : Nat} (hnd : d ≤ nd) {e : Int64}
    (h : (@ConLecheX86.F2.Prove.F11.G0.stripLamsBodyC _ RState T.I).Meets d e) :
    (stripLamsBodyIC T nd).Meets 0 e := by
  rw [stripLamsBodyIC_eq]
  exact stripBodyIC_of_stripBodyC hnd (@stripLams RState T.I) (fun _ hwf => stripLams_live (I := T.I) hwf) h

end ConLecheX86.F2.Compose.Bridge.B17

import ConLecheX86.F2.Prove.F11.TpdOwe
import ConLecheX86.Prove.F11.Records
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.Prove.F11.Hlb
import ConLecheX86.F2.Prove.F11.Tpd3Hlb
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.TpdModel
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.TpdLoop
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KSig KnotWords fuelTop cStackSlack LiveE resB_true resB_false HFD)
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.PartTpd
open_if_ns ConLecheX86.Prove.F11.PartTpd
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.PartTpd

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.TargetParamsDefeq
open ConLecheX86.Prove.F11.TargetParamsDefeq (Args cells regs acc sig)
open ConLecheX86.Prove.F11.Code.IbTargetParamsDefeq (code code_eq_text)
open ConLecheX86.Prove.F9 (words32RO_splitB)

variable (T : TierI) [XHost]

/-- **The memory at a cut with both handle lists witnessed**, in `CutMem`'s own order: the `ds` array's words
`vs` (read at `0(%rax,%rbp,4)` after `24(%rbx)`) and the recorded `eds` array's words `ws` (the same, through
`48(%rsp)`) stand where their read-only views stand in `CutMem`, and `TmajROw`'s pure facts are off. -/
def CutMemW (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64)
    (vs ws : List (BitVec 32)) : SepProp :=
  ((sp + 120#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ConLecheX86.Prove.F11.PartTpd.frameCells a.a g.tm sp ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
    ((a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.msw) ∗ IbList a.a.hA a.a.hv ∗
      ((a.a.mA ↦₆₄ᵣ* g.tm) ∗ (tmDs g.tm ↦₃₂ᵣ* vs) ∗ HsRO (tmPfvs g.tm) a.a.M.pfvs ∗
        CsRO (tmCtors g.tm) a.a.M.ctors ∗ NfsTblRO (tmNfs g.tm) a.a.M.nfs) ∗
      (a.a.edsA ↦₃₂ᵣ* ws)) ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ R

/-- What the two witnessed arrays stand for. -/
def ListsOK (a : IArgs T Args) (g : G T) (vs ws : List (BitVec 32)) : Prop :=
  TmOK a.a.M g.tm ∧ RdOK a.a.mA 64 ∧ vs.map BitVec.toNat = a.a.M.ds ∧ RdOK (tmDs g.tm) (4 * vs.length) ∧
    ws.map BitVec.toNat = a.a.eds ∧ RdOK a.a.edsA (4 * ws.length)

/-- **Opening the cut's memory**: both lists' words come out, with their facts. -/
theorem cutMem_openSat {m : Mem 64} (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
    (sp : BitVec 64) (hm : m ⊨ CutMem T a R ra t g sp) :
    ∃ vs ws, ListsOK T a g vs ws ∧ m ⊨ CutMemW T a R ra t g sp vs ws := by
  simp only [CutMem, argCells, TmajROw, HsRO, sepExists_sepConj, sepConj_sepExists] at hm
  obtain ⟨hh, hp, hk⟩ := hm
  obtain ⟨ws, hp⟩ := hp
  obtain ⟨us, hp⟩ := hp
  obtain ⟨vs, hp⟩ := hp
  have hb : m ⊨ _ := ⟨hh, hp, hk⟩
  have hp1 : TmOK a.a.M g.tm ∧ RdOK a.a.mA 64 := ConLecheX86.Prove.F11.PartTpd.pure_of_sat' (by xent) hb
  have hp2 : vs.map BitVec.toNat = a.a.M.ds ∧ RdOK (tmDs g.tm) (4 * vs.length) := ConLecheX86.Prove.F11.PartTpd.pure_of_sat' (by xent) hb
  have hp3 : ws.map BitVec.toNat = a.a.eds ∧ RdOK a.a.edsA (4 * ws.length) := ConLecheX86.Prove.F11.PartTpd.pure_of_sat' (by xent) hb
  exact ⟨vs, ws, ⟨hp1.1, hp1.2, hp2.1, hp2.2, hp3.1, hp3.2⟩,
    SepProp.Satisfies.mono (by
      simp only [CutMemW]
      refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
            (SepProp.sepConj_mono_left ?_)))))))))
      refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right ?_))
      refine SepProp.sepConj_mono ?_ (pure_elim fun _ => SepProp.entails_refl _)
      refine pure_elim fun _ => SepProp.sepConj_mono_right ?_
      refine SepProp.sepConj_mono (pure_elim fun _ => SepProp.entails_refl _) ?_
      exact SepProp.sepConj_mono_left
        (pure_elim fun h : us.map BitVec.toNat = a.a.M.pfvs ∧ RdOK (tmPfvs g.tm) (4 * us.length) =>
          ConLecheX86.Prove.F11.PartTpd.hsRO_intro h.1 h.2)) hb⟩

theorem wpS_cutMem_open {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64)
    (h : ∀ vs ws, ListsOK T a g vs ws → wpS p Q E s (CutMemW T a R ra t g sp vs ws).Satisfies) :
    wpS p Q E s (CutMem T a R ra t g sp).Satisfies :=
  fun m hm => let ⟨vs, ws, hok, hm'⟩ := cutMem_openSat T a R ra t g sp hm; h vs ws hok m hm'

/-- **Closing it again**: with the facts, the witnessed form is the cut's memory. -/
theorem cutMem_close (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (sp : BitVec 64)
    (vs ws : List (BitVec 32)) (h : ListsOK T a g vs ws) :
    CutMemW T a R ra t g sp vs ws ⊢ CutMem T a R ra t g sp := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [CutMem, CutMemW, argCells, TmajROw]
  refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left ?_)))))))))
  refine SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right ?_))
  refine SepProp.sepConj_mono (SepProp.entails_trans ?_ (pure_intro ⟨h1, h2⟩))
    (ConLecheX86.Prove.F11.PartTpd.hsRO_intro h5 h6)
  exact SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (ConLecheX86.Prove.F11.PartTpd.hsRO_intro h3 h4))

end
end ConLecheX86.F2.Prove.F11.PartTpd

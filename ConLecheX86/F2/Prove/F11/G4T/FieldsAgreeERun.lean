import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeRun
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsOpenEnv
import ConLecheX86.F2.Prove.F11.G4.P1TmajAtE
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeNodesE
import ConLecheX86.F2.Prove.F11.TierLendE
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1SlotVar
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
import ConLecheX86.F2.Prove.F11.G4T.FieldsAgreeLoop
import ConLecheX86.F2.Prove.F11.G4T.K53ESpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.PiDomsEC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsAgreeERun

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsAgree
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsAgree

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsAgree
open ConLecheX86.F2.Prove.F11.G4T.ACallees

variable (T : TierI) [XHost]

/-- A give-up of the function at a label (`ibC.out_end` for `ibEC`: the same `ends`). -/
theorem faE_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

macro_rules
  | `(tactic| faE_call $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

macro_rules
  | `(tactic| faE_lend $hout $h with $y $o $l $x (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE_lend _ (F := ?$f:ident) $hout ?htgt $h $y $o $l $x
      ?hl ?hx ?hdup ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
      ?hdf ?hret ?hend)

/-- The cuts of `fcuts` (the same labels, memories, measures), each but the entry with the image's environment as
at the entry as its last conjunct; the outcome is `fieldsAgreeEC`'s. -/
def fcutsE (nd : Nat) (a : IArgs T Cx) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (FCut T) where
  lab
    | .entry => "ib_class_fields_agree"
    | .loop .. => "ib_class_fields_agree__loop"
    | .strip .. => "ib_class_fields_agree__strip"
    | .spine .. => "ib_class_fields_agree__spine"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fieldsAgreeC T nd).args a s ∧ (fieldsAgreeC T nd).acc a s
    | .loop vs g => fun s => FRegs T a t s g.i ∧ FOk T a g ∧ FFix T nd a t vs ∧ g.x.env = a.x.env
    | .strip vs g fv fty ct n => fun s => FRegs T a t s g.i ∧ s.regs.rbp.toBitVec.toNat = ct ∧
        s.regs.r13.toBitVec.toNat = n ∧ s.regs.rsi.toBitVec.toNat = fty ∧ StOk T a g fv fty ct n ∧ FFix T nd a t vs ∧
        g.x.env = a.x.env
    | .spine vs g f cur => fun s => FRegs T a t s g.i ∧
        s.regs.rbp.toBitVec = cxMS a.a.cw + BitVec.ofNat 64 (64 * f.t) ∧ s.regs.r13.toBitVec.toNat = f.n ∧
        s.regs.rcx.toBitVec.toNat = cur ∧ SOk T a g f cur ∧ FFix T nd a t vs ∧ f.x1.env = a.x.env
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((fieldsAgreeC T nd).pre a t.noMem ∗ R))
    | .loop vs g => fun s => SepProp.Satisfies (
        Frame ra t s.regs.rsp.toBitVec (memRegion (s.regs.rsp.toBitVec + 16#64) 8)
          (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ a.a.cells ∗
        Copies a.a vs ∗ memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .strip vs g .. => fun s => SepProp.Satisfies (
        Frame ra t s.regs.rsp.toBitVec (memRegion (s.regs.rsp.toBitVec + 16#64) 8)
          (memRegion (s.regs.rsp.toBitVec + 8#64) 8) (memRegion s.regs.rsp.toBitVec 8) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗ a.a.cells ∗
        Copies a.a vs ∗ memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .spine vs g f _ => fun s => SepProp.Satisfies (
        Frame ra t s.regs.rsp.toBitVec (memRegion (s.regs.rsp.toBitVec + 16#64) 8)
          ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ g.rt) (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 f.leaf) ∗
        KCells T.V a.S a.B f.x1 ∗ KnotWords a.S a.lim f.φ1 false ∗ IbRoom a.S a.rb f.rt1 a.rl ∗
        IbList g.rt (G0.cells32 f.tys) ∗
        memRegion (g.rt + BitVec.ofNat 64 (4 * f.tys.length)) (round8 (4 * f.tys.length) - 4 * f.tys.length) ∗
        ((cxMS a.a.cw + BitVec.ofNat 64 (64 * f.t)) ↦₆₄ᵣ* f.tm) ∗
        TmajROw (cxMS a.a.cw + BitVec.ofNat 64 (64 * f.t)) f.M f.tm ∗ a.a.cells ∗
        Copies a.a vs ∗ memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 128
    | .loop _ g => fun _ => (a.a.fvs.length - g.i) * 2 ^ 34
    | .strip _ g .. => fun _ => (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 33
    | .spine _ g _ cur => fun _ => (a.a.fvs.length - g.i - 1) * 2 ^ 34 + 2 ^ 32 + cur

theorem fr_entryE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode k) (nd : Nat) (hnd : 64 ≤ nd) (a : IArgs T Cx)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (fcutsE T nd a R ra t).Region ((fieldsAgreeEC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hok, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  simp only [fieldsAgreeC, faSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame7 h56]
  refine wpS_intro_ex (X := fun vs : List (BitVec 32) => Copies a.a vs)
    (φ := fun vs => vs.map BitVec.toNat = a.a.fvs ∧ RdOK (cxFvs a.a.cw) (4 * vs.length) ∧
      RdOK a.a.cx (8 * a.a.cw.length) ∧ RdOK (cxKinds a.a.cw) (8 * a.a.kinds.length)) (fun m hm => ?_)
    (fun vs hvs => ?_)
  · obtain ⟨vs, hw, h⟩ := fa_reads (c := a.a) (Satisfies.mono (by xent) hm)
    exact ⟨vs, hw, Satisfies.mono (by simp only [Copies]; xent) h⟩
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hcwl : a.a.cw.length = 8 := hok.len
  obtain ⟨hvsv, hrdf, hrdcx, hrdk⟩ := hvs
  rw [hcwl] at hrdcx
  simp only [Copies]
  rw [← hdi] at hrdcx ⊢
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  xcut (.loop vs ⟨0, a.σ, a.x, a.φ, a.rt⟩)
  · refine ⟨⟨?_, hdi, ?_, ?_, ?_, hdf, hkept⟩,
      ⟨ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.FDone.zero _ _ _ _ _ _ _ _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom, Nat.zero_le _⟩, ?_, rfl⟩
    · dsimp only; rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · dsimp only; simp
    · dsimp only; exact h14'
    · dsimp only; exact h15'
    · exact ⟨by rw [← h14']; exact h14, by rw [← h15']; exact h15, hok, hlive, hφ,
        hlim, by rw [← hsp]; exact hneed', hroom, hka, hra, by rw [← hsp]; exact harea, by rw [← hsp]; exact hal,
        hvsv, hrdf, by rw [← hdi]; exact hrdcx, hrdk⟩
  · rw [hbx, hbp, h12, h13, hdi] at hm
    rw [Nat.sub_self, memRegion_zero]
    simp only [Frame, Copies]
    have e1 : s.regs.rsp.toBitVec - 56#64 + 56#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : s.regs.rsp.toBitVec - 56#64 + 48#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : s.regs.rsp.toBitVec - 56#64 + 40#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : s.regs.rsp.toBitVec - 56#64 + 32#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : s.regs.rsp.toBitVec - 56#64 + 24#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2, e3, e4, e5]
    xsep hm
  · have := hok.nf
    have := (cxNF a.a.cw).isLt
    show a.a.fvs.length * 2 ^ 34 < 2 ^ 128
    lia

/-! ## The regions (one Prop per segment between cuts) and the assembly -/

def LoopRegionE (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cx) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List (BitVec 32)) (g : FG T),
    (fcutsE T nd a R ra t).Region ((fieldsAgreeEC T nd).Outcome 0 a R ra t) (.loop vs g)

/-- **Region `strip`** for `fieldsAgreeEC` (block `b2`, calls `ib_strip_pis` and `ib_tmaj_at`). -/
def StripRegionE (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cx) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List (BitVec 32)) (g : FG T)
    (fv fty ct n : Nat),
    (fcutsE T nd a R ra t).Region ((fieldsAgreeEC T nd).Outcome 0 a R ra t) (.strip vs g fv fty ct n)

/-- **Region `spine`** for `fieldsAgreeEC` (blocks `b3`, `b4`, `b5`, calls `ib_class_nodes_agree`). -/
def SpineRegionE (nd : Nat) : Prop :=
  ∀ (a : IArgs T Cx) (R : SepProp) (ra : Int64) (t : MachineData) (vs : List (BitVec 32)) (g : FG T) (f : FS T)
    (cur : Handle),
    (fcutsE T nd a R ra t).Region ((fieldsAgreeEC T nd).Outcome 0 a R ra t) (.spine vs g f cur)

/-- **The assembly**: `ib_class_fields_agree`'s blocks meet `fieldsAgreeEC T nd` given the three regions. -/
theorem fa_meets_of_regionsE {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.G4T.FieldsAgree.faCode k) (nd : Nat) (hnd : 64 ≤ nd)
    (hL : LoopRegionE T nd) (hS : StripRegionE T nd) (hP : SpineRegionE T nd) :
    (fieldsAgreeEC T nd).Meets 0 (Kraken.Labels.label! "ib_class_fields_agree") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fcutsE T nd x R ra t).runs_label
    (fun | .entry => fr_entryE T hk nd hnd x R ra t
         | .loop vs g => hL x R ra t vs g
         | .strip vs g fv fty ct n => hS x R ra t vs g fv fty ct n
         | .spine vs g f cur => hP x R ra t vs g f cur)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4T.FieldsAgree

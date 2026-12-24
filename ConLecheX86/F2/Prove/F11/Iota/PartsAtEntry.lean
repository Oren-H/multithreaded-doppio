import ConLecheX86.F2.Prove.F11.Iota.PartsAtEntryLemmas
import ConLecheX86.F2.Prove.F11.Iota.PartsAtPd
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveLs u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

variable [XHost] (T : TierI) (L : EnvLink T.V)

theorem entry_pre_eq (nd : Nat) (a : IArgs T PA) (t : MachineData) :
    (iotaPartsAtLL T L nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ (emp ∗ emp) ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) := rfl

theorem entry_pre_eq' (nd : Nat) (a : IArgs T PA) {s t : MachineData} (hsp : s.regs.rsp = t.regs.rsp) :
    (iotaPartsAtLL T L nd).pre a t.noMem = KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ (emp ∗ emp) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) := by
  rw [entry_pre_eq, hsp]

theorem off_of (b : BitVec 64) (x c : Nat) (hx : x + c < 2 ^ 64) :
    (b + BitVec.ofNat 64 x + BitVec.ofNat 64 c - b).toNat = x + c := by
  rw [BitVec.add_assoc, add_sub_self, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  lia

/-- The high half of word `j` as a 32-bit load at byte `8 j + 4`. -/
theorem rd_hi32' (ws : List (BitVec 64)) (j : Nat) :
    ((ws.getD ((8 * j + 4) / 8) 0#64 >>> (8 * ((8 * j + 4) % 8))).setWidth 32) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 32 32) := by
  rw [show (8 * j + 4) / 8 = j by lia, show 8 * ((8 * j + 4) % 8) = 32 by lia]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  simp only [ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow, Nat.mod_mod]

/-- The low half of a word as its field. -/
theorem lo32_eq (w : BitVec 64) : w.setWidth 32 = BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one,
    Nat.mod_mod]

/-- A 32-bit number zero-extended. -/
theorem zx_ofNat (n : Nat) (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

theorem wpS_exP' [XHost] {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {φ : α → Prop} {G : α → SepProp} (hP : P ⊢ (∃∗ x, ⌜φ x⌝ ∗ G x) ∗ F)
    (h : ∀ x, φ x → wpS p Q E s (SepProp.Satisfies (G x ∗ F))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have h1 := Satisfies.mono hP hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, hP1, hk⟩ := h1
  obtain ⟨x, hx⟩ := holds_sepExists_iff.1 hP1
  rw [sepConj_assoc, pure_sepConj] at hx
  exact h x hx.1 m ⟨hh, hx.2, hk⟩

theorem rec72 {P F : SepProp} {r : BitVec 64} (h : P ⊢ memRegion r (round8 72) ∗ F) :
    P ⊢ (∃∗ ws : List (BitVec 64), ⌜ws.length = 9⌝ ∗ (r ↦₆₄* ws)) ∗ F :=
  entails_trans h (sepConj_mono_left (by
    rw [show round8 72 = 8 * 9 from rfl]; exact region_words r 9 (by decide)))

theorem fire_plain {ws : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH}
    (h : ConLecheX86.Prove.Env.FireAt ws lim f fi) (hf : f = 0) : fi = .plain := by
  cases fi with
  | plain => rfl
  | levels lv => obtain ⟨h1, -⟩ := h; lia
  | nested lv pins => obtain ⟨h1, -⟩ := h; lia

theorem fire_lv {ws : List (BitVec 64)} {lim f : Nat} {rl : RecRuleH} {st : Store} (lps : List Handle)
    (h : ConLecheX86.Prove.Env.FireAt ws lim f rl.fire) (hlive : ConLecheX86.Prove.F7.FireLive st rl.fire)
    (hf : f ≠ 0) :
    ∃ lv : List Handle, @ctorLevelsAtMkF2 RState T.I rl lps = @internLsNodeMkF2 RState T.I lv ∧
      f + 1 + (lv.length + 1) / 2 ≤ lim ∧ ConLecheX86.Prove.Store.fld (ws.getD f 0) 32 32 = lv.length ∧
      (∀ i (hi : i < lv.length), ConLecheX86.Prove.Env.u32At ws (f + 1) i = lv[i]) ∧
      (∀ l ∈ lv, (st.decodeL l).isSome = true) := by
  cases hfi : rl.fire with
  | plain => rw [hfi] at h; exact absurd (show f = 0 from h) hf
  | levels lv =>
    rw [hfi] at h hlive
    obtain ⟨-, h2, -, h4, h5⟩ := h
    exact ⟨lv, ctorLevels_levels T hfi lps, h2, h4, h5, hlive⟩
  | nested lv pins =>
    rw [hfi] at h hlive
    obtain ⟨-, h2, -, h4, h5, -⟩ := h
    exact ⟨lv, ctorLevels_nested T hfi lps, h2, h4, h5, hlive.1⟩

/-- `xcallKXa hc with y (frame := f)`: a call to a knot-form callee with an entry condition. -/
local syntax "xcallKXa " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXa $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

open Lean Elab Tactic X86WP.Loop.Tac in
/-- `xgoto1 hk`: one goto of `xrun` (an exit to a block that is not a cut, or the fall-through at a block's end)
on the main goal, no stepping: the block's first instruction is then stepped by hand (`xstep n`). -/
elab "xgoto1 " hk:term : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let bs ← blocksOf hkE
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let g ← if t.isMData then g.replaceTargetDefEq t.consumeMData else pure g
  let t := t.consumeMData
  let mut cuts := {}
  if let some C := tableOf? t then cuts ← g.withContext (cutLabels C)
  match ← classify bs cuts g with
  | .goto bl viaExit =>
    let hb ← Term.exprToSyntax bl.hb
    let he ← Term.exprToSyntax bl.hend
    let gs' ← if viaExit then
        runTac g (← `(tactic| refine X86WP.Loop.exit_goto_at $hb (X86WP.Loop.label_head $hb rfl) $he ?_))
      else runTac g (← `(tactic| refine X86WP.Loop.nil_goto_at $hb $he ?_))
    replaceMainGoal gs'
  | .toCut _ => throwError "xgoto1: an exit to a cut"
  | .stop => throwError "xgoto1: not a goto"

/-- **The frame of the entry**: the four pushes, the room's top and two arguments in their slots, the first two arguments
in `r12` and `r13`; over a memory that is a name but for the seven words and the room's top. -/
theorem wpS_entryFrame {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {v : BitVec 64}
    (h : P ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 88#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 104#64) 8 ∗ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ v) ∗ F)
    (hr : RdOK (s.regs.rsp.toBitVec - 104#64) (104 + 8)) (hw : WrOK (s.regs.rsp.toBitVec - 104#64) (104 + 8))
    (hr9 : RdOK (s.regs.r14.toBitVec + 944#64) 8)
    (k : wpS rest Q E
      { s with
        regs := { s.regs with rsp := ⟨s.regs.rsp.toBitVec - 104#64⟩, rax := ⟨v⟩, r12 := s.regs.rdi, r13 := s.regs.rsi },
        status := Flags.sub (s.regs.rsp.toBitVec - 32#64) 72#64 }
      (Satisfies (((s.regs.rsp.toBitVec - 88#64) ↦₆₄ s.regs.r8.toBitVec) ∗ ((s.regs.rsp.toBitVec - 96#64) ↦₆₄ s.regs.rcx.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 104#64) ↦₆₄ v) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((s.regs.r14.toBitVec + 944#64) ↦₆₄ v) ∗ F))) :
    wpS (⸨prog|
      pushq %rbx
      pushq %rbp
      pushq %r12
      pushq %r13
      subq $72, %rsp
      movq 944(%r14), %rax
      movq %rax, 0(%rsp)
      movq %rdi, %r12
      movq %rsi, %r13
      movq %rcx, 8(%rsp)
      movq %r8, 16(%rsp)⸩ ++ rest) Q E s (Satisfies P) := by
  refine wpS_conseq (fun _ hm => Satisfies.mono h hm) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 11
  exact wpS_conseq (fun _ hm => Satisfies.mono (by xent) hm) k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd n0 n1 : Nat) (h0 : 112 + n0 ≤ nd) (h1 : 112 + n1 ≤ nd)
    (hal0 : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hll : (mkLListXK T L n1).Meets 0 (Kraken.Labels.label! "st_mk_llist"))
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8⟩, hrep, hφt, hlim, hneed, hroom⟩, hwa⟩ := id hargs
  have hcrec := hwa.1.1
  obtain ⟨cvF2, np, nf, ind, hcij⟩ := hwa.1.2.1
  have hslot := hwa.1.2.2
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h104 : a.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hS' : s.regs.r14.toBitVec = a.S := h14
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS']; exact hra.2.1
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := RdOK.of_wr hw944
  obtain ⟨wsR, limR, oR, jR, hAR, hrR, hoR6, hmIf, hrPf, hrlaR, hruleR⟩ := rec_facts hslot
  obtain ⟨wsC, limC, oC, hAC, hcjC, hoC6, hnpf, hlpsC⟩ := ctor_facts hcrec hcij
  have henvacc : T.V.envAcc s.regs.r14.toBitVec a.B a.x.env := by rw [hS']; exact hka.2.2.1
  obtain ⟨hlR, hgR, hrdR, hKR⟩ := area_facts T L hrep.2.2.1 henvacc hAR
  obtain ⟨hlC, hgC, hrdC, hKC⟩ := area_facts T L hrep.2.2.1 henvacc hAC
  have haR1 : s.regs.rdx.toBitVec + 28#64 = a.a.rb + BitVec.ofNat 64 (8 * (oR + 3)) + BitVec.ofNat 64 4 := by
    rw [hdx, hrR]; exact addr3 _ (by lia)
  have hqR1 : RdOK (s.regs.rdx.toBitVec + 28#64) 4 := by rw [haR1]; exact rd_at hrdR (by lia)
  have haR2 : s.regs.rdx.toBitVec + 24#64 = a.a.rb + BitVec.ofNat 64 (8 * (oR + 3)) + BitVec.ofNat 64 0 := by
    rw [hdx, hrR]; exact addr3 _ (by lia)
  have hqR2 : RdOK (s.regs.rdx.toBitVec + 24#64) 4 := by rw [haR2]; exact rd_at hrdR (by lia)
  have haC1 : s.regs.rdi.toBitVec + 24#64 = a.a.cb + BitVec.ofNat 64 (8 * (oC + 3)) + BitVec.ofNat 64 0 := by
    rw [hdi, hcjC]; exact addr3 _ (by lia)
  have hqC1 : RdOK (s.regs.rdi.toBitVec + 24#64) 4 := by rw [haC1]; exact rd_at hrdC (by lia)
  rw [entry_pre_eq' T L nd a hsp, frame13 h104]
  delta IbRoom
  rw [← hS']
  generalize hKK : KCells T.V s.regs.r14.toBitVec a.B a.x = KK at hKR hKC ⊢
  have hk28 : (s.regs.rdx.toBitVec + 28#64 - a.a.rb).toNat = 8 * (oR + 3) + 4 := by
    rw [haR1, off_of _ _ _ (by lia)]
  have haR4 : s.regs.rcx.toBitVec + 4#64 = a.a.rb + BitVec.ofNat 64 (8 * jR) + BitVec.ofNat 64 4 := by
    rw [hcx, hrlaR] <;> rfl
  have hj2 := hruleR.1
  have hk4 : (s.regs.rcx.toBitVec + 4#64 - a.a.rb).toNat = 8 * jR + 4 := by
    rw [haR4, off_of _ _ _ (by lia)]
  have hk24 : (s.regs.rdx.toBitVec + 24#64 - a.a.rb).toNat = 8 * (oR + 3) := by
    rw [haR2, off_of _ _ _ (by lia), Nat.add_zero]
  have hk24C : (s.regs.rdi.toBitVec + 24#64 - a.a.cb).toNat = 8 * (oC + 3) := by
    rw [haC1, off_of _ _ _ (by lia), Nat.add_zero]
  have hrd4 : RdOK (s.regs.rcx.toBitVec + 4#64) 4 := by rw [haR4]; exact rd_at hrdR (by lia)
  xstep 1
  refine wpS_entryFrame (by xent) hsr hsw hr944 ?_
  refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) (via_k (by xent) hKR) hk28
    (by lia) (by show (8 * (oR + 3) + 4) % 8 + 4 ≤ 8; lia) (by lia)) fun hm28 => ?_
  rw [rd_hi32', show ConLecheX86.Prove.Store.fld (wsR.getD (oR + 3) 0#64) 32 32 = IR.rP a.a.ci from hrPf] at hm28
  xstep 2
  refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) (via_k (by xent) hKR) hk24
    (by lia) (by lia)) fun hm24 => ?_
  rw [show 8 * (oR + 3) / 8 = oR + 3 by lia, lo32_eq,
    show ConLecheX86.Prove.Store.fld (wsR.getD (oR + 3) 0#64) 0 32 = IR.mI a.a.ci from hmIf] at hm24
  xstep 2
  refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) (via_k (by xent) hKC) hk24C
    (by lia) (by lia)) fun hmC => ?_
  rw [show 8 * (oC + 3) / 8 = oC + 3 by lia, lo32_eq,
    show ConLecheX86.Prove.Store.fld (wsC.getD (oC + 3) 0#64) 0 32 = np from hnpf] at hmC
  xstep 2
  refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) (via_k (by xent) hKR) hk4
    (by lia) (by show (8 * jR + 4) % 8 + 4 ≤ 8; lia) (by lia)) fun hmN => ?_
  rw [rd_hi32', show ConLecheX86.Prove.Store.fld (wsR.getD jR 0#64) 32 32 = a.a.rl.nfields from hruleR.2.2.1] at hmN
  xstep 3
  have hs104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 104#64 - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 104#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0 := by rw [hs104]; lia
  xcallKWa hal0 with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨72⟩⟩ : IArgs T AlA)
    (frame := F1)
  case hmem =>
    simp only [IAt, IbRoom]
    rw [← hKK]
    simp only [hS']
    xent
  case h14 => exact hS'
  case h15 => exact h15
  case hregs => first | rfl | decide
  case hrep => exact hrep
  case htop => exact hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + n0 + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; rw [hs104]; lia
  case hroom => exact hroom
  case hw => trivial
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    have hσ1 : σ1 = a.σ := by
      have h : (pure () : RM Unit) a.σ = .ok (v1, σ1) := hm1
      cases h; rfl
    subst hσ1
    have hgeo1' : IGeom T a.x x1 := hgeo1
    have hrt1' : a.rt.toNat ≤ rt1.toNat := hrt1
    have hφ1' : φ1 ≤ a.φ := hφ1
    have henv1' : x1.env = a.x.env := henv1
    simp only [IAt]
    simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
    refine wpS_pure_front' ?_
    rintro ⟨hrax1, hrtn⟩
    simp only [afterCall] at hrax1 ⊢
    refine wpS_exP' (rec72 (by xent)) fun w hw => ?_
    have hAR1 : Area (L.img x1.env) a.a.rb wsR limR := by rw [henv1']; exact hAR
    obtain ⟨-, -, -, hKR1⟩ := area_facts T L hrep1.2.2.1 hka1.2.2.1 hAR1
    have hAC1 : Area (L.img x1.env) a.a.cb wsC limC := by rw [henv1']; exact hAC
    obtain ⟨-, -, -, hKC1⟩ := area_facts T L hrep1.2.2.1 hka1.2.2.1 hAC1
    have haR12 : s.regs.rcx.toBitVec + 12#64 = a.a.rb + BitVec.ofNat 64 (8 * (jR + 1)) + BitVec.ofNat 64 4 := by
      rw [hcx, hrlaR]; exact addr3 _ (by lia)
    have hk12 : (s.regs.rcx.toBitVec + 12#64 - a.a.rb).toNat = 8 * (jR + 1) + 4 := by
      rw [haR12, off_of _ _ _ (by lia)]
    have hrd12 : RdOK (s.regs.rcx.toBitVec + 12#64) 4 := by rw [haR12]; exact rd_at hrdR (by lia)
    have haC12 : s.regs.rdi.toBitVec + 12#64 = a.a.cb + BitVec.ofNat 64 (8 * (oC + 1)) + BitVec.ofNat 64 4 := by
      rw [hdi, hcjC]; exact addr3 _ (by lia)
    have hkC12 : (s.regs.rdi.toBitVec + 12#64 - a.a.cb).toNat = 8 * (oC + 1) + 4 := by
      rw [haC12, off_of _ _ _ (by lia)]
    have hrdC12 : RdOK (s.regs.rdi.toBitVec + 12#64) 4 := by rw [haC12]; exact rd_at hrdC (by lia)
    xstep 2
    refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) (via_k (by xent) hKR1) hk12
      (by lia) (by show (8 * (jR + 1) + 4) % 8 + 4 ≤ 8; lia) (by lia)) fun hm12 => ?_
    rw [rd_hi32'] at hm12
    refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) (via_k (by xent) hKC1) hkC12
      (by lia) (by show (8 * (oC + 1) + 4) % 8 + 4 ≤ 8; lia) (by lia)) fun hmP => ?_
    rw [rd_hi32'] at hmP
    have hcnp : PA.cnP a.a.cij = np := by rw [hcij]; rfl
    have hnp32 : np < 2 ^ 32 := by rw [← hnpf]; exact fld32_lt _ _
    have hmI32 : IR.mI a.a.ci < 2 ^ 32 := by rw [← hmIf]; exact fld32_lt _ _
    have hrP32 : IR.rP a.a.ci < 2 ^ 32 := by rw [← hrPf]; exact fld32_lt _ _
    have hnF32 : a.a.rl.nfields < 2 ^ 32 := by rw [← hruleR.2.2.1]; exact fld32_lt _ _
    have hcnP32 : aCnP T a < 2 ^ 32 := by show PA.cnP a.a.cij < 2 ^ 32; rw [hcnp]; exact hnp32
    have h72 : round8 72 = 72 := rfl
    have hrl1 := hroom1.le2
    have hrt1n : rt1.toNat = a.rt.toNat + 72 := by rw [hrtn, h72]
    have hrt72 : (a.rt + 72#64).toNat = a.rt.toNat + 72 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; have := rt1.isLt; lia
    have hrt1e : rt1 = a.rt + 72#64 := BitVec.eq_of_toNat_eq (by rw [hrt1n, hrt72])
    have hfire : ConLecheX86.Prove.Env.FireAt wsR limR
        (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32) a.a.rl.fire := hruleR.2.2.2.2
    have hfo32 := fld32_lt (wsR.getD (jR + 1) 0#64) 32
    have hsp104 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 104#64 + 104#64 := by
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    have e104 : s.regs.rsp.toBitVec - 104#64 + 104#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
    have e96 : s.regs.rsp.toBitVec - 104#64 + 96#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e88 : s.regs.rsp.toBitVec - 104#64 + 88#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e80 : s.regs.rsp.toBitVec - 104#64 + 80#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e72 : s.regs.rsp.toBitVec - 104#64 + 72#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e64 : s.regs.rsp.toBitVec - 104#64 + 64#64 = s.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e56 : s.regs.rsp.toBitVec - 104#64 + 56#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e48 : s.regs.rsp.toBitVec - 104#64 + 48#64 = s.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e40 : s.regs.rsp.toBitVec - 104#64 + 40#64 = s.regs.rsp.toBitVec - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e32 : s.regs.rsp.toBitVec - 104#64 + 32#64 = s.regs.rsp.toBitVec - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e24 : s.regs.rsp.toBitVec - 104#64 + 24#64 = s.regs.rsp.toBitVec - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e16 : s.regs.rsp.toBitVec - 104#64 + 16#64 = s.regs.rsp.toBitVec - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e8 : s.regs.rsp.toBitVec - 104#64 + 8#64 = s.regs.rsp.toBitVec - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    xstep 3
    ·
      rename_i hc
      have hfo : ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32 = 0 := by
        have h1 : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32)).toNat =
            (0#32 : BitVec 32).toNat := by rw [hc]
        simp only [BitVec.toNat_ofNat] at h1
        lia
      have hplain : a.a.rl.fire = .plain := fire_plain hfire hfo
      have hcnt : ConLecheX86.Prove.Store.fld (wsC.getD (ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32)
          0#64) 0 32 = (aLps T a).length := by
        have h0 := hlpsC.2.1
        unfold ConLecheX86.Prove.Env.u32At at h0
        simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at h0
        exact h0
      have hL32 : (aLps T a).length < 2 ^ 32 := by rw [← hcnt]; exact fld32_lt _ _
      have hpC32 := fld32_lt (wsC.getD (oC + 1) 0#64) 32
      have hpCb : ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32 +
          ConLecheX86.Prove.Env.listWords (aLps T a).length ≤ limC := hlpsC.1
      have hlw1 : 1 ≤ ConLecheX86.Prove.Env.listWords (aLps T a).length := by
        unfold ConLecheX86.Prove.Env.listWords; lia
      have hA8 : BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32)) *
          8#64 = BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      have hAe : s.regs.rsi.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32)) * 8#64 =
          a.a.cb + BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32) := by
        rw [hsi, hA8]
      have hkA : (s.regs.rsi.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32)) * 8#64 - a.a.cb).toNat =
          8 * ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32 := by
        rw [hAe, add_sub_self, BitVec.toNat_ofNat]; lia
      have hrdA : RdOK (s.regs.rsi.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32)) * 8#64) 4 :=
        RdOK.within hrdC (by rw [hkA]; lia)
      xgoto1 hk
      xstep 4
      clear hm12 hmP
      refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) (via_k (by xent) hKC1) hkA
        (by lia) (by lia)) fun hmA => ?_
      rw [show 8 * ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32 / 8 =
        ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32 by lia, lo32_eq, hcnt] at hmA
      xstep 2
      xcallKWa hal0 with
        (⟨a.S, a.B, a.fe, x1, a.σ, φ1, a.lo, a.lim, a.rb, rt1, a.rl, ⟨4 * (aLps T a).length⟩⟩ : IArgs T AlA)
        (frame := F3)
      case hmem =>
        simp only [IAt]
        xent
      case h14 => exact hS'
      case h15 => exact h15
      case hregs =>
        show (BitVec.setWidth 64 (BitVec.ofNat 32 (aLps T a).length) * 4#64).toNat = 4 * (aLps T a).length
        rw [zx_ofNat _ hL32, BitVec.toNat_mul, BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat]
        lia
      case hrep => exact hrep1
      case htop => exact Nat.le_trans hφ1' hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + n0 + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; rw [hs104]; lia
      case hroom => exact hroom1
      case hw => trivial
      case hacc => exact hka1
      case hracc => exact roomAcc_mono hra hrt1' hrl1
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
        · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
      case hret =>
        intro s4 v4 σ4 x4 φ4 rt4 hm4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4 henv4
        have hσ4 : σ4 = a.σ := by
          have h : (pure () : RM Unit) a.σ = .ok (v4, σ4) := hm4
          cases h; rfl
        subst hσ4
        have hgeo4' : IGeom T x1 x4 := hgeo4
        have hrt4' : rt1.toNat ≤ rt4.toNat := hrt4
        have hφ4' : φ4 ≤ φ1 := hφ4
        have henv4' : x4.env = x1.env := henv4
        simp only [IAt]
        simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
        refine wpS_pure_front' ?_
        rintro ⟨hrax4, hrtn4⟩
        simp only [afterCall] at hrax4 ⊢
        xrun hk
        xcut (.plp ⟨a.σ, x4, φ4, rt4, w, a.rt + 72#64⟩ [] (s.regs.rsi.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsC.getD (oC + 1) 0#64) 32 32)) * 8#64))
        · refine ⟨⟨hsp104, hrax1, hdi, hsi, h14', h15', rfl, hkept, by rw [← h14']; exact h14,
            by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hrep4,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1' hgeo4', henv4'.trans henv1', hka4, hext1.trans hext4, Nat.le_trans hφ4' hφ1', (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext4 hext1_pk hext4_pk),
            by show a.rt.toNat + 72 ≤ (a.rt + 72#64).toNat; lia,
            by show (a.rt + 72#64).toNat ≤ rt4.toNat; lia, hroom4, hw, hcnP32, hmI32, hrP32, hnF32⟩, hplain, ?_, ?_,
            Nat.zero_le _, rfl, ?_, ?_, fun h hh => absurd hh (List.not_mem_nil)⟩
          · rw [hAe]; exact area_list hAC hlpsC
          · first | rfl | decide | simp
          · show rt4.toNat = (a.rt + 72#64).toNat + round8 (4 * (aLps T a).length)
            rw [hrt72]; lia
          · simp only [List.length_nil, List.drop_zero, ConLecheX86.F2.Prove.F11.Leaf.ParamLevels.restRun_start]
        · delta FrameB RoomU LPart
          dsimp only
          simp only [e104, e96, e88, e80, e72, e64, e56, e48, e40, e32, e24, e16, e8, Nat.sub_self, memRegion_zero,
            List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero, show IbList (a.rt + 72#64) (u32s []) = emp
            from rfl, emp_sepConj, sepConj_emp, aNF, aCnP, aMI, aRP, hcnp]
          rw [zx_ofNat _ hnF32, zx_ofNat _ hnp32, zx_ofNat _ hmI32, zx_ofNat _ hrP32, h8, hcx, hbx, hbp, h12, h13,
            hrax4, hrt1e] at hm
          xsep hm
        all_goals first | decide | lia
    ·
      rename_i hc
      have hfo0 : ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32 ≠ 0 := by
        intro h0; rw [h0] at hc; simp at hc
      have hpal : PALive a.σ.store a.a.cij a.a.rl := by first | exact hwa.2 | exact hwa.2.1
      obtain ⟨lv, hctl, hlvb, hlvn, hlvu, hlvd⟩ := fire_lv T (aLps T a) hfire hpal.2.2 hfo0
      have hlv32 : lv.length < 2 ^ 32 := by rw [← hlvn]; exact fld32_lt _ _
      have hA8F : BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32)) *
          8#64 = BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      have hkF : (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32)) * 8#64 + 4#64 - a.a.rb).toNat =
          8 * ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32 + 4 := by
        rw [h8, hA8F, off_of _ _ _ (by lia)]
      have hrdF : RdOK (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32)) * 8#64 + 4#64) 4 := by
        rw [h8, hA8F]; exact rd_at hrdR (by lia)
      have hpF : s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32)) * 8#64 + 8#64 =
          a.a.rb + BitVec.ofNat 64 (8 * (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32 + 1)) := by
        rw [h8, hA8F]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      xstep 3
      refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) (via_k (by xent) hKR1) hkF
        (by lia) (by show (8 * ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32 + 4) % 8 + 4 ≤ 8; lia)
        (by lia)) fun hmF => ?_
      rw [rd_hi32', show ConLecheX86.Prove.Store.fld (wsR.getD (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64)
        32 32) 0#64) 32 32 = lv.length from hlvn] at hmF
      xstep 1
      xcallKXa hll with (⟨a.S, a.B, a.fe, x1, a.σ, φ1, false, a.lo, a.lim,
          ⟨s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
            (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32)) * 8#64 + 8#64, lv, .env⟩⟩ : KArgs T.V LlA)
        (frame := F2)
      case hmem =>
        show _ ⊢ KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ emp ∗
          memRegion a.lo ((s.regs.rsp.toBitVec - 104#64).toNat - a.lo.toNat) ∗ _
        xent
      case h14 => exact hS'
      case h15 => exact h15
      case hregs =>
        refine ⟨rfl, ?_, fun h hh => hlvd h hh⟩
        show (BitVec.setWidth 64 (BitVec.ofNat 32 lv.length)).toNat = lv.length
        rw [zx_ofNat _ hlv32, BitVec.toNat_ofNat]
        lia
      case hxa =>
        show EnvU32At (L.img x1.env) (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
          (ConLecheX86.Prove.Store.fld (wsR.getD (jR + 1) 0#64) 32 32)) * 8#64 + 8#64) lv
        rw [hpF]
        exact area_u32 hAR1 hlvb hlvu
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1' hφt
      case htop => exact Nat.le_trans hφ1' hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + n1 + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; rw [hs104]; lia
      case hacc => exact hka1
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14'
        · rw [F7.callEntry_r15]; exact h15'
        · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [afterCall] at hres2 ⊢
        xstep 1
        xcut (.lv ⟨σ2, x2, φ2, rt1, w, rt1⟩ v2)
        · refine ⟨⟨hsp104, hrax1, hdi, hsi, h14', h15', rfl, hkept, by rw [← h14']; exact h14,
            by rw [← h15']; exact h15, ⟨s, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, hrep2,
            ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1' (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2), hgeo2.2.2.1.trans henv1', hka1.of_geom hgeo2,
            hext1.trans hext2, Nat.le_trans hφ2 hφ1', (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), by show a.rt.toNat + 72 ≤ rt1.toNat; lia, Nat.le_refl _, hroom1, hw, hcnP32, hmI32, hrP32,
            hnF32⟩, hres2.1, rfl, ?_, hres2.2⟩
          rw [hctl]; exact hm2
        · delta FrameA FrameB RoomU
          dsimp only
          have hq0 : rt1.toNat - (a.rt + 72#64).toNat = 0 := by rw [hrt72]; lia
          simp only [e104, e96, e88, e80, e72, e64, e56, e48, e40, e32, e24, e16, e8, hq0, memRegion_zero,
            emp_sepConj, sepConj_emp, aNF, aCnP, aMI, aRP, hcnp]
          simp only [ConLecheX86.F2.Prove.F7.KAt] at hm
          try dsimp only at hm
          rw [zx_ofNat _ hnF32, zx_ofNat _ hnp32, zx_ofNat _ hmI32, zx_ofNat _ hrP32, h8, hcx, hbx, hbp, h12, h13] at hm
          xsep hm
        all_goals first | decide | lia

end ConLecheX86.F2.Prove.F11.Iota.PA

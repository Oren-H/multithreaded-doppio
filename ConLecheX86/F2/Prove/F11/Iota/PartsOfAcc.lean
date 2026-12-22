import ConLecheX86.F2.Prove.F11.Iota.PartsOfCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsOfForms
import ConLecheX86.F2.Prove.F11.KCallees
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
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Iota.PartsOfCuts

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove.F11.Iota.PartsOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PartsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

/-! ## The `toNat` arithmetic, done once -/

/-- **The one access step.** A span of `n` bytes at `base + off`, where `base` sits `d` bytes above the room's
top and `d + off + n` still fits under the room's limit, is readable and writable. The whole no-wrap argument
of this file is here: `base.toNat = rt.toNat + d` (no wrap up to `base`) plus `rt + (d + (off + n)) ≤ rl` and
`rl.toNat < 2 ^ 64` (no wrap up to the end of the span). -/
private theorem po_acc_core {S rt rl base : BitVec 64} {d off n : Nat}
    (h : IbRoomAcc S rt rl) (hb : base.toNat = rt.toNat + d)
    (hle : rt.toNat + (d + (off + n)) ≤ rl.toNat) :
    RdOK (base + BitVec.ofNat 64 off) n ∧ WrOK (base + BitVec.ofNat 64 off) n := by
  have hw : WrOK (base + BitVec.ofNat 64 off) n := by
    refine h.2.2.2.within ?_
    have h1 := rl.isLt
    have h2 := rt.isLt
    have h3 := base.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨RdOK.of_wr hw, hw⟩

/-- **The room's chain does not wrap:** the `toNat` of `P0 a`, `FD0 a` and `rtF a` from the `.fd` geometry. -/
private theorem po_chain_toNat {a : IArgs T PO}
    (hgeo : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) ≤ a.rl.toNat) :
    (P0 a).toNat = a.rt.toNat + round8 (4 * nFOf a) ∧
      (FD0 a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72) ∧
      (rtF a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) := by
  have hl := a.rl.isLt
  have hP : (P0 a).toNat = a.rt.toNat + round8 (4 * nFOf a) := by
    simp only [P0, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hF : (FD0 a).toNat = a.rt.toNat + (round8 (4 * nFOf a) + 72) := by
    simp only [FD0, BitVec.toNat_add, BitVec.toNat_ofNat, hP]; omega
  refine ⟨hP, hF, ?_⟩
  simp only [rtF, BitVec.toNat_add, BitVec.toNat_ofNat, hF]; omega

/-- **The parts record is readable and writable, word by word.** Nine 8-byte words at `P0 a` (72 bytes: the
record the `.fd` geometry reserves between the two `round8 (4 * nFOf a)` lists). -/
theorem po_rec_acc {a : IArgs T PO} (hacc : IbRoomAcc a.S a.rt a.rl)
    (hgeo : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) ≤ a.rl.toNat)
    (i : Nat) (hi : i < 9) :
    RdOK (P0 a + BitVec.ofNat 64 (8 * i)) 8 ∧ WrOK (P0 a + BitVec.ofNat 64 (8 * i)) 8 := by
  obtain ⟨hP, -, -⟩ := po_chain_toNat T hgeo
  have hr := round8_ge (4 * nFOf a)
  exact po_acc_core hacc hP (by omega)

theorem po_rec_acc16 {a : IArgs T PO} (hacc : IbRoomAcc a.S a.rt a.rl)
    (hgeo : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) ≤ a.rl.toNat) :
    RdOK (P0 a + 16#64) 8 ∧ WrOK (P0 a + 16#64) 8 := by
  have h := po_rec_acc T hacc hgeo 2 (by omega)
  have e : (BitVec.ofNat 64 (8 * 2) : BitVec 64) = 16#64 := rfl
  rwa [e] at h

theorem po_rec_acc24 {a : IArgs T PO} (hacc : IbRoomAcc a.S a.rt a.rl)
    (hgeo : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a)) ≤ a.rl.toNat) :
    RdOK (P0 a + 24#64) 8 ∧ WrOK (P0 a + 24#64) 8 := by
  have h := po_rec_acc T hacc hgeo 3 (by omega)
  have e : (BitVec.ofNat 64 (8 * 3) : BitVec 64) = 24#64 := rfl
  rwa [e] at h

/-! ## 2. The field-domain list's u32 cells at `FD0 a` -/

/-! ## 3. The strip list's u32 cells at `a.rt` -/

/-! ## 4. The index list's u32 cells at `rtF a` -/

/-- **The index list's cells are readable and writable** (`movl (%rax,%rbp,4), %esi` then
`movl %eax, (%rcx,%rbp,4)` of `b4`: the in-place write of round `k`). From the `.idx` geometry. -/
theorem po_idx_cell_acc {a : IArgs T PO} (args : List Handle) (hacc : IbRoomAcc a.S a.rt a.rl)
    (hgeo : a.rt.toNat + (round8 (4 * nFOf a) + 72 + round8 (4 * nFOf a) + round8 (4 * args.length))
      ≤ a.rl.toNat) :
    ∀ i, i < args.length →
      RdOK (rtF a + BitVec.ofNat 64 (4 * i)) 4 ∧ WrOK (rtF a + BitVec.ofNat 64 (4 * i)) 4 := by
  intro i hi
  have hr := round8_ge (4 * nFOf a)
  have hrA := round8_ge (4 * args.length)
  obtain ⟨-, -, hR⟩ := po_chain_toNat T (a := a) (by omega)
  exact po_acc_core hacc hR (by omega)

end ConLecheX86.F2.Prove.F11.Iota.PartsOf

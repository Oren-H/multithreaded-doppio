import ConLecheX86.Prove.F9.ResolveC
import ConLecheX86.Compose.Bridge.RefinePost
import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.M4a.Names
import ConLecheX86.M4a.ResWalk
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F9.LpSpec
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.Walk.Memo
import ConLecheX86.Prove.F0.GiveUp
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.F9.CrBoth
import ConLecheX86.F2.Compose.Bridge.CrC
import ConLecheX86.F2.Prove.F7.LitIface
import ConLecheX86.Prove.View.LitView
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.F2.Prove.F9.PinsC

namespace ConLecheX86.F2.Compose.Bridge.CrBC
open ConLecheX86.F2.Compose.Bridge.CrC (words32_eq hwk_of hnames_of)
open ConLecheX86.F2.Prove.F9.Uc

variable [XHost]

theorem crC_of_both (T : Tables2) {e0 : Int64} (h : ConLecheX86.F2.Prove.F9.Cr.crTopBoth.Meets 0 e0) : (crC T).Meets 0 e0 := by
  refine Contract.Meets.refine h ?_
  intro y t _ _ hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, w0, hnode⟩, hrep, hneed⟩ := hargs
  obtain ⟨⟨hsa, -, hea, hha, hwa, hna⟩, -, hstk⟩ := hacc
  have hneed' : y.x.lo.toNat + 64 ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  let c : ConLecheX86.F2.Prove.F9.Cr.GArgs := ⟨⟨y.x.S, y.x.B, y.x.st, y.x.img, y.x.V, y.x.e, y.x.f, y.x.lr, y.x.hs, y.x.lim, y.x.gen, y.x.wb, y.x.ws, y.x.lo, y.a, 0⟩, y.x.num.1⟩
  refine ⟨c, T.cells y.x.S y.x.tv, ?_, ?_, ?_, ?_, fun _ hr => hr, fun _ _ he => he.1⟩
  ·
    show QCells y.x ∗ emp ∗ _ ⊢ (ConLecheX86.F2.Prove.F9.Cr.TopCells c.toCArgs c.gen c.aws c.f _ ∗ (ConLecheX86.F2.Prove.Walk.Wn.NumCells y.x.S y.x.num.1 ∗ ConLecheX86.F2.Prove.F9.Cr.Top.CellD y.x.S)) ∗ _
    simp only [QCells, memoCells_eq, ConLecheX86.Prove.F9.PinsC.WalkArea, ConLecheX86.Prove.F9.PinsB.LimitCell,
      ConLecheX86.Prove.F9.PinsB.HCells, ConLecheX86.F2.Prove.F9.Cr.TopCells, ConLecheX86.F2.Prove.F9.Cr.Top.CellD, words32_eq,
      emp_sepConj, c]
    generalize ConLecheX86.F2.Prove.Walk.Wn.NumCells y.x.S y.x.num.1 = N
    exact Entails.of_eq (by ac_rfl)
  ·
    refine ⟨⟨h14, h15, hrdi, hrep.img, hrep.env, ⟨w0, hnode⟩, hnames_of hrep.pins hrep.lit,
      hwk_of hrep.pins hrep.okv.wk hrep.img.wf, y.x.num.2, ?_, Nat.le_trans (Nat.add_le_add_left (by decide) _) hneed', hrep.fuel, hrep.res⟩, hrep.wlen, hrep.stamps, hrep.wfit, hneed'⟩
    have := hrep.slack
    simp only [ConLecheX86.Prove.F9.PinsB.cSlack] at this
    show y.x.lo.toNat + 64 ≤ y.x.lim.toNat
    lia
  ·
    exact ⟨⟨hsa, hea, hha, RdOK.of_wr (hsa.state.sub 56 8 (by decide)), hna, hstk⟩, hsa.state.sub 532 4 (by decide), RdOK.of_wr (hsa.state.sub 928 8 (by decide)), hwa⟩
  ·
    intro s
    rintro hp ⟨h1, h2, hd, rfl, ⟨⟨nst', gen', aws'⟩, f', hh⟩, hT⟩
    dsimp only at hh
    rw [pure_sepConj] at hh
    obtain ⟨⟨⟨hn, hf⟩, hl, hsl⟩, hc⟩ := hh
    refine ⟨{ y.x with num := ⟨nst', hn⟩, gen := gen', ws := aws', f := f' }, ?_⟩
    show (⌜_⌝ ∗ _).holds _
    rw [pure_sepConj]
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf, rfl, rfl, rfl, rfl⟩,
      ⟨hrep.img, hrep.tab, hrep.env, hrep.okv, hrep.pins, Nat.lt_of_le_of_lt hf hrep.fuel, hrep.slack, hl,
        hrep.wfit, hsl, hrep.lit, hrep.closed, hrep.res⟩⟩, ?_⟩
    have e : (ConLecheX86.F2.Prove.F9.Cr.TopCells c.toCArgs gen' aws' f' t.noMem.regs.rsp.toBitVec ∗ (ConLecheX86.F2.Prove.Walk.Wn.NumCells y.x.S nst' ∗ ConLecheX86.F2.Prove.F9.Cr.Top.CellD y.x.S)) ∗ T.cells y.x.S y.x.tv ⊢
        QCells { y.x with num := ⟨nst', hn⟩, gen := gen', ws := aws', f := f' } ∗ emp ∗
          memRegion y.x.lo (t.noMem.regs.rsp.toBitVec.toNat - y.x.lo.toNat) := by
      simp only [QCells, memoCells_eq, ConLecheX86.Prove.F9.PinsC.WalkArea, ConLecheX86.Prove.F9.PinsB.LimitCell,
        ConLecheX86.Prove.F9.PinsB.HCells, ConLecheX86.F2.Prove.F9.Cr.TopCells, ConLecheX86.F2.Prove.F9.Cr.Top.CellD, words32_eq,
        emp_sepConj, c]
      generalize ConLecheX86.F2.Prove.Walk.Wn.NumCells y.x.S nst' = N
      exact Entails.of_eq (by ac_rfl)
    exact e _ ⟨h1, h2, hd, rfl, hc, hT⟩

end ConLecheX86.F2.Compose.Bridge.CrBC

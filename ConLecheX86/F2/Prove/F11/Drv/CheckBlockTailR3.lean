import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.TierLend
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlockTail

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode (code code_eq_text)
open ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare (frame5s pure_ok')

/-! ## Small facts on the chunks -/

variable [XHost]

/-- A suffix of readable chunks is readable. -/
theorem roAcc_suffix : ∀ A B : RO, ROAcc (A ++ B) → ROAcc B
  | [], _, h => h
  | _ :: A, B, h => roAcc_suffix A B h.2

/-! ## Pulling the tables' words and the `ovl_pop_to` fact out of the memory assertion -/

/-- **The tables' record at the cut, with its words named**: `TabsQV` is the tenth factor of `FrameM`, so the
assertion is `A1 ∗ (… ∗ (A9 ∗ (TabsQV … ∗ B)))`; the words `ws` and its four facts come out of it. -/
theorem wpS_tabs {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A1 A2 A3 A4 A5 A6 A7 A8 A9 B : SepProp} {pa qa q1 q2 : BitVec 64} {p0 : BlockShape}
    {Qs : List ProjTableH}
    (h : ∀ ws : List (BitVec 64), Tbl.TQAt pa p0 Qs qa ws → 8 * ws.length = q2.toNat - q1.toNat → qa = q1 →
      RdOK qa (8 * ws.length) →
      wpS prog Q E s (Satisfies (A1 ∗ (A2 ∗ (A3 ∗ (A4 ∗ (A5 ∗ (A6 ∗ (A7 ∗ (A8 ∗ (A9 ∗
        (Tbl.TQCells qa ws ∗ B)))))))))))) :
    wpS prog Q E s (Satisfies (A1 ∗ (A2 ∗ (A3 ∗ (A4 ∗ (A5 ∗ (A6 ∗ (A7 ∗ (A8 ∗ (A9 ∗
      (TabsQV pa p0 qa Qs q1 q2 ∗ B))))))))))) := by
  intro m hm
  obtain ⟨hh, h1, h2⟩ := hm
  simp only [TabsQV, sepExists_sepConj_left, sepExists_sepConj_right] at h1
  obtain ⟨ws, h1⟩ := h1
  dsimp only at h1
  rw [show ∀ (C : Prop) (E D : SepProp),
      (A1 ∗ (A2 ∗ (A3 ∗ (A4 ∗ (A5 ∗ (A6 ∗ (A7 ∗ (A8 ∗ (A9 ∗ (((⌜C⌝ : SepProp) ∗ E) ∗ D)))))))))) =
        ((⌜C⌝ : SepProp) ∗ (A1 ∗ (A2 ∗ (A3 ∗ (A4 ∗ (A5 ∗ (A6 ∗ (A7 ∗ (A8 ∗ (A9 ∗ (E ∗ D)))))))))))
      from fun C E D => by ac_rfl, pure_sepConj] at h1
  obtain ⟨⟨ht1, ht2, ht3, ht4⟩, h1⟩ := h1
  exact h ws ht1 ht2 ht3 ht4 m ⟨hh, h1, h2⟩

/-- **The pure `out` of a callee that leaves the room alone** (`ovl_pop_to`: `⌜rt' = rt⌝` beside its empty
argument records), in the fourth factor of `IAt`. -/
theorem wpS_pure_xc {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {A B C D F : SepProp}
    (h : φ → wpS prog Q E s (Satisfies (A ∗ (B ∗ (C ∗ (D ∗ F)))))) :
    wpS prog Q E s (Satisfies (A ∗ (B ∗ (C ∗ (((emp : SepProp) ∗ (⌜φ⌝ : SepProp)) ∗ (D ∗ F)))))) := by
  intro m hm
  rw [show (A ∗ (B ∗ (C ∗ (((emp : SepProp) ∗ (⌜φ⌝ : SepProp)) ∗ (D ∗ F))))) =
      ((⌜φ⌝ : SepProp) ∗ (A ∗ (B ∗ (C ∗ (D ∗ F))))) from by
    rw [emp_sepConj]; ac_rfl, pure_sepConj] at hm
  obtain ⟨hh, h1, h2⟩ := hm
  exact h h1.1 m ⟨hh, h1.2, h2⟩

/-! ## The region -/

variable (T : TierI)

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail

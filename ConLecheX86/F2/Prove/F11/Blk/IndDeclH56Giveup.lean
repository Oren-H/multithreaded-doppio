import ConLecheX86.F2.Prove.F11.Blk.IndDeclH56Hop2
import ConLecheX86.F2.Prove.F9.ArmsIface2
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
import ConLecheX86.F2.Prove.F11.Blk.IndDeclCode
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT4
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT5
import ConLecheX86.F2.Prove.F11.Blk.IndDeclT6
import ConLecheX86.F2.Prove.F11.Blk.IndDeclTail
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Blk.InstallLendF
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendXW
import ConLecheX86.F2.Prove.F11.TierLendXWP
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
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open Kraken.X64.Parser

namespace ConLecheX86.F2.Prove.F11.Blk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **The give-up inside call 6 of `ib_check_ind_decl`**, in the shape `hop2_of` takes it. -/
theorem hop2_giveup (A : F2.Prove.F9.Arms.ArmsIR) {tag : Nat}
    {x : ConLecheX86.Prove.F9.Decl.KArgs A.toIface} {R : SepProp} {ra : Int64}
    {t s c : MachineData} {post : MachineState → Prop}
    (hQ : ∀ p : MachineState,
      (F2.Prove.F9.Arms.armCR A tag).Outcome 0 x R ra t p → post p)
    (hr14 : s.regs.r14 = t.regs.r14) (hr15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hc14 : c.regs.r14 = s.regs.r14) (hc15 : c.regs.r15 = s.regs.r15) (hckept : Kept s c)
    {r12v rbpv rbxv : BitVec 64} {rav : Int64} {F6 : SepProp}
    (hmR : ∀ m : Mem 64,
      (m ⊨ SepProp.anyHeap ∗ (slots6 c r12v rbpv rbxv rav ∗ F6)) → (m ⊨ SepProp.anyHeap ∗ R)) :
    ∀ (ra' a' : Int64) (s'' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry c ra').noMem a' s''.noMem →
      (s''.dmem ⊨ SepProp.anyHeap ∗ (slots6 c r12v rbpv rbxv rav ∗ F6)) → Runs a' s'' post := by
  intro ra' a' s'' hg hm'
  obtain ⟨hga, hg14, hg15, hgdf, hgk⟩ := hg
  refine Runs.done (hQ _ (Or.inr ⟨⟨hga, ?_, ?_, hgdf, ?_⟩, hmR _ hm'⟩))
  ·
    rw [show s''.regs.r14 = c.regs.r14 from by rw [hg14]; exact F7.callEntry_r14 _ ra', hc14]
    exact hr14
  · rw [show s''.regs.r15 = c.regs.r15 from by rw [hg15]; exact F7.callEntry_r15 _ ra', hc15]
    exact hr15
  · exact ConLecheX86.Prove.Exit.kept_trans hkept
      (ConLecheX86.Prove.Exit.kept_trans hckept hgk)

end ConLecheX86.F2.Prove.F11.Blk

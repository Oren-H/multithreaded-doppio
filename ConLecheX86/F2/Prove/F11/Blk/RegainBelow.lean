import ConLecheX86.F2.Prove.F11.Blk.RbRegion
import ConLecheX86.F2.Prove.F11.RoomFrame
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.DgenREdHelp
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NCallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RoomLend
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.F9.LpsHas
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

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Blk.Part77
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

omit [XHost] in
theorem join_upper_first {a b c : BitVec 64} {X : SepProp} {m : Mem 64}
    (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat)
    (h : m ⊨ memRegion b (c.toNat - b.toNat) ∗ (memRegion a (b.toNat - a.toNat) ∗ X)) :
    m ⊨ memRegion a (c.toNat - a.toNat) ∗ X := by
  rw [← sepConj_assoc, sepConj_comm (memRegion b (c.toNat - b.toNat)) (memRegion a (b.toNat - a.toNat)),
    Part255.room_join a b c hab hbc] at h
  exact h

/-- **The room below `rt2` and above it are one region from `rb`, the narrowing dropped.** From the satisfaction
`ind_room_above` concludes (with its `G0 := Rec ∗ G`) to the region the arm's return gives back, the block's
words and the rest of the frame. -/
theorem regain_below {rb rt1 rt2 rt5 rt₃ rl : BitVec 64} {x : RbA} {b : Blk}
    {hdr mw cw rw : List (BitVec 64)} {G F' : SepProp} {m : Mem 64}
    (L : RbLayout x rt1 rt2 hdr mw cw rw) (hcw : 8 * cw.length ≤ 24 * x.nC)
    (h01 : rt1 = rb) (h25 : rt2.toNat ≤ rt5.toNat) (h3 : rt₃ = rt5)
    (h : m ⊨ memRegion rt2 (rt5.toNat - rt2.toNat) ∗
      ((G2.WRCells (rbR b rt1 hdr mw cw rw) ∗
          memRegion (G2.shCtors hdr + BitVec.ofNat 64 (8 * cw.length)) (24 * x.nC - 8 * cw.length) ∗
          memRegion (shRecs hdr + BitVec.ofNat 64 (48 * x.nR)) (round8 (4 * x.nT) + round8 (4 * x.nC))) ∗
        G) ∗ restrictReg rt2 (rl.toNat - rt2.toNat) F') :
    m ⊨ memRegion rb (rt₃.toNat - rb.toNat) ∗ (b.bb ↦₆₄* b.bw) ∗ G ∗ F' := by
  have h12 : rt1.toNat ≤ rt2.toNat := by have := L.top; omega
  have hrec := Part255.rb_records_region_wr (b := b) L hcw (Nat.le_of_lt rt2.isLt)
  have h1 : m ⊨ memRegion rt2 (rt5.toNat - rt2.toNat) ∗
      (((memRegion rt1 (rt2.toNat - rt1.toNat) ∗ (b.bb ↦₆₄* b.bw)) ∗ G) ∗ F') :=
    Satisfies.mono (sepConj_mono_right
      (sepConj_mono (sepConj_mono_left hrec) (restrictReg_le _ _ _))) h
  rw [sepConj_assoc, sepConj_assoc] at h1
  have h2 := join_upper_first h12 h25 h1
  subst h01 h3
  exact h2

end ConLecheX86.F2.Prove.F11.Blk.Part77

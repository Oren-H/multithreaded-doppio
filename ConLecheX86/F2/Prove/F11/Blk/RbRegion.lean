import ConLecheX86.F2.Prove.F11.Blk.ReadBlockC2
import ConLecheX86.Prove.F10.HoistPX
import ConLecheX86.F2.Prove.F11.DgenREdHelp
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Copies.DKXF11
import ConLecheX86.F2.Prove.F10.HoistSpec
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck
import ConLecheX86.F2.Prove.F11.DgenCtorsLink
import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.DgenInst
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
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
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
open ConLecheX86.F2.Prove.F11.Dgen.REd (memRegion_split')
open ConLecheX86.Prove.F10.Hoist (words_region)

namespace ConLecheX86.F2.Prove.F11.Blk.Part255
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Blk

variable [XHost]

/-- **The records `ib_read_block` made are the region `[rt, rt')`**: the owned part of `rbOut` entails the used
span, which is what the arm's regain reads back below `rt2`. -/
theorem rb_records_region {x : RbA} {rt rt' : BitVec 64} {hdr mw cw rw : List (BitVec 64)}
    (L : RbLayout x rt rt' hdr mw cw rw) (hcw : 8 * cw.length ≤ 24 * x.nC) (hnw : rt'.toNat ≤ 2 ^ 64) :
    ((rt ↦₆₄* hdr) ∗ (G2.shMembers hdr ↦₆₄* mw) ∗ (G2.shCtors hdr ↦₆₄* cw) ∗
      memRegion (G2.shCtors hdr + BitVec.ofNat 64 (8 * cw.length)) (24 * x.nC - 8 * cw.length) ∗
      (shRecs hdr ↦₆₄* rw) ∗
      memRegion (shRecs hdr + BitVec.ofNat 64 (48 * x.nR)) (round8 (4 * x.nT) + round8 (4 * x.nC))) ⊢
    memRegion rt (rt'.toNat - rt.toNat) := by
  have hrt := rt.isLt
  have htop := L.top
  have hclen := L.clen
  have hlen := L.hlen
  have hmlen := L.mlen
  have hrlen := L.rlen
  rw [L.ms, L.cs, L.rs]
  rw [show rt'.toNat - rt.toNat
        = 72 + (40 * x.nT + (8 * cw.length + ((24 * x.nC - 8 * cw.length)
            + (48 * x.nR + (round8 (4 * x.nT) + round8 (4 * x.nC)))))) from by
      have := L.top; omega]
  rw [memRegion_split' rt 72 _ _ rfl (by omega)]
  have hhdr := words_region rt hdr
  refine sepConj_mono (by simpa [L.hlen] using hhdr) ?_
  rw [show rt + BitVec.ofNat 64 72 = rt + 72#64 from rfl]
  rw [memRegion_split' (rt + 72#64) (40 * x.nT) _ _ rfl (by omega)]
  have hms : ((rt + 72#64) ↦₆₄* mw) ⊢ memRegion (rt + 72#64) (40 * x.nT) := by
    have h := words_region (rt + 72#64) mw
    rwa [L.mlen, show 8 * (5 * x.nT) = 40 * x.nT from by omega] at h
  refine sepConj_mono hms ?_
  rw [show rt + 72#64 + BitVec.ofNat 64 (40 * x.nT) = rt + BitVec.ofNat 64 (72 + 40 * x.nT) from by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  rw [memRegion_split' _ (8 * cw.length) _ _ rfl (by omega)]
  refine sepConj_mono (words_region _ cw) ?_
  rw [memRegion_split' _ (24 * x.nC - 8 * cw.length) _ _ rfl (by omega)]
  refine sepConj_mono (Entails.refl _) ?_
  rw [show rt + BitVec.ofNat 64 (72 + 40 * x.nT) + BitVec.ofNat 64 (8 * cw.length)
        + BitVec.ofNat 64 (24 * x.nC - 8 * cw.length)
      = rt + BitVec.ofNat 64 (72 + 40 * x.nT + 24 * x.nC) from by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
  rw [memRegion_split' _ (48 * x.nR) _ _ rfl (by omega)]
  have hrs : ((rt + BitVec.ofNat 64 (72 + 40 * x.nT + 24 * x.nC)) ↦₆₄* rw) ⊢
      memRegion (rt + BitVec.ofNat 64 (72 + 40 * x.nT + 24 * x.nC)) (48 * x.nR) := by
    have h := words_region (rt + BitVec.ofNat 64 (72 + 40 * x.nT + 24 * x.nC)) rw
    rwa [L.rlen, show 8 * (6 * x.nR) = 48 * x.nR from by omega] at h
  exact sepConj_mono hrs (Entails.refl _)

/-- **The same, in the shape the arm's frame has it**: at the return the four word
arrays are inside ONE factor, `WRCells (rbR b rt ..)`, while the two region tails stand beside it as top-level
factors of the frame.  `rbR`'s fifth cell is BLOCK, which is not inside the room's span, so it is handed back
on the right.  `WRCells` is a fold and `rbR` a five-element list, so unfolding both gives the five cells of `rb_records_region` plus BLOCK, and
`xentU` only permutes. -/
theorem rb_records_region_wr {x : RbA} {b : Blk} {rt rt' : BitVec 64}
    {hdr mw cw rw : List (BitVec 64)}
    (L : RbLayout x rt rt' hdr mw cw rw) (hcw : 8 * cw.length ≤ 24 * x.nC) (hnw : rt'.toNat ≤ 2 ^ 64) :
    (G2.WRCells (rbR b rt hdr mw cw rw) ∗
      memRegion (G2.shCtors hdr + BitVec.ofNat 64 (8 * cw.length)) (24 * x.nC - 8 * cw.length) ∗
      memRegion (shRecs hdr + BitVec.ofNat 64 (48 * x.nR)) (round8 (4 * x.nT) + round8 (4 * x.nC))) ⊢
    memRegion rt (rt'.toNat - rt.toNat) ∗ (b.bb ↦₆₄* b.bw) := by
  refine Entails.trans ?_ (sepConj_mono (rb_records_region L hcw hnw) (Entails.refl _))
  simp only [G2.WRCells, rbR, sepConj_emp]
  xentU

omit [XHost] in
theorem room_join (a b c : BitVec 64) (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)
      = memRegion a (c.toNat - a.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  rw [memRegion_split' a (b.toNat - a.toNat) (c.toNat - b.toNat) (c.toNat - a.toNat)
      (by omega) (by omega),
    show a + BitVec.ofNat 64 (b.toNat - a.toNat) = b from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega]

end ConLecheX86.F2.Prove.F11.Blk.Part255

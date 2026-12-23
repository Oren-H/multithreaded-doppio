import ConLecheX86.Prove.F11.Drv.PassRecG
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockCode
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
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
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

/-- An owned word list is the owned bytes it occupies (the proof of `TargetAbs.words64_memRegion`). -/
theorem proom_words64_memRegion : ∀ (ws : List (BitVec 64)) (a : BitVec 64), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | [], a, _ => by
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact entails_refl _
  | w :: ws, a, h => by
    simp only [List.length_cons] at h ⊢
    rw [pointsToWords64_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length from by omega,
      memRegion_split a 8 (8 * ws.length) (by omega)]
    exact sepConj_mono (pointsTo64_memRegion a w)
      (proom_words64_memRegion ws (a + BitVec.ofNat 64 8) (by omega))

variable [XHost]

/-- **The PASS record is one span of room bytes, with junk**: its two room spans and the seven words at `pp`
between them are together `RoomBytes r1 (r2 - r1)`; the frozen read-only chunks, which may lie anywhere, go to
`anyHeap` (`r_done_tail` drops it at the WP level). -/
theorem PassRecG.room {FA : FlagsView} {Ex : ConLecheX86.Prove.Env.EnvImg} {st : Store} (R : RO) (b : Blk)
    (block : List CInfoH) (pp : BitVec 64) (q : BlockPass) (r1 r2 : BitVec 64) :
    PassRecG FA Ex st R b block pp q r1 r2 ⊢ RoomBytes r1 (r2.toNat - r1.toNat) ∗ anyHeap := by
  unfold PassRecG
  refine Entails.sepExists_elim fun p1 => Entails.sepExists_elim fun rd => ?_
  refine Entails.sepExists_elim fun prm => Entails.sepExists_elim fun L => ?_
  refine Entails.sepExists_elim fun ntbl => Entails.sepExists_elim fun kflat => ?_
  refine Entails.sepExists_elim fun C => Entails.sepExists_elim fun Rn => ?_
  refine Entails.sepExists_elim fun Rn32 => Entails.sepExists_elim fun as => ?_
  refine Entails.sepExists_elim fun lv => Entails.sepExists_elim fun E => ?_
  refine SepProp.pure_elim fun ⟨hpp, _, _, _, _, _, _, _, _⟩ => ?_
  obtain ⟨h1, h2⟩ := hpp
  have hr2 : r2.toNat < 2 ^ 64 := r2.isLt
  have h56 : (pp + 56#64).toNat = pp.toNat + 56 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmid : (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) ⊢
      RoomBytes pp ((pp + 56#64).toNat - pp.toNat) := by
    rw [h56, show pp.toNat + 56 - pp.toNat = 8 * [p1, rd, prm, L, ntbl, kflat, C].length by
      simp only [List.length_cons, List.length_nil]; omega]
    exact entails_trans (proom_words64_memRegion _ pp (by simp only [List.length_cons, List.length_nil]; omega))
      (memRegion_entails_roomBytes _ _)
  have htile : RoomBytes r1 (pp.toNat - r1.toNat) ∗ (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) ∗
      RoomBytes (pp + 56#64) (r2.toNat - (pp.toNat + 56)) ⊢ RoomBytes r1 (r2.toNat - r1.toNat) := by
    rw [← h56]
    refine entails_trans (sepConj_mono_right (sepConj_mono_left hmid)) ?_
    exact roomBytes_seq3 h1 (by omega) (by omega)
  rw [sepConj_left_comm (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) (ROCells Rn),
    sepConj_left_comm (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) (Dgen.ROCells32 Rn32),
    sepConj_left_comm (pp ↦₆₄* [p1, rd, prm, L, ntbl, kflat, C]) (RoomBytes r1 (pp.toNat - r1.toNat))]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right htile)) ?_
  refine entails_trans (Entails.of_eq (show (ROCells Rn ∗ Dgen.ROCells32 Rn32 ∗ RoomBytes r1 (r2.toNat - r1.toNat)) =
    (RoomBytes r1 (r2.toNat - r1.toNat) ∗ (ROCells Rn ∗ Dgen.ROCells32 Rn32)) by ac_rfl)) ?_
  exact sepConj_mono_right (entails_anyHeap _)

end ConLecheX86.F2.Prove.F11.Drv

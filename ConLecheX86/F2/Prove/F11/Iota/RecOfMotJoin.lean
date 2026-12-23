import ConLecheX86.F2.Prove.F11.Iota.RecOfStart
import ConLecheX86.F2.Prove.F11.Iota.RecOfMotWords
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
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
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfMotJ
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.F11.Iota.RecOfC
open_if_ns ConLecheX86.F2.Prove.F11.Iota.RecOfC
open ConLecheX86.F2.Prove.F11.Iota.RecOfMotW
open_if_ns ConLecheX86.F2.Prove.F11.Iota

/-- **The loop's invariant at `j = 0` from the five parts of the room.** -/
theorem loop_rec_join {rt : BitVec 64} {w0 w1 w2 w3 w4 w5 w6 : BitVec 64}
    {wsP wsD wsM wsA : List (BitVec 64)} {pre : List Handle} {minors : List Nat} {us : Handle}
    {args : List Handle} {nIdx : Nat}
    (hal : rt.toNat % 8 = 0)
    (hw0 : w0.toNat = rt.toNat + 56) (hw1 : w1.toNat = pre.length)
    (hw2 : w2.toNat = rt.toNat + 8 * (7 + wsP.length + wsD.length)) (hw3 : w3.toNat = minors.length)
    (hw4 : w4.toNat = us) (hw5 : w5.toNat = rt.toNat + 8 * (7 + wsP.length + wsD.length + wsM.length))
    (hw6 : w6.toNat = args.length - nIdx)
    (hPl : 4 * pre.length ≤ 8 * wsP.length) (hP : ∀ j (hj : j < pre.length), segU32 wsP j = pre[j])
    (hMl : 4 * minors.length ≤ 8 * wsM.length)
    (hM : ∀ j (hj : j < minors.length), segU32 wsM j = minors[j])
    (hAl : 4 * args.length ≤ 8 * wsA.length) (hA : ∀ j (hj : j < args.length), segU32 wsA j = args[j]) :
    LoopRec rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) rt.toNat pre minors us args [] nIdx 0 ∧
      Disj rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) rt.toNat pre minors := by
  have hlen : ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA).length =
      7 + wsP.length + wsD.length + wsM.length + wsA.length := by
    simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have hseg : ∀ i, i < 7 → segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) (rt.toNat + 8 * i) =
      (([w0, w1, w2, w3, w4, w5, w6] : List (BitVec 64)).getD i 0#64).toNat := by
    intro i hi
    rw [show [w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA =
      [w0, w1, w2, w3, w4, w5, w6] ++ (wsP ++ wsD ++ wsM ++ wsA) by simp only [List.append_assoc]]
    exact segW_append_left _ (by simp only [List.length_cons, List.length_nil] <;> omega)
  have s0 : segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) rt.toNat = w0.toNat :=
    hseg 0 (by decide)
  have s1 : segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) (rt.toNat + 8) = w1.toNat :=
    hseg 1 (by decide)
  have s2 : segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) (rt.toNat + 16) = w2.toNat :=
    hseg 2 (by decide)
  have s3 : segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) (rt.toNat + 24) = w3.toNat :=
    hseg 3 (by decide)
  have s4 : segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) (rt.toNat + 32) = w4.toNat :=
    hseg 4 (by decide)
  have s5 : segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) (rt.toNat + 40) = w5.toNat :=
    hseg 5 (by decide)
  have s6 : segW rt ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA) (rt.toNat + 48) = w6.toNat :=
    hseg 6 (by decide)
  have cP : ∀ j (hj : j < pre.length),
      segU32 ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA)
        ((rt.toNat + 56 - rt.toNat) / 4 + j) = pre[j] := by
    intro j hj
    rw [show [w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA =
      [w0, w1, w2, w3, w4, w5, w6] ++ (wsP ++ (wsD ++ wsM ++ wsA)) by simp only [List.append_assoc],
      show (rt.toNat + 56 - rt.toNat) / 4 + j =
        2 * ([w0, w1, w2, w3, w4, w5, w6] : List (BitVec 64)).length + j by
          simp only [List.length_cons, List.length_nil] <;> omega,
      segU32_append_right, segU32_append_left wsP (wsD ++ wsM ++ wsA) (j := j) (by omega)]
    exact hP j hj
  have cM : ∀ j (hj : j < minors.length),
      segU32 ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA)
        ((rt.toNat + 8 * (7 + wsP.length + wsD.length) - rt.toNat) / 4 + j) = minors[j] := by
    intro j hj
    rw [show [w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA =
      ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD) ++ (wsM ++ wsA) by simp only [List.append_assoc],
      show (rt.toNat + 8 * (7 + wsP.length + wsD.length) - rt.toNat) / 4 + j =
        2 * ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD).length + j by
          simp only [List.length_append, List.length_cons, List.length_nil] <;> omega,
      segU32_append_right, segU32_append_left wsM wsA (j := j) (by omega)]
    exact hM j hj
  have cA : ∀ j (hj : j < args.length),
      segU32 ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM ++ wsA)
        ((rt.toNat + 8 * (7 + wsP.length + wsD.length + wsM.length) - rt.toNat) / 4 + j) = args[j] := by
    intro j hj
    rw [show (rt.toNat + 8 * (7 + wsP.length + wsD.length + wsM.length) - rt.toNat) / 4 + j =
        2 * ([w0, w1, w2, w3, w4, w5, w6] ++ wsP ++ wsD ++ wsM).length + j by
          simp only [List.length_append, List.length_cons, List.length_nil] <;> omega,
      segU32_append_right]
    exact hA j hj
  refine ⟨RecOfStart.loop_start_rec ⟨Nat.le_refl _, hal, by rw [hlen]; omega⟩ (s1.trans hw1) ?_
    (s3.trans hw3) ?_ (s4.trans hw4) (s6.trans hw6) (by rw [s5, hw5]; omega) (by rw [s5, hw5]; omega)
    (by rw [s5, hw5, hlen]; omega) (by rw [s5, hw5]; exact cA), ?_⟩
  · rw [s0, hw0]
    exact ⟨fun _ => ⟨by omega, by omega, by rw [hlen]; omega⟩, cP⟩
  · rw [s2, hw2]
    exact ⟨fun _ => ⟨by omega, by omega, by rw [hlen]; omega⟩, cM⟩
  · refine RecOfStart.loop_start_disj ?_ ?_ ?_
    · rw [s5, hw5]; omega
    · rw [s0, hw0, s5, hw5]; omega
    · rw [s2, hw2, s5, hw5]; omega

end ConLecheX86.F2.Prove.F11.Iota.RecOfMotJ

import ConLecheX86.F2.Prove.F11.Iota.RecOfSeg
import ConLecheX86.Prove.F11.Drv.ConsRecsBare
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.Prove.F11.G4.P1Lists
import ConLecheX86.Pilot.WordArrays
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.KSpec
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

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Model ConLecheX86.Model.Ind

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost]

theorem wpS_room_grow' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {n : Nat}
    (hq : P ⊢ (memRegion (a + BitVec.ofNat 64 (8 * ws.length)) (8 * n) ∗ (a ↦₆₄* ws)) ∗ F)
    (hn : 8 * n ≤ 2 ^ 64)
    (h : ∀ ws2 : List (BitVec 64), ws2.length = n →
      X86WP.wpS p Q E s (SepProp.Satisfies ((a ↦₆₄* (ws ++ ws2)) ∗ F))) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  refine wpS_conseq (M' := SepProp.Satisfies (∃∗ ws2 : List (BitVec 64),
      ⌜ws2.length = n⌝ ∗ ((a ↦₆₄* (ws ++ ws2)) ∗ F))) ?_
    (F2.Prove.F11.G4T.K53Erase.wpS_sepExists (fun ws2 =>
      F2.Prove.F11.G4T.K53Erase.wpS_pureL (fun hl => h ws2 hl)))
  intro m hm
  have hm1 := Satisfies.mono (SepProp.entails_trans hq (sepConj_mono_left (sepConj_mono_left
    (ConLecheX86.Prove.F11.Drv.ConsRecsBare.region_words _ n hn)))) hm
  rw [sepExists_sepConj, sepExists_sepConj] at hm1
  obtain ⟨ws2, hm2⟩ := ConLecheX86.Prove.F11.G4.P1.sat_sepExists.1 hm1
  refine ConLecheX86.Prove.F11.G4.P1.sat_sepExists.2 ⟨ws2, ?_⟩
  refine Satisfies.mono ?_ hm2
  rw [ConLecheX86.WordArrays.pointsToWords64_append]
  simp only [sepConj_assoc, sepConj_comm, sepConj_left_comm]
  exact entails_refl _

theorem LoopRec_append {rt : BitVec 64} {ws ws2 : List (BitVec 64)} {R : Nat} {pre : List Handle}
    {minors : List Nat} {us : Handle} {args ps : List Handle} {nIdx j : Nat}
    (hps : ps.length ≤ args.length) (h : LoopRec rt ws R pre minors us args ps nIdx j) :
    LoopRec rt (ws ++ ws2) R pre minors us args ps nIdx j := by
  obtain ⟨⟨hR1, hR2, hR3⟩, hn1, ⟨hpb, hp4⟩, hn2, ⟨hmb, hm4⟩, hus, hnp, hPr, hP4, hPb,
    hdone, hrest⟩ := h
  have hlen : (ws ++ ws2).length = ws.length + ws2.length := by simp
  have hW : ∀ c : Nat, c ≤ 48 → segW rt (ws ++ ws2) (R + c) = segW rt ws (R + c) := fun c hc =>
    segW_append (by omega)
  have hR0 : segW rt (ws ++ ws2) R = segW rt ws R := segW_append (by omega)
  refine ⟨⟨hR1, hR2, by omega⟩, by rw [hW 8 (by omega)]; exact hn1, ?_, by rw [hW 24 (by omega)]; exact hn2,
    ?_, by rw [hW 32 (by omega)]; exact hus, by rw [hW 48 (by omega)]; exact hnp,
    by rw [hW 40 (by omega)]; exact hPr, by rw [hW 40 (by omega)]; exact hP4,
    by rw [hW 40 (by omega)]; omega, ?_, ?_⟩
  · rw [hR0]
    refine ⟨fun hne => ⟨(hpb hne).1, (hpb hne).2.1, by have := (hpb hne).2.2; omega⟩, ?_⟩
    intro i hi
    obtain ⟨hb1, hb2, hb3⟩ := hpb (fun h => by rw [h] at hi; simp at hi)
    rw [segU32_append (by omega)]
    exact hp4 i hi
  · rw [hW 16 (by omega)]
    refine ⟨fun hne => ⟨(hmb hne).1, (hmb hne).2.1, by have := (hmb hne).2.2; omega⟩, ?_⟩
    intro i hi
    obtain ⟨hb1, hb2, hb3⟩ := hmb (fun h => by rw [h] at hi; simp at hi)
    rw [segU32_append (by omega)]
    exact hm4 i hi
  · intro i hi
    rw [hW 40 (by omega), segU32_append (by omega)]
    exact hdone i hi
  · intro i hi hj
    rw [hW 40 (by omega), segU32_append (by omega)]
    exact hrest i hi hj

theorem Disj_append {rt : BitVec 64} {ws ws2 : List (BitVec 64)} {R : Nat} {pre : List Handle}
    {minors : List Nat} {us : Handle} {args ps : List Handle} {nIdx j : Nat}
    (hl : LoopRec rt ws R pre minors us args ps nIdx j) (h : Disj rt ws R pre minors) :
    Disj rt (ws ++ ws2) R pre minors := by
  obtain ⟨⟨hR1, hR2, hR3⟩, -, -, -, -, -, -, -, -, -, -, -⟩ := hl
  obtain ⟨h1, h2, h3⟩ := h
  have hW : ∀ c : Nat, c ≤ 48 → segW rt (ws ++ ws2) (R + c) = segW rt ws (R + c) := fun c hc =>
    segW_append (by omega)
  have hR0 : segW rt (ws ++ ws2) R = segW rt ws R := segW_append (by omega)
  exact ⟨by rw [hW 40 (by omega)]; exact h1, by rw [hW 40 (by omega), hR0]; exact h2,
    by rw [hW 40 (by omega), hW 16 (by omega)]; exact h3⟩

end ConLecheX86.F2.Prove.F11.Iota.RecOfC

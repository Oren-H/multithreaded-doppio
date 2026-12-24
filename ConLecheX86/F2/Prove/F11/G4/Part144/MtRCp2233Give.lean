import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.Prove.F11.G4.Part144.MtRCp2233Give

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-! ## The thirteen frame slots -/

/-! ## The room given back -/

/-! ## The allocation tail -/

/-- **The `ret` cut's memory out of the call's return memory.** Stated on the memory itself (not as an
entailment) so that the frame matcher closes the rearrangement; the three real steps are the slots, the CCT
and the room. -/
theorem cp2_ret_mem {a : IArgs T MtA} {p : ConLecheX86.Prove.F11.G4.Part144.MinorTy.Pre4} {l : Nat} {bs ihs : List Handle}
    {KC KW IR GRp LO R : SepProp}
    {sp X allA rt0 rt1 r13 r12 rbp rbx ra ciA fvsA wsA ihsA : BitVec 64}
    {c d res : Nat} {concl : BitVec 32} {x : ClassCtor} {cw0 cw1 cw2 : BitVec 64}
    (hcok : CctOK x [cw0, cw1, cw2]) (hrdX : RdOK X 24)
    (hrdk : RdOK (cctKinds [cw0, cw1, cw2]) (8 * x.kinds.length))
    (haddr : Addrs T a p allA) (hat : TmAt T a p) (hihs : ihs.length = l) (hl : l ≤ a.a.x.nF)
    (hbs : bs.length = a.a.x.nF) (hrta : a.rt.toNat ≤ allA.toNat)
    (hhi : allA.toNat + 4 * (a.a.x.nF + l) ≤ rt0.toNat) (hrt01 : rt0.toNat ≤ rt1.toNat)
    {m : DataMem}
    (hm : m ⊨ KC ∗ KW ∗ IR ∗ (IbList allA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (bs ++ ihs)) ∗ memRegion rt0 (rt1.toNat - rt0.toNat)) ∗
      LO ∗
      ((sp + 104#64) ↦₆₄ r13 ∗ (sp + 112#64) ↦₆₄ r12 ∗ (sp + 120#64) ↦₆₄ rbp ∗
        (sp + 128#64) ↦₆₄ rbx ∗ (sp + 136#64) ↦₆₄ ra ∗ sp ↦₆₄ BitVec.ofNat 64 c ∗
        (sp + 8#64) ↦₆₄ BitVec.ofNat 64 d ∗ (sp + 16#64) ↦₆₄ ciA ∗ (sp + 24#64) ↦₆₄ fvsA ∗
        (sp + 32#64) ↦₆₄ BitVec.ofNat 64 res ∗ (sp + 40#64) ↦₆₄ wsA ∗ (sp + 48#64) ↦₆₄ ihsA ∗
        (sp + 56#64) ↦₆₄ allA ∗ memRegion (sp + 64#64) 8 ∗ memRegion (sp + 72#64) 8 ∗
        (sp + 80#64) ↦₃₂ concl ∗ memRegion (sp + 84#64) 4 ∗ memRegion (sp + 88#64) 8 ∗
        memRegion (sp + 96#64) 8 ∗ GRp ∗
        ((X ↦₃₂ᵣ BitVec.extractLsb' 0 32 cw0 ∗ (X + 4#64) ↦₃₂ᵣ BitVec.extractLsb' 32 32 cw0) ∗
          (X + 8#64) ↦₆₄ᵣ cw1 ∗ (X + 16#64) ↦₆₄ᵣ cw2) ∗
        (cctKinds [cw0, cw1, cw2] ↦₆₄ᵣ* List.map kindWord x.kinds) ∗ RoomRecs T a p l ihs allA ∗
        memRegion (allA + BitVec.ofNat 64 (4 * (a.a.x.nF + l))) (4 * l - 4 * l) ∗
        memRegion (allA + BitVec.ofNat 64 (4 * (a.a.x.nF + l)))
          (rt0.toNat - (allA.toNat + 4 * (a.a.x.nF + l))) ∗ R)) :
    m ⊨ ((sp + 104#64) ↦₆₄ r13 ∗ (sp + 112#64) ↦₆₄ r12 ∗ (sp + 120#64) ↦₆₄ rbp ∗
        (sp + 128#64) ↦₆₄ rbx ∗ (sp + 136#64) ↦₆₄ ra) ∗
      cellsDown sp 13 ∗ KC ∗ KW ∗ IR ∗ (GRp ∗ CctRO X x) ∗
        memRegion a.rt (rt1.toNat - a.rt.toNat) ∗ LO ∗ R := by
  have hrt1N := rt1.isLt
  have hmid : (allA + BitVec.ofNat 64 (4 * (a.a.x.nF + l))).toNat = allA.toNat + 4 * (a.a.x.nF + l) :=
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by lia)
  simp only [show 4 * l - 4 * l = 0 from by lia, memRegion_zero, emp_sepConj] at hm
  have hm2 : m ⊨ KC ∗ KW ∗ IR ∗
      (memRegion allA (4 * (a.a.x.nF + l)) ∗ memRegion rt0 (rt1.toNat - rt0.toNat)) ∗ LO ∗
      ((sp + 104#64) ↦₆₄ r13 ∗ (sp + 112#64) ↦₆₄ r12 ∗ (sp + 120#64) ↦₆₄ rbp ∗
        (sp + 128#64) ↦₆₄ rbx ∗ (sp + 136#64) ↦₆₄ ra ∗ memRegion sp 8 ∗ memRegion (sp + 8#64) 8 ∗
        memRegion (sp + 16#64) 8 ∗ memRegion (sp + 24#64) 8 ∗ memRegion (sp + 32#64) 8 ∗
        memRegion (sp + 40#64) 8 ∗ memRegion (sp + 48#64) 8 ∗ memRegion (sp + 56#64) 8 ∗
        memRegion (sp + 64#64) 8 ∗ memRegion (sp + 72#64) 8 ∗ memRegion (sp + 80#64) 8 ∗
        memRegion (sp + 88#64) 8 ∗ memRegion (sp + 96#64) 8 ∗ GRp ∗
        ((X ↦₃₂ᵣ BitVec.extractLsb' 0 32 cw0 ∗ (X + 4#64) ↦₃₂ᵣ BitVec.extractLsb' 32 32 cw0) ∗
          (X + 8#64) ↦₆₄ᵣ cw1 ∗ (X + 16#64) ↦₆₄ᵣ cw2) ∗
        (cctKinds [cw0, cw1, cw2] ↦₆₄ᵣ* List.map kindWord x.kinds) ∗
        memRegion a.rt (allA.toNat - a.rt.toNat) ∗
        memRegion (allA + BitVec.ofNat 64 (4 * (a.a.x.nF + l)))
          (rt0.toNat - (allA.toNat + 4 * (a.a.x.nF + l))) ∗ R) := by
    refine Satisfies.mono ?_ hm
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) ?_))
    refine sepConj_mono (sepConj_mono (ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion' allA (bs ++ ihs) (a.a.x.nF + l)
      (by rw [List.length_append, hbs, hihs]) (by lia)) (Entails.refl _)) ?_
    refine sepConj_mono (Entails.refl _) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) ?_))))
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (pointsTo64_memRegion _ _) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
    refine ConLecheX86.Prove.F11.G4.Part144.MinorTy.merge_head (ConLecheX86.Prove.F11.G4.Part144.MinorTy.slot32_pair (sp + 80#64) (sp + 84#64) concl (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) ?_))))
    exact sepConj_mono (roomRecs_give T haddr hat hihs hl) (Entails.refl _)
  rw [← ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := a.rt) (mid := rt0) (hi := rt1) (by lia) hrt01,
    ← ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := a.rt) (mid := allA + BitVec.ofNat 64 (4 * (a.a.x.nF + l))) (hi := rt0)
      (by rw [hmid]; lia) (by rw [hmid]; lia),
    ← ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (lo := a.rt) (mid := allA)
      (hi := allA + BitVec.ofNat 64 (4 * (a.a.x.nF + l))) hrta (by rw [hmid]; lia),
    hmid, show allA.toNat + 4 * (a.a.x.nF + l) - allA.toNat = 4 * (a.a.x.nF + l) from by lia,
    ConLecheX86.Prove.F11.G4.Part144.MinorTy.cellsDown13, cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left,
    sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right, sepExists_sepConj_right]
  refine Satisfies.mono (Entails.sepExists_intro [cw0, cw1, cw2]) ?_
  simp only [CctROw]
  rw [pure_sepConj_of_true ⟨hcok, hrdX, hrdk⟩, pointsToWords64RO_cons, pointsToWords64RO_cons,
    pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves,
    show X + 8#64 + 8#64 = X + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xsep hm2

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy

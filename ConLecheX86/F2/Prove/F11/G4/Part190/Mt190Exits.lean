import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.Pilot.WordArrays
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
import ConLecheX86.Prove.F11.G4.Part190.Mt190Exits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part190.MtExits
open_if_ns ConLecheX86.Prove.F11.G4.Part190.MtExits
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open ConLecheX86.Prove.F11.G4.Part144
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt
open_if_ns ConLecheX86.F2.Prove.F11.G4.Part144
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy

variable [XHost] (T : TierI)

/-- The `if` of `ib_tmaj_at`'s answer as both sources carry it: in range the place of the `c`-th record of the
MS and the room's top unmoved, out of range the new record at the old top with its eight words. -/
abbrev TmBlob (a : IArgs T MtA) (M : TargetMajor) (ciA rt1 : BitVec 64) : SepProp :=
  if a.a.c < a.a.g.cls.length then
    ⌜ciA = gMS a.a.q.gw + BitVec.ofNat 64 (64 * a.a.c) ∧ rt1 = a.rt⌝
  else
    ⌜ciA = a.rt ∧ rt1.toNat = a.rt.toNat + 64 ∧ TmOK M (P1.tmDefaultWords M.ind M.lvls)⌝ ∗
      (a.rt ↦₆₄* P1.tmDefaultWords M.ind M.lvls)

/-- **The target major's bytes given back**: `[a.rt, rt1)` as junk, out of the `if`. Out of range the eight
words of the default record become their 64 bytes; in range there is nothing to give and `rt1 = a.rt`. -/
theorem tm_give {a : IArgs T MtA} {M : TargetMajor} {ciA rt1 : BitVec 64} :
    TmBlob T a M ciA rt1 ⊢ memRegion a.rt (rt1.toNat - a.rt.toNat) := by
  by_cases hc : a.a.c < a.a.g.cls.length
  · simp only [TmBlob, if_pos hc]
    refine Entails.pure_left_only (fun h => ?_)
    rw [h.2, show a.rt.toNat - a.rt.toNat = 0 by lia, memRegion_zero]
    exact Entails.refl _
  · simp only [TmBlob, if_neg hc]
    refine Entails.pure_left (fun h => ?_)
    have hlen : (P1.tmDefaultWords M.ind M.lvls).length = 8 := rfl
    rw [h.2.1, show a.rt.toNat + 64 - a.rt.toNat = 8 * 8 by lia, ← hlen]
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.words64_memRegion _ _ (by rw [hlen]; lia)

/-! ## The exit after call 2 (`ib_open_pis` answered `none`) -/

set_option maxRecDepth 100000 in
/-- **The memory of the `ret` cut at the `none` exit after `ib_open_pis`.** `hm` is what the region holds at
`ib_class_minor_ty__ret` on that path (the frame, the tier's views lent back, `ib_tmaj_at`'s `if` and
`ib_open_pis`'s own `none` give-back `memRegion rt1 (rt2 - rt1)`); the conclusion is
`cuts … |>.mem (.ret ⟨…, x2, φ2, rt2⟩ none)` at the state whose `rsp` is `s.regs.rsp - 136`. -/
theorem exit_mem_open_none {a : IArgs T MtA} {R : SepProp} {ra : Int64} {t s s1 : MachineData}
    {M : TargetMajor} {cw : List (BitVec 64)} {x2 : KImg T.V} {φ2 : Nat} {rt1 rt2 : BitVec 64}
    {m : Mem 64}
    (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hdi : s.regs.rdi.toBitVec = a.a.G) (hdx : s.regs.rdx.toBitVec = a.a.X)
    (hgok : GOK a.a.g a.a.q.gw) (hgrd : RdOK a.a.G 64)
    (hgsl : a.a.q.rd.slots = a.a.g.slots)
    (hgfits : G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
      RdOK a.a.q.SA (24 * a.a.q.rd.slots.length))
    (hcok : CctOK a.a.x cw) (hcrd : RdOK a.a.X 24)
    (hkrd : RdOK (cctKinds cw) (8 * a.a.x.kinds.length))
    (hgl8 : a.a.q.gw.length = 8) (hcl3 : cw.length = 3)
    (hrt1 : a.rt.toNat ≤ rt1.toNat) (hrt2 : rt1.toNat ≤ rt2.toNat)
    (hm : m ⊨
      KCells T.V a.S a.B x2 ∗
        KnotWords a.S a.lim φ2 false ∗
          IbRoom a.S a.rb rt2 a.rl ∗
            memRegion rt1 (rt2.toNat - rt1.toNat) ∗
              memRegion a.lo ((s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat) ∗
                (s.regs.rsp.toBitVec - 120#64) ↦₆₄ s1.regs.rax.toBitVec ∗
                  (msRO (gMS a.a.q.gw) a.a.g.cls ∗ TmBlob T a M s1.regs.rax.toBitVec rt1) ∗
                    (s.regs.rsp.toBitVec - 128#64) ↦₆₄ s.regs.rcx.toBitVec ∗
                      (s.regs.rsp.toBitVec - 136#64) ↦₆₄ s.regs.rsi.toBitVec ∗
                        (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
                          (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
                            (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
                              (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                                s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                                  s.regs.rdi.toBitVec ↦₆₄ᵣ* List.take 0 a.a.q.gw ∗
                                    s.regs.rdi.toBitVec ↦₆₄ᵣ a.a.q.gw.getD 0 0#64 ∗
                                      (s.regs.rdi.toBitVec + 8#64) ↦₆₄ᵣ*
                                          List.take 1 (List.drop 1 a.a.q.gw) ∗
                                        (s.regs.rdi.toBitVec + 16#64) ↦₆₄ᵣ a.a.q.gw.getD 2 0#64 ∗
                                          (s.regs.rdi.toBitVec + 24#64) ↦₆₄ᵣ*
                                              List.drop 2 (List.drop 1 a.a.q.gw) ∗
                                            HsRO (gParams a.a.q.gw) a.a.g.params ∗
                                              HsRO (gFormers a.a.q.gw) a.a.g.formerTys ∗
                                                G4T.MinorSlot.RdRO (gRD a.a.q.gw) a.a.q.rd
                                                    a.a.g.cls.length a.a.q.SA a.a.q.RC a.a.q.Ps ∗
                                                  CtorsRO (gCtors a.a.q.gw) a.a.g.ctors ∗
                                                    HsRO (gPre a.a.q.gw) a.a.g.pre ∗
                                                      s.regs.rdx.toBitVec ↦₆₄ᵣ* List.take 0 cw ∗
                                                        s.regs.rdx.toBitVec ↦₆₄ᵣ cw.getD 0 0#64 ∗
                                                          (s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ*
                                                              List.take 0 (List.drop 1 cw) ∗
                                                            (s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ
                                                                cw.getD 1 0#64 ∗
                                                              (s.regs.rdx.toBitVec + 16#64) ↦₆₄ᵣ*
                                                                  List.drop 1 (List.drop 1 cw) ∗
                                                                cctKinds cw ↦₆₄ᵣ*
                                                                    List.map kindWord a.a.x.kinds ∗
                                                                  memRegion
                                                                      (s.regs.rsp.toBitVec - 112#64) 8 ∗
                                                                    memRegion
                                                                        (s.regs.rsp.toBitVec - 104#64) 8 ∗
                                                                      memRegion
                                                                          (s.regs.rsp.toBitVec - 96#64) 8 ∗
                                                                        memRegion
                                                                            (s.regs.rsp.toBitVec - 88#64)
                                                                            8 ∗
                                                                          memRegion
                                                                              (s.regs.rsp.toBitVec -
                                                                                80#64)
                                                                              8 ∗
                                                                            memRegion
                                                                                (s.regs.rsp.toBitVec -
                                                                                  72#64)
                                                                                8 ∗
                                                                              memRegion
                                                                                  (s.regs.rsp.toBitVec -
                                                                                    64#64)
                                                                                  8 ∗
                                                                                memRegion
                                                                                    (s.regs.rsp.toBitVec -
                                                                                      56#64)
                                                                                    8 ∗
                                                                                  memRegion
                                                                                      (s.regs.rsp.toBitVec -
                                                                                        48#64)
                                                                                      8 ∗
                                                                                    memRegion
                                                                                        (s.regs.rsp.toBitVec -
                                                                                          40#64)
                                                                                        8 ∗
                                                                                      R) :
    m ⊨
      ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots (s.regs.rsp.toBitVec - 136#64) ra t ∗
        cellsDown (s.regs.rsp.toBitVec - 136#64) 13 ∗
          KCells T.V a.S a.B x2 ∗
            KnotWords a.S a.lim φ2 false ∗
              IbRoom a.S a.rb rt2 a.rl ∗
                (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗
                  memRegion a.rt (rt2.toNat - a.rt.toNat) ∗
                    memRegion a.lo ((s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat) ∗ R := by
  have hroom : TmBlob T a M s1.regs.rax.toBitVec rt1 ∗ memRegion rt1 (rt2.toNat - rt1.toNat) ⊢
      memRegion a.rt (rt2.toNat - a.rt.toNat) := by
    refine Entails.trans (sepConj_mono_left (tm_give T)) ?_
    rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join hrt1 hrt2]
    exact Entails.refl _
  refine Satisfies.mono
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hroom))))))) ?_
  refine Satisfies.mono ?_ hm
  simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots]
  rw [show s.regs.rsp.toBitVec - 136#64 + 104#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 112#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 120#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 128#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 136#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ConLecheX86.Prove.F11.G4.Part190.MtExits.cellsDown13]
  simp only [cctRO_eq, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_right cw ?_
  simp only [GRO, GROw, CctROw]
  have hgpure : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
      RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) :=
    ⟨hgok, hgrd, hgsl, hgfits.1, hgfits.2.1, hgfits.2.2⟩
  have hcpure : CctOK a.a.x cw ∧ RdOK a.a.X 24 ∧ RdOK (cctKinds cw) (8 * a.a.x.kinds.length) :=
    ⟨hcok, hcrd, hkrd⟩
  rw [pure_sepConj_of_true hgpure, pure_sepConj_of_true hcpure,
    ConLecheX86.WordArrays.wordsRO_split a.a.G a.a.q.gw 0 (by lia),
    ConLecheX86.WordArrays.wordsRO_split _ (a.a.q.gw.drop 1) 1 (by rw [List.length_drop, hgl8]; lia),
    ConLecheX86.WordArrays.wordsRO_split a.a.X cw 0 (by lia),
    ConLecheX86.WordArrays.wordsRO_split _ (cw.drop 1) 0 (by rw [List.length_drop, hcl3]; lia),
    ← hdi, ← hdx]
  simp only [getD_drop']
  xnormt
  first | xent | xentU

/-! ## The exit after call 3 (`ib_target_pi_doms_with` answered `none`) -/

set_option maxRecDepth 100000 in
/-- **The memory of the `ret` cut at the `none` exit after `ib_target_pi_doms_with`.** Beside the target
major's bytes and the junk `ib_open_pis` left, the room now holds the `fvs` list that call 2 made, so the room
is given back out of four pieces. `pdOut … none … rt2 rt3` is `⌜rt3 = rt2⌝`: that path takes no new bytes. -/
theorem exit_mem_pidoms_none {a : IArgs T MtA} {R : SepProp} {ra : Int64} {t s s1 s2 : MachineData}
    {M : TargetMajor} {cw : List (BitVec 64)} {fvs : List Handle} {x3 : KImg T.V} {φ3 : Nat}
    {rt1 rt2 rt3 : BitVec 64} {m : Mem 64}
    (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hdi : s.regs.rdi.toBitVec = a.a.G) (hdx : s.regs.rdx.toBitVec = a.a.X)
    (hgok : GOK a.a.g a.a.q.gw) (hgrd : RdOK a.a.G 64)
    (hgsl : a.a.q.rd.slots = a.a.g.slots)
    (hgfits : G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
      RdOK a.a.q.SA (24 * a.a.q.rd.slots.length))
    (hcok : CctOK a.a.x cw) (hcrd : RdOK a.a.X 24)
    (hkrd : RdOK (cctKinds cw) (8 * a.a.x.kinds.length))
    (hgl8 : a.a.q.gw.length = 8) (hcl3 : cw.length = 3)
    (hrt1 : a.rt.toNat ≤ rt1.toNat)
    (hrwlo : rt1.toNat ≤ s2.regs.rdx.toBitVec.toNat)
    (hrwhi : s2.regs.rdx.toBitVec.toNat + 4 * fvs.length ≤ rt2.toNat)
    (hm : m ⊨
      KCells T.V a.S a.B x3 ∗
        KnotWords a.S a.lim φ3 false ∗
          IbRoom a.S a.rb rt3 a.rl ∗
            ((IbList s2.regs.rdx.toBitVec (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs) ∗ emp) ∗ ⌜rt3 = rt2⌝) ∗
              memRegion a.lo ((s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat) ∗
                (s.regs.rsp.toBitVec - 112#64) ↦₆₄ s2.regs.rdx.toBitVec ∗
                  (s.regs.rsp.toBitVec - 104#64) ↦₆₄ s2.regs.rax.toBitVec ∗
                    memRegion rt1 (s2.regs.rdx.toBitVec.toNat - rt1.toNat) ∗
                      memRegion (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length))
                          (rt2.toNat - (s2.regs.rdx.toBitVec.toNat + 4 * fvs.length)) ∗
                        (s.regs.rsp.toBitVec - 120#64) ↦₆₄ s1.regs.rax.toBitVec ∗
                          msRO (gMS a.a.q.gw) a.a.g.cls ∗
                            TmBlob T a M s1.regs.rax.toBitVec rt1 ∗
                              (s.regs.rsp.toBitVec - 128#64) ↦₆₄ s.regs.rcx.toBitVec ∗
                                (s.regs.rsp.toBitVec - 136#64) ↦₆₄ s.regs.rsi.toBitVec ∗
                                  (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
                                    (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
                                      (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
                                        (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                                          s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                                            s.regs.rdi.toBitVec ↦₆₄ᵣ* List.take 0 a.a.q.gw ∗
                                              s.regs.rdi.toBitVec ↦₆₄ᵣ a.a.q.gw.getD 0 0#64 ∗
                                                (s.regs.rdi.toBitVec + 8#64) ↦₆₄ᵣ*
                                                    List.take 1 (List.drop 1 a.a.q.gw) ∗
                                                  (s.regs.rdi.toBitVec + 16#64) ↦₆₄ᵣ
                                                      a.a.q.gw.getD 2 0#64 ∗
                                                    (s.regs.rdi.toBitVec + 24#64) ↦₆₄ᵣ*
                                                        List.drop 2 (List.drop 1 a.a.q.gw) ∗
                                                      HsRO (gParams a.a.q.gw) a.a.g.params ∗
                                                        HsRO (gFormers a.a.q.gw) a.a.g.formerTys ∗
                                                          G4T.MinorSlot.RdRO (gRD a.a.q.gw) a.a.q.rd
                                                              a.a.g.cls.length a.a.q.SA a.a.q.RC
                                                              a.a.q.Ps ∗
                                                            CtorsRO (gCtors a.a.q.gw) a.a.g.ctors ∗
                                                              HsRO (gPre a.a.q.gw) a.a.g.pre ∗
                                                                s.regs.rdx.toBitVec ↦₆₄ᵣ*
                                                                    List.take 0 cw ∗
                                                                  s.regs.rdx.toBitVec ↦₆₄ᵣ
                                                                      cw.getD 0 0#64 ∗
                                                                    (s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ*
                                                                        List.take 0 (List.drop 1 cw) ∗
                                                                      (s.regs.rdx.toBitVec + 8#64) ↦₆₄ᵣ
                                                                          cw.getD 1 0#64 ∗
                                                                        (s.regs.rdx.toBitVec +
                                                                              16#64) ↦₆₄ᵣ*
                                                                            List.drop 1
                                                                              (List.drop 1 cw) ∗
                                                                          cctKinds cw ↦₆₄ᵣ*
                                                                              List.map kindWord
                                                                                a.a.x.kinds ∗
                                                                            memRegion
                                                                                (s.regs.rsp.toBitVec -
                                                                                  96#64)
                                                                                8 ∗
                                                                              memRegion
                                                                                  (s.regs.rsp.toBitVec -
                                                                                    88#64)
                                                                                  8 ∗
                                                                                memRegion
                                                                                    (s.regs.rsp.toBitVec -
                                                                                      80#64)
                                                                                    8 ∗
                                                                                  memRegion
                                                                                      (s.regs.rsp.toBitVec -
                                                                                        72#64)
                                                                                      8 ∗
                                                                                    memRegion
                                                                                        (s.regs.rsp.toBitVec -
                                                                                          64#64)
                                                                                        8 ∗
                                                                                      memRegion
                                                                                          (s.regs.rsp.toBitVec -
                                                                                            56#64)
                                                                                          8 ∗
                                                                                        memRegion
                                                                                            (s.regs.rsp.toBitVec -
                                                                                              48#64)
                                                                                            8 ∗
                                                                                          memRegion
                                                                                              (s.regs.rsp.toBitVec -
                                                                                                40#64)
                                                                                              8 ∗
                                                                                            R) :
    m ⊨
      ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots (s.regs.rsp.toBitVec - 136#64) ra t ∗
        cellsDown (s.regs.rsp.toBitVec - 136#64) 13 ∗
          KCells T.V a.S a.B x3 ∗
            KnotWords a.S a.lim φ3 false ∗
              IbRoom a.S a.rb rt3 a.rl ∗
                (GRO a.a.G a.a.g a.a.q ∗ CctRO a.a.X a.a.x) ∗
                  memRegion a.rt (rt3.toNat - a.rt.toNat) ∗
                    memRegion a.lo ((s.regs.rsp.toBitVec - 136#64).toNat - a.lo.toNat) ∗ R := by
  have lf : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs).length = fvs.length := List.length_map ..
  have hF := s2.regs.rdx.toBitVec.isLt
  have hE : (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length)).toNat =
      s2.regs.rdx.toBitVec.toNat + 4 * fvs.length := by
    have := rt2.isLt
    exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by lia)
  have hroom :
      (IbList s2.regs.rdx.toBitVec (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs) ∗ emp) ∗ ⌜rt3 = rt2⌝ ∗
          (memRegion rt1 (s2.regs.rdx.toBitVec.toNat - rt1.toNat) ∗
            memRegion (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length))
              (rt2.toNat - (s2.regs.rdx.toBitVec.toNat + 4 * fvs.length)) ∗
              TmBlob T a M s1.regs.rax.toBitVec rt1) ⊢
        memRegion a.rt (rt3.toNat - a.rt.toNat) := by
    rw [sepConj_emp, sepConj_left_comm]
    refine Entails.pure_left (fun h32 => ?_)
    rw [h32]
    have cf : IbList s2.regs.rdx.toBitVec (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs) ⊢
        memRegion s2.regs.rdx.toBitVec
          ((s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length)).toNat -
            s2.regs.rdx.toBitVec.toNat) := by
      rw [hE, show s2.regs.rdx.toBitVec.toNat + 4 * fvs.length - s2.regs.rdx.toBitVec.toNat =
        4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s fvs).length by rw [lf]; lia]
      exact ConLecheX86.Prove.F11.G4.Part144.MinorTy.ibList_memRegion _ _ (by rw [lf]; lia)
    refine Entails.trans (sepConj_mono cf (sepConj_mono_right (sepConj_mono_right (tm_give T)))) ?_
    rw [show rt2.toNat - (s2.regs.rdx.toBitVec.toNat + 4 * fvs.length) =
        rt2.toNat - (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length)).toNat by rw [hE]]
    rw [show memRegion s2.regs.rdx.toBitVec
          ((s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length)).toNat -
            s2.regs.rdx.toBitVec.toNat) ∗
        (memRegion rt1 (s2.regs.rdx.toBitVec.toNat - rt1.toNat) ∗
          (memRegion (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length))
              (rt2.toNat - (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length)).toNat) ∗
            memRegion a.rt (rt1.toNat - a.rt.toNat))) =
        memRegion a.rt (rt1.toNat - a.rt.toNat) ∗
          (memRegion rt1 (s2.regs.rdx.toBitVec.toNat - rt1.toNat) ∗
            (memRegion s2.regs.rdx.toBitVec
                ((s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length)).toNat -
                  s2.regs.rdx.toBitVec.toNat) ∗
              memRegion (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length))
                (rt2.toNat - (s2.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * fvs.length)).toNat))) by
      ac_rfl]
    refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left hrt1 hrwlo) ?_
    refine Entails.trans (ConLecheX86.Prove.F11.G4.Part144.MinorTy.regions_join_left (by lia) (by lia)) ?_
    rw [ConLecheX86.Prove.F11.G4.Part144.MinorTy.memRegion_join (by lia : a.rt.toNat ≤ (s2.regs.rdx.toBitVec +
        BitVec.ofNat 64 (4 * fvs.length)).toNat) (by lia : (s2.regs.rdx.toBitVec +
        BitVec.ofNat 64 (4 * fvs.length)).toNat ≤ rt2.toNat)]
    exact Entails.refl _
  refine Satisfies.mono
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hroom))))))) ?_
  refine Satisfies.mono ?_ hm
  simp only [ConLecheX86.Prove.F11.G4.Part144.MinorTy.SavedSlots]
  rw [show s.regs.rsp.toBitVec - 136#64 + 104#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 112#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 120#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 128#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show s.regs.rsp.toBitVec - 136#64 + 136#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ConLecheX86.Prove.F11.G4.Part190.MtExits.cellsDown13]
  simp only [cctRO_eq, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_right cw ?_
  simp only [GRO, GROw, CctROw]
  have hgpure : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧
      RdOK a.a.q.SA (24 * a.a.q.rd.slots.length) :=
    ⟨hgok, hgrd, hgsl, hgfits.1, hgfits.2.1, hgfits.2.2⟩
  have hcpure : CctOK a.a.x cw ∧ RdOK a.a.X 24 ∧ RdOK (cctKinds cw) (8 * a.a.x.kinds.length) :=
    ⟨hcok, hcrd, hkrd⟩
  rw [pure_sepConj_of_true hgpure, pure_sepConj_of_true hcpure,
    ConLecheX86.WordArrays.wordsRO_split a.a.G a.a.q.gw 0 (by lia),
    ConLecheX86.WordArrays.wordsRO_split _ (a.a.q.gw.drop 1) 1 (by rw [List.length_drop, hgl8]; lia),
    ConLecheX86.WordArrays.wordsRO_split a.a.X cw 0 (by lia),
    ConLecheX86.WordArrays.wordsRO_split _ (cw.drop 1) 0 (by rw [List.length_drop, hcl3]; lia),
    ← hdi, ← hdx]
  simp only [getD_drop']
  xnormt
  first | xent | xentU

end ConLecheX86.F2.Prove.F11.G4.Part190.MtExits

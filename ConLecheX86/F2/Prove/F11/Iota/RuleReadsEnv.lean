import ConLecheX86.F2.Prove.F11.Iota.RuleReadsLem
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.RuleReadsForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F11.Iota.RuleReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

variable [XHost] (T : TierI) (L : F2.Prove.F11.Leaf.EnvLink T.V)

/-- What `env_find` answers for `nm` in the image `e`. -/
def FindAnsL (fe : EnvV) (st : Store) (e : EnvImg) (nm : Handle) (s : MachineData) : Prop :=
  match fe.findV st nm with
  | none => s.regs.rax.toBitVec = 0#64 ∧ s.regs.rdx.toBitVec = 0#64
  | some c => CRecAt e c s.regs.rax.toBitVec s.regs.rdx.toBitVec

omit [XHost] in
theorem rsp_sub8_toNat' (r : BitVec 64) (h : 8 ≤ r.toNat) : (r - 8#64).toNat = r.toNat - 8 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- **`env_find` called from an F11 function**. -/
theorem wpS_callEnvFindL {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 f)
    (S B lo lim : BitVec 64) (fe : EnvV) (x : KImg T.V) (σ : RState) (φ : Nat) (nm : Handle)
    (hmem : P ⊢ KCells T.V S B x ∗ KnotWords S lim φ false ∗ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ F)
    (h14 : s.regs.r14.toBitVec = S) (h15 : s.regs.r15.toBitVec = B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep T.V fe x σ) (hφ : φ < 2 ^ 64) (hacc : KAcc T.V S B x)
    (harea : StackArea lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ → FindAnsL fe σ.store (L.img x.env) nm (afterCall s s') →
      (afterCall s s').regs.rdi = s.regs.rdi →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KCells T.V S B x ∗ KnotWords S lim φ' false ∗
          memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := rsp_sub8_toNat' s.regs.rsp.toBitVec (by omega)
  have hsplit : memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let fa : ConLecheX86.F2.Prove.Env.FindArgs := { st := σ.store, V := fe, img := x.img, e := L.img x.env, n := nm, f := φ }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = B := e15
  have hcells : T.V.envCells S B x.env = EnvCells S (L.img x.env) := L.cells S B x.env
  refine wpS_callR' htgt hc (x := fa)
    (F := T.V.T.cells S x.tv ∗ ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗
      T.V.keptCells S B x.kept ∗ LimitCell S lim ∗ TowerCell S false ∗
      memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (ConLecheX86.F2.Prove.Env.envFindC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [ConLecheX86.F2.Prove.Env.envFindC, e14, e15, e14', e15', fa, ConLecheX86.F2.Prove.F7.KCells, KnotWords, F7.FuelCell, ConLecheX86.Prove.Env.FuelCell]
    rw [hsplit, hcells]
    xent
  · refine ⟨⟨hrep.1, L.rep hrep.2.2.1, hnm, ?_⟩, hφ⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  · intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [ConLecheX86.F2.Prove.Env.envFindC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hφ', hh1⟩ := hh1
    obtain ⟨hans, hdi, -, -, -⟩ := hres
    have hdi' : (afterCall s s').regs.rdi = s.regs.rdi := by
      rw [show (afterCall s s').regs.rdi = (afterCall s s').noMem.regs.rdi from rfl, hdi]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    refine hret s' φ' hφ' hans hdi' mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e14, e15, e14', e15', ConLecheX86.F2.Prove.F7.KCells, KnotWords, F7.FuelCell, ConLecheX86.Prove.Env.FuelCell, Reg64s.get64]
    rw [hsplit, hcells]
    xent
  · intro ra a' s' hg hm'
    exact hend ra a' s' hg (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  · refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact L.acc _ _ _ hacc.2.2.1
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end ConLecheX86.F2.Prove.F11.Iota.RuleReads

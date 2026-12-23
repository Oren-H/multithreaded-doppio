import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.KEnv

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable (W : KView) [XHost]

/-- **`env_find` called from a function in the knot form**. -/
theorem wpS_callEnvFind {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : envFindC.Meets 0 f)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat) (xc : SepProp)
    (nm : Handle)
    (hmem : P ⊢ KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ) (hφ : φ < 2 ^ 64)
    (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (φ' : Nat), φ' ≤ φ → ConLecheX86.Prove.F7.FindAns y.fe σ.store x.env nm (afterCall s s') →
      (afterCall s s').regs.rdi = s.regs.rdi → (afterCall s s').regs.r9 = s.regs.r9 →
      (afterCall s s').regs.r10 = s.regs.r10 → (afterCall s s').regs.r11 = s.regs.r11 →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ' xc s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := ConLecheX86.Prove.F7.rsp_sub8_toNat s.regs.rsp.toBitVec (by omega)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let fa : FindArgs := { st := σ.store, V := y.fe, img := x.img, e := x.env, n := nm, f := φ }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells y.S x.tv ∗ (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs) ∗
      (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗
      TowerCell y.S y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (envFindC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [envFindC, e14, e15, e14', e15', fa, KAt, KCells, KnotWords, FuelCell, ConLecheX86.Prove.Env.FuelCell,
      ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env from rfl]
    xent
  ·
    refine ⟨⟨hrep.1, hrep.2.2.1.1, hnm, ?_⟩, hφ⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [envFindC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨hφ', hh1⟩ := hh1
    obtain ⟨hans, hdi, h9, h10, h11⟩ := hres
    have hdi' : (afterCall s s').regs.rdi = s.regs.rdi := by
      rw [show (afterCall s s').regs.rdi = (afterCall s s').noMem.regs.rdi from rfl, hdi]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h9' : (afterCall s s').regs.r9 = s.regs.r9 := by
      rw [show (afterCall s s').regs.r9 = (afterCall s s').noMem.regs.r9 from rfl, h9]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h10' : (afterCall s s').regs.r10 = s.regs.r10 := by
      rw [show (afterCall s s').regs.r10 = (afterCall s s').noMem.regs.r10 from rfl, h10]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    have h11' : (afterCall s s').regs.r11 = s.regs.r11 := by
      rw [show (afterCall s s').regs.r11 = (afterCall s s').noMem.regs.r11 from rfl, h11]
      simp [callEntry, Reg64s.get64, Reg64s.set64]
    refine hret s' φ' hφ' hans hdi' h9' h10' h11' mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [fa, e14, e15, e14', e15', KAt, KCells, KnotWords, FuelCell, ConLecheX86.Prove.Env.FuelCell, ConLecheX86.F2.Prove.F7.KView.withEnv_envCells,
      Reg64s.get64]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env from rfl]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg (ConLecheX86.Prove.F7.any_absorb (ConLecheX86.Prove.F7.any_absorb (ConLecheX86.Prove.F7.any_absorb (ConLecheX86.Prove.F7.any_absorb (ConLecheX86.Prove.F7.any_absorb (ConLecheX86.Prove.F7.any_absorb (ConLecheX86.Prove.F7.any_absorb hm')))))))
  ·
    refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact hacc.2.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

/-- **`env_find_table` called from a function in the knot form**. -/
theorem wpS_callEnvFindTable {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64} {β : Type}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : envFindTableC.Meets 0 f)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (σ : RState) (φ : Nat) (xc : SepProp)
    (nm : Handle)
    (hmem : P ⊢ KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = nm) (hnm : ∃ v, σ.store.node? nm = some (.n v))
    (hrep : KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x σ)
    (hacc : KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B x)
    (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64)) (hlo8 : y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData), ConLecheX86.Prove.F7.TableAns y.fe σ.store x.env nm (afterCall s s') →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y x φ xc s.regs.rsp.toBitVec F)))
 :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub := ConLecheX86.Prove.F7.rsp_sub8_toNat s.regs.rsp.toBitVec (by omega)
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let fa : FindArgs := { st := σ.store, V := y.fe, img := x.img, e := x.env, n := nm }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = y.S := by rw [callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = y.B := by rw [callEntry_r15]; exact h15
  have e14' : (callEntry s 0).regs.r14.toBitVec = y.S := e14
  have e15' : (callEntry s 0).regs.r15.toBitVec = y.B := e15
  refine wpS_callR' htgt hc (x := fa)
    (F := (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells y.S x.tv ∗ (ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs) ∗
      (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells y.S y.B x.kept ∗ LimitCell y.S y.lim ∗
      FuelCell y.S φ ∗ TowerCell y.S y.e ∗ xc ∗ memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗ (envFindTableC.pre fa (callEntry s 0).noMem ∗ _)
    simp only [envFindTableC, e14, e15, e14', e15', fa, KAt, KCells, KnotWords, FuelCell, ConLecheX86.Prove.Env.FuelCell,
      ConLecheX86.F2.Prove.F7.KView.withEnv_envCells]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env from rfl]
    xent
  ·
    refine ⟨hrep.1, hrep.2.2.1.1, hnm, ?_⟩
    show (callEntry s 0).noMem.regs.rdi.toBitVec.toNat = nm
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    exact hrdi
  ·
    intro s' hres mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' hres mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [envFindTableC, fa, e14, e15, e14', e15', KAt, KCells, KnotWords, Reg64s.get64]
    rw [hsplit, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B x.env = ConLecheX86.Prove.Env.EnvCells y.S x.env from rfl]
    xent
  ·
    intro ra a' s' hg _
    exact hg.elim
  ·
    refine ⟨?_, ?_⟩
    · rw [e14, e15]; exact hacc.1
    · exact hacc.2.2.1
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end ConLecheX86.F2.Prove.F7

import ConLecheX86.F2.Prove.F7.IotaRecA2Model
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.Env.FactsBits
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F7.WhnfCoreBase
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.IotaRecA2Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Red ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec.Aux
open_if_ns ConLecheX86.Prove.F7.IotaRec.Aux
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.F2.Prove.F7

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-! ## Q1a. The arithmetic of the scan -/

/-! ## Q1b. The value the two reads leave, folded into `fld` -/

/-! ## Q1c. The fire offset: the test on it, the address it scales to, the low half it indexes -/

/-! ## Q1d. The stepping itself, on the real `InMem` -/

/-! ## Q2. Carving `IotaRec.Buf` out of the top of the free stack area, and giving it back -/

section ConLecheX86.Prove.F7.IotaRec.Buf
variable [XHost]

omit [XHost] in theorem rnd16_ge (m : Nat) : 4 * m ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 m := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
omit [XHost] in theorem rnd16_lt (m : Nat) : ConLecheX86.Prove.F7.IotaRec.rnd16 m < 4 * m + 16 := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
omit [XHost] in theorem rnd16_mod (m : Nat) : ConLecheX86.Prove.F7.IotaRec.rnd16 m % 16 = 0 := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega

/-- The byte count the text computes (`leaq 15(,%rcx,4), %rcx; andq $-16, %rcx`) is `rnd16 k`. -/
theorem rnd16_bv {k : Nat} (hk : 4 * k + 15 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 15#64) &&& (BitVec.ofInt 64 (-16)) = BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k) :=
  ConLecheX86.Prove.F7.WhnfCore.bufSz_bv hk hr

/-- **The free stack area with a buffer of `km` u32 cells carved off its top** (an EQUALITY). -/
theorem region_buf_eq {lo r : BitVec 64} {km : Nat} (h : lo.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 km ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      (∃∗ cs : List (BitVec 32), ⌜cs.length = km⌝ ∗
          BufCells (r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km)) cs) ∗
        (memRegion (r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km) + BitVec.ofNat 64 (4 * km)) (ConLecheX86.Prove.F7.IotaRec.rnd16 km - 4 * km) ∗
          memRegion lo ((r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km)).toNat - lo.toNat)) := by
  have hr := r.isLt
  have hge := rnd16_ge km
  rw [memRegion_split_below (n := ConLecheX86.Prove.F7.IotaRec.rnd16 km) h]
  have e1 : r.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 km - lo.toNat = (r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km)).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := lo.isLt; omega
  rw [e1]
  have e2 := memRegion_split (r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km)) (4 * km) (ConLecheX86.Prove.F7.IotaRec.rnd16 km - 4 * km) (by omega)
  rw [show 4 * km + (ConLecheX86.Prove.F7.IotaRec.rnd16 km - 4 * km) = ConLecheX86.Prove.F7.IotaRec.rnd16 km by omega] at e2
  rw [e2, sepConj_assoc, ConLecheX86.Prove.F7.WhnfCore.memRegion_words32 _ km (by omega)]
  rfl

/-- **Carving the buffer in a WP goal** (`subq %rcx, %rsp`: `c` is `rcx`, `r` the old `rsp`). -/
theorem wpS_bufCarve {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {lo r c : BitVec 64} {km : Nat}
    (h : lo.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 km ≤ r.toNat) (hc : c = BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km))
    (hP : P ⊢ memRegion lo (r.toNat - lo.toNat) ∗ F)
    (hw : ∀ cs : List (BitVec 32), cs.length = km →
      wpS p Q E s (SepProp.Satisfies ((ConLecheX86.Prove.F7.IotaRec.Buf (r - c) cs ∗
        memRegion lo ((r - c).toNat - lo.toNat)) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  subst hc
  have hm' := SepProp.Satisfies.mono hP hm
  rw [region_buf_eq (km := km) h, sepExists_sepConj, sepExists_sepConj] at hm'
  obtain ⟨hh, ⟨cs, hcs⟩, hk⟩ := hm'
  dsimp only at hcs
  rw [sepConj_assoc, sepConj_assoc, pure_sepConj] at hcs
  obtain ⟨hl, hcs⟩ := hcs
  refine hw cs hl m (SepProp.Satisfies.mono (P := BufCells (r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km)) cs ∗
    ((memRegion (r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km) + BitVec.ofNat 64 (4 * km)) (ConLecheX86.Prove.F7.IotaRec.rnd16 km - 4 * km) ∗
      memRegion lo ((r - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km)).toNat - lo.toNat)) ∗ F)) ?_ ⟨hh, hcs, hk⟩)
  unfold ConLecheX86.Prove.F7.IotaRec.Buf
  rw [hl]
  xent

/-- The WRITE access fact of the fresh buffer, from the knot's `StackArea`. -/
theorem buf_wr {lo r c : BitVec 64} {km : Nat} (harea : StackArea lo r)
    (hc : c = BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 km)) (h : lo.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 km ≤ r.toNat) :
    WrOK (r - c) (4 * km) := by
  have hge := rnd16_ge km
  have hr := r.isLt
  have hl := lo.isLt
  have h1 := harea.1
  have hsub : (r - c).toNat = r.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 km := by
    rw [hc, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine harea.2.2.within ?_
  rw [BitVec.toNat_sub, hsub]
  omega

end ConLecheX86.Prove.F7.IotaRec.Buf

/-! ## Q3. The `spine_fill` call: the memory entailment and the argument order -/

section Call
variable [XHost] (W : KView)

/-- The `harea` of a call at a stack pointer below the entry's (the `ParamLevels` idiom). -/
theorem call_harea {lo r0 r : BitVec 64} (harea : StackArea lo r0) (hlo : lo.toNat + 8 ≤ r.toNat)
    (hr : r.toNat ≤ r0.toNat) : StackArea lo (r - 8#64) := by
  have h1 := harea.below (n := r0.toNat - r.toNat + 8) (by have := harea.1; omega)
  have e : r0 - BitVec.ofNat 64 (r0.toNat - r.toNat + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := r0.isLt; have := r.isLt; omega
  rwa [e] at h1

end Call

/-! ## Q4. The give-up exit of `rmCX` -/

section GiveUp
variable [XHost]

theorem out_exhausted (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t st : MachineData)
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    Post W K n x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  unfold Post iotaRecC
  rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
  exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept hm

end GiveUp

end ConLecheX86.F2.Prove.F7.IotaRec.Aux

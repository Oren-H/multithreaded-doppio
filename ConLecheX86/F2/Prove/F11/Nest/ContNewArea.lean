import ConLecheX86.F2.Prove.F11.Nest.ContNewDefs
import ConLecheX86.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Nest.ContNew
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.ContNew

open_if_ns ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.Prove.F11.Nest.GrowGroup (words64_memRegion)

variable [XHost]

/-- **The 104-byte frame out of the stack area**: 72 slot bytes, then the four saved words, then the rest
(`ROForms.frame4` at `m = 72`; `ContKey.frame72` is the same at `m = 40`). -/
theorem frame104 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 104#64) 72 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 104#64).toNat - lo.toNat))))) :=
  frame4 (m := 72) (by lia)

variable (T : TierI)

/-- **The frame's slot bytes**: the eight words the function put in the slots, plus the eight bytes above them,
are the 72 bytes of the frame below the four saved words. -/
theorem slots_memRegion (x : IArgs T NKA) (b : BitVec 64) (M : Mid T) :
    Slots T x b M ⊢ memRegion b 72 := by
  have hw : (b ↦₆₄* [BitVec.ofNat 64 x.a.fuel, x.a.P, BitVec.ofNat 64 x.a.kb, BitVec.ofNat 64 x.a.cty,
      M.L, BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length), M.G, M.ah]) ⊢ memRegion b 64 :=
    words64_memRegion b _ (by simp)
  rw [Slots, msplit b (i := 64) (j := 8) rfl (by lia)]
  exact sepConj_mono hw (entails_refl _)

theorem ret_mem104 {m : DataMem} {r lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h104 : lo.toNat + 104 ≤ r.toNat)
    (hm : m ⊨ (r ↦₆₄ ra) ∗ ((r - 8#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 24#64) ↦₆₄ v3) ∗
      ((r - 32#64) ↦₆₄ v4) ∗ memRegion (r - 104#64) 72 ∗ memRegion lo ((r - 104#64).toNat - lo.toNat) ∗
      A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion r 8 ∗ ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame104 h104]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

/-- **`ret_mem104` in the frame's `b`-relative spelling** (`ContKey.ret_mem_b` is the 72/40 one): the cells
written at `b + 104 … b + 72` instead of `r … r - 32`. This is the spelling the block has at the `ret`, since
the stepper matches addresses syntactically and `r_done` respells the frame cells from the entry's
`t.regs.rsp - 32#64` to the instruction's own `s.regs.rbp.toBitVec + 72#64`. -/
theorem ret_mem104_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C D E R : SepProp}
    (h104 : lo.toNat + 104 ≤ (b + 104#64).toNat)
    (hm : m ⊨ ((b + 104#64) ↦₆₄ ra) ∗ ((b + 96#64) ↦₆₄ v1) ∗ ((b + 88#64) ↦₆₄ v2) ∗ ((b + 80#64) ↦₆₄ v3) ∗
      ((b + 72#64) ↦₆₄ v4) ∗ memRegion b 72 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion (b + 104#64) 8 ∗
      ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion lo ((b + 104#64).toNat - lo.toNat)) ∗ R) := by
  have e1 : b + 104#64 - 8#64 = b + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 104#64 - 16#64 = b + 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 104#64 - 24#64 = b + 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 104#64 - 32#64 = b + 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 104#64 - 104#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h := @ret_mem104 _ m (b + 104#64) lo ra v1 v2 v3 v4 A B C D E R h104
  rw [e1, e2, e3, e4, e5] at h
  exact h hm

/-- The `b`-relative form with the slots still held as the words the function wrote. **The one `r_done` wants**
at the `ret`: `b` is `s.regs.rbp.toBitVec`, `b + 104#64` the return cell. -/
theorem ret_mem104_b_slots {m : DataMem} {x : IArgs T NKA} {M : Mid T} {b ra v1 v2 v3 v4 : BitVec 64}
    {A B C D E R : SepProp} (h104 : x.lo.toNat + 104 ≤ (b + 104#64).toNat)
    (hm : m ⊨ ((b + 104#64) ↦₆₄ ra) ∗ ((b + 96#64) ↦₆₄ v1) ∗ ((b + 88#64) ↦₆₄ v2) ∗ ((b + 80#64) ↦₆₄ v3) ∗
      ((b + 72#64) ↦₆₄ v4) ∗ Slots T x b M ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ R) :
    m ⊨ memRegion (b + 104#64) 8 ∗
      ((A ∗ B ∗ C ∗ D ∗ E ∗ memRegion x.lo ((b + 104#64).toNat - x.lo.toNat)) ∗ R) :=
  ret_mem104_b h104 (SepProp.Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (slots_memRegion T x b M))))))) hm)

/-- The signature's `out` is just `nsOutR` once the room's bound is in hand (one of the five factors above). -/
theorem nkSig_out_eq (nd : Nat) (x : IArgs T NKA) (v : NestFieldKind × NestState) (st : MachineData)
    (rt' : BitVec 64) (hroom : NsRoomOK v.2 rt') :
    (nkSig nd).out x.a v st x.rt rt' = nsOutR x.a.C v.2 x.rt rt' := by
  show nsOutR x.a.C v.2 x.rt rt' ∗ ⌜NsRoomOK v.2 rt'⌝ = nsOutR x.a.C v.2 x.rt rt'
  rw [sepConj_comm, pure_sepConj_of_true hroom]

theorem words8_carved (b w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    ((b + 56#64) ↦₆₄ w7 ∗
        (((b + 16#64) ↦₆₄ w2 ∗ ((b ↦₆₄* [w0, w1]) ∗ (b + 24#64) ↦₆₄* [w3, w4, w5, w6])) ∗
          (b + 64#64) ↦₆₄* [])) ⊢
      (b ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  rw [show b + 8#64 + 8#64 = b + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 16#64 + 8#64 = b + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 24#64 + 8#64 = b + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 32#64 + 8#64 = b + 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 40#64 + 8#64 = b + 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 48#64 + 8#64 = b + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xent

/-- `words8_carved` at `Slots`' own eight words, with the eight bytes above them: the form `r_done` holds at the
`ret` entails the `Slots` that `ret_mem104_b_slots` asks for. -/
theorem slots_carved (x : IArgs T NKA) (b : BitVec 64) (M : Mid T) :
    ((b + 56#64) ↦₆₄ M.ah ∗
        (((b + 16#64) ↦₆₄ BitVec.ofNat 64 x.a.kb ∗
            ((b ↦₆₄* [BitVec.ofNat 64 x.a.fuel, x.a.P]) ∗
              (b + 24#64) ↦₆₄* [BitVec.ofNat 64 x.a.cty, M.L,
                BitVec.ofNat 64 (x.a.ctx.hiAt M.wp.length), M.G])) ∗
          (b + 64#64) ↦₆₄* [])) ∗ memRegion (b + 64#64) 8 ⊢ Slots T x b M := by
  rw [Slots]
  exact sepConj_mono (words8_carved b _ _ _ _ _ _ _ _) (entails_refl _)

end ConLecheX86.F2.Prove.F11.Nest.ContNew

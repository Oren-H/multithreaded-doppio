import ConLecheX86.F2.Prove.F11.Nest.ContCuts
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
import ConLecheX86.F2.Prove.F11.TierBridge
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## The pieces -/

/-- `j <u n` read as a comparison of numbers. -/
theorem ult_ofNatC (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem words32_snocC (a : BitVec 64) (vs : List (BitVec 32)) (v : BitVec 32) :
    X86WP.Heap.pointsToWords32 a (vs ++ [v]) =
      X86WP.Heap.pointsToWords32 a vs ∗ ((a + BitVec.ofNat 64 (4 * vs.length)) ↦₃₂ v) := by
  simp only [X86WP.Heap.WordList.words32_append, X86WP.Heap.pointsToWords32_cons,
    X86WP.Heap.pointsToWords32_nil, sepConj_emp]

/-- One element more of a list's prefix, the element written as `getD`. -/
theorem take_succ_getD {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (d : α) :
    l.take (i + 1) = l.take i ++ [l.getD i d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem le_round8C (a : Nat) : a ≤ round8 a := by unfold round8; omega

variable (T : TierI) [XHost]

/-! ## The region -/

set_option maxHeartbeats 8000000 in
/-- `ib_nest_cont__copy`. -/
theorem r_copy {k : Nat} (hk : XInfixAt contCode k) (nd : Nat) (hnd : 112 ≤ nd)
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) (K : BitVec 64) (m : Nat) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.copy g K m) := by
  xenter hk
  rename_i mc
  obtain ⟨⟨hsp, hbp, hbx, h14, h15, hdf, hkept⟩, hkin, h13, hdx, hcx, hmle, hok, hall, hfix⟩ := hpre
  have hnPc32 : g.nPc < 2 ^ 32 := hok.nPc32
  have hlen : g.nPc ≤ x.a.args.length := hok.len
  have hr8 : 24 + 4 * g.nPc ≤ round8 (24 + 4 * g.nPc) := le_round8C _
  have hrtK : x.rt.toNat ≤ K.toNat := hkin.1
  have hKtopE : K.toNat + round8 (24 + 4 * g.nPc) = g.rti.toNat := hkin.2
  have hKtop : K.toNat + round8 (24 + 4 * g.nPc) ≤ g.rti.toNat := Nat.le_of_eq hKtopE
  have hrtiL : g.rti.toNat ≤ x.rl.toNat := hok.room.le2
  have hrlLt : x.rl.toNat < 2 ^ 64 := x.rl.isLt
  have hKLt : K.toNat < 2 ^ 64 := K.isLt
  have hr8lt : round8 (24 + 4 * g.nPc) < 2 ^ 64 := by omega
  have hmaplen : (List.map (BitVec.ofNat 32) x.a.args).length = x.a.args.length := by
    simp only [List.length_map]
  have hKl : ∀ j, j ≤ g.nPc →
      List.map (BitVec.ofNat 32) (List.take j (List.take g.nPc x.a.args))
        = List.take j (List.map (BitVec.ofNat 32) x.a.args) := by
    intro j hj
    rw [List.take_take]
    first
      | rw [List.map_take]
      | rw [← List.take_map]
    congr 1
    omega
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 112) (by have := hfix.need; omega)
  have eslot : s.regs.rbp.toBitVec + 48#64
      = t.regs.rsp.toBitVec - BitVec.ofNat 64 112 + BitVec.ofNat 64 56 := by
    rw [hbp]; bv_omega
  have hslot : RdOK (s.regs.rbp.toBitVec + 48#64) 8 := by
    rw [eslot]; exact hsr.sub 56 8 (by omega)
  have e48 : t.regs.rsp.toBitVec - 104#64 + 48#64 = s.regs.rbp.toBitVec + 48#64 := by rw [hbp]
  have e8 : t.regs.rsp.toBitVec - 104#64 + 8#64 = t.regs.rsp.toBitVec - 96#64 := by bv_omega
  have e16 : t.regs.rsp.toBitVec - 104#64 + 16#64 = t.regs.rsp.toBitVec - 88#64 := by bv_omega
  have e24 : t.regs.rsp.toBitVec - 104#64 + 24#64 = t.regs.rsp.toBitVec - 80#64 := by bv_omega
  have e32 : t.regs.rsp.toBitVec - 104#64 + 32#64 = t.regs.rsp.toBitVec - 72#64 := by bv_omega
  have e40 : t.regs.rsp.toBitVec - 104#64 + 40#64 = t.regs.rsp.toBitVec - 64#64 := by bv_omega
  have e56 : t.regs.rsp.toBitVec - 104#64 + 56#64 = t.regs.rsp.toBitVec - 48#64 := by bv_omega
  simp only [BodyMem, Lent, ArgsOpen, Slots, Saved, KeyPart]
  rw [e48, ← hcx, ← h13]
  xrun hk
  rotate_left
  ·
    have hult : s.regs.rdx.toBitVec.ult (BitVec.ofNat 64 g.nPc) = true := by assumption
    have hmlt : mc < g.nPc := by
      rw [ult_ofNatC _ (show g.nPc < 2 ^ 64 by omega)] at hult
      simp only [decide_eq_true_eq] at hult
      omega
    have hrdxlt : s.regs.rdx.toBitVec.toNat < (List.map (BitVec.ofNat 32) x.a.args).length := by omega
    have e4 : s.regs.rdx.toBitVec * 4#64 = BitVec.ofNat 64 (4 * mc) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hdx]
      omega
    have hload : RdOK (s.regs.rcx.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 := by
      rw [hcx, e4]
      exact (hok.args.2.2.2).sub (4 * mc) 4 (by omega)
    xrun hk
    have eKa : s.regs.r13.toBitVec + 24#64 + BitVec.ofNat 64 (4 * mc)
        = s.regs.r13.toBitVec + s.regs.rdx.toBitVec * 4#64 + 24#64 := by
      rw [e4]
      first
        | bv_omega
        | rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 24#64]
    have eKb : s.regs.r13.toBitVec + 24#64 + BitVec.ofNat 64 (4 * (mc + 1))
        = s.regs.r13.toBitVec + s.regs.rdx.toBitVec * 4#64 + 28#64 := by
      rw [e4]
      first
        | bv_omega
        | (apply BitVec.eq_of_toNat_eq
           simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
           omega)
    have hsplit : memRegion (s.regs.r13.toBitVec + s.regs.rdx.toBitVec * 4#64 + 24#64)
          (round8 (24 + 4 * g.nPc) - 24 - 4 * mc) =
        memRegion (s.regs.r13.toBitVec + s.regs.rdx.toBitVec * 4#64 + 24#64) 4 ∗
          memRegion (s.regs.r13.toBitVec + s.regs.rdx.toBitVec * 4#64 + 24#64 + BitVec.ofNat 64 4)
            (round8 (24 + 4 * g.nPc) - 24 - 4 * mc - 4) := by
      rw [← memRegion_split _ 4 _ (by omega)]
      congr 1
      omega
    have hkwr : WrOK (s.regs.r13.toBitVec + s.regs.rdx.toBitVec * 4#64 + 24#64) 4 := by
      rw [h13, e4]
      refine (hfix.racc.2.2.2).within ?_
      have hea : (K + BitVec.ofNat 64 (4 * mc) + 24#64).toNat = K.toNat + 4 * mc + 24 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      simp only [BitVec.toNat_sub, hea]
      omega
    rw [eKa, hsplit]
    xrun hk
    xcut (.copy g K (mc + 1))
    · refine ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, hkin, h13, ?_, hcx,
        by omega, hok, hall, hfix⟩
      show (s.regs.rdx.toBitVec + 1#64).toNat = mc + 1
      rw [BitVec.toNat_add, hdx]
      simp only [BitVec.toNat_ofNat]
      omega
    · have hsnoc : List.map (BitVec.ofNat 32) (List.take (mc + 1) (List.take g.nPc x.a.args))
          = List.map (BitVec.ofNat 32) (List.take mc (List.take g.nPc x.a.args))
            ++ [(List.map (BitVec.ofNat 32) x.a.args).getD s.regs.rdx.toBitVec.toNat 0#32] := by
        rw [hKl (mc + 1) (by omega), hKl mc (by omega), hdx,
          take_succ_getD _ mc (by omega) 0#32]
      have hlenT :
          (List.map (BitVec.ofNat 32) (List.take mc (List.take g.nPc x.a.args))).length = mc := by
        rw [hKl mc (by omega), List.length_take]
        omega
      have hN : round8 (24 + 4 * g.nPc) - 24 - 4 * (mc + 1)
          = round8 (24 + 4 * g.nPc) - 24 - 4 * mc - 4 := by omega
      simp only [BodyMem, Lent, ArgsOpen, Slots, Saved, KeyPart, memRegion_zero, emp_sepConj]
      rw [e48, e8, e16, e24, e32, e40, e56, ← hcx, ← h13, hsnoc, words32_snocC, hlenT, eKa, hN, eKb]
      xsep hm
    · omega
  ·
    have hge : s.regs.rdx.toBitVec.ult (BitVec.ofNat 64 g.nPc) = false := by assumption
    have hmeq : mc = g.nPc := by
      rw [ult_ofNatC _ (show g.nPc < 2 ^ 64 by omega)] at hge
      simp only [decide_eq_false_iff_not] at hge
      omega
    subst hmeq
    xcut (.inst g K)
    · exact ⟨⟨hsp, hbp, hbx, h14, h15, by first | rfl | exact hdf, hkept⟩, hkin, h13, hok, hall,
        hfix⟩
    · simp only [BodyMem, Lent, ArgsOpen, Slots, Saved, KeyPart, memRegion_zero, emp_sepConj]
      rw [e48, e8, e16, e24, e32, e40, e56, ← hcx, ← h13]
      xsep hm
    · omega

end ConLecheX86.F2.Prove.F11.Nest.Cont

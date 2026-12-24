import ConLecheX86.F2.Prove.F9.PinsC.NatShapeFound
import ConLecheX86.F2.Prove.F9.PinsC.NatShapeOvl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (stack_split frame32 wpS_open1 giveUpAt_of)

namespace ConLecheX86.F2.Prove.F9.PinsC.NatShape
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : QArgs T NSArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T x R ra t).Region ((natShapeC T).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  rw [args_eq] at hargs
  rw [acc_eq] at hacc
  obtain ⟨h14, h15, ⟨hdi, ⟨v, hnv⟩, hsi, hkd, hdx, ht32, hcx, hlp⟩, hrep, hroom⟩ := hargs
  obtain ⟨⟨hsacc, htacc, heacc, hhacc, hwacc⟩, -, harea⟩ := hacc
  have hroom32 : x.x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := hroom
  have harea' : StackArea x.x.lo s.regs.rsp.toBitVec := harea
  have harea32 : StackArea x.x.lo (s.regs.rsp.toBitVec - 24#64 - 8) := by
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact harea'.below hroom32
  have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8) := harea32.guard (by have := harea32.1; lia)
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 32) hroom32
  rw [pre_eq, ← hsp, stack_split hroom32, frame32]
  simp only [QCells]
  rw [← h14, ← h15]
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  xrun hk
  xcallHe hef with (⟨x.x.st, x.x.V, x.x.img, x.x.e, x.a.n, 0, x.x.f⟩ : ConLecheX86.F2.Prove.Env.FindArgs) (frame := F)
  case hd => lia
  case hmem =>
    simp only [ef_pre_eq, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨⟨hrep.img, hrep.env, ⟨v, hnv⟩, hdi⟩, hrep.fuel⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]; exact ⟨hsacc, heacc⟩
  case hstk => exact hstk0
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [ConLecheX86.F2.Prove.Env.envFindC, afterCall, MachineData.noMem] at hres1
    simp only [ConLecheX86.F2.Prove.Env.envFindC]
    refine wpS_open1 (fun f' hf' => ?_)
    simp only [callEntry, Reg64s.get64, Reg64s.set64, MachineData.noMem, memRegion_zero, EnvCells]
    obtain ⟨hres, hdi1, h91, h101, h111⟩ := hres1
    cases hfv : EnvV.findV x.x.st x.x.V x.a.n with
    | none =>
      rw [hfv] at hres
      obtain ⟨hax, hdx1⟩ := hres
      xrun hk
      all_goals xcut .out
      all_goals first
        | exact out_obl hsp hsaved hf' hm
        | decide
        | (refine out_pre_of (b := false) hsp (by exact rfl) (by exact rfl) (by exact hsaved.2.1) (by exact h14')
              (by exact h15') (by exact hkept) ?_ (by exact rfl) h14 h15 h14' h15' hroom32 hrep hsr
           unfold natShapeM; rw [hfv])
    | some c =>
      rw [hfv] at hres
      obtain ⟨o, ⟨hax, hdx1, hc⟩ | ⟨hax, hdx1, hc⟩⟩ := hres
      · exact found_env hk hsp hsaved hdf hkept hal h14 h15 hdi hnv hsi hkd hdx ht32 hcx hlp hrep hsacc htacc heacc hhacc hwacc.1
          hroom32 harea' hsr hsw h14' h15' hf' hfv hax hdx1 hc
      · exact found_ovl hk hsp hsaved hdf hkept hal h14 h15 hdi hnv hsi hkd hdx ht32 hcx hlp hrep hsacc htacc heacc hhacc hwacc.1
          hroom32 harea' hsr hsw h14' h15' hf' hfv hax hdx1 hc

set_option maxHeartbeats 4000000 in
/-- The region of `nat_shape__out`: the three pops and the return. -/
theorem r_out {k : Nat} (hk : XInfixAt code k) (T : Tables2) (x : QArgs T NSArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts T x R ra t).Region ((natShapeC T).Outcome 0 x R ra t) .out := by
  xenter hk
  obtain ⟨hrsp, hdf, hbp, h14', h15', hkept, hrax, h14, h15, hroom, hrep, hsr⟩ := hpre
  have r0 : RdOK s.regs.rsp.toBitVec 8 :=
    rd_off (off := 8) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  have r8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 :=
    rd_off (off := 16) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  have r16 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 :=
    rd_off (off := 24) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  have r24 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 :=
    rd_off (off := 32) hsr (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by decide) (by decide)
  refine wpS_out hrsp (fun f' hf' => ?_)
  unfold OutMemS
  xrun hk
  xend
  exact ns_ret (s := t) rfl h14 h15 hroom hf' hrep (by dsimp only; rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by exact hdf)
    (by exact ⟨rfl, hbp, rfl, rfl, h14', h15'⟩) (by exact hkept) rfl (by exact hrax) (out_back (f' := f') hrsp hm)

/-- `nat_shape` (the code above) meets `natShapeC T`, for every `T`, given that `env_find` meets `envFindC`. -/
theorem natShape_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables2)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    (natShapeC T).Meets 0 (Kraken.Labels.label! "nat_shape") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label (fun | .entry => r_entry hk T hef x R ra t | .out => r_out hk T x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.F9.PinsC.NatShape

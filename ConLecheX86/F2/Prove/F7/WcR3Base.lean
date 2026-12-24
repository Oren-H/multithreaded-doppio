import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Hand.Prove.F7.WcFill
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.Hand.Prove.Env.FindInline

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7.WhnfCore.R3Aux
open ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

/-- A measure `φ' * 2 ^ 66 + r` with `φ' ≤ φ` and `r ≤ 2 ^ 65` is below any `n0` above `φ * 2 ^ 66 + 2 ^ 65`. -/
theorem app_k_meas {φ φ' r n0 : Nat} (hφ : φ' ≤ φ) (hr : r ≤ 2 ^ 65) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) :
    φ' * 2 ^ 66 + r < n0 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hφ) hr) hn0

/-- `Com` at a state whose frame registers and direction flag are those of a state where it holds. -/
theorem com_walk {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle}
    {s : MachineData} (hc : Com W K n f y t σ x φ P sp rest s) {s' : MachineData}
    (hsp : s'.regs.rsp = s.regs.rsp) (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) :
    Com W K n f y t σ x φ P sp rest s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, c1, c2, c3, c4, c5, c6, c7, c8,
    c9, c10, c11⟩ := hc
  exact ⟨a1, a2, a3, a4, a5, a6, a7, by rw [hsp]; exact b1, by rw [hbp]; exact b2, by rw [h12]; exact b3,
    by rw [h14]; exact b4, by rw [h15]; exact b5, by rw [hdf]; exact b6, b7, b8, b9, b10, b11, c1, c2, c3, c4, c5, c6,
    c7, c8, c9, c10, c11⟩

def AppEf (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ : Nat) (P : List Handle) (cur : Handle) (n0 : Nat)
    (l : Loc) (s : MachineData) (kk hh : Nat) (cn : Handle) : Prop :=
  ∀ (s2 : MachineData) (φ' : Nat) (ci : CInfoH), φ' ≤ φ → y.fe.findV σ.store cn = some ci →
    CRecAt x.env ci s2.regs.rax.toBitVec s2.regs.rdx.toBitVec →
    s2.regs.rbx = UInt64.ofBitVec (BitVec.ofNat 64 cur) → s2.regs.rsp = UInt64.ofBitVec (pk t P) →
    s2.regs.rbp = UInt64.ofBitVec (fb t) → s2.regs.r12 = s.regs.r12 → s2.regs.r13 = s.regs.r13 →
    s2.regs.r14 = UInt64.ofBitVec y.S → s2.regs.r15 = UInt64.ofBitVec y.B → s2.df = false →
    ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ef_a_k") s2
      (SepProp.Satisfies (KAt (KView.withEnv W) y x φ' emp (pk t P)
        (Fr L.r ra t y.a.d y.a.f { l with w16 := BitVec.ofNat 64 kk, w32 := BitVec.ofNat 64 hh } P ∗ R)))

end ConLecheX86.F2.Prove.F7.WhnfCore

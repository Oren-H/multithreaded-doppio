import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Model2.U5
import ConLecheX86.M3a.Asks

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (RangeA HHN resH fuelTop)

namespace ConLecheX86.F2.Prove.F7

noncomputable section

section Doors

variable [XHost] (V : KView)

def asksRangeK (nd : Nat) : Contract (KArgs V RangeA) :=
  rmC V { regs := RangeA.regs, res := resH, xcells := RangeA.xcells, xacc := RangeA.xacc, need := nd }
    (fun x _ _ => asks (Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d)) fuelTop

def asksRangeCK (nd : Nat) : Contract (KArgs V RangeA) :=
  rmC V { regs := RangeA.regsC, res := resH, xcells := RangeA.xcells, xacc := RangeA.xacc, need := nd }
    (fun x _ _ => do
      let st ← get
      asksIf (deepT st.store x.e) (Red.instRevRangeF2 x.e x.args 0 x.cs.length x.d)) fuelTop

def asksInst1K (nd : Nat) : Contract (KArgs V HHN) :=
  rmC V { regs := HHN.regs, res := resH, need := nd } (fun x _ _ => asks (Red.inst1F2 x.e x.v x.d)) fuelTop

def asksConstValK : Contract (KArgs V ConLecheX86.Prove.F5c.CK) :=
  rmC V { regs := ConLecheX86.Prove.F5c.CK.regs, res := resH, need := 80 }
    (fun x fe _ => asks (constValAtFH fe (M3c.constValMissHF2 fe) x.k)) fuelTop

end Doors

end

theorem askBetaHF2_run (e t : Handle) (args : Array Handle) (s i : Nat) (σ : RState) :
    askBetaHF2 e t args s i σ = (Red.instRevRangeF2 t args s i) (if σ.store.lbr e != 0 || deepT σ.store t then σ.asked else σ) := asksIf_run _ _ σ

theorem askBeta_open {e t r : Handle} {args : Array Handle} {i : Nat} {σ σ' : RState} (h0 : σ.store.lbr e ≠ 0)
    (h : asks (Red.instRevRangeF2 t args 0 i 0) σ = .ok (r, σ')) : askBetaHF2 e t args 0 i σ = .ok (r, σ') := by
  rw [askBetaHF2_run, bne_iff_ne.mpr h0]
  exact h

theorem askBeta_shut {e t r : Handle} {args : Array Handle} {i : Nat} {σ σ' : RState} (h0 : σ.store.lbr e = 0)
    (h : (do let st ← get; asksIf (deepT st.store t) (Red.instRevRangeF2 t args 0 i 0) : RM Handle) σ = .ok (r, σ')) :
    askBetaHF2 e t args 0 i σ = .ok (r, σ') := by
  rw [askBetaHF2_run, h0]
  have h' : asksIf (deepT σ.store t) (Red.instRevRangeF2 t args 0 i 0) σ = .ok (r, σ') := h
  rw [asksIf_run] at h'
  simpa using h'

theorem askConst_hit {fe : EnvV} {h v : Handle} {σ : RState} (hv : σ.constVal.get? h = some v) : M3c.askConstValHF2 fe h σ = .ok (v, σ) := by
  have hp : probeConstVal h σ = .ok (some v, σ) := by show Except.ok (σ.constVal.get? h, σ) = _; rw [hv]
  unfold M3c.askConstValHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  exact ⟨_, σ, hp, rfl⟩

theorem askConst_miss {fe : EnvV} {h v : Handle} {σ σ' : RState} (hv : σ.constVal.get? h = none)
    (hm : asks (constValAtFH fe (M3c.constValMissHF2 fe) h) σ = .ok (v, σ')) : M3c.askConstValHF2 fe h σ = .ok (v, σ') := by
  have hp : probeConstVal h σ = .ok (none, σ) := by show Except.ok (σ.constVal.get? h, σ) = _; rw [hv]
  unfold M3c.askConstValHF2
  rw [ConLecheX86.Link.RM.bind_ok]
  exact ⟨_, σ, hp, hm⟩

end ConLecheX86.F2.Prove.F7

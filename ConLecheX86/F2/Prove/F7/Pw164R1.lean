import ConLecheX86.F2.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.F7.Pw164Facts
import ConLecheX86.Prove.F7.Pw164Base
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.PropPwLsubSpec
import ConLecheX86.F2.Prove.F7.PropPwM
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F7.PropPw

namespace ConLecheX86.F2.Prove.F7.Pw164
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Pw164

open_if_ns ConLecheX86.F2.Prove.F7

variable [XHost] (W : KView)

set_option maxHeartbeats 1000000

/-- The return cell may be read and written at the hot path's stack pointer. -/
theorem ret_cell {lo r r' : BitVec 64} (harea : StackArea lo r) (hsp : r' = r) :
    X86WP.RdOK r' 8 ∧ X86WP.WrOK r' 8 := by
  obtain ⟨h1, h2⟩ := harea.guard (slack := 0) (by have := harea.1; omega)
  subst hsp
  constructor
  · simpa using h1
  · simpa using h2

/-- **`prop_pw__ret0`**: `rax := 0` and return, where the model answers `none` (`pwCode none = 0`). -/
theorem r_ret0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.ret0 φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩, hres⟩ := hpre
  obtain ⟨hsr, hsw⟩ := ret_cell (r' := s.regs.rsp.toBitVec) harea (by rw [hsp])
  simp only [HotMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← hsp]
  xrun hk
  xend
  refine pw_ret W none φc ?_ (by first | rfl | exact hdf) (by first | exact hsaved | assumption)
    (by first | exact hkept | assumption) hres (by first | rfl | simp) hrep hφc hm ?_
  · rw [← hsp]
  · simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← hsp]
    xent

/-- **`prop_pw__ret1`**: `rax := 1` and return, where the model answers `some never`
(`pwCode (some never) = 1`). -/
theorem r_ret1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.ret1 φc) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩, hres⟩ := hpre
  obtain ⟨hsr, hsw⟩ := ret_cell (r' := s.regs.rsp.toBitVec) harea (by rw [hsp])
  simp only [HotMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← hsp]
  xrun hk
  xend
  refine pw_ret W (some .never) φc ?_ (by first | rfl | exact hdf) (by first | exact hsaved | assumption)
    (by first | exact hkept | assumption) hres (by first | rfl | simp) hrep hφc hm ?_
  · rw [← hsp]
  · simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← hsp]
    xent

/-- **`prop_pw__r0`**: `rax := 0` and on to `prop_pw__out` with the key in `r8`, where the model answers `none`
at the call's state (`pwCode none = 0`). -/
theorem r_r0 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.r0 φc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩, hres⟩, hkey⟩ := hpre
  simp only [HotMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  xrun hk
  xcut (.out none x.σ φc)
  · exact ⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
      by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, Store.Ext.refl _, hφc,
      hres, by first | rfl | simp [pwCode], hkey⟩
  · refine ⟨x.x, ⟨hrep, hacc, KGeom.refl _, fun _ _ _ => rfl⟩, ?_⟩
    refine SepProp.Satisfies.mono ?_ (by assumption)
    simp only [OutMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent

/-- **`prop_pw__r1`**: `rax := 1` and on to `prop_pw__out` (the next label) with the key in `r8`, where the
model answers `some never` at the call's state (`pwCode (some never) = 1`). -/
theorem r_r1 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.PropPw.code k) (nd : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HE) (R : SepProp) (ra : Int64) (t : MachineData) (φc : Nat) :
    (cuts W nd x t R ra).Region ((propPwC W nd).Outcome 0 x R ra t) (.r1 φc) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hdf, hkept, hsaved, h14, h15, hal, hneed, harea, hlim, hφt, hrep, hacc, hφc⟩, hres⟩, hkey⟩ := hpre
  simp only [HotMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  xrun hk
  xcut (.out (some .never) x.σ φc)
  · exact ⟨hsp, by first | rfl | exact hdf, by first | exact hkept | assumption,
      by first | exact hsaved | assumption, h14, h15, hal, hneed, harea, hlim, hφt, hrep, Store.Ext.refl _, hφc,
      hres, by first | rfl | simp [pwCode] | decide, hkey⟩
  · refine ⟨x.x, ⟨hrep, hacc, KGeom.refl _, fun _ _ _ => rfl⟩, ?_⟩
    refine SepProp.Satisfies.mono ?_ (by assumption)
    simp only [OutMem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    xent

end ConLecheX86.F2.Prove.F7.Pw164

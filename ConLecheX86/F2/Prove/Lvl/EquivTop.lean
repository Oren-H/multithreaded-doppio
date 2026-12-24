import ConLecheX86.F2.Prove.Lvl.Equiv
import ConLecheX86.F2.Prove.Lvl.EquivSplit
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Lvl.EquivN
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC hiding LsRel lput LGrow LKeep LArgs LCells LPost lvC
open ConLecheX86.Prove.Lvl.EquivN
open ConLecheX86.F2.Prove.Lvl.LvlC ConLecheX86.F2.Prove.Lvl.EquivN ConLecheX86.F2.Prove.Lvl.EquivRun

set_option linter.unusedSimpArgs false

namespace ConLecheX86.F2.Prove.Lvl.Equiv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The put region.** At `lvl_equiv__put`: `edx` holds the verdict `b`, `ebx` and `ebp` the two handles of the
call; `leqv_put` writes the row and the frame is unwound. -/
theorem r_put {k : Nat} (hk : XInfixAt eqvCode k) {V : Tables2}
    (hput : leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put"))
    (x : TArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ' : RState) (img' : StoreImg2) (vi' : V.Img) (b : Bool) :
    (ecuts V x R ra t).Region ((equivNC V).Outcome 0 x R ra t) (.put σ' img' vi' b) := by
  xenter hk
  generalize hO : (equivNC V).Outcome 0 x R ra t = O
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx, hbp, hdx, hrun, hlp, hfix⟩ := hpre
  obtain ⟨hdok, hrel, hu1, hu32, hv32, hrd4, htw, hneed, hal16, hstk48⟩ := hfix
  obtain ⟨hr48, hw48⟩ := hstk48
  rw [hsp, show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    at hr48 hw48
  have hstk8 : StackAt 0 (s.regs.rsp.toBitVec - 8#64) :=
    ⟨hr48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hw48.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  have hrd40 : RdOK (s.regs.rsp.toBitVec + 40#64) 8 :=
    hr48.within (by
      rw [show s.regs.rsp.toBitVec + 40#64 - (s.regs.rsp.toBitVec - 8#64) = 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      decide)
  have hrd8 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 :=
    hr48.within (by
      rw [show s.regs.rsp.toBitVec + 8#64 - (s.regs.rsp.toBitVec - 8#64) = 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      decide)
  have halc : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    have h := hal16
    rw [hsp] at h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hzb : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec) = t.regs.rdi.toBitVec := by
    rw [hbx]; exact zext_eq hu32
  have hzp : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) = t.regs.rsi.toBitVec := by
    rw [hbp]; exact zext_eq hv32
  have hbmod : s.regs.rdx.toBitVec.toNat % 2 = b.toNat := by
    have hb : b.toNat < 2 := by cases b <;> decide
    rw [hdx]; lia
  xrun hk
  xcallHe hput with
    (⟨x.tab, t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat, b⟩ : ConLecheX86.Prove.Kept.LPArgs)
    (frame := Fp)
  case hd => decide
  case hmem =>
    simp only [leqvPutC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, h14]
    xent
  case hal => exact halc
  case hdf => exact hdf
  case hargs =>
    simp only [leqvPutC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨?_, ?_, hu32, hv32, ?_, hdok⟩
    · rw [hzb]
    · rw [hzp]
    · exact hbmod
  case hacc =>
    simp only [leqvPutC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14]
    exact ⟨hrd4, htw⟩
  case hstk => exact hstk8
  case hend =>
    intro ra' a' s' hends
    exact hends.elim
  case hret =>
    intro s' hres
    simp only [leqvPutC, afterCall, MachineData.noMem, callEntry, Reg64s.get64, Reg64s.set64] at hres
    xrun hk
    xend
    all_goals try (first | exact hrd40 | exact hrd8)
    rw [← hO]
    refine eqv_out (o := some b) (σ' := σ'.putEqv (t.regs.rdi.toBitVec.toNat, t.regs.rsi.toBitVec.toNat) b)
      (img' := img') (vi' := vi')
      (tab' := leqvPut x.tab t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat b)
      ?_ ?_ ?_ ?_ hrun ?_ (LPostT.of_put (h14 ▸ hlp) hrel hdok hu1 hu32 hv32 b) ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    · exact hkept
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = ocode (some b)
      have hb : b.toNat < 2 := by cases b <;> decide
      simp only [BitVec.toNat_setWidth]
      rw [hdx]
      cases b <;> simp [ocode]
    · show m ⊨ _
      simp only [leqvPutC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
      rw [h14] at hm
      simp only [LCells, TCells] at hm ⊢
      rw [hsp, split48 (lo := x.lo) (T := s.regs.rsp.toBitVec + 40#64) (by rw [← hsp]; lia),
        show s.regs.rsp.toBitVec + 40#64 - 8#64 = s.regs.rsp.toBitVec + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 40#64 - 16#64 = s.regs.rsp.toBitVec + 24#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 40#64 - 24#64 = s.regs.rsp.toBitVec + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 40#64 - 32#64 = s.regs.rsp.toBitVec + 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 40#64 - 40#64 = s.regs.rsp.toBitVec from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 40#64 - 48#64 = s.regs.rsp.toBitVec - 8#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm

/-- **`lvl_equiv` meets its native contract**, relative to the four callees' contracts. -/
theorem eqv_meets_code {k : Nat} (hk : XInfixAt eqvCode k) (V : Tables2)
    (hget : leqvGetC.Meets 0 (Kraken.Labels.label! "leqv_get"))
    (hput : leqvPutC.Meets 0 (Kraken.Labels.label! "leqv_put"))
    (hsimp : (SimpRoom.simpRC V).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hform : FormC.LvlFormC)
    (hsplit : (ConLecheX86.F2.Prove.Lvl.LvlC.splitC V).Meets 0 (Kraken.Labels.label! "lvl_leq_split")) :
    (equivNC V).Meets 0 (Kraken.Labels.label! "lvl_equiv") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (ecuts V x R ra t).runs_label
    (fun
      | .entry => eqv_entry hk hget hsimp hform x R ra t
      | .split σ₁ σ₂ img₂ vi₂ u' v' => r_split hk hsplit x R ra t σ₁ σ₂ img₂ vi₂ u' v'
      | .put σ' img' vi' b => r_put hk hput x R ra t σ' img' vi' b) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk, rfl, rfl⟩ hmem

end ConLecheX86.F2.Prove.Lvl.Equiv

/-! Axiom print of the routine theorem, guarded. -/
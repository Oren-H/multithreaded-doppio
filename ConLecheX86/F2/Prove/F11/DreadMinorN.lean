import ConLecheX86.F2.Prove.F11.DreadMinorE
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2 ArenaOK2 pack HotCells StoreCells2 FieldsOK2)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s ihWords SlotFits)

namespace ConLecheX86.F2.Prove.F11.Dread.MinorP
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor (code)

variable (T : TierI) [XHost]

/-- `ibC.out_ret` at `ib_class_read_minor`'s contract. -/
theorem out_ret_m {nd : Nat} {a : IArgs T MinorArgs} {F : SepProp} {ra : Int64} {t st : MachineData}
    (v : Option ClassSlot) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : @classReadMinorF2 RState T.I a.a.nP (posOf a.a.ms) a.a.d a.a.dom a.σ = .ok (v, σ') ∧
      st.regs.rax.toBitVec.toNat = (if v.isSome then 1 else 0) ∧ KRep T.V a.fe x' σ' ∧
      IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧
      IbRoomOK a.rb rt' a.rl)
    (hm : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ (a.a.mp ↦₃₂ᵣ* a.a.ms) ∗
        minorOut a.a.out v a.rt rt' ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ F)) :
    (minorC T nd).Outcome 0 a F ra t ⟨st, ra⟩ :=
  ConLecheX86.F2.Prove.F11.ibC.out_ret T (sig := minorSig nd) (m := fun x _ => @classReadMinorF2 RState T.I x.nP (posOf x.ms) x.d x.dom)
    v σ' x' φ' rt' hrsp hdf hsaved hkept hres hm

/-- `none`: the room's top back to the entry's (the word at `0(%rsp)`), `eax` = 0, on to the return. -/
theorem r_none {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (top : BitVec 64) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.none σ' x' φ' top) := by
  xenter hk
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hcrm, hrep, hgeo, hka', hext, hφ', hext_pk, hle, hroom'⟩ := hpre
  obtain ⟨⟨h14, h15, -, -, -, -, hneed, hroom⟩, -⟩ := id hA
  obtain ⟨-, hra, -, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by lia)
  have hS : s.regs.r14.toBitVec = a.S := by rw [e14]; exact h14
  have hIb : WrOK (s.regs.r14.toBitVec + 944#64) 8 := hS ▸ hra.2.1
  delta MemN Frm
  simp only [IbRoom]
  rw [← hS]
  xrun hk
  xcut (.ret none σ' x' φ' a.rt)
  · exact ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, rfl, hcrm, hrep, hgeo, hka', hext, hφ', hext_pk, Nat.le_refl _,
      hroom⟩
  · delta MemR Frm; xnormt
    simp only [minorOut, IbRoom, Nat.sub_self, memRegion_zero, sepConj_emp]
    rw [← junk_join (c := a.rl) hle hroom'.le2, ← hS]
    xsep hm
  · show Rk T (.ret none σ' x' φ' a.rt) < Rk T (.none σ' x' φ' top)
    simp only [Rk]; lia

/-- The return: the frame popped, `ret`; the outcome `ibC.out_ret`. -/
theorem r_ret {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd) (a : IArgs T MinorArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Option ClassSlot) (σ' : RState) (x' : KImg T.V)
    (φ' : Nat) (rt' : BitVec 64) :
    (cuts T nd a R ra t).Region ((minorC T nd).Outcome 0 a R ra t) (.ret v σ' x' φ' rt') := by
  xenter hk
  obtain ⟨⟨htsp, hdf, hkept, e14, e15, hal, hA, hC⟩, hrax, hcrm, hrep, hgeo, hka', hext, hφ', hext_pk, hle, hroom'⟩ :=
    hpre
  obtain ⟨⟨h14, h15, -, -, -, -, hneed, -⟩, -⟩ := id hA
  obtain ⟨-, -, -, harea⟩ := id hC
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hsN := sN htsp hneed' (by lia)
  obtain ⟨hfr, hfw⟩ := frame_acc htsp harea (by lia)
  have hlo : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hb : s.regs.rsp.toBitVec.toNat + 88 < 2 ^ 64 := by have := t.regs.rsp.toBitVec.isLt; lia
  delta MemR Frm
  xrun hk
  xend
  refine out_ret_m T v σ' x' φ' rt' ?_ hdf ⟨rfl, rfl, rfl, rfl, e14, e15⟩ hkept
    ⟨hcrm, hrax, hrep, hgeo, hka', hext, hφ', hext_pk, hle, hroom'⟩ ?_
  · show s.regs.rsp.toBitVec + 96#64 = _
    rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [htsp, frameUp11 hlo hb]
    xsep hm

end ConLecheX86.F2.Prove.F11.Dread.MinorP

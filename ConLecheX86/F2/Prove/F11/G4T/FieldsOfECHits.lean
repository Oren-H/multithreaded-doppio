import ConLecheX86.F2.Prove.F11.G4T.FieldsOfHits
import ConLecheX86.F2.Prove.F11.G4T.FieldsOfEC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.FieldsOfHits
import ConLecheX86.Prove.F11.G4T.FieldsOf
import ConLecheX86.Prove.F11.Nest.EForm

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.FieldsOf.EC
open_if_ns ConLecheX86.Prove.F11.G4T.FieldsOf.EC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.FieldsOf

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T.FieldsOf
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassFieldsOf (code code_eq_text)
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.viewFVarTy_apply ExprOpsAux.tagV)

section RegionsE

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
/-- **Region `hits`**: one ih pair scanned (back to `hits` at `j + 1`), or every pair scanned. -/
theorem r_hitsE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 96 ≤ nd)
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (h : H T) (j : Nat) :
    (cuts T nd a R ra t).Region ((fieldsOfE T nd).Outcome 0 a R ra t) (.hits g h j) := by
  xenter hk
  obtain ⟨hlr, hhr⟩ := hpre
  have hlr0 := hlr
  have hhr0 := hhr
  obtain ⟨hbase, hi, hksl, hks, hbx, h12, hpfx, hrep, hgeo, hext, hφ, hext_pk, hroom, htop⟩ := hlr
  obtain ⟨hiF, h13, hfw, hocc, hrepH, hgeoH, hextH, hφH, hextH_pk, hlw, hbp, hj, hsi, hcx, h8, h9⟩ := hhr
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrpA, hrmw, hih, hrfv, hrl, hf32⟩ :=
    id hbase
  obtain ⟨-, -, ⟨-, -, -, -, -, hhl, hshk, hms, hnf, hni, hq, hlive⟩, -, -, -, -, -⟩ := id hargs
  have hni' : nI T a < 2 ^ 32 := hni
  have hnf' : nF T a < 2 ^ 32 := hnf
  have hi32 : g.i < 2 ^ 32 := by have : g.i < nF T a := hiF; omega
  simp only [loopMem, frameM, ro] at hmem ⊢
  xrun hk
  case h.hf =>
    rename_i hne
    have hjl : j < nI T a := ConLecheX86.Prove.F11.G4T.FieldsOf.hits_lt hcx hj hne
    have hjl' : j < a.a.ihs.length := hjl
    have hq1 : (a.a.ihs[j]).1 < 2 ^ 32 := (hq _ (List.getElem_mem hjl')).1
    have hq2 : (a.a.ihs[j]).2 < 2 ^ 32 := by have := (hq _ (List.getElem_mem hjl')).2; omega
    have hrd1 : RdOK (a.a.ihA + BitVec.ofNat 64 (8 * j)) 4 := hih.sub (8 * j) 4 (by simp only [nI] at hjl ⊢; omega)
    have hrd2 : RdOK (a.a.ihA + BitVec.ofNat 64 (8 * j) + 4#64) 4 :=
      (hih.sub (8 * j) 8 (by simp only [nI] at hjl ⊢; omega)).sub 4 4 (by omega)
    rw [← hsi] at hrd1 hrd2
    rw [ConLecheX86.Prove.F11.G4T.FieldsOf.ih_split a.a.ihA a.a.ihs j hjl', ← hsi]
    have hlen := ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ_len_le a.a.ihs g.i j
    xrun hk
    case ht.h.h =>
      rename_i hne'
      have hmiss : (a.a.ihs[j]).1 ≠ g.i := fun he => by
        rw [(ConLecheX86.Prove.F11.G4T.FieldsOf.ih_eq_iff hbx hi32 hq1).2 he] at hne'; simp at hne'
      obtain ⟨hl8, hl9⟩ := ConLecheX86.Prove.F11.G4T.FieldsOf.hits_miss hjl' hmiss
      xcut (.hits g h (j + 1))
      case pre =>
        exact ⟨hlr0, hitsRegs_next T hhr0 hjl (by rfl) (by rfl) (by rfl) (by rfl) (by rw [hl8]; exact h8)
          (by rw [hl9]; exact h9)⟩
      case mem =>
        simp only [loopMem, frameM, ro]
        rw [ConLecheX86.Prove.F11.G4T.FieldsOf.ih_split a.a.ihA a.a.ihs j hjl', ← hsi,
          show s.regs.rsi.toBitVec + 4#64 + 4#64 = s.regs.rsi.toBitVec + 8#64 by rw [BitVec.add_assoc]; rfl]
        xsep hm
      case meas =>
        show (nF T a - g.i) * (nI T a + 5) + (nI T a - (j + 1)) + 2 <
          (nF T a - g.i) * (nI T a + 5) + (nI T a - j) + 2
        omega
    case ht.h.h.h =>
      rename_i heq _ hne8
      have hhit : (a.a.ihs[j]).1 = g.i := (ConLecheX86.Prove.F11.G4T.FieldsOf.ih_eq_iff hbx hi32 hq1).1 heq
      have h80 : (ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ a.a.ihs g.i j).length ≠ 0 := by
        intro h0
        have : s.regs.r8.toBitVec ≠ 0#64 := by simpa using hne8
        exact this (BitVec.eq_of_toNat_eq (by rw [h8, h0]; rfl))
      obtain ⟨hl8, hl9⟩ := ConLecheX86.Prove.F11.G4T.FieldsOf.hits_more hjl' hhit h80
      xcut (.hits g h (j + 1))
      case pre =>
        refine ⟨hlr0, hitsRegs_next T hhr0 hjl (by rfl) (by rfl) (by rfl) (by rfl) ?_ (by rw [hl9]; exact h9)⟩
        show (s.regs.r8.toBitVec + 1#64).toNat = _
        rw [hl8, BitVec.toNat_add, h8]; simp only [BitVec.toNat_ofNat]; omega
      case mem =>
        simp only [loopMem, frameM, ro]
        rw [ConLecheX86.Prove.F11.G4T.FieldsOf.ih_split a.a.ihA a.a.ihs j hjl', ← hsi,
          show s.regs.rsi.toBitVec + 4#64 + 4#64 = s.regs.rsi.toBitVec + 8#64 by rw [BitVec.add_assoc]; rfl]
        xsep hm
      case meas =>
        show (nF T a - g.i) * (nI T a + 5) + (nI T a - (j + 1)) + 2 <
          (nF T a - g.i) * (nI T a + 5) + (nI T a - j) + 2
        omega
    case h.hf.h.hf.h.h.h.h =>
      rename_i heq _ h80
      have hhit : (a.a.ihs[j]).1 = g.i := (ConLecheX86.Prove.F11.G4T.FieldsOf.ih_eq_iff hbx hi32 hq1).1 heq
      have hl0 : (ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ a.a.ihs g.i j).length = 0 := by rw [← h8, h80]; rfl
      obtain ⟨hl8, hl9⟩ := ConLecheX86.Prove.F11.G4T.FieldsOf.hits_first hjl' hhit hl0
      xcut (.hits g h (j + 1))
      case pre =>
        refine ⟨hlr0, hitsRegs_next T hhr0 hjl (by rfl) (by rfl) (by rfl) (by rfl) ?_ ?_⟩
        · show (s.regs.r8.toBitVec + 1#64).toNat = _
          rw [h80, hl8]; rfl
        · show (BitVec.setWidth 64 (BitVec.ofNat 32 (a.a.ihs[j]).2)).toNat = _
          rw [hl9, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      case mem =>
        simp only [loopMem, frameM, ro]
        rw [ConLecheX86.Prove.F11.G4T.FieldsOf.ih_split a.a.ihA a.a.ihs j hjl', ← hsi,
          show s.regs.rsi.toBitVec + 4#64 + 4#64 = s.regs.rsi.toBitVec + 8#64 by rw [BitVec.add_assoc]; rfl]
        xsep hm
      case meas =>
        show (nF T a - g.i) * (nI T a + 5) + (nI T a - (j + 1)) + 2 <
          (nF T a - g.i) * (nI T a + 5) + (nI T a - j) + 2
        omega
  rename_i heq0
  have hjn : j = nI T a := ConLecheX86.Prove.F11.G4T.FieldsOf.hits_eq hcx hj heq0
  subst hjn
  xcut (.judge g h)
  case pre =>
    exact ⟨hlr0, hiF, h13, hfw, hocc, hrepH, hgeoH, hextH, hφH, hextH_pk, hlw, hbp, by rw [← ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ_all]; exact h8,
      by rw [← ConLecheX86.Prove.F11.G4T.FieldsOf.hitsJ_all]; exact h9⟩
  case mem =>
    simp only [loopMem, frameM, ro]
    xsep hm
  case meas =>
    show (nF T a - g.i) * (nI T a + 5) + 1 < (nF T a - g.i) * (nI T a + 5) + (nI T a - nI T a) + 2
    omega

end RegionsE

end ConLecheX86.F2.Prove.F11.G4T.FieldsOf.EC

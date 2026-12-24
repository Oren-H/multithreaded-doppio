import ConLecheX86.F2.Prove.F11.DabsBGo152Cuts
import ConLecheX86.Prove.F11.DabsTac
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB
import ConLecheX86.F2.Prove.F11.DabsBSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.DabsGo152Cuts

open Kraken.X64

open Kraken.X64
set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
namespace ConLecheX86.F2.Prove.F11.TargetAbsB.MissGo152

open ConLecheX86.F2.Prove.F11.TargetAbs.Go152 (IsComp area_top6)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs
open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbsB
open ConLecheX86.F2.Prove.F11.TargetAbsB.Go152
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbsB (code)
variable [XHost]

omit [XHost] in
private theorem tagOf_lt' (v : NodeE) : tagOf (.e v) < 256 := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
private theorem tag_rax' {r : BitVec 64} {c : Nat} (h : r = BitVec.ofNat 64 c) (hc : c < 256) :
    BitVec.setWidth 32 r = BitVec.ofNat 32 c := by
  subst h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
private theorem zext32 {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

omit [XHost] in
private theorem tag_eq_of {X : BitVec 32} {c d : Nat} (hX : X = BitVec.ofNat 32 c) (hc : c < 256)
    (hd : d < 256) (h : X = BitVec.ofNat 32 d) : c = d := by
  rw [hX] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  lia

omit [XHost] in
private theorem tag_ne_of {X : BitVec 32} {c d : Nat} (hX : X = BitVec.ofNat 32 c) (hc : c < 256)
    (hd : d < 256) (h : (X == BitVec.ofNat 32 d) = false) : c ≠ d := by
  intro e; subst e; rw [hX] at h; simp at h

omit [XHost] in
private theorem shape5 {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
private theorem shape6 {v : NodeE} (h : tagOf (.e v) = 6) : ∃ f a, v = .lam f a := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
private theorem shape7 {v : NodeE} (h : tagOf (.e v) = 7) : ∃ f a, v = .forallE f a := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
private theorem shape8 {v : NodeE} (h : tagOf (.e v) = 8) : ∃ a b c, v = .letE a b c := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
private theorem shape11 {v : NodeE} (hc : IsComp v) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6)
    (h7 : tagOf (.e v) ≠ 7) (h8 : tagOf (.e v) ≠ 8) : ∃ sn i c, v = .proj sn i c := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

private theorem mem_armApp (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts V dm n x R ra t).mem .armApp s m =
      SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws) m := rfl

private theorem mem_armLam (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts V dm n x R ra t).mem .armLam s m =
      SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws) m := rfl

private theorem mem_armPi (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts V dm n x R ra t).mem .armPi s m =
      SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws) m := rfl

private theorem mem_armLet (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts V dm n x R ra t).mem .armLet s m =
      SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws) m := rfl

private theorem mem_armProj (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64)
    (t s : MachineData) (m : DataMem) :
    (cuts V dm n x R ra t).mem .armProj s m =
      SepProp.Satisfies (MissMem x R ra t x.img x.vi x.ws) m := rfl

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hE, hlim, ⟨v, hv, hcomp, hrax⟩, hrdx, hrcx⟩ := hpre
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hn⟩ := id hE
  obtain ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, hml, hwb, hmok, hmst, hslack⟩ := id hargs
  obtain ⟨hsa, hva, hW, hrc, hrm, hrh, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := congrArg (·.toBitVec) hsp
  have hdiB : s.regs.rdi.toBitVec = t.regs.rdi.toBitVec := congrArg (·.toBitVec) hrdi
  have hr13 : s.regs.r13.toBitVec = x.ctx := by rw [h13']; exact h13
  rw [← hdiB] at h32
  have hal' : t.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [← hspB]; exact hal
  have hlim' : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by rw [← hspB]; exact hlim
  have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have h48t : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hspB]; exact h48
  obtain ⟨hsr6, hsw6⟩ := hSA.guard (slack := 48) h48t
  rw [← hspB] at hsr6 hsw6
  have hX := tag_rax' hrax (tagOf_lt' v)
  simp only [goC, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
  rw [← h14, ← h15, ← hr13, ← hspB]
  rw [area_top6 x.lo s.regs.rsp.toBitVec h48]
  xrun hk
  ·
    have hc : tagOf (.e v) = 5 := by
      first
      | exact tag_eq_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_eq_of' hX (tagOf_lt' v) (by decide) (by assumption)
    obtain ⟨f, a, rfl⟩ := shape5 hc
    tcutm Cut.armApp
    · rw [cuts_pre_app]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hal', hargs, hacc, hlim', hn⟩, f, a, hv⟩
      · xnormt; rw [hspB] <;> try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt
        first
        | exact (zext32 h32).trans hdiB
        | exact hdiB
        | (rw [zext32 h32]; exact hdiB)
      · tn h13'
      · tn h14
      · tn h15
      · tn hdf
      · tn hkept.1
      · tn hkept.2.1
      · tn hkept.2.2.1
      · tn hkept.2.2.2
    · rw [mem_armApp]
      simp only [MissMem, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13, ← hspB, ← hrcx, ← hrdx, ← hbx, ← hbp, ← h12]
      xnormt
      xsep hm
    · show 1 < 2
      decide
  ·
    have hc : tagOf (.e v) = 6 := by
      first
      | exact tag_eq_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_eq_of' hX (tagOf_lt' v) (by decide) (by assumption)
    obtain ⟨f, a, rfl⟩ := shape6 hc
    tcutm Cut.armLam
    · rw [cuts_pre_lam]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hal', hargs, hacc, hlim', hn⟩, f, a, hv⟩
      · xnormt; rw [hspB] <;> try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt
        first
        | exact (zext32 h32).trans hdiB
        | exact hdiB
        | (rw [zext32 h32]; exact hdiB)
      · tn h13'
      · tn h14
      · tn h15
      · tn hdf
      · tn hkept.1
      · tn hkept.2.1
      · tn hkept.2.2.1
      · tn hkept.2.2.2
    · rw [mem_armLam]
      simp only [MissMem, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13, ← hspB, ← hrcx, ← hrdx, ← hbx, ← hbp, ← h12]
      xnormt
      xsep hm
    · show 1 < 2
      decide
  ·
    have hc : tagOf (.e v) = 7 := by
      first
      | exact tag_eq_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_eq_of' hX (tagOf_lt' v) (by decide) (by assumption)
    obtain ⟨f, a, rfl⟩ := shape7 hc
    tcutm Cut.armPi
    · rw [cuts_pre_pi]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hal', hargs, hacc, hlim', hn⟩, f, a, hv⟩
      · xnormt; rw [hspB] <;> try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt
        first
        | exact (zext32 h32).trans hdiB
        | exact hdiB
        | (rw [zext32 h32]; exact hdiB)
      · tn h13'
      · tn h14
      · tn h15
      · tn hdf
      · tn hkept.1
      · tn hkept.2.1
      · tn hkept.2.2.1
      · tn hkept.2.2.2
    · rw [mem_armPi]
      simp only [MissMem, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13, ← hspB, ← hrcx, ← hrdx, ← hbx, ← hbp, ← h12]
      xnormt
      xsep hm
    · show 1 < 2
      decide
  ·
    have hc : tagOf (.e v) = 8 := by
      first
      | exact tag_eq_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_eq_of' hX (tagOf_lt' v) (by decide) (by assumption)
    obtain ⟨a, b, c, rfl⟩ := shape8 hc
    tcutm Cut.armLet
    · rw [cuts_pre_let]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hal', hargs, hacc, hlim', hn⟩, a, b, c, hv⟩
      · xnormt; rw [hspB] <;> try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt
        first
        | exact (zext32 h32).trans hdiB
        | exact hdiB
        | (rw [zext32 h32]; exact hdiB)
      · tn h13'
      · tn h14
      · tn h15
      · tn hdf
      · tn hkept.1
      · tn hkept.2.1
      · tn hkept.2.2.1
      · tn hkept.2.2.2
    · rw [mem_armLet]
      simp only [MissMem, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13, ← hspB, ← hrcx, ← hrdx, ← hbx, ← hbp, ← h12]
      xnormt
      xsep hm
    · show 1 < 2
      decide
  ·
    have n5 : tagOf (.e v) ≠ 5 := by
      first
      | exact tag_ne_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_ne_of' hX (tagOf_lt' v) (by decide) (by assumption)
    have n6 : tagOf (.e v) ≠ 6 := by
      first
      | exact tag_ne_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_ne_of' hX (tagOf_lt' v) (by decide) (by assumption)
    have n7 : tagOf (.e v) ≠ 7 := by
      first
      | exact tag_ne_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_ne_of' hX (tagOf_lt' v) (by decide) (by assumption)
    have n8 : tagOf (.e v) ≠ 8 := by
      first
      | exact tag_ne_of hX (tagOf_lt' v) (by decide) (by assumption)
      | exact tag_ne_of' hX (tagOf_lt' v) (by decide) (by assumption)
    obtain ⟨sn, i, c, rfl⟩ := shape11 hcomp n5 n6 n7 n8
    tcutm Cut.armProj
    · rw [cuts_pre_proj]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hal', hargs, hacc, hlim', hn⟩, sn, i, c, hv⟩
      · xnormt; rw [hspB] <;> try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · xnormt
        first
        | exact (zext32 h32).trans hdiB
        | exact hdiB
        | (rw [zext32 h32]; exact hdiB)
      · tn h13'
      · tn h14
      · tn h15
      · tn hdf
      · tn hkept.1
      · tn hkept.2.1
      · tn hkept.2.2.1
      · tn hkept.2.2.2
    · rw [mem_armProj]
      simp only [MissMem, WalkCells, StoreCells2, ConLecheX86.F2.Prove.F11.TargetAbsB.GoArgs.ctxCells, ctxWords]
      rw [← h14, ← h15, ← hr13, ← hspB, ← hrcx, ← hrdx, ← hbx, ← hbp, ← h12]
      xnormt
      xsep hm
    · show 1 < 2
      decide

theorem hmiss_of {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) :
    ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData),
      (cuts V dm n x R ra t).Region ((goC V dm).Outcome 0 x R ra t) .miss :=
  fun n x R ra t => r_miss hk V dm n x R ra t

end ConLecheX86.F2.Prove.F11.TargetAbsB.MissGo152

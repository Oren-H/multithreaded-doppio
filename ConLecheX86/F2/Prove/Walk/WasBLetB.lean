import ConLecheX86.F2.Prove.Walk.WnGLetB
import ConLecheX86.F2.Prove.Walk.WasBBase
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

namespace ConLecheX86.F2.Prove.Walk.GoN.Was.B
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ Bnd FitsQ OldOK NumCells numW keyN slotN nPut nKey nRes wnWords wnSlots oWn)
open ConLecheX86.F2.Prove.Walk.GoM (addr_sub any_absorb any_frame cut_of_jbe cut_of_ne eq_of_range frame2 frame5 kd48_dec kd48_inc nocut_of_eq nocut_of_jbe node_at range_of_eq stack_kid)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk.GoM

variable [XHost]

set_option maxHeartbeats 8000000 in
theorem r_letB {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Walk.WnBWasCode.code_inst_rev_was_b k) {V : Tables2}
    {dm dd : Nat}
    (cal : CalleesM V dm) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm true dd).args x t.noMem) (hacc : (goMC V dm true dd).acc x t.noMem) (hstk : StackOK dd t)
    (hdd : dd < 2 ^ 64)
    (hcr : ClassRoom dm dd t.regs.rsp.toBitVec.toNat x.img.us t.regs.rdi.toBitVec.toNat) (hfr : 48 + dm ≤ dd ∧ 48 + dm ≤ t.regs.rsp.toBitVec.toNat) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (c : St V) (ty' v' b' : Nat) :
    (cuts V dd x R ra t).Region (Post V dm dd x R ra t) (.letB c ty' v' b') := by
  xenter hk
  obtain ⟨⟨hsp, h13, h14, h15, hdf, hkept⟩, hg, hq12, hdi', hcont, hdt, hdv, hdb, hc⟩ := hpre
  obtain ⟨hsa, hva, hwW, hrA, -⟩ := id hacc
  obtain ⟨hok, hvok, hAD, hkn, hk16, hc48, htop, hdi32, hdec, hsi1, hcut, hwl, hwb, hmi1, hmi2, hsl, hlim, hrsp, -⟩ :=
    id hargs
  simp only at hdi32 hdec hsi1 hcut hrsp hsa hva
  have hdd48 : 48 + dm ≤ dd := by have := hfr.1; lia
  have hr48 : 48 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have hty'32 : ty' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdt).2.2
  have hv'32 : v' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdv).2.2
  have hb'32 : b' < 2 ^ 32 := (MkApp.kid_facts2 hc.ok hdb).2.2
  have hsac := hsa.of_grow hc.grow
  rw [← h14, ← h15] at hsac
  have hvac := hc.vacc
  rw [← h14] at hvac
  have h12n : s.regs.r12.toBitVec.toNat = ty' + v' * 2 ^ 32 := by rw [hq12, pack_toNat hty'32 hv'32]
  have hr12' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r12.toBitVec)).toNat = ty' := by
    simp only [BitVec.toNat_setWidth]; lia
  have hsi' : (s.regs.r12.toBitVec >>> 32).toNat = v' := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia
  have hdi'' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = b' := by
    simp only [BitVec.toNat_setWidth]; lia
  simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open]
  rw [← h14, ← h15]
  xrun hk
  xcallRe cal.letE with (⟨c.st, c.img, c.vi⟩ : MkArgs2 V)
  case frame =>
    exact WalkCellsM s.regs.r14.toBitVec x x.gen c.ws ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf x t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
      ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.r12.toBitVec) ∗ R
  case room => exact dd - 40
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, StoreCells2, HotCellsApp2, HotCells, WalkCellsM,
      WalkCells, StateCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, sepConj_emp, oldPart_open]
    rw [hsp]
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hc.ok, hc.vok, by rw [hr12']; exact hdt, by rw [hsi']; exact hdv, by rw [hdi'']; exact hdb⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    exact ⟨hsac, hvac, trivial⟩
  case hstk =>
    show StackAt dm (s.regs.rsp.toBitVec - 8)
    rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 48 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact StackAt.mono (stack_kid hstk (j := 48) (by lia) hdd rfl) (by lia) (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, -, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (go_exh (h14'.trans h14) (h15'.trans h15) hdf' (ConLecheX86.F2.Prove.Walk.GoM.Kept.trans' hkept hk')
      (by have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))))
  case hret =>
    intro s' _
    simp only [ConLecheX86.F2.Prove.Store.mkLetVC, mkVC2]
    refine wpS_open3' (fun st' img' vi' hφ => ?_)
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hφ
    obtain ⟨hmk, hok', hvok', hva', hgr, -⟩ := hφ
    rw [hr12', hsi', hdi''] at hmk
    obtain ⟨et', het'⟩ := Option.isSome_iff_exists.1 hdt
    obtain ⟨ev', hev'⟩ := Option.isSome_iff_exists.1 hdv
    obtain ⟨eb', heb'⟩ := Option.isSome_iff_exists.1 hdb
    obtain ⟨-, hxt, -⟩ := mkLetE2_spec hc.ok.wf het' hev' heb' hmk
    have hc' := hc.maker hok' hvok' (by rw [← h14]; exact hva') hgr hxt
    xrun hk
    xcut (.out3 ⟨st', img', vi', c.gen, c.ws⟩ s'.regs.rax.toBitVec.toNat)
    · exact ⟨⟨hsp, h13, h14, h15, rfl, hkept⟩, hg, rfl, hcont _ _ hmk, hc'⟩
    · rw [hsp, h14, h15] at hm
      simp only [frame5, cellsAt, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, oldPart_open] at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.Walk.GoN.Was.B

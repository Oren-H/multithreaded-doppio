import ConLecheX86.F2.Prove.F11.HoleBLib
import ConLecheX86.F2.Prove.F5.MkAppNC2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F11.HoleMLib
import ConLecheX86.F2.Prove.F11.RfvPolicy

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.HoleM

open ConLecheX86.F2.Prove.F11.Replace (mkAppNW_grows)
open ConLecheX86.F2.Prove.F11.Rfv.HoleM (root_model)

open ConLecheX86.Prove.F11 (WalkCells lo32 hi32)
open ConLecheX86.Prove.F11.Rfv (HolesRO)
open ConLecheX86.Prove.F11.Rfv.HoleM (Recs Mine P3 sat_drop sw64 ld_lo lo32_toNat getD_map_toNat getD_mem' stk_sub
  wpS_openE3 wpS_pure3 grant_call24)
open ConLecheX86.Prove.F11.Replace (FvMapOK)
open ConLecheX86.F2.Prove.F5.MkAppN (Args cellAt mkAppNC)
open ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_root {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (hc : RfvCallees V dm)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (N : Nat)
    (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) (he : EF V dm dd x t) (hF : x.F = .holeImg ctx prog N)
    (hr : Recs ctx N t.regs.rbx.toBitVec mw cw nvs pvs) :
    (cuts V dd x R ra t ctx prog mw cw nvs pvs).Region ((holeC V dm dd).Outcome dd x R ra t) .root := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hbp, hrcx, hinv⟩ := hpre
  obtain ⟨hmlen, hm0, hm3, hmrd, hclen, hK, hNP, hplen, hlv, hcrd, hnv, hnrd, hpv, hprd⟩ := hr
  obtain ⟨⟨hok, hvok, hfok, hlev, h12lt, hlen, hwb, hmemo, hst, hlim48, hroom⟩, hdi32, -⟩ := he.args
  obtain ⟨hsa, hva, -, -, -, -⟩ := he.acc
  dsimp only [MachineData.noMem] at hlev h12lt hroom hdi32 hsa hva
  have hdd := hroom hge
  have hd64 := he.dd64
  have hal := he.al
  have hstk := he.stk
  rw [← hbx] at hmrd
  have hcrd' := hcrd
  rw [← hrcx] at hcrd'
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  have hKl : ctx.names.length < 2 ^ 32 := by rw [← hK]; exact (lo32 cw 0).isLt
  have hNl : ctx.nP < 2 ^ 32 := by rw [← hNP]; exact (hi32 cw 0).isLt
  have hnvl : nvs.length = ctx.names.length := by rw [← hnv, List.length_map]
  have hpvl : pvs.length = ctx.nP := by rw [← hplen, ← hpv, List.length_map]
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  simp only [Mem0, Mine, P3, RC, RCells, WalkCells, LS.ofArgs]
  rw [grant_call24 _ (D := dm) (by lia) hd64]
  rw [← hbx, ← h14, ← h15, ← hrcx, ht]
  xnormt
  have hA : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))).toNat = ctx.names.length := by
    rw [ld_lo, ← hK, lo32_toNat]
  have hB : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = ctx.nP := by
    rw [sw64, ← hNP]
  have hi32' : s.regs.rbp.toBitVec.toNat = t.regs.rdi.toBitVec.toNat := by rw [hbp]
  xrun hk
  ·
    have h1 : s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) = false := by
      assumption
    have h2 : BitVec.ult (s.regs.rbp.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = true := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt] at h1 h2
    rw [hB, hi32'] at h1
    have hix : (s.regs.rbp.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat =
        t.regs.rdi.toBitVec.toNat - ctx.nP := by
      rw [BitVec.toNat_sub, hB, hi32']; have := t.regs.rdi.toBitVec.isLt; lia
    rw [hix, hA] at h2
    have hb : (s.regs.rbp.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat <
        nvs.length := by rw [hix, hnvl]; exact h2
    have hrdn : RdOK (cw.getD 1 0#64 +
        (s.regs.rbp.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) * 4#64) 4 := by
      rw [WordList.ix4_addr0]; exact hnrd.sub _ 4 (by lia)
    have hfok' : FvMapOK x.st (.holeImg ctx prog N) := hF ▸ hfok
    have hj : t.regs.rdi.toBitVec.toNat - ctx.nP < nvs.length := by rw [hnvl]; exact h2
    have hnm : (BitVec.setWidth 64 (nvs.getD (BitVec.toNat
        (s.regs.rbp.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))) 0#32)).toNat =
        ctx.names.getD (t.regs.rdi.toBitVec.toNat - ctx.nP) default := by
      rw [sw64, hix, ← hnv, getD_map_toNat _ _ hj]
    have hlvs : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 7 0#64 >>> 32))).toNat = ctx.lvls := by
      rw [sw64, ← hlv]
    have hstk1 : StackAt dm (s.regs.rsp.toBitVec - 8) := by
      have := stk_sub hstk (n := 32) (D := dm) (by lia) (by lia)
      rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact this
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
      rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    xrun hk
    xcallHe hc.const with (⟨x.st, x.img, x.vi⟩ : MkArgs2 V) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => exact hal0
    case hdf => exact hdf
    case hargs =>
      simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok, hvok, hc.decl _ _ _ hvok, ?_, ?_⟩
      · rw [hnm]; exact hfok'.2.1 _ (getD_mem' (by rw [← hnvl]; exact hj))
      · rw [hlvs]; exact hfok'.2.2.1
    case hacc =>
      simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa, hva, trivial⟩
    case hstk => exact hstk1
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨hex, -, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (Or.inr ⟨⟨hex ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf',
        kept_trans hkept hk'⟩, Satisfies.mono (by xaf) hm'⟩))
    case hret =>
      intro s' hk1
      simp only [ConLecheX86.F2.Prove.Store.mkConstVC, mkVC2]
      refine wpS_openE3 fun st1 => wpS_openE3 fun img1 => wpS_openE3 fun vi1 => wpS_pure3 fun hφ => ?_
      obtain ⟨hmk1, hok1, hvok1, hva1, hg1, -⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk1 hva1
      rw [hnm, hlvs] at hmk1
      obtain ⟨nn, hnN⟩ := Option.isSome_iff_exists.mp (hfok'.2.1 _ (getD_mem' (by rw [← hnvl]; exact hj)))
      obtain ⟨lus, hlN⟩ := Option.isSome_iff_exists.mp hfok'.2.2.1
      obtain ⟨hwf1, hx1, hd1⟩ := ConLecheX86.Link.mkConst2_spec_WF2 hok.wf2 hnN hlN hmk1
      have h1lt : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := (kid_facts2 hok1 (by rw [hd1]; rfl)).2.2
      have hz1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat =
          s'.regs.rax.toBitVec.toNat := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt (by lia)]
      have hprd0 : RdOK (cw.getD 4 0#64 + 0#64 * 4#64) (4 * pvs.length) := by
        rw [show cw.getD 4 0#64 + 0#64 * 4#64 = cw.getD 4 0#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hprd
      rw [hrcx]
      xrun hk
      xcallHe hc.appN with (⟨st1, img1, vi1, pvs⟩ : Args V) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [mkAppNC, cellAt, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [show cw.getD 4 0#64 + 0#64 * 4#64 = cw.getD 4 0#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => exact hal0
      case hdf => rfl
      case hargs =>
        simp only [mkAppNC, callEntry, MachineData.noMem, Reg64s.get64,
          Reg64s.set64]
        refine ⟨hok1, hvok1, by rw [hz1, hd1]; rfl, fun c hcm => ConLecheX86.Link.isSome_decodeE_ext hx1
          (hfok'.2.2.2.1 _ (by rw [← hpv]; exact List.mem_map_of_mem hcm)), ?_⟩
        rw [hB, hpvl]; rfl
      case hacc =>
        simp only [mkAppNC, cellAt, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64]
        exact ⟨StoreAcc2.of_grow hsa hg1, hva1, hprd0⟩
      case hstk => exact hstk1
      case hend =>
        intro ra' a' s2 hends hm'
        exact Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends h14 h15 hkept,
          Satisfies.mono (by xaf) hm'⟩))
      case hret =>
        intro s2 hk2
        simp only [mkAppNC]
        refine wpS_openE3 fun st2 => wpS_openE3 fun img2 => wpS_openE3 fun vi2 => wpS_pure3 fun hφ => ?_
        obtain ⟨hmk2, hok2, hvok2, hva2, hg2⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk2 hva2
        rw [hz1, hpv] at hmk2
        obtain ⟨hwf2, hx2, -⟩ := mkAppNW_grows hwf1 (by rw [hd1]; rfl)
          (fun c hcm => ConLecheX86.Link.isSome_decodeE_ext hx1 (hfok'.2.2.2.1 _ hcm)) hmk2
        xrun hk
        have hva1' : V.acc t.regs.r14.toBitVec vi1 := by rw [← h14]; exact hva1
        have hva2' : V.acc t.regs.r14.toBitVec vi2 := by rw [← h14]; exact hva2
        xcut (.out (some s2.regs.rax.toBitVec.toNat) ⟨st2, img2, vi2, x.ws⟩)
        · refine ⟨hsp, ⟨hbx, h14, h15, rfl, hkept, hge⟩, rfl, ?_, ?_⟩
          · rw [hinv]; exact root_model ⟨h1, by rw [NestCtx.hiAt]; lia⟩ hmk1 hmk2
          · exact ((LS.OK.ofArgs he).after_mk hx1 hok1 hvok1 hva1' hg1).after_mk hx2 hok2 hvok2 hva2' hg2.1.1
        · simp only [cellAt, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
          rw [show cw.getD 4 0#64 + 0#64 * 4#64 = cw.getD 4 0#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
          simp only [MemO, P3, RC, RCells, WalkCells]
          rw [grant_call24 _ (D := dm) (by lia) hd64]
          rw [← hbx, ← h14, ← h15, ht]
          xnormt
          refine sat_drop ((cw.getD 4 0#64 ↦₃₂ᵣ* pvs) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* mw) ∗
            (mw.getD 1 0#64 ↦₆₄ᵣ* cw) ∗ (cw.getD 1 0#64 ↦₃₂ᵣ* nvs) ∗ HolesRO (mw.getD 2 0#64 + 8#64) prog) ?_ hm
          xent
  ·
    have h1 : s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) = true := by
      assumption
    simp only [BitVec.ult, decide_eq_true_eq] at h1
    rw [hB, hi32'] at h1
    have hneg : ¬ (ctx.nP ≤ t.regs.rdi.toBitVec.toNat ∧ t.regs.rdi.toBitVec.toNat < ctx.hiAt 0) := by lia
    xcut (.out none (LS.ofArgs x))
    · refine ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, rfl, ?_, LS.OK.ofArgs he⟩
      rw [hinv]; exact ConLecheX86.F2.Prove.F11.Replace.RfvAux.holeS_zero_neg hneg
    · rw [hrcx] at hm
      simp only [MemO, P3, RC, RCells, WalkCells, LS.ofArgs]
      rw [grant_call24 _ (D := dm) (by lia) hd64]
      rw [← hbx, ← h14, ← h15, ht]
      xnormt
      refine sat_drop ((cw.getD 4 0#64 ↦₃₂ᵣ* pvs) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* mw) ∗
        (mw.getD 1 0#64 ↦₆₄ᵣ* cw) ∗ (cw.getD 1 0#64 ↦₃₂ᵣ* nvs) ∗ HolesRO (mw.getD 2 0#64 + 8#64) prog) ?_ hm
      xent
  ·
    have h1 : s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))) = false := by
      assumption
    have h2 : BitVec.ult (s.regs.rbp.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 0))) = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    rw [hB, hi32'] at h1
    have hix : (s.regs.rbp.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat =
        t.regs.rdi.toBitVec.toNat - ctx.nP := by
      rw [BitVec.toNat_sub, hB, hi32']; have := t.regs.rdi.toBitVec.isLt; lia
    rw [hix, hA] at h2
    have hneg : ¬ (ctx.nP ≤ t.regs.rdi.toBitVec.toNat ∧ t.regs.rdi.toBitVec.toNat < ctx.hiAt 0) := by
      rw [NestCtx.hiAt]; lia
    xcut (.out none (LS.ofArgs x))
    · refine ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, rfl, ?_, LS.OK.ofArgs he⟩
      rw [hinv]; exact ConLecheX86.F2.Prove.F11.Replace.RfvAux.holeS_zero_neg hneg
    · rw [hrcx] at hm
      simp only [MemO, P3, RC, RCells, WalkCells, LS.ofArgs]
      rw [grant_call24 _ (D := dm) (by lia) hd64]
      rw [← hbx, ← h14, ← h15, ht]
      xnormt
      refine sat_drop ((cw.getD 4 0#64 ↦₃₂ᵣ* pvs) ∗ (s.regs.rbx.toBitVec ↦₆₄ᵣ* mw) ∗
        (mw.getD 1 0#64 ↦₆₄ᵣ* cw) ∗ (cw.getD 1 0#64 ↦₃₂ᵣ* nvs) ∗ HolesRO (mw.getD 2 0#64 + 8#64) prog) ?_ hm
      xent

end ConLecheX86.F2.Prove.F11.RfvB.HoleM

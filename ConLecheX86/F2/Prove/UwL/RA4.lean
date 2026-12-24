import ConLecheX86.F2.Prove.UwL.RABase
import X86WP.Loop.Tactic

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack LimitCell FuelCell TowerCell)
open ConLecheX86.F2.Prove.F5.HLB (live_facts2 tag32u)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.UwL

variable {W : KView} {E : Env} {nc nd nm k : Nat} [XHost]

set_option maxHeartbeats 4000000 in
/-- The end of the storing walk: the name's link word, the value kept, its tag; the frame shrunk to the buffer. -/
theorem r_wdone (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (hd : Handle) (args : List Handle) :
    Reg W E (.wdone hd args) := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  obtain ⟨hW, ⟨hrsp, hrbx⟩, hr10, hdx, hr9, hl1, hl255, hargs, hfn⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hW.r14]; exact hF.r14
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hW.r15]; exact hF.r15
  have hB := hF.rdB
  rw [← h15] at hB
  have hS := hF.wrS
  rw [← h14] at hS
  obtain ⟨nn, hH⟩ := head_at hF hu hfn
  have h32 := hH.h32
  have h8 := hH.h8
  have h5 := hH.nm5
  have hst := start_const (E := E) hu hH hargs
  obtain ⟨hK0, hK1⟩ := kept_word hL hF hH
  have hok := hF.rep.1
  have hbp : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = hd := ConLecheX86.Prove.F7.UnfoldDef.zext32 hdx h32
  have hdi : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = nn := by
    rw [hdx, hH.name]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hH.nm32
  have hvl : (x.x.img.us.getD (hd + 7) 0#32).toNat < x.x.img.us.length := by
    by_cases h0 : x.x.img.us.getD (hd + 7) 0#32 = 0#32
    · rw [h0]; simp only [BitVec.toNat_ofNat]; lia
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hK1 h0).2
      have := (ConLecheX86.F2.Prove.F5.Spine.live_facts hok hw).2.2.2.1
      lia
  have hvl' : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 7) 0#32)))).toNat < x.x.img.us.length := by
    rw [hbp]; simp only [BitVec.toNat_setWidth]; have := BitVec.isLt (x.x.img.us.getD (hd + 7) 0#32); lia
  have hvl2 : (BitVec.setWidth 64 (x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 7) 0#32)).toNat <
      x.x.img.us.length := by
    rw [hbp]; simp only [BitVec.toNat_setWidth]; lia
  have hnu := hF.nu
  have hneed := hF.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hslack := hF.slack
  have hr12 : ((s.regs.rsp.toBitVec + 1024#64 - s.regs.r9.toBitVec) >>> 2).toNat = args.length := by
    rw [hr9]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  have happ : ∃ f a, x.σ.store.viewE? x.a.i = some (.app f a) := app_of_args hF.live fun h => by
    rw [hargs] at h; injection h with h; subst h; simp at hl1
  simp only [MemW, Knot, g0, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h15, ← h14]
  xrun hk
  ·
    have h0 := ‹x.x.img.us.getD (_ + 4) 0#32 = 0#32›
    rw [hdi] at h0
    xcut .wback
    · exact ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, noRaw_link hH (hH.link.mpr h0), happ⟩
    · refine Satisfies.mono (memW_free hl255) ?_
      simp only [MemW, Knot, g0, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm
  ·
    have h0 := ‹(x.x.img.us.getD ((BitVec.setWidth 64 (x.x.img.us.getD _ 0#32)).toNat + 4) 0#32 == 0#32) = false›
    have h1 := ‹x.x.img.us.getD (_ + 7) 0#32 = 0#32›
    rw [hdi] at h0
    rw [hbp] at h1
    xcut (.wraw hd nn args)
    · exact ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hdx, hbp, hdi, hr12, hr9, hl1, hl255, hargs, hfn, hH.view,
        fun h => (beq_eq_false_iff_ne.mp h0) (hH.link.mp h), hK0 h1⟩
    · simp only [MemW, Knot, g0, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm
  ·
    have h1 := ‹(x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 7) 0#32 == 0#32) = false›
    rw [hbp] at h1
    xcut .wback
    · exact ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, noRaw_kept hH (hK1 (beq_eq_false_iff_ne.mp h1)).1, happ⟩
    · refine Satisfies.mono (memW_free hl255) ?_
      simp only [MemW, Knot, g0, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14]
      xsep hm
  ·
    xend
    exact out_exh hW.r14 hW.r15 hW.df (end_any_h hm (by xent))
  ·
    have h1 := ‹(x.x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat + 7) 0#32 == 0#32) = false›
    have h6 := ‹BitVec.setWidth 8 _ = 6#8›
    have hf2 := ‹(BitVec.ofNat 64 x.φ).ult 2#64 = false›
    rw [hbp] at h1 h6
    obtain ⟨hp, hlv⟩ := hK1 (beq_eq_false_iff_ne.mp h1)
    have hvE : (BitVec.setWidth 64 (x.x.img.us.getD (hd + 7) 0#32)).toNat = (x.x.img.us.getD (hd + 7) 0#32).toNat := unit64 _
    rw [hvE] at h6
    obtain ⟨ty, b, hvv⟩ := lam_of_tag hok hlv h6
    have hφ2 : 2 ≤ x.φ ∧ BitVec.ofNat 64 x.φ - 2#64 = BitVec.ofNat 64 (x.φ - 2) := by
      have := hF.φt
      simp only [fuelTop] at this
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at hf2
      exact ⟨by lia, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
    have hB4 := bufSz_ge args.length
    have hB24 : bufSz args.length ≤ 1024 := by unfold bufSz; lia
    have h13 : (s.regs.rsp.toBitVec + 1024#64 - s.regs.r9.toBitVec) >>> 2 * 4#64 + 95#64 &&& 18446744073709551600#64 =
        BitVec.ofNat 64 (80 + bufSz args.length) := bufSz_bv95 (by lia) hr12
    have hsp : s.regs.rsp.toBitVec - (BitVec.ofNat 64 (80 + bufSz args.length) - 1104#64) =
        s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - bufSz args.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hr0 : s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - bufSz args.length) + BitVec.ofNat 64 (80 + bufSz args.length) =
        s.regs.rsp.toBitVec + 1104#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hspN : (s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - bufSz args.length)).toNat = t.regs.rsp.toBitVec.toNat - 120 - bufSz args.length := by
      rw [hrsp]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [h13, hsp]
    xcut (.lbody ⟨x.σ, x.x, x.φ - 2⟩ x.a.lim (x.x.img.us.getD (hd + 7) 0#32).toNat b args)
    · refine ⟨⟨(hW.to (x.φ - 2) (Nat.sub_le _ _) (hst.trans ((const_kept hp).trans (val_lam hvv ?_)))).regs rfl rfl hW.df,
        ⟨⟨?_, ?_, hr12, hl1, by lia, ?_, ?_⟩, hrbx, by rw [hbp]; exact hvE, ?_⟩, hlv, hargs, fun c hc => nomatch hc⟩, hr10, ty, hvv⟩
      · intro h; subst h; simp at hl1
      · show s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - bufSz args.length) + BitVec.ofNat 64 (80 + bufSz args.length) = _
        rw [hr0, hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (BitVec.ofNat 64 (80 + bufSz args.length)).toNat = _
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
      · show _ ≤ (s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - bufSz args.length)).toNat
        rw [hspN]; lia
      · show (s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - bufSz args.length)).toNat + 80 + _ + 40 = _
        rw [hspN]; lia
      · show s.regs.r9.toBitVec =
          s.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - bufSz args.length) + BitVec.ofNat 64 (80 + bufSz args.length) - 80#64 - BitVec.ofNat 64 (4 * args.length)
        rw [hr0, hr9]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    · rw [hr0]
      refine Satisfies.mono (memW_lbody hl255 (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) ?_
      simp only [MemW, Knot, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h15, ← h14, ← hφ2.2]
      xsep hm

end ConLecheX86.F2.Prove.UwL

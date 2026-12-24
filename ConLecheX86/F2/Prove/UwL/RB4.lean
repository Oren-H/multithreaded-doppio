import ConLecheX86.F2.Prove.UwL.RBBase

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

namespace RB end RB
open RB

variable [XHost] {W : KView} {E : Env}

omit [XHost] in
/-- The stack below the frame `r`, with room for `k` arguments: the area left, the padding, the buffer, the 80 bytes in their three parts. -/
theorem RB.lam_split {lo r : BitVec 64} {k : Nat} (h : lo.toNat + (80 + bufSz k) ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion lo ((r - BitVec.ofNat 64 (80 + bufSz k)).toNat - lo.toNat) ∗ (memRegion (r - BitVec.ofNat 64 (80 + bufSz k)) (bufSz k - 4 * k) ∗
        (memRegion (r - 80#64 - BitVec.ofNat 64 (4 * k)) (4 * k) ∗ (memRegion (r - 80#64) 24 ∗ (memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 48)))) := by
  have hr := r.isLt
  have hr1 : (r - 80#64).toNat = r.toNat - 80 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e80 : memRegion (r - 80#64) 80 = memRegion (r - 80#64) 24 ∗ (memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 48) := by
    have a1 := memRegion_split (r - 80#64) 24 56 (by lia)
    have a2 := memRegion_split (r - 80#64 + BitVec.ofNat 64 24) 8 48 (by lia)
    rw [show (24 : Nat) + 56 = 80 from rfl] at a1
    rw [show (8 : Nat) + 48 = 56 from rfl] at a2
    rw [a1, a2, show r - 80#64 + BitVec.ofNat 64 24 = r - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 56#64 + BitVec.ofNat 64 8 = r - 48#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  have esub : r - 80#64 - BitVec.ofNat 64 (bufSz k) = r - BitVec.ofNat 64 (80 + bufSz k) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 80) (by lia), show r.toNat - 80 = (r - 80#64).toNat from hr1.symm,
    alloc_split_top (lo := lo) (r := r - 80#64) (B := bufSz k) (k := k) (by lia) (bufSz_ge k), esub, ← e80]
  ac_rfl

set_option maxHeartbeats 4000000 in
theorem r_lam {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v b : Handle) (args : List Handle) : Reg W E (.lam g lim v b args) := by
  intro x R ra t hE hU
  have F := hE.factsB
  xenter hk
  obtain ⟨hw, ⟨hrsp, hrbx⟩, hr10, hrbp, hr12, h1, hlive, hargs, hty⟩ := hpre
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hw.r14, F.S]
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact F.acc.1.1
  simp only [MemA, Knot, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell]
  rw [← h14]
  have hlen : args.length ≤ x.a.i := args_le hargs
  have hi32 : x.a.i < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hw.rep.1.wf2 (hw.liveB F)
  have hk32 : args.length < 2 ^ 32 := Nat.lt_of_le_of_lt hlen hi32
  xrun hk
  ·
    xend
    exact out_exh ConLecheX86.Prove.Exit.GiveUp.exhausted hw.r14 hw.r15 hw.df (end_any_h hm (by xent))
  ·
    xend
    exact out_exh ConLecheX86.Prove.Exit.GiveUp.exhausted hw.r14 hw.r15 hw.df (end_any_h hm (by xent))
  ·
    xend
    exact out_exh ConLecheX86.Prove.Exit.GiveUp.exhausted hw.r14 hw.r15 hw.df (end_any_h hm (by xent))
  ·
    have hf : (BitVec.ofNat 64 g.φ).ult 2#64 = false := by assumption
    have hr1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    have hr2 : (s.regs.rsp.toBitVec - x.lim).ult (s.regs.r12.toBitVec * 4#64 + 95#64 &&& 18446744073709551600#64) = false := by assumption
    have hbz : s.regs.r12.toBitVec * 4#64 + 95#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (80 + bufSz args.length) := bufSz_bv95 (by lia) hr12
    rw [hbz] at hr2 ⊢
    have hBlt := bufSz_lt args.length
    have hBge := bufSz_ge args.length
    obtain ⟨hroom1, hroom2⟩ := room_of (by lia) hr1 hr2
    obtain ⟨hs40, hslo⟩ := F.sub40 hE.nu hrsp
    have hlo := F.lo
    have hnu := hE.nu
    have hnu' := hE.nu'
    have hsl : x.lo.toNat + 331776 ≤ x.lim.toNat := hlo
    have hrl := s.regs.rsp.toBitVec.isLt
    have hφt := F.top
    have hφw := hw.fuel
    have hφ : g.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
    have hφ2 : 2 ≤ g.φ := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at hf; lia
    have hfuel : BitVec.ofNat 64 g.φ - 2#64 = BitVec.ofNat 64 (g.φ - 2) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have h9 : s.regs.r12.toBitVec * 4#64 = BitVec.ofNat 64 (4 * args.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr12]; lia
    have hsp' : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (80 + bufSz args.length)).toNat = s.regs.rsp.toBitVec.toNat - (80 + bufSz args.length) := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hadd : s.regs.rsp.toBitVec - BitVec.ofNat 64 (80 + bufSz args.length) + BitVec.ofNat 64 (80 + bufSz args.length) = s.regs.rsp.toBitVec :=
      BitVec.sub_add_cancel _ _
    rw [h9, hfuel]
    rw [lam_split (lo := x.lo) (r := s.regs.rsp.toBitVec) (k := args.length) (by lia)]
    xcut (.cp ⟨g.σ, g.x, g.φ - 2⟩ lim v b args x.a.i args.length)
    · refine ⟨⟨(hw.payB (Nat.sub_le _ _)).atB rfl rfl rfl, ⟨⟨?_, ?_, hr12, h1, hk32, ?_, ?_⟩, hrbx, hrbp, ?_⟩, hlive, hargs, by intro c hc; cases hc⟩, hr10, hty, ?_, hr12, ?_, h1,
        Nat.le_refl _, ?_, args_num hargs⟩
      · show s.regs.rsp.toBitVec - BitVec.ofNat 64 (80 + bufSz args.length) + BitVec.ofNat 64 (80 + bufSz args.length) = _
        rw [hadd]; exact hrsp
      · show (BitVec.ofNat 64 (80 + bufSz args.length)).toNat = _
        rw [BitVec.toNat_ofNat]; lia
      · show x.lo.toNat + (E.nu - 1144) ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (80 + bufSz args.length)).toNat
        lia
      · show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (80 + bufSz args.length)).toNat + 80 + bufSz args.length + 40 = _
        lia
      · show s.regs.rsp.toBitVec - 80#64 - BitVec.ofNat 64 (4 * args.length) =
          s.regs.rsp.toBitVec - BitVec.ofNat 64 (80 + bufSz args.length) + BitVec.ofNat 64 (80 + bufSz args.length) - 80#64 - BitVec.ofNat 64 (4 * args.length)
        rw [hadd]
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = _
        exact ConLecheX86.Prove.F7.UnfoldDef.zext32 hrbx hi32
      · rfl
      · rw [List.drop_length]; exact hargs
    · rw [List.drop_length]
      simp only [MemL, Knot, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, LCell, List.map_nil,
        ConLecheX86.Prove.Store.pointsToWords32_nil]
      rw [← h14]
      xsep hm
    · lia

end ConLecheX86.F2.Prove.UwL

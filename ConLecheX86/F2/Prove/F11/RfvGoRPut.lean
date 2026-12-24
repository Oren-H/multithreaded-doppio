import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv
open ConLecheX86.F2.Prove.Walk.Wn (Place IsPlace keyP keyP_of)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says putK putK_mark wpS_putK)

variable [XHost]

theorem GS.OK.put {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} {g : GS V} (hE : EF V dm dd x t)
    (hg : GS.OK x t.regs.r14.toBitVec g) {pl : Place} (hpl : IsPlace pl) {r : Nat} (hrun : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (hOf t) x.st = some (r, g.st))
    (hr32 : r < 2 ^ 32) :
    GS.OK x t.regs.r14.toBitVec ⟨g.st, g.img, g.vi, putK g.nst pl (keyOf x t) (BitVec.ofNat 32 r)⟩ := by
  have hN1 := hg.memo.pos
  have hN := hg.memo.lt
  have hd : dpOf t ≤ 65535 := by unfold dpOf; lia
  have hP : RfvP x.F g.st (hOf t) (dpOf t) (BitVec.ofNat 32 r) := by
    unfold RfvP
    rw [show 65534 - dpOf t = lvOf t by have := hE.r12; unfold dpOf; lia, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr32]
    exact ConLecheX86.F2.Prove.F11.Replace.Stable.self hE.iok.wf2 (hE.fok_at (Ext.refl _)) hrun
  exact ⟨hg.img, hg.vok, hg.vacc, hg.grow, hg.ext, hg.memo.put hpl (keyP_of hE.h32 hd hN1 hN) (Says.mkP hE.h32 hd hN1 hN hP), (putK_mark ..).trans hg.mark⟩

set_option maxHeartbeats 4000000 in
theorem r_put {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (pl : Place) (r : Nat) (g : GS V) :
    (cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t) (.put pl r g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, h12, h14, h15, hdf, hkept⟩, hE, hge, hpl⟩, hrun, hrax, hr32, hg⟩ := hpre
  have hd64 := hE.dd64
  have hroom := hE.room hge
  have hl48 := hE.lim48
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hwN, -, hwK⟩ := hE.nacc
  rw [← h14] at hwN hwK
  simp only [Mem5, Pushed5, GCells, RCells, NWalk]
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
  have hG := GS.OK.put hE hg hpl hrun hr32
  xstep 6
  refine wpS_putK (S := s.regs.r14.toBitVec) (c := g.nst) (i := pl) (F := ?F) rfl hg.memo.ok hpl rfl hwN hwK ?hP ?_
  case hP => xent
  xrun hk
  xend
  rw [hres] at hm
  refine go_ret' ⟨g.st, g.img, g.vi, putK g.nst pl (keyOf x t) (BitVec.ofNat 32 r)⟩
    (by dsimp only; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨hbx, rfl, h12, rfl, h14, h15⟩ hkept (by lia)
    (by dsimp only; rw [hrax]; exact hrun) hG ?_
  simp only [GCells, RCells, NWalk]
  rw [split40 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
  xnormt
  xsep hm

end ConLecheX86.F2.Prove.F11.Rfv.GoM

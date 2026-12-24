import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.RappGoFacts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappGoCuts
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords wnSlots oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_put {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (g : GS V) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region (RappOut V dm dd x R ra t) (.put r g) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hrun, hrax, hr32, hg⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hmemo, hmk, hpl, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hwT, hwK⟩ := hB.acc
  have hgd := hB.guard
  have hdd32 : 32 ≤ dd := by have := hres hgd; lia
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 24) (by lia)
  rw [← hsp] at hrs hws
  rw [← h14] at hwT hwK
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hf1, hf2, hf3⟩ := put_facts hiok hB.h32 hpl hrun hr32 hg
  have hr' : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
  have hd64 := hB.dd64
  simp only [Mem3, GCells, PCells, RCells]
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  xstep 4
  refine ConLecheX86.F2.Prove.Walk.Wn.Key.wpS_putK (c := g.ws) (i := x.pl) (F := ?F) (S := s.regs.r14.toBitVec) rfl hg.memo.ok hpl rfl hwT hwK ?hF ?_
  case hF => xent
  xstep 1
  refine exit_runs (fun m hm => X86WP.Runs.done (Or.inl ?_))
  rw [hr'] at hm
  refine go_ret (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
  rw [ht, frame3 _ hdd32 hd64]
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
    (SepProp.sepConj_mono_left (post_of g.st g.img g.vi _
      ⟨by rw [hrax]; exact hrun, hg.img, hg.vok, hg.vacc, hg.grow, hf1, hf2, hf3⟩)))) ?_
  simp only [PCells, RCells, GS.put]
  rw [← h14, ← h15, ← hbx]
  xnormt
  xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM

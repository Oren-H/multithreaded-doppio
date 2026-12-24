import ConLecheX86.F2.Prove.F11.RappGoRPut
import ConLecheX86.F2.Prove.F11.RappOldGoFacts
import ConLecheX86.F2.Prove.F11.RappOldC
import ConLecheX86.F2.Prove.F11.RappOldGoCuts
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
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
import ConLecheX86.F2.Prove.F11.RappsOldCode

open Kraken.X64

open Kraken.X64.Parser

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store

open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.Old.GoM
open ConLecheX86.F2.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

variable [XHost]

omit [XHost] in
/-- The slot's byte offset: a multiple of 16 inside the area. -/
theorem slotJ_facts (t : MachineData) :
    slotJ t % 16 = 0 ∧ slotJ t / 16 = kslot rappKind (slotOf t.regs.rdi.toBitVec) ∧ slotJ t + 16 ≤ 8 * aWords := by
  have := slotOf_lt t.regs.rdi.toBitVec
  unfold slotJ kslot rappKind at *
  simp only [kSlots, aWords, kWords] at *
  lia

set_option maxHeartbeats 4000000 in
theorem r_put {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsOldCode.code k) (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (r : Nat) (g : GS V) :
    (ConLecheX86.F2.Prove.F11.Rapp.Old.GoM.cuts V dm dd x R ra t).Region ((rgoC V dm dd).Outcome dd x R ra t) (.put r g) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hrun, hrax, hr32, hg⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hJ16, hJdiv, hJlt⟩ := slotJ_facts t
  have hlen2 : g.ws.length = 2097152 := hg.len
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hlen, hnw, hmemo, hst, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hw532, hr928, hwA⟩ := hB.acc
  have hwA : WrOK x.wbase 16777216 := hwA
  have hnw : x.wbase.toNat + 16777216 ≤ 2 ^ 64 := hnw
  have hgd := hB.guard
  have hdd32 : 32 ≤ dd := by have := hres hgd; lia
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 24) (by lia)
  rw [← hsp] at hrs hws
  rw [← h14] at hw532
  simp only [Mem3, GCells, PCells, WalkCells, slotA]
  rw [slot_split x.wbase g.ws hJ16 (by rw [hlen2]; simp only [aWords, kWords] at hJlt; lia)]
  have hrcx : (x.wbase + BitVec.ofNat 64 (slotJ t)).toNat = x.wbase.toNat + slotJ t := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [aWords, kWords] at hJlt; lia
  have ho0 : (x.wbase + BitVec.ofNat 64 (slotJ t) - x.wbase).toNat = slotJ t := by
    have e : x.wbase + BitVec.ofNat 64 (slotJ t) - x.wbase = BitVec.ofNat 64 (slotJ t) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat]; simp only [aWords, kWords] at hJlt; lia
  generalize hrc : x.wbase + BitVec.ofNat 64 (slotJ t) = rc at hrcx ho0 ⊢
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  obtain ⟨hf1, hf2, hf3, hf4⟩ := put_facts hiok hB.h32 hrun hr32 hg
  have hJ' : slotJ t / 8 + 1 < g.ws.length := by rw [hlen2]; simp only [aWords, kWords] at hJlt; lia
  have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
  have hd64 := hB.dd64
  as_aux_lemma =>
    xrunH hk
    xend
    rw [hres] at hm
    refine go_ret (by show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (by lia) ?_
    rw [ht, frame3 _ hdd32 hd64]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of g.st g.img g.vi _
        ⟨by rw [hrax]; exact hrun, hg.img, hg.vok, hg.vacc, hg.grow, hf3, hf1, hf2, hf4⟩)))) ?_
    simp only [PCells, WalkCells]
    rw [← hJdiv, ← slot_join x.wbase g.ws hJ16 hJ' t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r), hrc,
      ← h14, ← h15, ← hbx]
    xnormt
    xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.Old.GoM

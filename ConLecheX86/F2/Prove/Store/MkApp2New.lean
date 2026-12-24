import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkApp2Cuts
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Heap.FieldBytes
import ConLecheX86.Hand.F2.HdrMask5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkApp

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_new {k : Nat} (hk : XInfixAt code_new k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) .new := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9⟩, htop, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  simp only [StoreCells2, HotCellsApp2]
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  xstep
  xstep
  xstep
  generalize hF : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec) = F
  have hF' : F.toNat = x.f := by rw [← hF, hr9]; exact swk_key_lo hf32 ha32
  generalize hA : s.regs.r9.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := by rw [← hA, hr9]; exact swk_key_hi hf32 ha32
  clear hF hA
  xrun hk
  ·
    xend; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hroom : (BitVec.ofNat 64 (x.img.limit - 3)).ult (BitVec.ofNat 64 x.img.top) = false := by
      assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have htop3 : x.img.top + 3 ≤ x.img.us.length := by
      have hl := hok.wf2.top_le
      have hc := hok.wf2.cap_le
      have h2 := hok.wf2.top_two
      have ht := hok.top
      have hli := hok.limit
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
      omega
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws
        | (rw [hsaved.2.2.2.2.2]; exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws)
    xrun hk
    xend
    have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
      rw [BitVec.toNat_ofNat]; omega
    rw [hr9, pack_loU, pack_hiU hf32, hF', hA', htopN, hdr3_fold,
      ofNat_add_ofNat, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    have hroom' : x.st.top + 3 ≤ x.st.cap := by
      rw [← hok.top, ← hok.arena.len]; exact htop3
    obtain ⟨st', hmk, hok'⟩ := hok.new_app hfd had htop hroom'
      (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.new _ _ _ _, rfl, Nat.le_succ _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]; exact hmk
    · show m ⊨ _
      rw [show x.img.tapp.n = 2 ^ x.img.tapp.lg from rfl] at hm
      simp only [StoreCells2, HotCellsApp2, newImg2, HotImg.n]
      xsep hm

end ConLecheX86.F2.Prove.Store.MkApp

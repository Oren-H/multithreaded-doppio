import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXRun
import X86WP.Heap.Field
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.X
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

theorem r_mark {k : Nat} (hk : XInfixAt rwCode k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (vis : HSet) (ws : List (BitVec 32)) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (.mark vis ws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hres, harv, hfw⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  simp only [Handle] at hs1 hs2
  have hwl : ws.length = x.us.length := hfw.1
  have hW : WrOK s.regs.r15.toBitVec (4 * ws.length) := by rw [hwl]; exact h15 ▸ hwB
  have hB : RdOK s.regs.r15.toBitVec (4 * ws.length) := RdOK.of_wr hW
  have hh : x.h + 3 ≤ ws.length := by simp only [Handle]; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh hh32
  have ht8 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  have hst16 := hstk.guard (slack := 16) (by omega)
  have hR : RdOK s.regs.rsp.toBitVec 16 := by
    rw [hsp]
    exact hst16.1.within (by
      rw [show t.regs.rsp.toBitVec - 8#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 8#64 by bv_omega]
      decide)
  rw [ht8]
  xrun hk
  xend
  rw [hbx, show (4294966271#32 : BitVec 32) = ~~~1024#32 by decide] at hm
  have hm2 := Satisfies.mono
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
  refine rw_ret true (vis.insert x.h) (ws.set x.h (ws.getD x.h 0#32 &&& ~~~1024#32)) ?_ hdf
    ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept
    ⟨hres, rfl, ArenaOK2.mark hwf harv hent, FreshW.mark hfw hent (by simp only [Handle]; omega)⟩ ?_
  · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
    rw [ht8]; bv_omega
  · simp only [rwCells]
    rw [ht8, ← h14, ← h15, area_split16 (by rw [← ht8]; omega)]
    rw [show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by bv_omega,
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
    xsep hm2

theorem r_no {k : Nat} (hk : XInfixAt rwCode k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (vis : HSet) (ws : List (BitVec 32)) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (.no vis ws) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hres, harv, hfw⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  have ht8 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 := by rw [hsp]; bv_omega
  have hst16 := hstk.guard (slack := 16) (by omega)
  have hR : RdOK s.regs.rsp.toBitVec 16 := by
    rw [hsp]
    exact hst16.1.within (by
      rw [show t.regs.rsp.toBitVec - 8#64 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 8#64 by bv_omega]
      decide)
  rw [ht8]
  xrun hk
  xend
  have hm2 := Satisfies.mono
    (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _))) hm
  refine rw_ret false vis ws ?_ hdf ⟨rfl, hbp, h12, h13, h14, h15⟩ hkept ⟨hres, rfl, harv, hfw⟩ ?_
  · show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64
    rw [ht8]; bv_omega
  · simp only [rwCells]
    rw [ht8, ← h14, ← h15, area_split16 (by rw [← ht8]; omega)]
    rw [show s.regs.rsp.toBitVec + 8#64 - 8#64 = s.regs.rsp.toBitVec by bv_omega,
      show s.regs.rsp.toBitVec + 8#64 - 16#64 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
    xsep hm2

end ConLecheX86.F2.Prove.Kept.Fresh.X

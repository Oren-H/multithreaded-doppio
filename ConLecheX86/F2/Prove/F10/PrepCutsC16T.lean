import ConLecheX86.F2.Prove.F10.PrepCutsC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)
open ConLecheX86.Prove.F1 (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

/-- An end at a give-up, the caller's frame unchanged. -/
theorem prep_endT {H : HoistSpec} {K : H.Img → H.Img → Prop} {dh : Nat} {x : Args H} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (ha : ConLecheX86.Prove.F1.GiveUp a) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

set_option maxHeartbeats 1000000 in
theorem r_entryT {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k) (dh : Nat) (hdh : dh + 48 < 2 ^ 64)
    (x : Args H) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts dh x R ra t).Region ((F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩, ⟨hsa, hda, hoa, hha⟩,
    hstk⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hS := hsa.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hda.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hda.2.2
  have hOw : WrOK x.o.ob (4 * x.o.cells.length) := hoa
  have hsr := hstk.1
  have hsw := hstk.2
  rw [prPrepC_pre]
  simp only [StoreCells2, DeclCells, OrderCells]
  rw [← h14, ← h15]
  have hnc := hds.nle
  have hc58 := hds.cap58
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hcapo : x.d.cap ≤ x.o.cells.length := hcap.1
  have hcap28 : x.d.cap ≤ 2 ^ 28 := hcap.2
  have hnsz : x.d.n = 5 + x.ds.size := by rw [hds.size, Array.size_append, hpre5]
  xrun hk
  all_goals try (xend; exact prep_endT (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by give_mem hm))
  rename_i hn6 _ _
  have hn6' := ult_ofNat_false (by lia) (by decide) hn6
  have hn28' : x.d.n ≤ 2 ^ 28 := by lia
  have ht30' : x.d.top ≤ 2 ^ 32 := by lia
  have e8 : s.regs.rsp.toBitVec - 40#64 - 8#64 - BitVec.ofNat 64 dh =
      s.regs.rsp.toBitVec - BitVec.ofNat 64 (dh + 48) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dh = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xcut (.aRec (zero5 x.o.cells))
  · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, ?_, ?_, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
      ⟨hsa, hda, hoa, hha⟩, hn6', hn28', ht30', hdh⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, by decide, hn6',
      ⟨zero5_length _, zero5_drop _⟩, ?_⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show RdOK (s.regs.rsp.toBitVec - 40#64 - 8#64 - BitVec.ofNat 64 dh) (dh + 56)
      rw [e8]; exact hsr
    · show WrOK (s.regs.rsp.toBitVec - 40#64 - 8#64 - BitVec.ofNat 64 dh) (dh + 56)
      rw [e8]; exact hsw
    · intro k hk6
      rw [zero5_getD _ _ hk6]
      show 0 = pickAt x.keys x.ds.toList (5 - 5) k
      rw [Nat.sub_self, pickAt_zero]
  · simp only [fr, body, StoreCells2, DeclCells, OrderCells, zero5]
    rw [← hbx, ← hbp, ← h12, ← h13]
    rw [grantPad _ _ (by lia)] at hm
    xnorm_at hm
    xnormt
    xsep hm

end ConLecheX86.F2.Prove.F10.PrepareC16

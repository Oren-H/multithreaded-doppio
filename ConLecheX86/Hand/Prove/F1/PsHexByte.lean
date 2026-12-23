import ConLecheX86.Hand.Prove.F1.PsHexCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche.Frontend
open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStrC16 (StrArgs StrOut StrWhere StrRes psStrC clsAddr)
open ConLecheX86.Prove.F1.PsStr (clsBytes)

namespace ConLecheX86.Hand.Prove.F1.PsHex

variable [XHost]

theorem r_byte {k : Nat} (hk : XInfixAt code k) (dg : Nat) (x : StrArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (h : Hx) (a b : Nat) :
    (cuts dg x R ra t).Region (psHexC.Outcome (dg + 16) x R ra t) (.byte h a b) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, h9, hi⟩, hlt, ha, hb, hcx, h10, hda, hdb⟩ := hpre
  have hm28 : h.m ≤ 2 ^ 28 := Nat.le_trans hi.room hi.c28
  have hroom := hi.room
  have hkb : h.v.length < h.buf.length := by rw [hi.blen]; omega
  have hwd : X86WP.WrOK (s.regs.r8.toBitVec + s.regs.r9.toBitVec) 1 := by
    rw [h8, h9]; exact hwB.sub h.v.length 1 (by omega)
  have w0 := X86WP.Heap.MemWr.of_bytes_at (P := loopMem dg x h R ra s.regs.rsp.toBitVec) (a := x.base) (bs := h.buf)
    (off := h.v.length) (w := .W8) (v := BitVec.ofNat 8 (16 * a + b)) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄ x.base) ∗ ((x.sl + 8#64) ↦₆₄ BitVec.ofNat 64 h.m)) ∗ R))
    (by unfold loopMem; xent) (by simp only [Width.bytes]; omega)
  rw [show Width.W8.bytes = 1 from rfl, store_eq _ hkb, ← h9,
    show x.base + s.regs.r9.toBitVec = s.regs.r8.toBitVec + s.regs.r9.toBitVec by rw [h8]] at w0
  rw [← pair_byte ha hb, ← hcx, ← h10] at w0
  xrun hk
  xcut (.pair (h.next a b))
  · have hl : (h.next a b).v.length = h.v.length + 1 := by simp [Hx.next]
    refine ⟨hsp, hsaved, hdf, hkept, hrsp, hrL, hwB, hax, hdx, hdi, h8, ?_, hi.next hlt hda hdb⟩
    show s.regs.r9.toBitVec + 1#64 = _
    rw [h9, hl, BitVec.ofNat_add]
  · rw [hcx, h10, pair_byte ha hb] at hm
    show m ⊨ loopMem dg x (h.next a b) R ra s.regs.rsp.toBitVec
    unfold loopMem
    show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dg + 16)) (dg + 16) ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
      ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗ (x.sl ↦₆₄ x.base) ∗ ((x.sl + 8#64) ↦₆₄ BitVec.ofNat 64 h.m) ∗
      (x.base ↦ₛ (h.buf.take h.v.length ++ BitVec.ofNat 8 (16 * a + b) :: h.buf.drop (h.v.length + 1)))) ∗ R)
    xsep hm
  · have hl : (h.next a b).v.length = h.v.length + 1 := by simp [Hx.next]
    show (h.m - (h.next a b).v.length) * 3 + 2 < (h.m - h.v.length) * 3
    rw [hl]; omega

end ConLecheX86.Hand.Prove.F1.PsHex

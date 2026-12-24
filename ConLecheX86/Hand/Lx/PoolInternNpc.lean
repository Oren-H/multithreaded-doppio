import ConLecheX86.Hand.Lx.PoolInternLib

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open ConLecheX86.Prove.F5c (u32Of)

namespace ConLecheX86.Hand.Lx.PoolIntern

/-- The byte offset of `B + x + 4 r9` from `B`, `r9 = i`, when it is below `2^64`. -/
theorem npc_ea (B r9 : BitVec 64) (x i : Nat) (h9 : r9.toNat = i) (hx : x + 4 * i < 2 ^ 64) :
    (B + BitVec.ofNat 64 x + r9 * 4#64 - B).toNat = x + 4 * i := by
  have h1 : x < 2 ^ 64 := by omega
  have h2 : i * 4 < 2 ^ 64 := by omega
  rw [BitVec.add_assoc, off_eq, BitVec.toNat_add, BitVec.toNat_mul, h9, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two u32 values below `2^32` with equal 32-bit words are equal. -/
theorem npc_eq32 {x y : Nat} (h : BitVec.ofNat 32 x = BitVec.ofNat 32 y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x = y := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

variable [XHost]

section regions

variable {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (a : PIA) (hf : Facts a)
  (hdx : a.t.regs.rdx.toBitVec.toNat = a.n)
include hk hf hdx

theorem r_npc (j4 off i : Nat) : (cuts a).Region (post a) (.npc j4 off i) := by
  xenter hk
  obtain ⟨hK, hrbx, hr8, hJ, hidx, hrec, hn, hr10, hr9, hi, hpre⟩ := hpre
  obtain ⟨hn1, hn32, hkl, hk32, hpok, hrdS, hwrP, hks⟩ := hf
  have hlen : a.pws.length = 2097152 := hpok.1
  have hrec' := hrec
  obtain ⟨hr0, ho4, hob, hlow⟩ := hrec'
  rw [hn] at hob
  have hbump : bumpOf a.pws ≤ 16777216 := by
    rcases hpok.2.1 with h0 | ⟨_, h1, _⟩
    · simp only [poolRec0] at hr0; omega
    · exact Nat.le_trans h1 (by decide)
  have hoff : off + 4 + 4 * a.n ≤ 16777216 := by omega
  have heaP : (s.regs.r10.toBitVec + s.regs.r9.toBitVec * 4#64 - poolBase a.lxb).toNat = 4 * (off / 4 + 1 + i) := by
    rw [hr10, npc_ea _ _ _ _ hr9 (by omega)]; omega
  have hokP : RdOK (s.regs.r10.toBitVec + s.regs.r9.toBitVec * 4#64) 4 :=
    RdOK.within_wr hwrP (by rw [heaP]; simp only [poolBytes]; omega)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r10.toBitVec + s.regs.r9.toBitVec * 4#64)
    (w := .W32) (v := BitVec.ofNat 32 (u32Of a.pws (off / 4 + 1 + i))) (rdPool heaP (by omega)) (fun hrdP => ?_)
  have hokK : RdOK (s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64) 4 := by
    rw [hK.rdi]; exact (hks emp i _ hi hr9).1
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.rdi.toBitVec + s.regs.r9.toBitVec * 4#64)
    (w := .W32) (v := BitVec.ofNat 32 (a.ks.getD i 0)) (by rw [hK.rdi]; exact rdKs hks _ _ hi hr9) (fun hrdK => ?_)
  have hr9b := s.regs.r9.toBitVec.isLt
  have hdxs : s.regs.rdx.toBitVec.toNat = a.n := by rw [hK.rdx]; exact hdx
  xrun hk stops ["inst_lparams_x__npnote", "inst_lparams_x__npfull"]
  ·
    xcut (.npnew j4)
    · exact ⟨hK, hrbx, hr8, hJ⟩
    · exact hm
    · show 3 * MW < 4 * MW + (a.n - i)
      have : 0 < MW := Nat.two_pow_pos 33
      omega
  ·
    rename_i heqv hc
    have hc' := ult_t hc
    have heq := npc_eq32 heqv (Nat.mod_lt _ (by decide)) (hk32 i hi)
    have h9' : (s.regs.r9.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hr9]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.npc j4 off (i + 1))
    · refine ⟨hK, hrbx, hr8, hJ, hidx, hrec, hn, hr10, h9', ?_, ?_⟩
      · rw [h9', hdxs] at hc'; exact hc'
      · intro i' hi'
        by_cases h : i' < i
        · exact hpre i' h
        · have : i' = i := by omega
          rw [this]; exact heq
    · exact hm
    · show 4 * MW + (a.n - (i + 1)) < 4 * MW + (a.n - i); omega
  ·
    rename_i heqv hc
    have hc' := ult_f hc
    have heq := npc_eq32 heqv (Nat.mod_lt _ (by decide)) (hk32 i hi)
    have h9' : (s.regs.r9.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hr9]; simp only [BitVec.toNat_ofNat]; omega
    rw [h9', hdxs] at hc'
    have hnm : ∀ i', i' < a.n → u32Of a.pws (off / 4 + 1 + i') = a.ks.getD i' 0 := by
      intro i' hi'
      by_cases h : i' < i
      · exact hpre i' h
      · have : i' = i := by omega
        rw [this]; exact heq
    xend
    refine Or.inl ⟨rfl, hK, a.pws, off / 4 + 1, got_found hpok hrec hn hnm hkl, fun _ _ => rfl, ?_, ?_⟩
    · show s.regs.r10.toBitVec = poolBase a.lxb + BitVec.ofNat 64 (4 * (off / 4 + 1))
      rw [hr10, show 4 * (off / 4 + 1) = off + 4 by omega]
    · show Satisfies (pm a.t.regs.r14.toBitVec a.lxb a.pws a.F) m
      rw [← hK.r14]
      exact hm

end regions

end ConLecheX86.Hand.Lx.PoolIntern

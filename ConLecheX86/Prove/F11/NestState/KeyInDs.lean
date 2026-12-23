import ConLecheX86.Prove.F11.NestState.KeyInCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.Prove.F11.NestSt.KeyIn

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt
open ConLecheX86.Prove.F11.Nest (KeyRO KChain)
open ConLecheX86.Prove.F11.NestState.Code (code)

/-! ## Lists -/

theorem ds_take_succ {as bs : List (BitVec 32)} {i : Nat} (hi : i < as.length) (hib : i < bs.length)
    (ht : as.take i = bs.take i) (he : as.getD i 0#32 = bs.getD i 0#32) :
    as.take (i + 1) = bs.take (i + 1) := by
  rw [List.take_add_one, List.take_add_one, ht]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hib] at he
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hib]
  simp only [Option.getD_some] at he
  rw [he]

theorem ds_eq_of_take {as bs : List (BitVec 32)} {n : Nat} (ha : as.length = n) (hb : bs.length = n)
    (ht : as.take n = bs.take n) : as = bs := by
  rw [← List.take_length (l := as), ← List.take_length (l := bs), ha, hb, ht]

theorem ds_map_inj {as bs : List (BitVec 32)} (h : as.map BitVec.toNat = bs.map BitVec.toNat) : as = bs :=
  (List.map_inj_right (fun _ _ e => BitVec.eq_of_toNat_eq e)).1 h

/-- Two keys whose opened ds lists differ at one index are not equal. -/
theorem ds_ne {g c : KV} {k k' : NestKey} (hg : g.Facts k) (hc : c.Facts k') {i : Nat}
    (hne : (c.vs.getD i 0#32 == g.vs.getD i 0#32) = false) : ¬ NkEq k' k := by
  intro he
  have hv : c.vs = g.vs := ds_map_inj (by rw [hc.2.2.2, hg.2.2.2, he.2.2])
  rw [hv] at hne
  simp at hne

variable [XHost]

theorem r_ds {k : Nat} (hk : XInfixAt code k) (x : KIArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : KV) (pre : List NestKey) (k' : NestKey) (post' : List NestKey) (cv : CV) :
    (cuts x R ra t).Region (keyInC.Outcome 0 x R ra t) (.ds g pre k' post' cv) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, hg, hcf, hrdx, hrdi, hrax, hdi0, hdx, hax,
    hks, hpre, hcn, hlv, hlen, hi, ht⟩ := hpre
  have hvl : g.vs.length = x.k.ds.length := by rw [← hg.2.2.2, List.length_map]
  have hr10 : s.regs.r10.toBitVec.toNat = g.vs.length := by
    rw [h10, hvl, ← hg.2.2.1]
    simp only [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  xrun hk
  ·
    rename_i hlt
    simp only [BitVec.ult, decide_eq_true_eq, hr10] at hlt
    have hltc : s.regs.rcx.toBitVec.toNat < cv.key.vs.length := by omega
    have hi1 : (s.regs.rcx.toBitVec + 1#64).toNat = s.regs.rcx.toBitVec.toNat + 1 := by
      have := s.regs.r10.toBitVec.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [words32RO_splitB _ s.regs.rcx.toBitVec g.vs hlt, words32RO_splitB _ s.regs.rcx.toBitVec cv.key.vs hltc]
    xrun hk
    ·
      have heq : cv.key.vs.getD s.regs.rcx.toBitVec.toNat 0#32 = g.vs.getD s.regs.rcx.toBitVec.toNat 0#32 := by
        assumption
      xcut .ds g pre k' post' cv
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, hg, hcf, hrdx, hrdi, hrax, hdi0, hdx, hax,
          hks, hpre, hcn, hlv, hlen, by rw [hi1]; omega, by rw [hi1]; exact ds_take_succ hlt hltc ht heq.symm⟩
      · rw [words32RO_splitB _ s.regs.rcx.toBitVec g.vs hlt, words32RO_splitB _ s.regs.rcx.toBitVec cv.key.vs hltc]
        exact hm
      · rw [hi1]; omega
    ·
      have hne : (cv.key.vs.getD s.regs.rcx.toBitVec.toNat 0#32 ==
          g.vs.getD s.regs.rcx.toBitVec.toNat 0#32) = false := by assumption
      have hnk : ¬ NkEq k' x.k := ds_ne hg hcf hne
      xcut .cell g (pre ++ [k']) post'
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hrS, hsi, hrK⟩, ⟨h8, h9, h10⟩, hg, hdx ▸ hrdx, ?_,
          contains_snoc_false hpre hnk⟩
        rw [hks, List.append_assoc, List.singleton_append]
      · rw [← words32RO_splitB _ s.regs.rcx.toBitVec g.vs hlt,
          ← words32RO_splitB _ s.regs.rcx.toBitVec cv.key.vs hltc, hdx] at hm
        refine sat_keep (D := (s.regs.rdi.toBitVec ↦₆₄ᵣ cv.nx) ∗ ((s.regs.rdi.toBitVec + 8#64) ↦₆₄ᵣ cv.key.w0) ∗
          ((s.regs.rdi.toBitVec + 16#64) ↦₆₄ᵣ cv.key.w1) ∗ ((s.regs.rdi.toBitVec + 24#64) ↦₆₄ᵣ cv.key.w2) ∗
          (s.regs.rax.toBitVec ↦₃₂ᵣ* cv.key.vs)) hm ?_
        xent
      · show U * post'.length + 1 < U * post'.length + 2 + (g.vs.length - s.regs.rcx.toBitVec.toNat)
        omega
  ·
    rename_i hge
    simp only [BitVec.ult, decide_eq_false_iff_not, hr10] at hge
    have hn : s.regs.rcx.toBitVec.toNat = g.vs.length := by omega
    rw [hn] at ht
    have hv : g.vs = cv.key.vs := ds_eq_of_take rfl hlen ht
    have hnk : NkEq k' x.k := ⟨hcn, hlv, by rw [← hcf.2.2.2, ← hg.2.2.2, hv]⟩
    have hc : x.ks.contains x.k = true := by rw [hks]; exact contains_mid_true pre post' hnk
    xend
    rw [hsp] at hm
    refine ki_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · show (1#64 : BitVec 64) = _
      rw [hc]; rfl
    · show m ⊨ _
      rw [memRegion_zero, emp_sepConj]
      refine sat_keep (D := ((s.regs.rdi.toBitVec ↦₆₄ᵣ cv.nx) ∗ ((s.regs.rdi.toBitVec + 8#64) ↦₆₄ᵣ cv.key.w0) ∗
          ((s.regs.rdi.toBitVec + 16#64) ↦₆₄ᵣ cv.key.w1) ∗ ((s.regs.rdi.toBitVec + 24#64) ↦₆₄ᵣ cv.key.w2) ∗
          (s.regs.rax.toBitVec ↦₃₂ᵣ* cv.key.vs) ∗ KChain cv.nx post') ∗
        ((s.regs.rsi.toBitVec ↦₆₄ᵣ g.w0) ∗ ((s.regs.rsi.toBitVec + 8#64) ↦₆₄ᵣ g.w1) ∗
          ((s.regs.rsi.toBitVec + 16#64) ↦₆₄ᵣ g.w2) ∗ (s.regs.rdx.toBitVec ↦₃₂ᵣ* g.vs))) hm ?_
      xent

end ConLecheX86.Prove.F11.NestSt.KeyIn

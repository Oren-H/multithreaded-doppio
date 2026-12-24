import ConLecheX86.F2.Prove.Store.MkLListIn2
import ConLecheX86.F2.Prove.Store.MkLListCode2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F11.Tac

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLListIn
open_if_ns ConLecheX86.F2.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove
open ConLecheX86.F2.Prove.Store.MkLList (Args Args.v pl withWs)
open ConLecheX86.F2.Prove.Store.MkLListRO (mkLListCR mkLListCR_pre)
open ConLecheX86.Prove.Store.MkLList (n32_of_shr)

set_option linter.unusedSectionVars false

variable [XHost]

omit [XHost] in
theorem room_ll {lim top n : Nat} {r : BitVec 64} (hr : r.toNat = n) (hn : n < 2 ^ 32)
    (h : (BitVec.ofNat 64 lim).ult ((BitVec.ofNat 64 top + 1#64 &&& 18446744073709551614#64) +
      ((r + 1#64) >>> 1 + 2#64) * 2#64) = false)
    (ht : top ≤ lim) (hl : lim ≤ 2 ^ 32) : top + top % 2 + 2 * (2 + (n + 1) / 2) ≤ lim := by
  rw [GenChunkMk.place_code (by omega)] at h
  have h := GenChunkMk.ult_false h
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hr] at h
  omega

omit [XHost] in
theorem hpart0 (x : Args) : 11400714819323198485#64 * BitVec.ofNat 64 21 = GenVar.hpart x.v 0 := rfl

theorem tag21_hash : (18054082321272548793#64 : BitVec 64) = 11400714819323198485#64 * BitVec.ofNat 64 21 := by
  decide

/-- `Base` at a state from its fourteen facts. -/
theorem base_of {x : Args} {t u : MachineData} (h1 : u.regs.rsp = t.regs.rsp) (h2 : Kraken.X64.SysV.SavedRegs t u)
    (h3 : u.df = false) (h4 : Kept t u) (h5 : RdOK u.regs.rsp.toBitVec 8) (h6 : u.regs.rdi = t.regs.rdi)
    (h7 : u.regs.rsi.toBitVec.toNat = x.hs.length) (h8 : GenImgsOK2 x.st x.img x.g)
    (h9 : ∀ h ∈ x.hs, (x.st.decodeL h.toNat).isSome) (h10 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img)
    (h11 : GenAcc x.g) (h12 : RdOK t.regs.rdi.toBitVec (4 * x.hs.length)) (h13 : x.hs.length < 2 ^ 32)
    (h14 : pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.limit) : Base x t u :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨⟨hok, hg, hp⟩, hdec, hsi⟩, ⟨⟨hwS, hwB, hwA, hwL, hwP⟩, hG, hrd⟩, hstk⟩ := hpre
  have ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkLListCR_pre]
  delta StoreCells2 HotCellsApp2 HotCells; try dsimp only
  rw [← h14, ← h15, ← hdi]
  xrunH hk
  · xend; exact mk_exh hsp h14 h15 hdf hkept hm
  · xend; exact mk_exh hsp h14 h15 hdf hkept hm
  have hz : s.regs.rsi.toBitVec >>> 32 = 0#64 := by assumption
  have hsi' : s.regs.rsi.toBitVec.toNat = x.hs.length := hsi
  have hn32 : x.hs.length < 2 ^ 32 := n32_of_shr hsi' hz
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  have hcap : x.img.limit ≤ 2 ^ 32 := by rw [hok.limit]; exact hok.wf2.cap_le
  have hroom : x.img.top + x.img.top % 2 + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.limit :=
    room_ll hsi' hn32 (by assumption) htopc hcap
  have htl : x.img.top < x.img.us.length := by omega
  have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  have ho4 : (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.img.top := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, bv_add_sub_cancel_left]
    omega
  have hw04 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) 4 :=
    hwP.2.off (by have := hok.floor; rw [ho4]; omega) (by rw [ho4]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have ho8 : (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64 + 4#64 - s.regs.r15.toBitVec).toNat = 4 * x.img.top + 4 := by
    rw [BitVec.add_assoc, bv_add_sub_cancel_left]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hw08 : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64 + 4#64) 4 :=
    hwP.2.off (by have := hok.floor; rw [ho8]; omega) (by rw [ho8]; omega) (by have := hok.arena.len; have := hok.wf2.cap_le; omega)
  have hk0 : (genKeyWords x.v).getD 0 0#64 = s.regs.rsi.toBitVec := by
    rw [key_zero]; apply BitVec.eq_of_toNat_eq; rw [hsi', BitVec.toNat_ofNat]; omega
  have hklen := key_len x
  have hrax1 : (18054082321272548793#64 ^^^ s.regs.rsi.toBitVec) * 11400714819323198485#64 = GenVar.hpart x.v 1 := by
    have h0 : (18054082321272548793#64 : BitVec 64) = GenVar.hpart x.v 0 :=
      tag21_hash.trans (hpart0 x)
    rw [h0, ← hk0]
    exact GenVar.hpart_succ x.v (by omega)
  have hr8 : (s.regs.rsi.toBitVec >>> 1).toNat = np x := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsi']
  have hacc : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := by
    rw [← h14, ← h15]; exact ⟨hwS, hwB, hwA, hwL, hwP⟩
  have hrd' : RdOK t.regs.rdi.toBitVec (4 * x.hs.length) := by rw [← hdi]; exact hrd
  xstep 1
  xrunH hk
  ·
    have hz1 : s.regs.rsi.toBitVec >>> 1 = 0#64 := by assumption
    have hnp : np x = 0 := by rw [← hr8, hz1]; rfl
    xcutm Cut.hodd
    · rw [cuts_pre_hodd]
      refine ⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_, ?_, ?_⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi'
      · xnormt; rw [hnp]
      · xnormt; rw [hnp]; exact hrax1
      · xnormt
    · rw [cuts_mem_lk x R ra t _ m .hodd (Or.inr (Or.inl rfl))]
      rw [hT] at hm
      rw [hsp, h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, padL, ConLecheX86.Hand.Prove.Store.HotSeq.left_zero, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    · show 2 ^ 119 < 2 ^ 128
      decide
  ·
    have hnz1 : (s.regs.rsi.toBitVec >>> 1 == 0#64) = false := by assumption
    have hnp : 0 < np x := by
      rcases Nat.eq_zero_or_pos (np x) with h | h
      · have e : s.regs.rsi.toBitVec >>> 1 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr8, h]; rfl)
        rw [e] at hnz1; exact absurd hnz1 (by decide)
      · exact h
    xcutm (Cut.hash 0)
    · rw [cuts_pre_hash]
      refine ⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_, hnp, ?_, ?_, ?_⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi'
      · xnormt
      · xnormt; exact hrax1
      · xnormt
      · xnormt; exact hr8
    · rw [cuts_mem_lk x R ra t _ m (.hash 0) (Or.inl ⟨0, rfl⟩)]
      rw [hT] at hm
      rw [hsp, h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, padL, ConLecheX86.Hand.Prove.Store.HotSeq.left_zero, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    · show 2 ^ 120 + (np x - 0) < 2 ^ 128
      have : np x < 2 ^ 32 := by unfold np; omega
      omega

/-- The facts of `Base` that the hash and probe regions use, read off at the region's entry. -/
theorem base_parts {x : Args} {t s : MachineData} (h : Base x t s) :
    s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    s.regs.rdi = t.regs.rdi ∧ s.regs.rsi.toBitVec.toNat = x.hs.length ∧ GenImgsOK2 x.st x.img x.g ∧
    (∀ h ∈ x.hs, (x.st.decodeL h.toNat).isSome) ∧
    StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ GenAcc x.g ∧
    RdOK t.regs.rdi.toBitVec (4 * x.hs.length) ∧ x.hs.length < 2 ^ 32 ∧
    pl x + 2 * (2 + (x.hs.length + 1) / 2) ≤ x.img.limit :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Address of the buffer's 64-bit word `j` (handles `2 j`, `2 j + 1`) is inside the caller's cells. -/
theorem rd_pair {a r : BitVec 64} {n j : Nat} (h : RdOK a (4 * n)) (hr : r.toNat = j) (hj : 2 * j + 1 < n) :
    RdOK (a + r * 8#64) 8 :=
  RdOK.within h (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]
    omega)

theorem rd_one {a r : BitVec 64} {n j : Nat} (h : RdOK a (4 * n)) (hr : r.toNat = j) (hj : 2 * j < n) :
    RdOK (a + r * 8#64) 4 :=
  RdOK.within h (by
    rw [bv_add_sub_cancel_left, BitVec.toNat_mul, hr, BitVec.toNat_ofNat]
    omega)

set_option maxHeartbeats 4000000 in
theorem r_hash {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) (.hash j) := by
  xenter hk
  obtain ⟨hB, hrcx, hj, hrax, hr10, hr8⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd', hn32, hroom⟩ := base_parts hB
  have ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ← hdi]
  have hrd : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd'
  have hb : 2 * s.regs.rcx.toBitVec.toNat + 1 < x.hs.length := by rw [hrcx]; unfold np at hj; omega
  have hRd := rd_pair hrd hrcx (by unfold np at hj; omega)
  have hkey := key_pair x hj
  have hkl : 1 + j < (genKeyWords x.v).length := by rw [key_len]; unfold np at hj; omega
  have hnext : (s.regs.rax.toBitVec ^^^ u64At x.hs (2 * s.regs.rcx.toBitVec.toNat)) * s.regs.r10.toBitVec =
      GenVar.hpart x.v (1 + j + 1) := by
    rw [hrax, hr10, hrcx, ← hkey]; exact GenVar.hpart_succ x.v hkl
  have hc1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, hrcx, BitVec.toNat_ofNat]; unfold np at hj; omega
  rw [w32RO_pair s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
    ← ix8_addr s.regs.rdi.toBitVec s.regs.rcx.toBitVec]
  xrunH hk
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r8.toBitVec = true := by assumption
    have hj1 : j + 1 < np x := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; rw [hc1, hr8] at hlt; exact hlt
    xcutm (Cut.hash (j + 1))
    · rw [cuts_pre_hash]
      refine ⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_, hj1, ?_, ?_, ?_⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi
      · xnormt; exact hc1
      · xnormt; rw [show 1 + (j + 1) = 1 + j + 1 by omega]; exact hnext
      · xnormt; exact hr10
      · xnormt; exact hr8
    · rw [cuts_mem_lk x R ra t _ m (.hash (j + 1)) (Or.inl ⟨j + 1, rfl⟩)]
      rw [h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells]
      rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
        ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec,
        (by rw [BitVec.add_assoc]; rfl : t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 4#64 + 4#64 =
          t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64)]
      xsep hm
    · show 2 ^ 120 + (np x - (j + 1)) < 2 ^ 120 + (np x - j)
      omega
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.r8.toBitVec = false := by assumption
    have hj1 : j + 1 = np x := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hlt; rw [hc1, hr8] at hlt; omega
    xcutm Cut.hodd
    · rw [cuts_pre_hodd]
      refine ⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_, ?_, ?_⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi
      · xnormt; rw [hc1, hj1]
      · xnormt; rw [← hj1]; exact hnext
      · xnormt; exact hr10
    · rw [cuts_mem_lk x R ra t _ m .hodd (Or.inr (Or.inl rfl))]
      rw [h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells]
      rw [w32RO_pair t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
        ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec,
        (by rw [BitVec.add_assoc]; rfl : t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 4#64 + 4#64 =
          t.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 8#64 + 8#64)]
      xsep hm
    · show 2 ^ 119 < 2 ^ 120 + (np x - j)
      omega

theorem and1_toNat (r : BitVec 64) : (r &&& 1#64).toNat = r.toNat % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]

set_option maxHeartbeats 4000000 in
theorem r_hodd {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) .hodd := by
  xenter hk
  obtain ⟨hB, hrcx, hrax, hr10⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd', hn32, hroom⟩ := base_parts hB
  have ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15, ← hdi]
  have hrd : RdOK s.regs.rdi.toBitVec (4 * x.hs.length) := by rw [hdi]; exact hrd'
  have hkl := key_len x
  xrunH hk
  ·
    have hev : s.regs.rsi.toBitVec &&& 1#64 = 0#64 := by assumption
    have h2 : x.hs.length % 2 = 0 := by
      have e := congrArg BitVec.toNat hev
      rw [and1_toNat, hsi] at e; exact e
    have hfull : GenVar.hpart x.v (1 + np x) = genH64 x.v := by
      rw [show 1 + np x = (genKeyWords x.v).length by rw [hkl]; unfold np; omega]
      exact GenVar.hpart_full rfl rfl
    xcutm Cut.hashed
    · rw [cuts_pre_hashed]
      refine ⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi
      · xnormt; rw [hrax]; exact hfull
    · rw [cuts_mem_lk x R ra t _ m .hashed (Or.inr (Or.inr (Or.inl rfl)))]
      rw [h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    · show 2 ^ 118 < 2 ^ 119
      decide
  ·
    have hodd : (s.regs.rsi.toBitVec &&& 1#64 == 0#64) = false := by assumption
    have h1 : x.hs.length % 2 = 1 := by
      have e : s.regs.rsi.toBitVec &&& 1#64 ≠ 0#64 := by intro h; rw [h] at hodd; exact absurd hodd (by decide)
      have e2 : (s.regs.rsi.toBitVec &&& 1#64).toNat ≠ 0 := fun h => e (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      rw [and1_toNat, hsi] at e2; omega
    have hb : 2 * s.regs.rcx.toBitVec.toNat < x.hs.length := by rw [hrcx]; unfold np; omega
    have hRd := rd_one hrd hrcx (by unfold np; omega)
    have hkey := key_odd x h1
    have hfull : (s.regs.rax.toBitVec ^^^ BitVec.setWidth 64 (x.hs.getD (2 * s.regs.rcx.toBitVec.toNat) 0#32)) *
        s.regs.r10.toBitVec = genH64 x.v := by
      rw [hrax, hr10, hrcx, ← hkey, GenVar.hpart_succ x.v (by rw [hkl]; unfold np; omega)]
      rw [show 1 + np x + 1 = (genKeyWords x.v).length by rw [hkl]; unfold np; omega]
      exact GenVar.hpart_full rfl rfl
    rw [w32RO_at s.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
      ← ix8_addr s.regs.rdi.toBitVec s.regs.rcx.toBitVec]
    xrunH hk
    xcutm Cut.hashed
    · rw [cuts_pre_hashed]
      refine ⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi
      · xnormt; exact hfull
    · rw [cuts_mem_lk x R ra t _ m .hashed (Or.inr (Or.inr (Or.inl rfl)))]
      rw [h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells]
      rw [w32RO_at t.regs.rdi.toBitVec x.hs (2 * s.regs.rcx.toBitVec.toNat) hb,
        ← ix8_addr t.regs.rdi.toBitVec s.regs.rcx.toBitVec]
      xsep hm
    · show 2 ^ 118 < 2 ^ 119
      decide

set_option maxHeartbeats 4000000 in
theorem r_hashed {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Store.MkLList.code k) (x : Args) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mkLListCR.Outcome 0 x R ra t) .hashed := by
  xenter hk
  obtain ⟨hB, hrax⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hstk, hdi, hsi, ⟨hok, hg, hp⟩, hdec, hacc, hG, hrd', hn32, hroom⟩ := base_parts hB
  have ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hdi]
  have hG' : WrOK x.g.base (8 * x.g.n) := hG
  have hwl : slotAt x 0 < x.g.n := x.g.way_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := GenVar.n_le x.g hg.lg_le
  have ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  have hwS' : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hwS
  have h8 : (BitVec.ofNat 64 (8 * slotAt x 0)).toNat = 8 * slotAt x 0 := by rw [BitVec.toNat_ofNat]; omega
  have hi : (BitVec.ofNat 64 (8 * slotAt x 0)).toNat / 8 = slotAt x 0 := by rw [h8]; omega
  xrunH hk
  rw [hrax, way0_ok hg.flg_ge3 hg.flg_le hg.lg_le31, GenVar.hash32_reg_var rfl]
  have hwl0 : x.g.way x.v 0 < x.g.n := x.g.way_lt _ _
  have h8w : (BitVec.ofNat 64 (8 * x.g.way x.v 0)).toNat = 8 * x.g.way x.v 0 := by
    rw [BitVec.toNat_ofNat]; omega
  have hiw : (BitVec.ofNat 64 (8 * x.g.way x.v 0)).toNat / 8 = x.g.way x.v 0 := by
    rw [h8w]; omega
  have hmw : (BitVec.ofNat 64 (8 * x.g.way x.v 0)).toNat % 8 = 0 := by rw [h8w]; omega
  have hr11 : x.g.slots.getD ((BitVec.ofNat 64 (8 * x.g.way x.v 0)).toNat / 8) 0#64 =
      x.g.slot (slotAt x 0) := by rw [hiw]; rfl
  generalize hH : hash32 x.v = H
  xrunH hk
  ·
    rename_i hlo
    rw [← hH, hiw] at hlo
    have hl := GenVar.low_eqV (S := x.g.slot (slotAt x 0)) hlo
    xcutm (Cut.tag 0)
    · rw [cuts_pre_tag]
      refine ⟨⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_, ?_, ?_, (by have := x.g.n_pos; unfold GenImg.seqLen; omega), fun e he => absurd he (Nat.not_lt_zero _)⟩, ?_, hl⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi
      · xnormt; rfl
      · xnormt; rw [hH]
      · xnormt; exact h8w
      · first | xn hr11 | (xnormt; exact hr11)
    · rw [cuts_mem_lk x R ra t _ m (.tag 0) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))))]
      rw [h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - 0) + 2 ^ 38 < 2 ^ 118
      have hsl := hg.seqLen_lt
      omega
  ·
    rename_i hlne
    rw [← hH, hiw] at hlne
    have hl := GenVar.low_neV (S := x.g.slot (slotAt x 0)) hlne
    xcutm (Cut.chk 0)
    · rw [cuts_pre_chk]
      refine ⟨⟨base_of ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ Kept.intro ?_ ?_ ?_ ⟨hok, hg, hp⟩ hdec hacc hG hrd' hn32 hroom,
        ?_, ?_, ?_, (by have := x.g.n_pos; unfold GenImg.seqLen; omega), fun e he => absurd he (Nat.not_lt_zero _)⟩, ?_, hl⟩
      · xn hsp
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · xn hstk
      · xn hdi
      · xn hsi
      · xnormt; rfl
      · xnormt; rw [hH]
      · xnormt; exact h8w
      · first | xn hr11 | (xnormt; exact hr11)
    · rw [cuts_mem_lk x R ra t _ m (.chk 0) (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))))]
      rw [h14, h15, hdi] at hm
      simp only [Cut.cnt, LkMem, padImg, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.seqLen - 0) + 2 ^ 38 < 2 ^ 118
      have hsl := hg.seqLen_lt
      omega

end ConLecheX86.F2.Prove.Store.MkLListIn

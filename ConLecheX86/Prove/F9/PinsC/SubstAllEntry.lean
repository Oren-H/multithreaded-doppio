import ConLecheX86.Prove.F9.PinsC.SubstAllLemmas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  subst hst
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩ := hargs
  obtain ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩ := hacc
  have hlo' : x.x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := hlo
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  rw [pre_eq]
  simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  obtain ⟨ent, hent⟩ := hen
  have hwf := hq.img.wf
  have hspan := hwf.span _ _ hent
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hwp := Node.words_pos ent.node
  have hsp2 : (x.a.e : Nat) + ent.node.words ≤ x.x.st.top := hspan.2
  have hex : s.regs.rdx.toBitVec.toNat < x.x.img.ws.length := by omega
  have he32 : x.a.e < 2 ^ 32 := lt32_of_ent hwf hent
  have hv := node_of_ent hent
  have hst0 : StackAt 0 s.regs.rsp.toBitVec := harea.guard (slack := 0) (by omega)
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by simpa using hst0.1
  xrun hk
  ·
    xend
    exact sc_give GiveUp.exhausted h14' h15' hdf hkept (any2 hm)
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [idx8 hdx he32, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [idx8 hdx he32, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [idx8 hdx he32, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [idx8 hdx he32, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [idx8 hdx he32, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i _ h4 h5 h6 h7 h8 h11
    rw [idx8 hdx he32, tag_rd hq.img.arena hv] at h4 h5 h6 h7 h8 h11
    xend
    refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
    · rw [scaM_leaf hv (tag_ne' h4) (tag_ne' h5) (tag_ne' h6) (tag_ne' h7) (tag_ne' h8) (tag_ne' h11)]
      show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
      rw [zext32_toNat hdx he32]
    · simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
      rw [← h14, ← h15]
      exact hm
  ·
    rename_i _ h4
    rw [idx8 hdx he32, tag_rd hq.img.arena hv] at h4
    have ht4 := tag_eq' h4 (by decide)
    obtain ⟨c, us, hnode⟩ : ∃ c us : Nat, ent.node = .e (.const c us) := by
      revert ht4; rcases ent.node with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]
    rw [hnode] at hv hsp2
    obtain ⟨hc, hus, l, hl⟩ := const_facts hwf hv
    have hf1 : x.x.img.ws.getD (x.a.e + 1) 0#64 = pack c us := by
      obtain ⟨ent', hent', he'⟩ := node?_eq_some hv
      have := (hq.img.arena.node _ ent' hent').2
      rw [he'] at this; exact this
    have hw4 : Node.words (.e (.const c us)) = 4 := rfl
    have hex1 : s.regs.rdx.toBitVec.toNat + 1 < x.x.img.ws.length := by omega
    have hc32 : c < 2 ^ 32 := by omega
    have hu32 : us < 2 ^ 32 := by omega
    xrun hk
    ·
      obtain ⟨entu, hentu, heu⟩ := node?_eq_some hl
      have hspu := hwf.span _ _ hentu
      rw [heu] at hspu
      have hspu2 : us + Node.words (.ls l) ≤ x.x.st.top := hspu.2
      have hwl : 2 ≤ Node.words (.ls l) := by simp [Node.words]
      have hul : (BitVec.ofNat 64 us).toNat < x.x.img.ws.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hul1 : (BitVec.ofNat 64 us).toNat + 1 < x.x.img.ws.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hdx, hf1, hi32_pack64 hc32 hu32]
      rename_i hcn
      rw [idx8_8 hdx he32, hf1, lo32_pack hc32 hu32, sw32_of hdi hn32] at hcn
      have hcn' := ofNat32_eq hn32 hc32 hcn
      obtain ⟨hcnt, hl32⟩ := ls_count hwf hq.img.arena hl
      have hu64 := ofNat64_toNat hu32
      xrun hk
      ·
        rename_i _ hz
        rw [idx8_8 hu64 hu32, hcnt] at hz
        have hl0 : l.length = 0 := by
          have := congrArg BitVec.toNat hz
          simp only [BitVec.toNat_ofNat] at this; omega
        xend
        refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
        · rw [scaM_const' hv, isNil_of hl, List.length_eq_zero_iff.1 hl0]
          simp only [hcn', beq_self_eq_true, List.isEmpty_nil, Bool.and_self, if_true]
          show some (x.a.r, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat, x.x.st)
          rw [zext32_toNat hsi hr32]
        · simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
          rw [← h14, ← h15]
          exact hm
      ·
        rename_i h21
        rw [idx8 hu64 hu32, tag_rd hq.img.arena hl] at h21
        exact absurd h21 (by simp [tagOf])
      ·
        rename_i _ hz
        rw [idx8_8 hu64 hu32, hcnt] at hz
        have hl0 : l.length ≠ 0 := by
          intro h0; rw [h0] at hz; simp at hz
        xend
        refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
        · rw [scaM_const' hv, isNil_of hl]
          have : l.isEmpty = false := by
            cases l with
            | nil => exact absurd rfl hl0
            | cons _ _ => rfl
          simp only [this, Bool.and_false]
          show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
          rw [zext32_toNat hdx he32]
        · simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
          rw [← h14, ← h15]
          exact hm
    ·
      rename_i hne
      rw [idx8_8 hdx he32, hf1, lo32_pack hc32 hu32, sw32_of hdi hn32] at hne
      have hcn := ofNat32_ne hne
      xend
      refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
      · rw [scaM_const' hv]
        have : (c == x.a.n) = false := by simpa using Ne.symm hcn
        simp only [this, Bool.false_and]
        show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
        rw [zext32_toNat hdx he32]
      · simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
        rw [← h14, ← h15]
        exact hm

omit [XHost] in
theorem subk_add {T : BitVec 64} {a k b : Nat} (h : b + k = a) (ha : a < 2 ^ 64) :
    T - BitVec.ofNat 64 a + BitVec.ofNat 64 k = T - BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hT := T.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The 56 bytes below `T`: the 24-byte frame (8, 8, 4, 4), the four pushed words, the area below. -/
theorem stack56 {lo T : BitVec 64} (h : lo.toNat + 56 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) =
      memRegion (T - 56#64) 8 ∗ memRegion (T - 48#64) 8 ∗ memRegion (T - 40#64) 4 ∗ memRegion (T - 36#64) 4 ∗
      memRegion (T - 32#64) 8 ∗ memRegion (T - 24#64) 8 ∗ memRegion (T - 16#64) 8 ∗ memRegion (T - 8#64) 8 ∗
      memRegion lo ((T - 56#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e56 : (T - 56#64).toNat = T.toNat - 56 := toNat_subk (a := 56) (by omega)
  rw [memRegion_split_below (n := 56) h, e56]
  have s1 : memRegion (T - 56#64) 56 = memRegion (T - 56#64) 8 ∗ memRegion (T - 56#64 + BitVec.ofNat 64 8) 48 :=
    memRegion_split _ 8 48 (by omega)
  have s2 : memRegion (T - 48#64) 48 = memRegion (T - 48#64) 8 ∗ memRegion (T - 48#64 + BitVec.ofNat 64 8) 40 :=
    memRegion_split _ 8 40 (by omega)
  have s3 : memRegion (T - 40#64) 40 = memRegion (T - 40#64) 4 ∗ memRegion (T - 40#64 + BitVec.ofNat 64 4) 36 :=
    memRegion_split _ 4 36 (by omega)
  have s4 : memRegion (T - 36#64) 36 = memRegion (T - 36#64) 4 ∗ memRegion (T - 36#64 + BitVec.ofNat 64 4) 32 :=
    memRegion_split _ 4 32 (by omega)
  have s5 : memRegion (T - 32#64) 32 = memRegion (T - 32#64) 8 ∗ memRegion (T - 32#64 + BitVec.ofNat 64 8) 24 :=
    memRegion_split _ 8 24 (by omega)
  have s6 : memRegion (T - 24#64) 24 = memRegion (T - 24#64) 8 ∗ memRegion (T - 24#64 + BitVec.ofNat 64 8) 16 :=
    memRegion_split _ 8 16 (by omega)
  have s7 : memRegion (T - 16#64) 16 = memRegion (T - 16#64) 8 ∗ memRegion (T - 16#64 + BitVec.ofNat 64 8) 8 :=
    memRegion_split _ 8 8 (by omega)
  rw [subk_add (a := 56) (k := 8) (b := 48) rfl (by decide)] at s1
  rw [subk_add (a := 48) (k := 8) (b := 40) rfl (by decide)] at s2
  rw [subk_add (a := 40) (k := 4) (b := 36) rfl (by decide)] at s3
  rw [subk_add (a := 36) (k := 4) (b := 32) rfl (by decide)] at s4
  rw [subk_add (a := 32) (k := 8) (b := 24) rfl (by decide)] at s5
  rw [subk_add (a := 24) (k := 8) (b := 16) rfl (by decide)] at s6
  rw [subk_add (a := 16) (k := 8) (b := 8) rfl (by decide)] at s7
  rw [s1, s2, s3, s4, s5, s6, s7]
  simp only [sepConj_assoc]

omit [XHost] in
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
/-- A field of a literal state, read without comparing the literal with the state it came from (the kernel's
same-head shortcut compares the two states field by field and unfolds the arithmetic of the changed ones). -/
theorem lit_r14 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a15 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r14 = v := h

omit [XHost] in
theorem lit_r15 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a16 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r15 = v := h

omit [XHost] in
theorem lit_rsp {v : BitVec 64} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64}
    {z st df dm} (h : a7.toBitVec = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.rsp.toBitVec = v := h

omit [XHost] in
theorem lit_saved {t : MachineData} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64}
    {z st df dm} (h2 : a2 = t.regs.rbx) (h8 : a8 = t.regs.rbp) (h13 : a13 = t.regs.r12)
    (h14 : a14 = t.regs.r13) (h15 : a15 = t.regs.r14) (h16 : a16 = t.regs.r15) :
    Kraken.X64.SysV.SavedRegs t
      (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm) :=
  ⟨h2, h8, h13, h14, h15, h16⟩

set_option maxHeartbeats 4000000 in
theorem r_comp {k : Nat} (hk : XInfixAt code k) (T : Tables) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .comp := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrdi, hrsi, hrdx, hent0, hcomp⟩ := hpre
  have hent1 := hent0
  obtain ⟨hal, ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩, hlim⟩ := hent0
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  rw [← hrdi] at hdi
  rw [← hrsi] at hsi
  rw [← hrdx] at hdx
  rw [← h14'] at h14
  rw [← h15'] at h15
  rw [← hsp] at harea hlim hal
  have hsl : x.x.lo.toNat + 1048576 ≤ x.x.lim.toNat := hq.slack
  have h56 : x.x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 56) h56
  rw [pre_eq]
  simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, MachineData.noMem, WalkArea]
  rw [← hsp, stack56 h56, ← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hS4 := hsa.state
  have hwlen := hq.wlen
  have hwfit := hq.wfit
  xrun hk
  have he32 : x.a.e < 2 ^ 32 := by obtain ⟨ent, hent⟩ := hen; exact lt32_of_ent hq.img.wf hent
  have hKe : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = x.a.e := zext32_toNat hdx he32
  have hi := ConLecheX86.Prove.Walk.slotOf_lt (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
  have hi' : slotOf (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) < 65536 := hi
  have hj : 2 * kslot kSall (slotOf (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) + 1 < x.x.ws.length := by
    rw [hwlen, kslot15]; show _ < 2097152; omega
  have hA := slot_addr15 x.x.wb (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
  have hrA : WrOK (x.x.wb + ((11400714819323198485#64 * BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) >>> 44 &&&
      18446744073709551600#64) + 15728640#64) 16 := by
    rw [hA]; refine hwa.sub _ _ ?_; rw [kslot15]; show _ ≤ 8 * 2097152; omega
  have hrA' := RdOK.of_wr hrA
  generalize hAg : (x.x.wb + ((11400714819323198485#64 * BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) >>> 44 &&&
      18446744073709551600#64) + 15728640#64) = Ag at hrA hrA' hA ⊢
  rw [slot_cells x.x.wb Ag x.x.ws _ hA hj]
  generalize hjd : kslot kSall (slotOf (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) = j at hA hj ⊢
  xrun hk
  ·
    xcut .miss
    · refine ⟨by show s.regs.rsp.toBitVec - 56#64 = _; rw [hsp], lit_r14 h14', lit_r15 h15', hdf, hkept,
        zext32_toNat hdi hn32,
        zext32_toNat hsi hr32, hKe, hent1, hcomp⟩
    · simp only [Mem7, Pushed4, FrM, QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
      rw [← hsp, ← h14, ← h15, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1,
        slot_cells x.x.wb Ag x.x.ws j hA hj]
      xsep hm
  ·
    xcut .miss
    · refine ⟨by show s.regs.rsp.toBitVec - 56#64 = _; rw [hsp], lit_r14 h14', lit_r15 h15', hdf, hkept,
        zext32_toNat hdi hn32,
        zext32_toNat hsi hr32, hKe, hent1, hcomp⟩
    · simp only [Mem7, Pushed4, FrM, QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
      rw [← hsp, ← h14, ← h15, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1,
        slot_cells x.x.wb Ag x.x.ws j hA hj]
      xsep hm
  ·
    have hkey : wKey x.x.ws j = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) := by assumption
    have hgen : wGen x.x.ws j = x.x.gen := by assumption
    rw [← hjd] at hkey hgen
    have hslot := ConLecheX86.Prove.Walk.memo_hit hmemo hi hkey hgen
    rw [hjd] at hslot
    xend
    refine sc_ret x.x (lit_rsp (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp])) hdf
      (lit_saved hsaved.1 hsaved.2.1 hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2) hkept
      (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
    · show scaM x.a.n x.a.r x.x.st x.a.e = some ((BitVec.setWidth 64 (wRes x.x.ws j)).toNat, x.x.st)
      rw [toNat_setWidth32]; exact scaM_of_hit hKe hslot
    · simp only [QCells, StoreCells, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
      rw [← hsp, stack56 h56, ← h14, ← h15, slot_cells x.x.wb Ag x.x.ws j hA hj]
      have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _))))) hm
      xsep hm2

end ConLecheX86.Prove.F9.PinsC.SCA

import ConLecheX86.F2.Prove.Store.MkLetCuts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLet
open_if_ns ConLecheX86.Prove.Store.MkLet ConLecheX86.Prove.Store ConLecheX86.Prove

open ConLecheX86.F2.Prove.Store.BehindLet (placeL)

variable [XHost]

set_option maxHeartbeats 2000000 in
theorem r_tab {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hg : GenOKx x.st x.g) (ht32 : x.ty < 2 ^ 32) (hv32 : x.v < 2 ^ 32) (hb32 : x.b < 2 ^ 32) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) .tab := by
  xenter hk
  obtain ⟨hkr, hnb⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩ := id hkr
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, GenCells]
  rw [← h14, ← h15]
  obtain ⟨-, hk3⟩ := let_keys hdi hsi hdx ht32 hv32 hb32
  have hH : (s.regs.rdx.toBitVec * 11400714819323198485#64 ^^^ s.regs.r8.toBitVec ^^^
      8#64) * 11400714819323198485#64 = genH64 x.node := by
    rw [genH64_fix rfl, hr8, hk3]; rfl
  xrun hk
  rw [hH]
  xcut (.probe 0)
  · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hash32_reg rfl, rfl,
      hg.first_rax x.node, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 520 _), rfl, fun e he => absurd he (Nat.not_lt_zero e), hnb⟩
  · rw [h14, h15] at hm
    simp only [StoreCells2, GenCells]
    xsep hm
  · show 2 * (x.g.seqLen - 0) + 2 < 2 ^ 62
    have := hg.seqLen_lt
    omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) (hp : PayloadOK2 x.st x.img.us)
    (ht32 : x.ty < 2 ^ 32) (hv32 : x.v < 2 ^ 32) (hb32 : x.b < 2 ^ 32) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hrax, hd, hcn, hprev, hnb⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  have hG' : WrOK s.regs.r9.toBitVec (8 * x.g.n) := by rw [hr9]; exact hG
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, GenCells]
  rw [← h14, ← h15, ← hr9]
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi8 : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
  have hlenw : x.st.top ≤ x.img.us.length := by
    have := hok.wf.top_le; have := hok.wf.cap_le; have := hok.arena.len; omega
  have hh32 : hash32 x.node < 2 ^ 32 := hash32_lt _
  xstep 7
  ·
    have hz : x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 := by assumption
    xcut (.miss d)
    · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hrax, hd, hcn, hprev,
        hnb⟩, ?_⟩
      show x.g.slots.getD (x.slotAt d) 0#64 = 0#64
      rw [← hi8]; exact hz
    · rw [h14, h15, hr9] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
    · show 1 < 2 * (x.g.seqLen - d) + 2
      omega
  ·
    have hnz : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by assumption
    have hs : x.g.slot (x.slotAt d) ≠ 0#64 := by
      intro h0; unfold GenImg.slot at h0; rw [hi8, h0] at hnz; exact absurd hnz (by decide)
    have hlo : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := by
      refine hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inl fun he => ?_)
      rw [hr10] at hlo
      have : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
          BitVec.setWidth 32 (BitVec.ofNat 64 (hash32 x.node)) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hi8]
        unfold GenImg.slot at he
        rw [he, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (by omega)]
      rw [this] at hlo; simp at hlo
    xcut (.next d)
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hrax, hd, hcn, hprev, hnb⟩, hs, hne⟩
    · rw [h14, h15, hr9] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - d) + 1 < 2 * (x.g.seqLen - d) + 2
      omega
  ·
    have hnz : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by assumption
    have hs : x.g.slot (x.slotAt d) ≠ 0#64 := by
      intro h0; unfold GenImg.slot at h0; rw [hi8, h0] at hnz; exact absurd hnz (by decide)
    obtain ⟨v', hv', hin', hh1, hhl, hhw, hlow⟩ := hg.occupied hok.wf hwl hs
    have hhd : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat = x.g.hdl (x.slotAt d) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hi8]; rfl
    obtain ⟨ent', hent', hev'⟩ := node?_eq_some hv'
    have hspan := hok.wf2.span _ ent' hent'
    have hsm : v'.small = false := inGen_not_small2 hin'
    have hu4 : 4 ≤ v'.units := by
      have := gen_two_le_words v'; unfold Node.units; rw [hsm]; simp only [Bool.false_eq_true, ite_false]; omega
    have hlenu : x.img.us.length = x.st.cap := hok.arena.len
    have htopc := hok.wf2.top_le
    have hcap32 := hok.wf2.cap_le
    rw [hev'] at hspan
    obtain ⟨-, hspan⟩ := hspan
    simp only [Handle] at hspan
    have hW4 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 4 ≤ x.img.us.length := by
      rw [hhd]; omega
    have hW32 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat < 2 ^ 32 := by
      rw [hhd]; exact hhl
    have hhd' : x.g.hdl (x.slotAt d) = (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat := hhd.symm
    have hh :(x.g.slot (x.slotAt d)).toNat % 2 ^ 32 = hash32 x.node := by
      have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) = BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
      have := congrArg BitVec.toNat hlo
      simp only [BitVec.toNat_setWidth, hr10, BitVec.toNat_ofNat] at this
      rw [hi8] at this
      show (x.g.slots.getD (x.slotAt d) 0#64).toNat % 2 ^ 32 = hash32 x.node
      omega
    xstep 4
    ·
      have htg : (BitVec.setWidth 8 (x.img.us.getD (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat 0#32) == 8#8) = false := by
        assumption
      rw [hhd] at htg
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := by
        refine hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inr (Or.inl fun he => ?_))
        have he' : (x.img.us.getD (x.g.hdl (x.slotAt d)) 0#32).toNat % 256 = 8 := (fld_hdrAt_tag _ _).symm.trans he
        have := (tag8_iff (n := 8) (by decide)).mpr he'
        rw [this] at htg; simp at htg
      xcut (.next d)
      · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hrax, hd, hcn, hprev, hnb⟩, hs, hne⟩
      · rw [h14, h15, hr9] at hm
        simp only [StoreCells2, GenCells]
        xsep hm
      · show 2 * (x.g.seqLen - d) + 1 < 2 * (x.g.seqLen - d) + 2
        omega
    ·
      have hw1 : (u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 2) == s.regs.r8.toBitVec) = false := by
        assumption
      rw [hhd, hr8] at hw1
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := by
        refine hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inr (Or.inr (Or.inl fun he => ?_)))
        rw [he] at hw1; simp at hw1
      xcut (.next d)
      · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hrax, hd, hcn, hprev, hnb⟩, hs, hne⟩
      · rw [h14, h15, hr9] at hm
        simp only [StoreCells2, GenCells]
        xsep hm
      · show 2 * (x.g.seqLen - d) + 1 < 2 * (x.g.seqLen - d) + 2
        omega
    ·
      have htg : BitVec.setWidth 8 (x.img.us.getD (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat 0#32) = 8#8 := by
        assumption
      have hw1 : u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 2) = s.regs.r8.toBitVec := by
        assumption
      rw [hhd] at htg hw1
      rw [hr8] at hw1
      have htag : (x.img.us.getD (x.g.hdl (x.slotAt d)) 0#32).toNat % 256 = 8 := (tag8_iff (by decide)).mp htg
      have htag8 : fld (hdrAt x.img.us (x.g.hdl (x.slotAt d))) 0 8 = 8 := (fld_hdrAt_tag _ _).trans htag
      have h4 : v'.words = 4 := tag8_words ((tag_of_live2 hok.arena hv').symm.trans htag8)
      have hu8 : v'.units = 8 := by unfold Node.units; rw [hsm, h4]; rfl
      have hW8 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 8 ≤ x.img.us.length := by
        rw [hhd]; omega
      have hw3 : genKey3 x.node = true → u64At x.img.us (x.g.hdl (x.slotAt d) + 6) ≠ genW3 x.node →
          x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node := fun hk3 hne3 =>
        hg.next_fix2 hok.wf hok.arena hp rfl hwl hs (Or.inr (Or.inr (Or.inr ⟨hk3, hne3⟩)))
      have hdx3 : s.regs.rdx.toBitVec = genW3 x.node := (let_keys hdi hsi hdx ht32 hv32 hb32).2
      xrun hk
      ·
        have he3 : (u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 6) == s.regs.rdx.toBitVec) = false := by
          assumption
        rw [hhd, hdx3] at he3
        have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.node :=
          hw3 rfl (fun h => by rw [h] at he3; simp at he3)
        xcut (.next d)
        · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hrax, hd, hcn, hprev, hnb⟩, hs, hne⟩
        · rw [h14, h15, hr9] at hm
          simp only [StoreCells2, GenCells]
          xsep hm
        · show 2 * (x.g.seqLen - d) + 1 < 2 * (x.g.seqLen - d) + 2
          omega
      ·
        have he3 : u64At x.img.us ((x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat + 6) = s.regs.rdx.toBitVec := by
          assumption
        rw [hhd, hdx3] at he3
        have hv := hg.hit_fix2 hok.wf hok.arena hp (v := x.node) rfl ⟨ht32, hv32, hb32⟩ hwl hs hh htag8 hw1
          (fun _ => he3)
        have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat = x.g.hdl (x.slotAt d) := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hhd]; omega
        have hlt : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat < x.img.top := by
          rw [hval, hok.top]; omega
        xend
        refine mk_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
          ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_⟩ ?_
        · show x.st.intern2 x.node = some ((BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32))).toNat, x.st)
          rw [hval]; exact intern2_hit hok.wf hv
        · intro w _ hle
          exact absurd hle (Nat.not_le.mpr hlt)
        · intro hgt
          exact absurd hgt (Nat.lt_asymm hlt)
        · show m ⊨ _
          simp only [StoreCells2, GenCells]
          rw [hsp, h14, h15, hr9] at hm
          xsep hm

/-- **One step of the path**: the count's carry, the next slot of the same home or the first of the next one. -/
theorem r_next {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hg : GenOKx x.st x.g) (ht32 : x.ty < 2 ^ 32) (hv32 : x.v < 2 ^ 32) (hb32 : x.b < 2 ^ 32) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hrax, hd, hcn, hprev, hnb⟩, hs, hne⟩ := hpre
  obtain ⟨⟨hS, hB, hA, hL, hP⟩, hG⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hdx3 : s.regs.rdx.toBitVec = genW3 x.node := (let_keys hdi hsi hdx ht32 hv32 hb32).2
  simp only [StoreCells2, GenCells]
  rw [← h14, ← h15]
  have hd1 : d + 1 < x.g.seqLen := hg.next_lt' hs fun e he => (hprev e he).1
  have hprev1 : ∀ e, e < d + 1 → x.g.slot (x.slotAt e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (x.slotAt e)) ≠ some x.node := by
    intro e he
    rcases Nat.lt_or_ge e d with h | h
    · exact hprev e h
    · have e' : e = d := by omega
      rw [e']; exact ⟨hs, hne⟩
  xrun hk
  ·
    obtain ⟨hc1, h16, hn⟩ := far_count hcn (by with_reducible assumption) (by with_reducible assumption)
    obtain ⟨X, hXe, hX⟩ := hg.far_rax (v := x.node) rfl hc1 h16 hn hdx3 hr8
    rw [hXe]
    clear hXe
    xcut (.probe (d + 1))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, rfl, hX, hd1, (cnt_reg _).trans hc1, hprev1, hnb⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - (d + 1)) + 2 < 2 * (x.g.seqLen - d) + 1
      omega
  ·
    obtain ⟨hc1, hn⟩ := stay_count hcn (by with_reducible assumption) (by with_reducible assumption)
    xcut (.probe (d + 1))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hg.on_step hrax hn, hd1, (cnt_reg _).trans hc1, hprev1, hnb⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - (d + 1)) + 2 < 2 * (x.g.seqLen - d) + 1
      omega
  ·
    obtain ⟨hc1, hn⟩ := on_count hcn (by with_reducible assumption)
    xcut (.probe (d + 1))
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, hr9, hg.on_step hrax hn, hd1, (cnt_reg _).trans hc1, hprev1, hnb⟩
    · rw [h14, h15] at hm
      simp only [StoreCells2, GenCells]
      xsep hm
    · show 2 * (x.g.seqLen - (d + 1)) + 2 < 2 * (x.g.seqLen - d) + 1
      omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) (hp : PayloadOK2 x.st x.img.us)
    (hdt : (x.st.decodeE x.ty).isSome) (hdv : (x.st.decodeE x.v).isSome) (hdb : (x.st.decodeE x.b).isSome) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hkr, hr10, hr9, hrax, hd, hcn, hprev, hnb⟩, hz⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩ := id hkr
  obtain ⟨⟨hS, hB, hA, hL, hP0⟩, hG⟩ := id hacc
  have hG' : WrOK s.regs.r9.toBitVec (8 * x.g.n) := by rw [hr9]; exact hG
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, GenCells]
  rw [← h14, ← h15, ← hr9]
  have hwl : x.slotAt d < x.g.n := x.g.way_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  xstep 11
  ·
    xend; exact mk_exh hsp h14 h15 hdf hkept hm
  ·
    xend; exact mk_exh hsp h14 h15 hdf hkept hm
  · have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    have hroom : (BitVec.ofNat 64 x.img.limit).ult (BitVec.ofNat 64 x.img.top + 9#64 &&& 18446744073709551614#64) =
        false := by assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; omega
    have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
    have hroom8 : x.img.top + x.img.top % 2 + 8 ≤ x.img.us.length := by
      have h := GenChunkMk.ult_false hroom
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      omega
    have htl : x.img.top < x.img.us.length := by omega
    have hplace := GenChunkMk.place_code (top := x.img.top) (by omega)
    have h9 : BitVec.ofNat 64 x.img.top + 9#64 &&& 18446744073709551614#64 =
        BitVec.ofNat 64 (x.img.top + x.img.top % 2 + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
    have hroom' : placeU x.st.top x.node + 8 ≤ x.st.cap := by
      show x.st.top + x.st.top % 2 + 8 ≤ x.st.cap
      have := hok.top; have := hok.limit; omega
    have hlim : x.g.count < x.g.limit := by
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcnt
      omega
    have habs := hg.absent_let hok.wf (v := x.node) rfl hnb hz (fun e he => (hprev e he).2)
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hP0.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hcap
        | (rw [h15]; exact hP0.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hcap)
    xrun hk
    rw [hplace]
    xcut (.node (x.g.put (x.slotAt d) (slotWord x.node (x.img.top + x.img.top % 2))))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hr10, rfl, rfl, rfl, hroom8, ?_⟩
      intro w hw hf
      have h := hok.miss_let hg hp ⟨hdt, hdv, hdb⟩ habs hroom' hz (fun e he => (hprev e he).1) hlim hw hf
      rw [← hok.top] at h
      exact h
    · have hi8 : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
      have h32 : x.img.top + x.img.top % 2 < 2 ^ 32 := by omega
      have hc1 : BitVec.ofNat 64 x.g.count + 1#64 = BitVec.ofNat 64 (x.g.count + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [hT, hi8, hr10, slot_word _ h32, h9, hc1, h14, h15, hr9] at hm
      simp only [StoreCells2, GenCells, Args.img1, GenImg.put_n]
      simp only [GenImg.put]
      xsep hm

end ConLecheX86.F2.Prove.Store.MkLet

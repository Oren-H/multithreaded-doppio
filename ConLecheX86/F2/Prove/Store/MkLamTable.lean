import ConLecheX86.F2.Prove.Store.MkLamCuts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLam

open ConLecheX86.F2.Prove.Store (binC mkLamC mkLamRC AppKeep AppKeep.refl bin_exhR bin_retR bin_slot_facts)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat
  sw32_of_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots wrap1_toNat)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamRC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := bin_slot_facts .lam hok (by omega)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tlam.n) := by rw [hr8]; exact hwL
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : slotAt x d < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tlam.slots.length = x.img.tlam.n := hok.tlam.len
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  have hi : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = slotAt x d := by
    rw [BitVec.toNat_mul, hrax]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3' : (x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hi]; exact hsl _ hwl
  generalize hv : x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = v at hv3'
  have hv3 : (BitVec.setWidth 64 v).toNat + 3 ≤ x.img.us.length := by
    rw [zext_toNat]; exact hv3'
  have hslot : x.img.tlam.slot (slotAt x d) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hi]; rfl
  xstep
  ·
    have hz : x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = 0#32 := by assumption
    rw [hv] at hz
    rw [hv]
    xrun hk
    xcut (.miss d)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, ?_, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < x.img.tlam.n - d
      omega
  ·
    have hnz : (x.img.tlam.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false := by
      assumption
    rw [hv] at hnz
    rw [hv]
    xrun hk
    ·
      have hne : (u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
      have hnz' : x.img.tlam.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      have hne' : NotApp x.img.us (x.img.tlam.slot (slotAt x d)) x.f x.a := by
        rw [hslot]; exact notApp_of_ne64 hdx hf32 hne
      have hd1 : d + 1 < x.img.tlam.n := next_lt' hok (fun e he => (hprev e he).1) hnz'
      xcut (.pn d)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hd1, ⟨hnz', hne'⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8] at hm
        xsep hm
      · show x.img.tlam.n - (d + 1) < x.img.tlam.n - d
        omega

    ·
      have hu : u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) = s.regs.r9.toBitVec := by assumption
      have hnz' : x.img.tlam.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      xend
      rw [hdx] at hu
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
      rw [← hslot] at h1 h2
      have hv : x.st.node? (x.img.tlam.slot (slotAt x d)) = some (.e (.lam x.f x.a)) :=
        HotOKx.hit_bin2 .lam hok.wf hok.arena hok.tlam hwl hnz' hf32 ha32 h1 h2
      refine bin_retR x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow2.refl _, AppKeep.refl _⟩ ?_
      · show x.st.intern2 (.e (.lam x.f x.a)) =
          some ((BitVec.setWidth 64 (v)).toNat, x.st)
        rw [← hslot]; exact intern2_hit hok.wf hv
      · show m ⊨ _
        simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm
set_option maxHeartbeats 4000000 in
theorem r_pn {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamRC.Outcome 0 x R ra t) (.pn d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax0, hd0, hprev0⟩, hd, hcur, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := bin_slot_facts .lam hok (by omega)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tlam.n) := by rw [hr8]; exact hwL
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl0 : slotAt x d < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tlam.slots.length = x.img.tlam.n := hok.tlam.len
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  have hprev : ∀ e, e < d + 1 →
      x.img.tlam.slot (slotAt x e) ≠ 0 ∧ NotApp x.img.us (x.img.tlam.slot (slotAt x e)) x.f x.a := by
    intro e he
    rcases Nat.lt_or_ge e d with h | h
    · exact hprev0 e h
    · have : e = d := by omega
      subst this; exact hcur
  xstep
  xstep
  have hrax : ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tlam.n - 1)).toNat = slotAt x (d + 1) := by
    show ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (2 ^ x.img.tlam.lg - 1)).toNat =
      (x.img.tlam.home x.k + (d + 1)) % x.img.tlam.n
    rw [wrap1_toNat hrax0 hwl0 hok.tlam.lg_le]
    show ((x.img.tlam.home x.k + d) % x.img.tlam.n + 1) % x.img.tlam.n = _
    rw [Nat.mod_add_mod, Nat.add_assoc]
  generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tlam.n - 1) = r at hrax ⊢
  have hwl : slotAt x (d + 1) < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hi : (r * 4#64).toNat / 4 = slotAt x (d + 1) := by
    rw [BitVec.toNat_mul, hrax]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3' : (x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hi]; exact hsl _ hwl
  generalize hv : x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32 = v at hv3'
  have hv3 : (BitVec.setWidth 64 v).toNat + 3 ≤ x.img.us.length := by
    rw [zext_toNat]; exact hv3'
  have hslot : x.img.tlam.slot (slotAt x (d + 1)) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hi]; rfl
  xstep
  ·
    have hz : x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32 = 0#32 := by assumption
    rw [hv] at hz
    rw [hv]
    xrun hk
    xcut (.miss (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, ?_, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < x.img.tlam.n - (d + 1)
      omega
  ·
    have hnz : (x.img.tlam.slots.getD ((r * 4#64).toNat / 4) 0#32 == 0#32) = false := by
      assumption
    rw [hv] at hnz
    rw [hv]
    xrun hk
    ·
      have hne : (u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) ==
          s.regs.r9.toBitVec) = false := by assumption
      have hnz' : x.img.tlam.slot (slotAt x (d + 1)) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      have hne' : NotApp x.img.us (x.img.tlam.slot (slotAt x (d + 1))) x.f x.a := by
        rw [hslot]; exact notApp_of_ne64 hdx hf32 hne
      have hd2 : d + 1 + 1 < x.img.tlam.n := next_lt' hok (fun e he => (hprev e he).1) hnz'
      xcut (.pn (d + 1))
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hd2, ⟨hnz', hne'⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8] at hm
        xsep hm
      · show x.img.tlam.n - (d + 1 + 1) < x.img.tlam.n - (d + 1)
        omega
    ·
      have hu : u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) =
          s.regs.r9.toBitVec := by assumption
      have hnz' : x.img.tlam.slot (slotAt x (d + 1)) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      xend
      rw [hdx] at hu
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
      rw [← hslot] at h1 h2
      have hv : x.st.node? (x.img.tlam.slot (slotAt x (d + 1))) = some (.e (.lam x.f x.a)) :=
        HotOKx.hit_bin2 .lam hok.wf hok.arena hok.tlam hwl hnz' hf32 ha32 h1 h2
      refine bin_retR x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow2.refl _, AppKeep.refl _⟩ ?_
      · show x.st.intern2 (.e (.lam x.f x.a)) =
          some ((BitVec.setWidth 64 (v)).toNat, x.st)
        rw [← hslot]; exact intern2_hit hok.wf hv
      · show m ⊨ _
        simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkLamRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hz', hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tlam.n) := by rw [hr8]; exact hwL
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : slotAt x d < x.img.tlam.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tlam.slots.length = x.img.tlam.n := hok.tlam.len
  have hpow : x.img.tlam.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tlam.lg_le
  have hi : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = slotAt x d := by
    rw [BitVec.toNat_mul, hrax]; simp only [BitVec.toNat_ofNat]
    omega
  xstep
  xstep
  generalize hA : s.regs.rsi.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := hA ▸ shr32_toNat hsi
  clear hA
  simp only [n_mk]
  xrun hk
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact bin_exhR hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact bin_exhR hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 (x.img.tlam.limit - x.img.tlam.count)).ult 1#64 = false := by
      assumption
    have hl := hok.tlam.limit_lt
    have hlim : x.img.tlam.count < x.img.tlam.limit := room_pos hcnt (by omega)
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
    xrun hk
    xend
    have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
      rw [BitVec.toNat_ofNat]; omega
    rw [lea_sub32, rng3_eq] at hm
    rw [hdx, pack_loU, pack_hiU hf32, hdi, hA', htopN, hdrL3_fold 6 (by decide), hi,
      sw32_ofNat (show x.img.top < 2 ^ 32 by omega),
      ofNat_add_ofNat, hr8, hsp,
      hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, room_sub1 hlim (by omega)] at hm
    have hmiss := HotOKx.miss_bin2 .lam hok.wf hok.arena hok.tlam hf32 ha32 hnb hz' (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by rw [← hok.top, ← hok.limit]; omega
    obtain ⟨st', hmk, hok'⟩ := StoreImgOK2.miss_bin .lam (by decide) hok hfd had hmiss hroom' hd hz'
      (fun e he => (hprev e he).1) hlim (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_ok hok.arena hfd had)
      (ConLecheX86.Hand.F2.HdrBin5.hdrLam5_fvr _ _ _)
    refine bin_retR st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.missBin _ _ _ _ _ _, rfl, rfl⟩ ?_
    · show x.st.intern2 (.e (.lam x.f x.a)) = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]
      exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells, missImgBin2, Bin.setTbl2, Bin.tbl2, HotImg.put_n, put_base,
        put_lg, put_count, put_limit, put_slots, n_mk, BitVec.ofNat_eq_ofNat]
      xsep hm

end ConLecheX86.F2.Prove.Store.MkLam

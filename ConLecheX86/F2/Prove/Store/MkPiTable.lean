import ConLecheX86.F2.Prove.Store.MkPiCuts
import ConLecheX86.F2.Prove.Store.HotRun2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkPi

open ConLecheX86.F2.Prove.Store (binC mkPiC mkPiRC AppKeep AppKeep.refl bin_exhR bin_retR bin_slot_facts)
open ConLecheX86.F2.Prove.Store.MkApp (Args NotApp kid_facts2 slot_ne_of_beq zext_toNat sw32_ofNat put_base put_lg put_count put_limit put_slots)

open ConLecheX86.Hand.Prove.Store.HotSeq (seqLen left runKey left_zero left_succ left_low4 left_above runKey_far runKey_on)
open ConLecheX86.Hand.Prove.Store.HotWay (Way)

theorem zext32_32 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- The first look. -/
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkPiRC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hd0⟩, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := bin_slot_facts .pi hok (by omega)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tpi.n) := by rw [hr8]; exact hwP.1
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : slotAt x d < x.img.tpi.n := Way.seq_lt _ _ _ _
  have hlen : x.img.tpi.slots.length = x.img.tpi.n := hok.tpi.len
  have hpow : x.img.tpi.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tpi.lg_le
  have hi : s.regs.rdx.toBitVec.toNat = slotAt x d := hrax
  have hv3' : (x.img.tpi.slots.getD (s.regs.rdx.toBitVec.toNat) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hi]; exact hsl _ hwl
  generalize hv : x.img.tpi.slots.getD (s.regs.rdx.toBitVec.toNat) 0#32 = v at hv3'
  have hv3 : (BitVec.setWidth 64 v).toNat + 3 ≤ x.img.us.length := by
    rw [zext_toNat]; exact hv3'
  have hslot : x.img.tpi.slot (slotAt x d) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hi]; rfl
  have raS := RdOK.of_wr (FixRun.acc_unit0 (n := 4) (idx := s.regs.rdx.toBitVec) hwT (by omega))
  have raK : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 v * 4#64 + 4#64) 8 :=
    ConLecheX86.F2.Store.Given.acc_unit 4 8 hwB (by omega) (by omega)
  refine FixRun.wpS_rdU (HotRun.rd_slotU (a := s.regs.r8.toBitVec) (idx := s.regs.rdx.toBitVec) (vs := x.img.tpi.slots) (by xent) (by omega))
    (fun rdS => ?_)
  rw [hv] at rdS
  refine FixRun.wpS_rdU (HotRun.rd_keyU (a := s.regs.r15.toBitVec) (idx := BitVec.setWidth 64 v) (us := x.img.us) (by xent) (by omega))
    (fun rdK => ?_)
  xstep 4
  ·
    have hz : v = 0#32 := by assumption
    xrun hk
    xcut (.miss d)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, ?_, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < 2 * (seqLen x.img.tpi - d) + 1
      omega
  ·
    have hnz : (v == 0#32) = false := by assumption
    xrun hk
    ·
      have hne : (u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
      have hnz' : x.img.tpi.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      have hne' : NotApp x.img.us (x.img.tpi.slot (slotAt x d)) x.f x.a := by
        rw [hslot]; exact notApp_of_ne64 hdx hf32 hne
      have hd1 : d + 1 < seqLen x.img.tpi := next_lt' hok (fun e he => (hprev e he).1) hnz'
      xcut (.pn d)
      · refine ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, ?_, ?_⟩, hd1, ⟨hnz', hne'⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
        · show 11400714819323198485#64 * s.regs.r9.toBitVec = runKey (Way.bin.base x.k) d
          rw [hdx, hd0]; rfl
        · show BitVec.setWidth 32 520#64 = left d
          rw [hd0]; decide
      · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8] at hm
        xsep hm
      · show 2 * (seqLen x.img.tpi - (d + 1)) + 1 < 2 * (seqLen x.img.tpi - d) + 1
        omega
    ·
      have hu : u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) = s.regs.r9.toBitVec := by assumption
      have hnz' : x.img.tpi.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      xend
      rw [hdx] at hu
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
      rw [← hslot] at h1 h2
      have hv : x.st.node? (x.img.tpi.slot (slotAt x d)) = some (.e (.forallE x.f x.a)) :=
        HotOKw.hit_bin2 .pi hok.wf hok.arena hok.tpi hwl hnz' hf32 ha32 h1 h2
      refine bin_retR x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow2.refl _, AppKeep.refl _⟩ ?_
      · show x.st.intern2 (.e (.forallE x.f x.a)) =
          some ((BitVec.setWidth 64 (v)).toNat, x.st)
        rw [← hslot]; exact intern2_hit hok.wf hv
      · show m ⊨ _
        simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm
set_option maxHeartbeats 4000000 in
/-- The look at the slot after `d` steps. -/
theorem r_look {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkPiRC.Outcome 0 x R ra t) (.look d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hwk⟩, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := bin_slot_facts .pi hok (by omega)
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tpi.n) := by rw [hr8]; exact hwP.1
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : slotAt x d < x.img.tpi.n := Way.seq_lt _ _ _ _
  have hlen : x.img.tpi.slots.length = x.img.tpi.n := hok.tpi.len
  have hpow : x.img.tpi.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tpi.lg_le
  have hi : s.regs.rdx.toBitVec.toNat = slotAt x d := hrax
  have hv3' : (x.img.tpi.slots.getD (s.regs.rdx.toBitVec.toNat) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hi]; exact hsl _ hwl
  generalize hv : x.img.tpi.slots.getD (s.regs.rdx.toBitVec.toNat) 0#32 = v at hv3'
  have hv3 : (BitVec.setWidth 64 v).toNat + 3 ≤ x.img.us.length := by
    rw [zext_toNat]; exact hv3'
  have hslot : x.img.tpi.slot (slotAt x d) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hi]; rfl
  have raS := RdOK.of_wr (FixRun.acc_unit0 (n := 4) (idx := s.regs.rdx.toBitVec) hwT (by omega))
  have raK : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 v * 4#64 + 4#64) 8 :=
    ConLecheX86.F2.Store.Given.acc_unit 4 8 hwB (by omega) (by omega)
  refine FixRun.wpS_rdU (HotRun.rd_slotU (a := s.regs.r8.toBitVec) (idx := s.regs.rdx.toBitVec) (vs := x.img.tpi.slots) (by xent) (by omega))
    (fun rdS => ?_)
  rw [hv] at rdS
  refine FixRun.wpS_rdU (HotRun.rd_keyU (a := s.regs.r15.toBitVec) (idx := BitVec.setWidth 64 v) (us := x.img.us) (by xent) (by omega))
    (fun rdK => ?_)
  xstep 4
  ·
    have hz : v = 0#32 := by assumption
    xrun hk
    xcut (.miss d)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, ?_, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < 2 * (seqLen x.img.tpi - d)
      omega
  ·
    have hnz : (v == 0#32) = false := by assumption
    xrun hk
    ·
      have hne : (u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) == s.regs.r9.toBitVec) = false := by assumption
      have hnz' : x.img.tpi.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      have hne' : NotApp x.img.us (x.img.tpi.slot (slotAt x d)) x.f x.a := by
        rw [hslot]; exact notApp_of_ne64 hdx hf32 hne
      have hd1 : d + 1 < seqLen x.img.tpi := next_lt' hok (fun e he => (hprev e he).1) hnz'
      xcut (.pn d)
      · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hwk⟩, hd1, ⟨hnz', hne'⟩,
          ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8] at hm
        xsep hm
      · show 2 * (seqLen x.img.tpi - (d + 1)) + 1 < 2 * (seqLen x.img.tpi - d)
        omega
    ·
      have hu : u64At x.img.us ((BitVec.setWidth 64 (v)).toNat + 1) = s.regs.r9.toBitVec := by assumption
      have hnz' : x.img.tpi.slot (slotAt x d) ≠ 0 := by
        rw [hslot, zext_toNat]; exact slot_ne_of_beq hnz
      xend
      rw [hdx] at hu
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
      rw [← hslot] at h1 h2
      have hv : x.st.node? (x.img.tpi.slot (slotAt x d)) = some (.e (.forallE x.f x.a)) :=
        HotOKw.hit_bin2 .pi hok.wf hok.arena hok.tpi hwl hnz' hf32 ha32 h1 h2
      refine bin_retR x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow2.refl _, AppKeep.refl _⟩ ?_
      · show x.st.intern2 (.e (.forallE x.f x.a)) =
          some ((BitVec.setWidth 64 (v)).toNat, x.st)
        rw [← hslot]; exact intern2_hit hok.wf hv
      · show m ⊨ _
        simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm
set_option maxHeartbeats 4000000 in
/-- One step of the walk: one slot further, or the key's next place; then the look. -/
theorem r_pn {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img) :
    (cuts x R ra t).Region (mkPiRC.Outcome 0 x R ra t) (.pn d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax0, hd0, hprev0⟩, h11, hcx⟩, hd, hcur, hacc, hrS, hnb⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := hacc.1
  have h32 := hok.tpi.seqLen_lt
  have hprev : ∀ e, e < d + 1 →
      x.img.tpi.slot (slotAt x e) ≠ 0 ∧ NotApp x.img.us (x.img.tpi.slot (slotAt x e)) x.f x.a := by
    intro e he
    rcases Nat.lt_or_ge e d with h | h
    · exact hprev0 e h
    · have : e = d := by omega
      subst this; exact hcur
  have hc : BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32 = left (d + 1) := by rw [hcx]; exact left_succ d
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  xstep 2
  rw [hc]
  have H11 := fun (_ : Unit) => h11
  clear h11 hcx hc
  xrun hk stops ["st_mk_pi__look"]
  ·
    have h16' : BitVec.setWidth 8 (left (d + 1)) &&& 7#8 = 0#8 := by with_reducible assumption
    have ha : (512#32).ult (left (d + 1)) = false := by with_reducible assumption
    have h16 := (left_low4 _).mp h16'
    have hn : d + 1 < 528 := by
      refine Nat.lt_of_not_le fun h => ?_
      have := (left_above h16 (Nat.succ_pos d) (by omega)).mpr h
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at ha
      omega
    have hr : s.regs.r11.toBitVec * 11400714819323198485#64 = runKey (Way.bin.base x.k) (d + 1) := by
      rw [H11 (), BitVec.mul_comm]; exact runKey_far _ h16 hn
    have hf : (BitVec.ofInt 64 ((BitVec.unsigned (s.regs.r11.toBitVec * 11400714819323198485#64) *
        (BitVec.ofNat 64 x.img.tpi.n).unsigned) >>> 64)).toNat = slotAt x (d + 1) := hok.tpi.far_step hr h16 hn
    obtain ⟨q, hq⟩ : ∃ q, s.regs.r11.toBitVec * 11400714819323198485#64 = q := ⟨_, rfl⟩
    rw [hq] at hr hf ⊢
    obtain ⟨w, hw⟩ : ∃ w, BitVec.ofInt 64 ((BitVec.unsigned q * (BitVec.ofNat 64 x.img.tpi.n).unsigned) >>> 64) = w := ⟨_, rfl⟩
    rw [hw] at hf ⊢
    clear hq hw
    xcut (.look (d + 1))
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hf, hd, hprev⟩, hr, zext32_32 _⟩, hacc, hrS, hnb⟩
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      exact hm
    · show 2 * (seqLen x.img.tpi - (d + 1)) < 2 * (seqLen x.img.tpi - (d + 1)) + 1
      omega
  ·
    have h16' : BitVec.setWidth 8 (left (d + 1)) &&& 7#8 = 0#8 := by with_reducible assumption
    have ha : (512#32).ult (left (d + 1)) = true := by with_reducible assumption
    have h16 := (left_low4 _).mp h16'
    have hn : 528 ≤ d + 1 := by
      refine (left_above h16 (Nat.succ_pos d) (by omega)).mp ?_
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at ha
      omega
    xcut (.look (d + 1))
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hok.tpi.on_step hrax0 (Or.inr hn), hd, hprev⟩, (H11 ()).trans (runKey_on _ (Or.inr hn)).symm, zext32_32 _⟩, hacc, hrS, hnb⟩
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      exact hm
    · show 2 * (seqLen x.img.tpi - (d + 1)) < 2 * (seqLen x.img.tpi - (d + 1)) + 1
      omega
  ·
    have h16' : (BitVec.setWidth 8 (left (d + 1)) &&& 7#8 == 0#8) = false := by with_reducible assumption
    have h16 : (d + 1) % 8 ≠ 0 := fun h => by rw [(left_low4 _).mpr h] at h16'; exact absurd h16' (by decide)
    xcut (.look (d + 1))
    · exact ⟨⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hok.tpi.on_step hrax0 (Or.inl h16), hd, hprev⟩, (H11 ()).trans (runKey_on _ (Or.inl h16)).symm, zext32_32 _⟩, hacc, hrS, hnb⟩
    · simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
      exact hm
    · show 2 * (seqLen x.img.tpi - (d + 1)) < 2 * (seqLen x.img.tpi - (d + 1)) + 1
      omega

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkPiRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hz', hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tpi.n) := by rw [hr8]; exact hwP.1
  simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : slotAt x d < x.img.tpi.n := Way.seq_lt _ _ _ _
  have hlen : x.img.tpi.slots.length = x.img.tpi.n := hok.tpi.len
  have hpow : x.img.tpi.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tpi.lg_le
  have hi : s.regs.rdx.toBitVec.toNat = slotAt x d := hrax
  xstep 3
  generalize hA : s.regs.rsi.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := hA ▸ shr32_toNat hsi
  clear hA
  xstep 21
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact bin_exhR hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact bin_exhR hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 (x.img.tpi.limit - x.img.tpi.count)).ult 1#64 = false := by
      assumption
    have hl := hok.tpi.limit_lt
    have hlim : x.img.tpi.count < x.img.tpi.limit := room_pos hcnt (by omega)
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
    have htopN : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
      rw [BitVec.toNat_ofNat]; omega
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws
        | (rw [hsaved.2.2.2.2.2]; exact hwP.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hws)
    refine HotRun.wpS_hotPut (us := x.img.us) (vs := x.img.tpi.slots) (F := ?FF) (by xent) (by show WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - (BitVec.ofNat 64 x.img.top).toNat)); rw [htopN]; exact hTW) (by rw [hlen]; exact hwT)
      hwS hws (by show (BitVec.ofNat 64 x.img.top).toNat + 3 ≤ _; rw [htopN]; exact htop3)
      (by show s.regs.rdx.toBitVec.toNat < _; rw [hlen, hi]; exact hwl) ?_
    intro st
    xrun hk
    xend
    rw [lea_sub32, rng3_eq] at hm
    rw [hdx, pack_loU, pack_hiU hf32, hdi, hA', htopN, hdrL3_fold 7 (by decide), hi,
      sw32_ofNat (show x.img.top < 2 ^ 32 by omega),
      ofNat_add_ofNat, hr8, hsp,
      hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, room_sub1 hlim (by omega)] at hm
    have hmiss := HotOKw.miss_bin2 .pi hok.wf hok.arena hok.tpi hf32 ha32 hnb hz' (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by rw [← hok.top, ← hok.limit]; omega
    obtain ⟨st', hmk, hok'⟩ := StoreImgOK2.miss_bin .pi (by decide) hok hfd had hmiss hroom' hz'
      (fun e he => (hprev e he).1) hlim (ConLecheX86.Hand.F2.HdrBin5.hdrPi5_ok hok.arena hfd had)
      (ConLecheX86.Hand.F2.HdrBin5.hdrPi5_fvr _ _ _)
    refine bin_retR st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.missBin _ _ _ _ _ _, rfl, rfl⟩ ?_
    · show x.st.intern2 (.e (.forallE x.f x.a)) = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]
      exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells, missImgBin2, Bin.setTbl2, Bin.tbl2, HotImg.put_n, put_base,
        put_lg, put_count, put_limit, put_nearB, put_slots, n_mk, BitVec.ofNat_eq_ofNat]
      xsep hm

end ConLecheX86.F2.Prove.Store.MkPi

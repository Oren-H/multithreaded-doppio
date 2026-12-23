import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Prove.Store.MkApp2Cuts
import ConLecheX86.F2.Prove.Store.MkApp2Behind
import ConLecheX86.F2.Prove.Store.MkApp2New
import ConLecheX86.F2.Prove.Store.MkApp2Tags
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.Behind
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Heap.FieldBytes
import ConLecheX86.Hand.F2.HdrMask5

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkApp

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) .probe := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := slot_facts2 hok (by omega)
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : x.slotAt 0 < x.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = x.slotAt 0 := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    have : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
    omega
  have h2' : (BitVec.setWidth 64 (x.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32)).toNat + 3 ≤
      x.img.us.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (x.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32).isLt; omega), hidx]
    exact hsl _ hwl
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hv3 : (x.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hidx]; exact hsl _ hwl
  generalize hv : x.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = v at hv3
  have hslot : x.img.tapp.slot (x.slotAt 0) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  xstep
  ·
    have hz : x.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 = 0#32 := by assumption
    rw [hv] at hz
    rw [hv]
    xrun hk
    xcut (.miss 0)
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, Nat.two_pow_pos _, ?_,
        fun e he => absurd he (Nat.not_lt_zero e), ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
  ·
    have hnz : (x.img.tapp.slots.getD ((s.regs.rdx.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false := by
      assumption
    rw [hv] at hnz
    rw [hv]
    xrun hk
    ·
      have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by
        assumption
      have hb1 : Before x 1 := by
        intro e he
        obtain rfl : e = 0 := by omega
        rw [hslot]
        exact ⟨by rw [zext_toNat]; exact slot_ne_of_beq hnz, notApp_of_ne64 hr9 hf32 hne⟩
      xcut (.step 0)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx,
          next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      · simp only [StoreCells2, HotCellsApp2, HotCells]
        rw [hr8] at hm
        xsep hm
      · show x.img.tapp.n - 0 < 2 ^ 64 + 1
        omega
    ·
      have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by
        assumption
      xend
      rw [hr9] at hu
      obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
      rw [← hslot] at h1 h2
      have hmk := hit_facts hok hwl hf2 hf32 ha32 h1 h2
      refine mk_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow2.refl _, AppStep.refl _⟩ ?_
      · show x.st.mkApp2 x.f x.a = some ((BitVec.setWidth 64 v).toNat, x.st)
        rw [← hslot]; exact hmk
      · show m ⊨ _
        simp only [StoreCells2, HotCellsApp2, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_step {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) (.step d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx0, hd1, hb, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := slot_facts2 hok (by omega)
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells2, HotCellsApp2, HotCells]
  rw [← hr8]
  xstep
  xstep
  have hdx : ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tapp.n - 1)).toNat = x.slotAt (d + 1) := by
    show ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (2 ^ x.img.tapp.lg - 1)).toNat = _
    rw [wrap1_toNat hdx0 (Nat.mod_lt _ (Nat.two_pow_pos _)) hok.tapp.lg_le]
    simp only [Args.slotAt, HotImg.walk]
    show ((x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp x.k) + d) % x.img.tapp.n + 1) % x.img.tapp.n = _
    rw [Nat.mod_add_mod, Nat.add_assoc]
  generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tapp.n - 1) = r at hdx ⊢
  have hwl : x.slotAt (d + 1) < x.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hidx : (r * 4#64).toNat / 4 = x.slotAt (d + 1) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    have : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
    omega
  have h2' : (BitVec.setWidth 64 (x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32)).toNat + 3 ≤
      x.img.us.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32).isLt; omega), hidx]
    exact hsl _ hwl
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hv3 : (x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hidx]; exact hsl _ hwl
  generalize hv : x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32 = v at hv3
  have hslot : x.img.tapp.slot (x.slotAt (d + 1)) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  xstep
  rw [hv]
  xrun hk
  ·
    have hz : v = 0#32 := by assumption
    xcut (.miss (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hd1, ?_, hb, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < x.img.tapp.n - d
      omega
  ·
    have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by
      assumption
    have hnz : (v == 0#32) = false := by assumption
    have hb1 : Before x (d + 1 + 1) := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hb e he
      · rw [hslot]
        exact ⟨by rw [zext_toNat]; exact slot_ne_of_beq hnz, notApp_of_ne64 hr9 hf32 hne⟩
    xcut (.step (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx,
        next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show x.img.tapp.n - (d + 1) < x.img.tapp.n - d
      omega
  ·
    have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by
      assumption
    xend
    rw [hr9] at hu
    obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
    rw [← hslot] at h1 h2
    have hmk := hit_facts hok hwl hf2 hf32 ha32 h1 h2
    refine mk_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, Grow2.refl _, AppStep.refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.setWidth 64 v).toNat, x.st)
      rw [← hslot]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hd, hz, hprev, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : x.slotAt d < x.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = x.slotAt d := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  xstep
  xstep
  generalize hA : s.regs.rsi.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := hA ▸ shr32_toNat hsi
  clear hA
  simp only [n_mk]
  xrun hk
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 (x.img.tapp.limit - x.img.tapp.count)).ult 1#64 = false := by
      assumption
    have hl := hok.tapp.limit_lt
    have hlim : x.img.tapp.count < x.img.tapp.limit := room_pos hcnt (by omega)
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
    rw [hr9, pack_loU, pack_hiU hf32, hdi, hA', htopN, hdr3_fold, hidx, sw32_ofNat (by omega),
      ofNat_add_ofNat, hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, room_sub1 hlim (by omega)] at hm
    have hmiss := ConLecheX86.Prove.Store.HotOKx.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hd hz (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by
      rw [← hok.top, ← hok.arena.len]; exact htop3
    obtain ⟨st', hmk, hok'⟩ := hok.miss_app hfd had hmiss hroom' hd hz (fun e he => (hprev e he).1) hlim
      (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.miss _ _ _ _ _, rfl, Nat.le_refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells, missImg2, HotImg.put_n, put_base, put_lg, put_count,
        put_limit, put_slots, n_mk]
      xsep hm

/-! ## The second entry `st_mk_app_swk`: a probe in progress handed over by the caller -/

/-- The cuts of `st_mk_app_swk`. -/
inductive CutW | entry | step (d : Nat) | miss (d : Nat)

/-- The cuts of `st_mk_app_swk` (the caller's probe `d0` at the entry; the children are the
halves of the key in `r9`). -/
def cutsW (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CutW where
  lab | .entry => "st_mk_app_swk" | .step _ => "st_mk_app_swk__step" | .miss _ => "st_mk_app_swk__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkAppSwkC2.args ⟨x, d0⟩ s ∧ mkAppSwkC2.acc ⟨x, d0⟩ s ∧ RdOK s.regs.rsp.toBitVec 8
    | .step d => fun s => ProbeRegs x t s ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ d + 1 < x.img.tapp.n ∧ Before x (d + 1) ∧ CutAcc x s
    | .miss d => fun s => ProbeRegs x t s ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ d < x.img.tapp.n ∧ x.img.tapp.slot (x.slotAt d) = 0 ∧
        Before x d ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkAppSwkC2.pre ⟨x, d0⟩ t.noMem ∗ R))
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .step d => fun _ => x.img.tapp.n - d
    | .miss _ => fun _ => 0

set_option maxHeartbeats 1000000 in
theorem rw_entry {k : Nat} (hk : XInfixAt code_swk k) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cutsW x d0 R ra t).Region (mkAppRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hr9, hr8, hdx, hd, hrax, himp, hprev, hnb⟩, hacc, hrS⟩ :=
    hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [show mkAppSwkC2.pre ⟨x, d0⟩ t.noMem = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img from rfl]
  rw [← h14, ← h15]
  have hs32 : x.img.tapp.slot (x.slotAt d0) < 2 ^ 32 := (x.img.tapp.slots.getD (x.slotAt d0) 0).isLt
  have he32 : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = x.img.tapp.slot (x.slotAt d0) := by
    rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt hs32]
  xrun hk
  ·
    have hz : BitVec.setWidth 32 s.regs.rax.toBitVec = 0#32 := by assumption
    xcut (.miss d0)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hr9, hr8⟩, hdx, hd, ?_, hprev,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [← he32, hz]; rfl
    · xsep hm
  ·
    have hnz : (BitVec.setWidth 32 s.regs.rax.toBitVec == 0#32) = false := by assumption
    have hne : x.img.tapp.slot (x.slotAt d0) ≠ 0 := by
      rw [← he32]; exact slot_ne_of_beq hnz
    have hb1 : Before x (d0 + 1) := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hprev e he
      · exact ⟨hne, himp hne⟩
    xcut (.step d0)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hr9, hr8⟩, hdx,
        next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
    · xsep hm
    · show x.img.tapp.n - d0 < 2 ^ 64 + 1
      have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
      omega

set_option maxHeartbeats 4000000 in
theorem rw_step {k : Nat} (hk : XInfixAt code_swk k) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) :
    (cutsW x d0 R ra t).Region (mkAppRC.Outcome 0 x R ra t) (.step d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx0, hd1, hb, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hsl := slot_facts2 hok (by omega)
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells2, HotCellsApp2, HotCells]
  rw [← hr8]
  xstep
  xstep
  have hdx : ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tapp.n - 1)).toNat = x.slotAt (d + 1) := by
    show ((s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (2 ^ x.img.tapp.lg - 1)).toNat = _
    rw [wrap1_toNat hdx0 (Nat.mod_lt _ (Nat.two_pow_pos _)) hok.tapp.lg_le]
    simp only [Args.slotAt, HotImg.walk]
    show ((x.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey x.img.tapp x.k) + d) % x.img.tapp.n + 1) % x.img.tapp.n = _
    rw [Nat.mod_add_mod, Nat.add_assoc]
  generalize (s.regs.rdx.toBitVec + 1#64) &&& BitVec.ofNat 64 (x.img.tapp.n - 1) = r at hdx ⊢
  have hwl : x.slotAt (d + 1) < x.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hidx : (r * 4#64).toNat / 4 = x.slotAt (d + 1) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    have : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
    omega
  have h2' : (BitVec.setWidth 64 (x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32)).toNat + 3 ≤
      x.img.us.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32).isLt; omega), hidx]
    exact hsl _ hwl
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hv3 : (x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32).toNat + 3 ≤ x.img.us.length := by
    rw [hidx]; exact hsl _ hwl
  generalize hv : x.img.tapp.slots.getD ((r * 4#64).toNat / 4) 0#32 = v at hv3
  have hslot : x.img.tapp.slot (x.slotAt (d + 1)) = (BitVec.setWidth 64 v).toNat := by
    rw [zext_toNat, ← hv, hidx]; rfl
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  xstep
  rw [hv]
  xrun hk
  ·
    have hu : u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) = s.regs.r9.toBitVec := by
      assumption
    xend
    rw [hr9] at hu
    obtain ⟨h1, h2⟩ := (u64At_key_iff (a := x.a) hf32).1 hu
    rw [← hslot] at h1 h2
    have hmk := hit_facts hok hwl hf2 hf32 ha32 h1 h2
    refine mk_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok, Grow2.refl _, AppStep.refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.setWidth 64 v).toNat, x.st)
      rw [← hslot]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      xsep hm
  ·
    have hne : (u64At x.img.us ((BitVec.setWidth 64 v).toNat + 1) == s.regs.r9.toBitVec) = false := by
      assumption
    have hnz : (v == 0#32) = false := by assumption
    have hb1 : Before x (d + 1 + 1) := by
      intro e he
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · exact hb e he
      · rw [hslot]
        exact ⟨by rw [zext_toNat]; exact slot_ne_of_beq hnz, notApp_of_ne64 hr9 hf32 hne⟩
    xcut (.step (d + 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx,
        next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show x.img.tapp.n - (d + 1) < x.img.tapp.n - d
      omega
  ·
    have hz : v = 0#32 := by assumption
    xcut (.miss (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hd1, ?_, hb, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS, hnb⟩
      rw [hslot, hz]; rfl
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show 0 < x.img.tapp.n - d
      omega

set_option maxHeartbeats 4000000 in
theorem rw_miss {k : Nat} (hk : XInfixAt code_swk k) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cutsW x d0 R ra t).Region (mkAppRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hd, hz, hprev, hacc, hrS, hnb⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  obtain ⟨hf2, hfw, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨ha2, haw, ha32⟩ := kid_facts2 hok had
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells2, HotCellsApp2, HotCells]
  rw [← hr8]
  have hwl : x.slotAt d < x.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  have hidx : (s.regs.rdx.toBitVec * 4#64).toNat / 4 = x.slotAt d := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  xstep
  xstep
  xstep
  generalize hF : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec) = F
  have hF' : F.toNat = x.f := by rw [← hF, hr9]; exact swk_key_lo hf32 ha32
  generalize hA : s.regs.r9.toBitVec >>> 32 = A
  have hA' : A.toNat = x.a := by rw [← hA, hr9]; exact swk_key_hi hf32 ha32
  clear hF hA
  simp only [n_mk]
  xrun hk
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; rw [← SepProp.sepConj_assoc] at hm; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 (x.img.tapp.limit - x.img.tapp.count)).ult 1#64 = false := by
      assumption
    have hl := hok.tapp.limit_lt
    have hlim : x.img.tapp.count < x.img.tapp.limit := room_pos hcnt (by omega)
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
    rw [hr9, pack_loU, pack_hiU hf32, hF', hA', htopN, hdr3_fold, hidx, sw32_ofNat (by omega),
      ofNat_add_ofNat, hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, room_sub1 hlim (by omega)] at hm
    have hmiss := ConLecheX86.Prove.Store.HotOKx.miss_app2 hok.wf hok.arena hok.tapp hf32 ha32 hnb hd hz (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by
      rw [← hok.top, ← hok.arena.len]; exact htop3
    obtain ⟨st', hmk, hok'⟩ := hok.miss_app hfd had hmiss hroom' hd hz (fun e he => (hprev e he).1) hlim
      (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.miss _ _ _ _ _, rfl, Nat.le_refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells, missImg2, HotImg.put_n, put_base, put_lg, put_count,
        put_limit, put_slots, n_mk]
      xsep hm

/-! ## The three entries meet their contracts -/

/-- **`st_mk_app` meets its contract** on every host that holds its code, at every placement `k`: the composition
of its regions. -/
theorem mkApp_meets_room {k kn : Nat} (hk : XInfixAt code k) (hkn : XInfixAt code_new kn) :
    mkAppRC.Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hdi, hsi⟩ := hargs
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .tab => r_tab hk x R ra t hok
         | .beh => r_beh hk x R ra t hok hfd had
         | .new => r_new hkn x R ra t hok hfd had
         | .probe => r_probe hk x R ra t hok hfd had
         | .step d => r_step hk x R ra t hok hfd had d
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hfd, had, hdi, hsi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

theorem mkApp_meets_code {k kn : Nat} (hk : XInfixAt code k) (hkn : XInfixAt code_new kn) :
    mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  intro x R ra t hcall hargs hacc hstk
  exact Runs.mono (mkApp_meets_room hk hkn x R ra t hcall hargs hacc hstk) (fun _ hst => mkAppRC_outcome hst)

/-- **`st_mk_app_new` meets its contract** on every host that holds the code: the same cut table, entered at `new`. -/
theorem new_meets_code {k kn : Nat} (hk : XInfixAt code k) (hkn : XInfixAt code_new kn) :
    mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hr9, htop⟩ := hargs
  refine Runs.mono ((cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .tab => r_tab hk x R ra t hok
         | .beh => r_beh hk x R ra t hok hfd had
         | .new => r_new hkn x R ra t hok hfd had
         | .probe => r_probe hk x R ra t hok hfd had
         | .step d => r_step hk x R ra t hok hfd had d
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .new rfl ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hr9⟩, htop, hacc, hstk.ret (by decide)⟩ hmem) (fun _ hst => mkAppRC_outcome hst)

/-- **`st_mk_app_swk` meets its contract** on every host that holds its code, at every placement `k`: the
composition of its three regions. -/
theorem swk_meets_code {k : Nat} (hk : XInfixAt code_swk k) :
    mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  have hok : StoreImgOK2 x.st x.img := hargs.1
  have hfd : (x.st.decodeE x.f).isSome := hargs.2.1
  have had : (x.st.decodeE x.a).isSome := hargs.2.2.1
  refine Runs.mono ((cutsW x.toArgs x.d R ra t).runs_label
    (fun | .entry => rw_entry hk x.toArgs x.d R ra t
         | .step d => rw_step hk x.toArgs x.d R ra t hok hfd had d
         | .miss d => rw_miss hk x.toArgs x.d R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem) (fun _ hst => mkAppRC_outcome hst)

set_option maxRecDepth 8192 in
omit [XHost] in
theorem code_eq_text : ConLecheX86.Text.Version14.fn.st_mk_app = code ++ code_swk ++ code_new := by rfl

/-- **`st_mk_app` meets its contract at the text.** The code of the text's `st_mk_app`, placed anywhere in any host
program, meets `mkAppC2`: for every store image that stands for an M1 store (`StoreImgOK2`) and every two decodable
children `f` (`rdi`), `a` (`rsi`), the call returns with the System V registers kept and `rax` = the handle `h` with
`Store.mkApp2 f a = some (h, st')`, the image of `st'` in memory (`StoreImgOK2 st' img'`, `Grow2 img img'`); or it
ends at `cl_exhausted` (T_APP at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_app_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k) :
    mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  mkApp_meets_code (XInfixAt.append_left (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (code_eq_text ▸ hk))

/-- `st_mk_app` at the text, with T_APP's room. -/
theorem st_mk_app_meets_room {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k) :
    mkAppRC.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  mkApp_meets_room (XInfixAt.append_left (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (code_eq_text ▸ hk))

/-- **`st_mk_app_swk` meets its contract at the text.** The second entry of the text's `st_mk_app`, entered with a probe
in progress (`r9` = the key, whose halves are f and a, `r8` = T_APP's base, `rdx` = the probe's slot `d`, `rax` = its
handle, every earlier slot occupied by another node), meets `mkAppSwkC2`: the same outcomes as `st_mk_app`. -/
theorem st_mk_app_swk_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k) :
    mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk") :=
  swk_meets_code (XInfixAt.append_right (XInfixAt.append_left (code_eq_text ▸ hk)))

/-- **`st_mk_app_new` meets its contract at the text.** The third entry of the text's `st_mk_app`, entered when the arena ends right
behind the younger child (`r9` = the key), meets `mkAppNewC2`: the same outcomes as `st_mk_app`; the node is made there and not
entered in the table. -/
theorem st_mk_app_new_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_mk_app k) :
    mkAppNewC2.Meets 0 (Kraken.Labels.label! "st_mk_app_new") :=
  new_meets_code (XInfixAt.append_left (XInfixAt.append_left (code_eq_text ▸ hk))) (XInfixAt.append_right (code_eq_text ▸ hk))

end ConLecheX86.F2.Prove.Store.MkApp

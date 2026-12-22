import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import X86WP.Heap.FieldBytes
import ConLecheX86.Hand.F2.HdrMask5

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkApp

variable [XHost]

/-- The cuts of `st_mk_app`. -/
inductive Cut | entry | probe | step (d : Nat) | miss (d : Nat)

/-- The registers every probe cut keeps: the caller's frame, the key in `r9`, T_APP's base in `r8`. -/
def ProbeRegs (x : Args) (t : MachineData) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.r9.toBitVec = x.k ∧ s.regs.r8.toBitVec = x.img.tapp.base

/-- The probes before `d` met occupied slots whose node is not `app f a`. -/
def Before (x : Args) (d : Nat) : Prop :=
  ∀ e, e < d → x.img.tapp.slot (x.slotAt e) ≠ 0 ∧ NotApp x.img.us (x.img.tapp.slot (x.slotAt e)) x.f x.a

/-- What every cut may access: the store's bytes and the return cell. -/
def CutAcc (x : Args) (s : MachineData) : Prop :=
  StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ RdOK s.regs.rsp.toBitVec 8

/-- The cut table of `st_mk_app`. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "st_mk_app" | .probe => "st_mk_app__probe" | .step _ => "st_mk_app__step"
      | .miss _ => "st_mk_app__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkAppC2.args x s ∧ mkAppC2.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe => fun s => ProbeRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt 0 ∧ CutAcc x s
    | .step d => fun s => ProbeRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ d + 1 < x.img.tapp.n ∧ Before x (d + 1) ∧ CutAcc x s
    | .miss d => fun s => ProbeRegs x t s ∧ s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a * 2 ^ 32 ∧
        s.regs.rdx.toBitVec.toNat = x.slotAt d ∧ d < x.img.tapp.n ∧ x.img.tapp.slot (x.slotAt d) = 0 ∧
        Before x d ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkAppC2.pre x t.noMem ∗ R))
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .probe => fun _ => 2 ^ 64 + 1
    | .step d => fun _ => x.img.tapp.n - d
    | .miss _ => fun _ => 0

theorem mkAppC2_pre (x : Args) (t : MachineData) :
    mkAppC2.pre x t = StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := rfl

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem mk_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    mkAppC2.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨rfl, hsp, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_mk_app`: what the contract's outcome asks, from the result and the memory. -/
theorem mk_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.mkApp2 x.f x.a = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ R)) :
    mkAppC2.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mkAppC2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (SepProp.pure_intro hres))

/-- `shlq $32, %rsi; leaq (%rsi,%rdi), %r9` is the key `pack f a`: the shifted second child has zero low bits. -/
theorem key_regs_add {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 + x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64)]
  omega

/-- The second child shifted up by 32 bits (`shlq $32, %rsi`). -/
theorem shl32_toNat {y : BitVec 64} {a : Nat} (hy : y.toNat = a) (ha : a < 2 ^ 32) :
    (y <<< 32).toNat = a * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, hy, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

/-- The second child shifted back (`shrq $32, %rsi`). -/
theorem shr32_toNat {y : BitVec 64} {a : Nat} (hy : y.toNat = a * 2 ^ 32) : (y >>> 32).toNat = a := by
  rw [BitVec.toNat_ushiftRight, hy, Nat.shiftRight_eq_div_pow]
  omega

/-- The key's low half (`movl %r9d, %esi`) is its first child. -/
theorem swk_key_lo {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (pack f a))).toNat = f := by
  have hp : (pack f a).toNat = f + a * 2 ^ 32 := by
    unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hp]
  omega

/-- The key's high half (`movq %r9, %rdi; shrq $32, %rdi`) is its second child. -/
theorem swk_key_hi {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) : (pack f a >>> 32).toNat = a := by
  have hp : (pack f a).toNat = f + a * 2 ^ 32 := by
    unfold pack; rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [BitVec.toNat_ushiftRight, hp, Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkAppC2.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkAppC2_pre]
  simp only [StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  obtain ⟨-, -, hf32⟩ := kid_facts2 hok hfd
  obtain ⟨-, -, ha32⟩ := kid_facts2 hok had
  have hkey := key_regs_add hdi hsi hf32 ha32
  xrun hk
  xcut .probe
  · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hkey, rfl⟩, hdi, shl32_toNat hsi ha32, ?_,
      ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
    show (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 +
      s.regs.rdi.toBitVec)) * (BitVec.ofNat 64 x.img.tapp.limit).unsigned) >>> 64)).toNat = x.slotAt 0
    rw [hkey, ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit _ _ (Nat.le_of_lt hok.tapp.limit_lt) hok.tapp.lg_le]
    simp only [Args.slotAt, Args.k, HotImg.walk, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (HotImg.home_lt _ _ hok.tapp.lg_pos hok.tapp.lg_le)]
  · simp only [StoreCells2, HotCellsApp2, HotCells]
    xsep hm

omit [XHost] in
/-- Units `h+1`, `h+2` read as ONE 64-bit word (a probe's `cmpq %r9, 4(..)`, `u64At`) are the key `pack f a`
exactly when they are `f` and `a` (`f < 2 ^ 32`). -/
theorem u64At_key_iff {us : List (BitVec 32)} {h f a : Nat} (hf : f < 2 ^ 32) :
    u64At us (h + 1) = pack f a ↔
      (us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ us.getD (h + 2) 0#32 = BitVec.ofNat 32 a) := by
  constructor
  · intro he
    refine ⟨?_, ?_⟩
    · rw [← WordsU.u64At_lo us (h + 1), he, pack_loU]
    · rw [show h + 2 = h + 1 + 1 by omega, ← WordsU.u64At_hi us (h + 1), he, pack_hiU hf]
  · rintro ⟨h1, h2⟩
    exact u64At_eq_packU h1 h2 hf

omit [XHost] in
/-- The 64-bit compare of a probe with the key failed: the slot's node is not `app f a`. -/
theorem notApp_of_ne64 {us : List (BitVec 32)} {h f a : Nat} {r : BitVec 64} (hr : r = pack f a)
    (hf : f < 2 ^ 32) (hne : (u64At us (h + 1) == r) = false) : NotApp us h f a := by
  rintro ⟨h1, h2⟩
  rw [(u64At_key_iff (us := us) (h := h) (a := a) hf).2 ⟨h1, h2⟩, hr] at hne
  simp at hne

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppC2.Outcome 0 x R ra t) .probe := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hacc, hrS⟩ := hpre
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
        fun e he => absurd he (Nat.not_lt_zero e), ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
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
          next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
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
        ⟨?_, hok, Grow2.refl _⟩ ?_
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
    (cuts x R ra t).Region (mkAppC2.Outcome 0 x R ra t) (.step d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx0, hd1, hb, hacc, hrS⟩ := hpre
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
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hd1, ?_, hb, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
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
        next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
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
      ⟨?_, hok, Grow2.refl _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.setWidth 64 v).toNat, x.st)
      rw [← hslot]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
      xsep hm

/-! ## The header unit of a new app node, as the miss blocks compute it -/

/-- The height class of the new header as the miss block computes it: the masked height field `m` of the child with
the larger low half, plus one class by a 16-bit add whose carry means "saturated", then the saturation cell. -/
def hdrH3 (x y : BitVec 32) : BitVec 32 :=
  if decide (65536 ≤ 4096 + (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true then y
      else x) &&& 61440#32)).toNat) = true then 61440#32
  else BitVec.setWidth 32 ((BitVec.setWidth 64 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true then y
      else x) &&& 61440#32)).replaceLow (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true
      then y else x) &&& 61440#32) + 4096#16))

def hdrApp3 (x y : BitVec 32) : BitVec 32 :=
  BitVec.setWidth 32 ((BitVec.setWidth 64 (if x.ult y = true then y else x)).replaceLow
    (BitVec.setWidth 16 (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) + BitVec.setWidth 64 (hdrH3 x y) + 5#64)))

theorem hdrH3_eq (x y : BitVec 32) : hdrH3 x y = hdrC x y := by
  have hH : (61440#32).toNat = 61440 := by decide
  have ex : (x &&& 61440#32).toNat = 4096 * (x.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have ey : (y &&& 61440#32).toNat = 4096 * (y.toNat / 4096 % 16) := by rw [BitVec.toNat_and, hH, and_H]
  have hp : x.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  have hq : y.toNat / 4096 % 16 < 16 := Nat.mod_lt _ (by decide)
  unfold hdrH3 hdrC
  rw [hdrH_eq]
  dsimp only
  have hm : ∃ j, j < 16 ∧
      (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32 else x &&& 61440#32).toNat =
        4096 * j := by
    split
    · exact ⟨_, hq, ey⟩
    · exact ⟨_, hp, ex⟩
  obtain ⟨j, hj, ej⟩ := hm
  generalize (if BitVec.ult (x &&& 61440#32) (y &&& 61440#32) = true then y &&& 61440#32
    else x &&& 61440#32) = a at ej ⊢
  have e16 : (BitVec.setWidth 16 a).toNat = 4096 * j := by
    rw [BitVec.toNat_setWidth, ej]; omega
  have ec : (a + 4096#32).toNat = 4096 * (j + 1) := by
    rw [BitVec.toNat_add, ej]; simp only [BitVec.toNat_ofNat]; omega
  rw [e16]
  by_cases h15 : j = 15
  · subst h15
    have : (61440#32).ult (a + 4096#32) = true := by
      rw [BitVec.ult_eq_decide, decide_eq_true_eq, ec, hH]; omega
    simp [this]
  · have hd : decide (65536 ≤ 4096 + 4096 * j) = false := by
      rw [decide_eq_false_iff_not]; omega
    have hn : (61440#32).ult (a + 4096#32) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, ec, hH]; omega
    rw [hd, hn]
    simp only [Bool.false_eq_true, ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_replaceLow _ _ (by decide), ec, BitVec.toNat_add, e16]
    simp only [BitVec.toNat_setWidth, ej, X86WP.Heap.fld, BitVec.toNat_ofNat]
    have e1 : (4096 * j + 4096 % 2 ^ 16) % 2 ^ 16 = 4096 * (j + 1) := by omega
    have e2 : 4096 * j % 2 ^ 64 / 2 ^ 16 % 2 ^ (64 - 16) = 0 := by
      rw [Nat.mod_eq_of_lt (by omega : 4096 * j < 2 ^ 64)]
      rw [Nat.div_eq_of_lt (by omega : 4096 * j < 2 ^ 16)]
    rw [e1, e2]
    omega

def hdrApp5 (x y : BitVec 32) : BitVec 32 :=
  (((x ||| y) &&& 3840#32 ||| hdrR x y) ||| hdrC x y) ||| 5#32

/-- `hdrApp5` as a sum of its disjoint fields. -/
theorem hdrApp5_toNat (x y : BitVec 32) : ∃ k, k < 16 ∧
    ((hdrApp5 x y).setWidth 64).toNat = 5 + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) + 4096 * k +
      65536 * max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) := by
  have hm : max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) < 65536 := by
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat x y
  exact ⟨k, hk, ConLecheX86.Hand.F2.HdrMask5.word_toNat5 x y (hdrR x y) (hdrC x y) 5#32 (hdrR_toNat _ _) hm ec hk
    (by decide)⟩

theorem hdrApp3_eq (x y : BitVec 32) : hdrApp3 x y = hdrApp5 x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hm : max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) < 65536 := by
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat x y
  have h2 : ((hdrApp5 x y).setWidth 64).toNat = (5#32).toNat + 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) +
      4096 * k + 65536 * max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) :=
    ConLecheX86.Hand.F2.HdrMask5.word_toNat5 x y (hdrR x y) (hdrC x y) 5#32 (hdrR_toNat _ _) hm ec hk (by decide)
  have hl2 := (hdrApp5 x y).isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h2
  apply BitVec.eq_of_toNat_eq
  rw [h2]
  unfold hdrApp3
  rw [hdrH3_eq]
  have hF : ((x ||| y) &&& 3840#32).toNat = 256 * ((x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4) := by
    rw [ConLecheX86.Hand.F2.HdrMask5.flags5_toNat, BitVec.toNat_or]
  have hg : (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4 < 16 := Nat.mod_lt _ (by decide)
  have hP : (if x.ult y = true then y else x).toNat / 65536 = max (x.toNat / 65536 % 65536) (y.toNat / 65536 % 65536) := by
    split
    · rename_i h
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
      rw [Nat.max_def]; split <;> omega
    · rename_i h
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h
      rw [Nat.max_def]; split <;> omega
  have hPl := (if x.ult y = true then y else x).isLt
  generalize (x.toNat ||| y.toNat) / 2 ^ 8 % 2 ^ 4 = g at hF hg h2 ⊢
  have hS : (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) + BitVec.setWidth 64 (hdrC x y) + 5#64).toNat =
      256 * g + 4096 * k + 5 := by
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, hF, ec, BitVec.toNat_ofNat]
    omega
  generalize (if x.ult y = true then y else x) = P at hP hPl ⊢
  rw [BitVec.toNat_setWidth, toNat_replaceLow _ _ (by decide), BitVec.toNat_setWidth, hS,
    BitVec.toNat_setWidth]
  simp only [X86WP.Heap.fld]
  have e1 : (256 * g + 4096 * k + 5) % 2 ^ 16 = 256 * g + 4096 * k + 5 := Nat.mod_eq_of_lt (by omega)
  have e2 : P.toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ (64 - 16) = P.toNat / 65536 := by
    rw [Nat.mod_eq_of_lt (by omega : P.toNat < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, hP]
  have h5 : (5#32).toNat = 5 := rfl
  rw [h5]
  omega

/-- `hdrApp3` unfolded, in the form the symbolic run of the miss block leaves in memory. -/
theorem hdr3_fold (x y : BitVec 32) :
    BitVec.setWidth 32 ((BitVec.setWidth 64 (if x.ult y = true then y else x)).replaceLow
      (BitVec.setWidth 16 (BitVec.setWidth 64 ((x ||| y) &&& 3840#32) +
        BitVec.setWidth 64 (if decide (65536 ≤ 4096 + (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult
            (BitVec.setWidth 16 y) = true then y else x) &&& 61440#32)).toNat) = true then 61440#32
          else BitVec.setWidth 32 ((BitVec.setWidth 64 ((if (BitVec.setWidth 16 x).ult (BitVec.setWidth 16 y) = true
            then y else x) &&& 61440#32)).replaceLow (BitVec.setWidth 16 ((if (BitVec.setWidth 16 x).ult
            (BitVec.setWidth 16 y) = true then y else x) &&& 61440#32) + 4096#16))) + 5#64))) = hdrApp5 x y :=
  hdrApp3_eq x y

/-- `HotImg.n` of a record written out field by field: `2 ^ lg`. -/
theorem n_mk {b : BitVec 64} {l c m : Nat} {sl : List (BitVec 32)} : (HotImg.mk b l c m sl).n = 2 ^ l := rfl

/-- The miss block's `subq $1` on T_APP's room word `limit - count`, when room is left: the room after the put. -/
theorem room_sub1 {L C : Nat} (h : C < L) (h2 : L < 2 ^ 64) :
    BitVec.ofNat 64 (L - C) - 1#64 = BitVec.ofNat 64 (L - (C + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The miss block's `jb` not taken: the room word `limit - count` is not zero, so `count < limit`. -/
theorem room_pos {L C : Nat} (h : (BitVec.ofNat 64 (L - C)).ult 1#64 = false) (h2 : L < 2 ^ 64) : C < L := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  have : (1#64).toNat = 1 := by decide
  omega

theorem hdrApp5_ok {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {f a : Nat}
    (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome) :
    HdrOK ((hdrApp5 (us.getD f 0) (us.getD a 0)).setWidth 64) (.e (.app f a)) (hdrOf st (.e (.app f a)))
      (st.resOf (.e (.app f a))) := by
  obtain ⟨vf, hvf⟩ := live_of_decodeE hf
  obtain ⟨entf, hentf, -⟩ := node?_eq_some hvf
  obtain ⟨va, hva⟩ := live_of_decodeE ha
  obtain ⟨enta, henta, -⟩ := node?_eq_some hva
  have HF := (har.node f entf hentf).1
  have HA := (har.node a enta henta).1
  have hdf : st.hdrD f = entf.hdr := by unfold Store.hdrD Store.hdr?; rw [hentf]; rfl
  have hda : st.hdrD a = enta.hdr := by unfold Store.hdrD Store.hdr?; rw [henta]; rfl
  unfold hdrAt at HF HA
  generalize us.getD f 0 = wx at HF ⊢
  generalize us.getD a 0 = wy at HA ⊢
  have sx : (wx.setWidth 64).toNat = wx.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := wx.isLt; omega)
  have sy : (wy.setWidth 64).toNat = wy.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := wy.isLt; omega)
  obtain ⟨k, hk, e⟩ := hdrApp5_toNat wx wy
  have bf8 : wx.toNat.testBit 8 = entf.hdr.fv := bool_eq_of (by rw [← sx, ← fld1_iff]; exact HF.fv)
  have ba8 : wy.toNat.testBit 8 = enta.hdr.fv := bool_eq_of (by rw [← sy, ← fld1_iff]; exact HA.fv)
  have bf9 : wx.toNat.testBit 9 = entf.hdr.lp := bool_eq_of (by rw [← sx, ← fld1_iff]; exact HF.lp)
  have ba9 : wy.toNat.testBit 9 = enta.hdr.lp := bool_eq_of (by rw [← sy, ← fld1_iff]; exact HA.lp)
  have bf10 : wx.toNat.testBit 10 = !st.resBit f := bool_eq_of (by
    rw [← sx, ← fld1_iff, HF.nres]; cases st.resBit f <;> simp)
  have ba10 : wy.toNat.testBit 10 = !st.resBit a := bool_eq_of (by
    rw [← sy, ← fld1_iff, HA.nres]; cases st.resBit a <;> simp)
  have hlf : wx.toNat / 65536 % 65536 = entf.hdr.lbr := by rw [← HF.lbr]; unfold ConLecheX86.Prove.Store.fld; rw [sx]
  have hla : wy.toNat / 65536 % 65536 = enta.hdr.lbr := by rw [← HA.lbr]; unfold ConLecheX86.Prove.Store.fld; rw [sy]
  have hmx : max entf.hdr.lbr enta.hdr.lbr < 65536 := by
    rw [← hlf, ← hla, Nat.max_def]; split <;> omega
  rw [hlf, hla] at e
  generalize hO : wx.toNat ||| wy.toNat = O at e
  have hOb : ∀ j, O.testBit j = (wx.toNat.testBit j || wy.toNat.testBit j) := by
    intro j
    rw [← hO, Nat.testBit_or]
  have bitO : ∀ j, (O / 2 ^ j % 2 = 1) = (O.testBit j = true) := fun j => by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  generalize hM : max entf.hdr.lbr enta.hdr.lbr = Mx at e hmx
  have hres : st.resOf (.e (.app f a)) = (st.resBit f && st.resBit a) := rfl
  have hhdr : hdrOf st (.e (.app f a)) =
      { lbr := max entf.hdr.lbr enta.hdr.lbr, fv := entf.hdr.fv || enta.hdr.fv,
        lp := entf.hdr.lp || enta.hdr.lp } := by
    simp only [hdrOf, hdf, hda]
  rw [hhdr, hres]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ConLecheX86.Prove.Store.fld _ 0 8 = 5
    unfold ConLecheX86.Prove.Store.fld
    rw [e]
    omega
  · rw [show ConLecheX86.Prove.Store.fld ((hdrApp5 wx wy).setWidth 64) 8 1 = O / 2 ^ 8 % 2 by unfold ConLecheX86.Prove.Store.fld; rw [e]; omega, bitO,
      hOb 8, bf8, ba8]
  · rw [show ConLecheX86.Prove.Store.fld ((hdrApp5 wx wy).setWidth 64) 9 1 = O / 2 ^ 9 % 2 by unfold ConLecheX86.Prove.Store.fld; rw [e]; omega, bitO,
      hOb 9, bf9, ba9]
  · rw [show ConLecheX86.Prove.Store.fld ((hdrApp5 wx wy).setWidth 64) 10 1 = O / 2 ^ 10 % 2 by unfold ConLecheX86.Prove.Store.fld; rw [e]; omega, bitO,
      hOb 10, bf10, ba10]
    cases st.resBit f <;> cases st.resBit a <;> simp
  · show ConLecheX86.Prove.Store.fld _ 16 16 = max entf.hdr.lbr enta.hdr.lbr
    rw [hM]
    unfold ConLecheX86.Prove.Store.fld
    rw [e]
    omega

omit [XHost] in
theorem hdrApp5_fvr (us : List (BitVec 32)) (f a : Nat) :
    FvrW ((hdrApp5 (us.getD f 0) (us.getD a 0)).setWidth 64) us (.e (.app f a)) := by
  show decide (ConLecheX86.Prove.Store.fld ((hdrApp5 (us.getD f 0) (us.getD a 0)).setWidth 64) 11 1 = 1) = (bit11 us f || bit11 us a)
  have hm : max ((us.getD f 0).toNat / 65536 % 65536) ((us.getD a 0).toNat / 65536 % 65536) < 65536 := by
    rw [Nat.max_def]; split <;> omega
  obtain ⟨k, hk, ec⟩ := hdrC_toNat (us.getD f 0) (us.getD a 0)
  unfold bit11 hdrAt
  exact ConLecheX86.Hand.F2.HdrMask5.fld11_word5 _ _ (hdrR _ _) (hdrC _ _) 5#32 (hdrR_toNat _ _) hm ec hk
    (by decide)

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppC2.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdi, hsi, hdx, hd, hz, hprev, hacc, hrS⟩ := hpre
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
    have hmiss := hok.tapp.miss_app2 hok.wf hok.arena hf32 ha32 hd hz (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by
      rw [← hok.top, ← hok.arena.len]; exact htop3
    obtain ⟨st', hmk, hok'⟩ := hok.miss_app hfd had hmiss hroom' hd hz (fun e he => (hprev e he).1) hlim
      (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.miss _ _ _ _ _⟩ ?_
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
    (cutsW x d0 R ra t).Region (mkAppC2.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hr9, hr8, hdx, hd, hrax, himp, hprev⟩, hacc, hrS⟩ :=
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
        ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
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
        next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
    · xsep hm
    · show x.img.tapp.n - d0 < 2 ^ 64 + 1
      have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
      omega

set_option maxHeartbeats 4000000 in
theorem rw_step {k : Nat} (hk : XInfixAt code_swk k) (x : Args) (d0 : Nat) (R : SepProp) (ra : Int64)
    (t : MachineData) (hok : StoreImgOK2 x.st x.img)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) (d : Nat) :
    (cutsW x d0 R ra t).Region (mkAppC2.Outcome 0 x R ra t) (.step d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx0, hd1, hb, hacc, hrS⟩ := hpre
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
      ⟨?_, hok, Grow2.refl _⟩ ?_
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
        next_lt hok.tapp (fun e he => (hb1 e he).1), hb1, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
    · simp only [StoreCells2, HotCellsApp2, HotCells]
      rw [hr8] at hm
      xsep hm
    · show x.img.tapp.n - (d + 1) < x.img.tapp.n - d
      omega
  ·
    have hz : v = 0#32 := by assumption
    xcut (.miss (d + 1))
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hd1, ?_, hb, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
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
    (cutsW x d0 R ra t).Region (mkAppC2.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hr9, hr8⟩, hdx, hd, hz, hprev, hacc, hrS⟩ := hpre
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
    have hmiss := hok.tapp.miss_app2 hok.wf hok.arena hf32 ha32 hd hz (fun e he => (hprev e he).2)
    have hroom' : x.st.top + 3 ≤ x.st.cap := by
      rw [← hok.top, ← hok.arena.len]; exact htop3
    obtain ⟨st', hmk, hok'⟩ := hok.miss_app hfd had hmiss hroom' hd hz (fun e he => (hprev e he).1) hlim
      (hdrApp5_ok hok.arena hfd had) (hdrApp5_fvr _ _ _)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow2.miss _ _ _ _ _⟩ ?_
    · show x.st.mkApp2 x.f x.a = some ((BitVec.ofNat 64 x.img.top).toNat, st')
      rw [htopN, hok.top]; exact hmk
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells, missImg2, HotImg.put_n, put_base, put_lg, put_count,
        put_limit, put_slots, n_mk]
      xsep hm

/-! ## The two entries meet their contracts -/

/-- **`st_mk_app` meets its contract** on every host that holds its code, at every placement `k`: the composition
of the four regions. -/
theorem mkApp_meets_code {k : Nat} (hk : XInfixAt code k) :
    mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hdi, hsi⟩ := hargs
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .probe => r_probe hk x R ra t hok hfd had
         | .step d => r_step hk x R ra t hok hfd had d
         | .miss d => r_miss hk x R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hfd, had, hdi, hsi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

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
  exact (cutsW x.toArgs x.d R ra t).runs_label
    (fun | .entry => rw_entry hk x.toArgs x.d R ra t
         | .step d => rw_step hk x.toArgs x.d R ra t hok hfd had d
         | .miss d => rw_miss hk x.toArgs x.d R ra t d hok hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

set_option maxRecDepth 8192 in
omit [XHost] in
theorem code_eq_text : ConLecheX86.Text.Version9.fn.st_mk_app = code ++ code_swk := by rfl

/-- **`st_mk_app` meets its contract at the text.** The code of the text's `st_mk_app`, placed anywhere in any host
program, meets `mkAppC2`: for every store image that stands for an M1 store (`StoreImgOK2`) and every two decodable
children `f` (`rdi`), `a` (`rsi`), the call returns with the System V registers kept and `rax` = the handle `h` with
`Store.mkApp2 f a = some (h, st')`, the image of `st'` in memory (`StoreImgOK2 st' img'`, `Grow2 img img'`); or it
ends at `cl_exhausted` (T_APP at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_app_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_app k) :
    mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  mkApp_meets_code (XInfixAt.append_left (code_eq_text ▸ hk))

/-- **`st_mk_app_swk` meets its contract at the text.** The second entry of the text's `st_mk_app`, entered with a probe
in progress (`r9` = the key, whose halves are f and a, `r8` = T_APP's base, `rdx` = the probe's slot `d`, `rax` = its
handle, every earlier slot occupied by another node), meets `mkAppSwkC2`: the same outcomes as `st_mk_app`. -/
theorem st_mk_app_swk_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version9.fn.st_mk_app k) :
    mkAppSwkC2.Meets 0 (Kraken.Labels.label! "st_mk_app_swk") :=
  swk_meets_code (XInfixAt.append_right (code_eq_text ▸ hk))

end ConLecheX86.F2.Prove.Store.MkApp

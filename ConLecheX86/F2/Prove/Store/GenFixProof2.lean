import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.AppKeepGen
import ConLecheX86.F2.Prove.Store.GenFixCode2
import ConLecheX86.Prove.Store.GenFixProof
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Core2
import ConLecheX86.F2.Store.FixLemmas2
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenFix
open_if_ns ConLecheX86.Prove.Store.GenFix ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

inductive Cut | entry | probe (d : Nat) | chk (d : Nat) | tag (d : Nat) | miss (d : Nat)

abbrev Args.slotAt (x : Args) (d : Nat) : Nat := x.g.walk (x.g.home x.v) d

/-- The facts of the ghost values alone. -/
def ArgsOK (x : Args) : Prop :=
  StoreImgOK2 x.st x.img ∧ GenOKx x.st x.g ∧ PayloadOK2 x.st x.img.us ∧ x.st.KidsOK x.v ∧
    x.v.entered = true ∧ x.v.fits = true

def ProbeRegs (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  ArgsOK x ∧ FixRegs x.st x.img.us x.v s ∧ genFixRC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.rcx.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  s.regs.rax.toBitVec.toNat = 8 * x.slotAt d ∧ d < x.g.n ∧
  ∀ e, e < d → x.g.slot (x.slotAt e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (x.slotAt e)) ≠ some x.v

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_gen_fix" | .probe _ => "st_gen_fix__probe" | .chk _ => "st_gen_fix__chk"
    | .tag _ => "st_gen_fix__tag" | .miss _ => "st_gen_fix__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        genFixRC.args x s ∧ genFixRC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe d => ProbeRegs x t d
    | .chk d => fun s => ProbeRegs x t d s ∧ (s.regs.r11.toBitVec = 0#64 ↔ x.g.slot (x.slotAt d) = 0#64) ∧
        (x.g.slot (x.slotAt d) ≠ 0#64 → x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v)
    | .tag d => fun s => ProbeRegs x t d s ∧ s.regs.r11.toBitVec = x.g.slot (x.slotAt d) ∧
        (x.g.slot (x.slotAt d)).toNat % 2 ^ 32 = hash32 x.v
    | .miss d => fun s => ProbeRegs x t d s ∧ x.g.slot (x.slotAt d) = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (genFixRC.pre x t.noMem ∗ R))
    | .probe _ | .chk _ | .tag _ | .miss _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => 2 * (x.g.n - d) + 3
    | .tag d => fun _ => 2 * (x.g.n - d) + 2
    | .chk d => fun _ => 2 * (x.g.n - d) + 1
    | .miss _ => fun _ => 0

theorem genFixRC_pre (x : Args) (t : MachineData) :
    genFixRC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g) := rfl

omit [XHost] in
/-- A one-byte xor into the low byte of a 64-bit register (`xorb`) is the 64-bit xor with the byte zero-extended. -/
theorem xorb_low (X r : BitVec 64) :
    X.replaceLow (X.setWidth 8 ^^^ r.setWidth 8) =
      X ^^^ BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 r)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_xor]
  show (X.drop 8 ++ (X.setWidth 8 ^^^ r.setWidth 8)).getLsbD i = _
  rw [BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    simp [h8, h32]
  · simp [h8, BitVec.drop, BitVec.getLsbD_extractLsb']
    have e1 : i - 8 < 56 := by omega
    have e2 : 8 + (i - 8) = i := by omega
    simp [e1, e2]

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit, hregs⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs⟩ :=
    hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [genFixRC_pre]
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hvar := gen_genFixed_genVar hfx
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  xrun hk
  rw [xorb_low, h64_ok hvar hhdr.tag hrsi hrdx]
  xcut (.probe 0)
  · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
      ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, rfl, ?_, ?_, n_pos _, ?_⟩
    · exact hash32_reg hvar
    · exact rax_ok' hg.lg_pos hg.lg_le
    · intro e he; omega
  · rw [hsp, h14, h15] at hm
    simp only [StoreCells2, HotCells, GenCells]
    xsep hm
  · have hn := n_le x.g hg.lg_le
    show 2 * (x.g.n - 0) + 3 < 2 ^ 64
    omega

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem fix_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    genFixRC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh (t := t.noMem) (s := st.noMem) hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_gen_fix`: what the contract's outcome asks, from the result and the memory. -/
theorem fix_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (g' : GenImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.intern2 x.v = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ GenOKx st' g' ∧
      PayloadOK2 st' img'.us ∧ Grow2 x.img img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg ∧
      (∀ w ∈ freshW x.v, Fresh02 x.img img' st.regs.rax.toBitVec.toNat w) ∧
      Pad02 x.img img' st.regs.rax.toBitVec.toNat ∧ AppKeep x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ R)) :
    genFixRC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [genFixRC, withPost, genFixC, GenMadeRPost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro hres)))

omit [XHost] in
/-- The tag byte compare at a unit against `dil`: the unit's tag field is `rdi`'s. -/
theorem tag_unit_eq {u : BitVec 32} {w : BitVec 64} (h : BitVec.setWidth 8 u = BitVec.setWidth 8 w) :
    (u.toNat % 256) = ConLecheX86.Prove.Store.fld w 0 8 := by
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at e
  unfold ConLecheX86.Prove.Store.fld
  simpa using e

omit [XHost] in
theorem tag_unit_ne {u : BitVec 32} {w : BitVec 64}
    (h : (BitVec.setWidth 8 u == BitVec.setWidth 8 w) = false) : (u.toNat % 256) ≠ ConLecheX86.Prove.Store.fld w 0 8 := by
  intro he
  have e : BitVec.setWidth 8 u = BitVec.setWidth 8 w := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    unfold ConLecheX86.Prove.Store.fld at he
    simpa using he
  rw [e] at h
  simp at h

omit [XHost] in
/-- A unit that is 0 never matches the tag byte of a word whose tag field is not 0 (the compare of an empty slot's
handle 0 against `dil`). -/
theorem tag_unit_zero_ne {u : BitVec 32} {w : BitVec 64} (hu : u = 0#32)
    (hw : ConLecheX86.Prove.Store.fld w 0 8 ≠ 0) : (BitVec.setWidth 8 u == BitVec.setWidth 8 w) = false := by
  cases h : (BitVec.setWidth 8 u == BitVec.setWidth 8 w)
  · rfl
  · exfalso
    apply hw
    rw [← tag_unit_eq (beq_iff_eq.mp h), hu]
    rfl

omit [XHost] in
/-- At `st_gen_fix__tag` and after it, `r11 >>> 32` is the slot's handle: 0 exactly when the slot is empty (an
occupied slot's handle is at least 1). -/
theorem hdl_zero_iff {x : Args} (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) {i : Nat} (hi : i < x.g.n)
    {r : BitVec 64} (hr : r = x.g.slot i) : (r >>> 32 = 0#64 ↔ x.g.slot i = 0#64) := by
  have hhd : (r >>> 32).toNat = x.g.hdl i := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr]; rfl
  constructor
  · intro h0
    refine Classical.byContradiction fun hs => ?_
    obtain ⟨_, _, _, hh1, _⟩ := hg.occupied hok.wf hi hs
    have e := congrArg BitVec.toNat h0
    rw [hhd] at e
    simp at e
    omega
  · intro hs
    apply BitVec.eq_of_toNat_eq
    rw [hhd]
    show (x.g.slot i).toNat / 2 ^ 32 = 0
    rw [hs]; rfl

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_gen_fix__probe`: the slot at step `d` is loaded and its low half compared with the hash. -/
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : x.slotAt d < x.g.n := x.g.walk_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  xrun hk
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    rw [hr10] at hlo
    have hh := low_eq hlo
    rw [hi] at hh
    xcut (.tag d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, hh⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slots.getD (x.slotAt d) 0#64
      rw [hi]
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    rw [hr10] at hlne
    have hl := low_ne hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        ?_, ?_⟩
      · show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 ↔ x.g.slots.getD (x.slotAt d) 0#64 = 0#64
        rw [hi]
      · intro hs
        exact hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inl hl)
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_gen_fix__chk`: an empty slot goes to the miss; past an occupied slot (another node) the next slot is loaded
and its low half compared with the hash. -/
theorem r_chk {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.chk d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hz11, hocc⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : x.slotAt d < x.g.n := x.g.walk_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  have hnext : x.g.slot (x.slotAt d) ≠ 0#64 → x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v → d + 1 < x.g.n := by
    intro hs _
    refine Nat.lt_of_not_le fun hc => ?_
    obtain ⟨de, hde, hz⟩ := hg.exists_empty (x.g.home x.v)
    rcases Nat.lt_or_ge de d with h | h
    · exact (hprev de h).1 hz
    · have : de = d := by omega
      subst this; exact hs hz
  have hrax1 : ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat =
      8 * x.slotAt (d + 1) := by
    show _ = 8 * x.g.walk (x.g.home x.v) (d + 1)
    rw [wrap8 x.g hrax hwl hg.lg_le, GenImg.walk_succ]
  have hwl1 : x.slotAt (d + 1) < x.g.n := x.g.walk_lt _ _
  have hi1 : ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8 = x.slotAt (d + 1) := by
    omega
  xrun hk
  ·
    have h0 : s.regs.r11.toBitVec = 0#64 := by assumption
    xcut (.miss d)
    · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        hz11.mp h0⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    have hn0 : (s.regs.r11.toBitVec == 0#64) = false := by assumption
    have hs : x.g.slot (x.slotAt d) ≠ 0#64 := fun h => by rw [hz11.mpr h] at hn0; exact absurd hn0 (by decide)
    have hne := hocc hs
    have hd1 : d + 1 < x.g.n := hnext hs hne
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&&
        BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64) == BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by
      assumption
    rw [hr10] at hlne
    have hl := low_ne hlne
    rw [hi1] at hl
    xcut (.chk (d + 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax1, hd1, ?_⟩,
        ?_, ?_⟩
      · intro e he
        rcases Nat.lt_or_ge e d with h | h
        · exact hprev e h
        · have e' : e = d := by omega
          rw [e']; exact ⟨hs, hne⟩
      · show x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64 =
          0#64 ↔ x.g.slots.getD (x.slotAt (d + 1)) 0#64 = 0#64
        rw [hi1]
      · intro hs1
        exact hg.next_fix2 hok.wf hok.arena hp hfx hwl1 hs1 (Or.inl hl)
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    have hn0 : (s.regs.r11.toBitVec == 0#64) = false := by assumption
    have hs : x.g.slot (x.slotAt d) ≠ 0#64 := fun h => by rw [hz11.mpr h] at hn0; exact absurd hn0 (by decide)
    have hne := hocc hs
    have hd1 : d + 1 < x.g.n := hnext hs hne
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&&
        BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64) = BitVec.setWidth 32 s.regs.r10.toBitVec := by
      assumption
    rw [hr10] at hlo
    have hh := low_eq hlo
    rw [hi1] at hh
    xcut (.tag (d + 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax1, hd1, ?_⟩,
        ?_, hh⟩
      · intro e he
        rcases Nat.lt_or_ge e d with h | h
        · exact hprev e h
        · have e' : e = d := by omega
          rw [e']; exact ⟨hs, hne⟩
      · show x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64 =
          x.g.slots.getD (x.slotAt (d + 1)) 0#64
        rw [hi1]
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
/-- `st_gen_fix__tag`: the tag byte, word 1 and (a key word 3) word 3 of the node at the slot's handle against the
call's; a hit returns the handle, a mismatch goes to `st_gen_fix__chk` with `r11` the handle. -/
theorem r_tag {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.tag d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hr11, hh⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hwl : x.slotAt d < x.g.n := x.g.walk_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hb := fixBounds_of_kids hok.wf hkids hfit hfx
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  have hhd : (s.regs.r11.toBitVec >>> 32).toNat = x.g.hdl (x.slotAt d) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr11]; rfl
  have hz32 := hdl_zero_iff hok hg hwl hr11
  have hlenu : x.img.us.length = x.st.cap := hok.arena.len
  have htopc := hok.wf2.top_le
  have hcap32 := hok.wf2.cap_le
  have htop2 := hok.wf2.top_two
  by_cases hs : x.g.slot (x.slotAt d) = 0#64
  ·
    have hh0 : x.g.hdl (x.slotAt d) = 0 := by
      show (x.g.slot (x.slotAt d)).toNat / 2 ^ 32 = 0
      rw [hs]; rfl
    have hW1 : (s.regs.r11.toBitVec >>> 32).toNat < x.img.us.length := by
      rw [hhd, hh0]; omega
    have hW32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by rw [hhd, hh0]; decide
    have hu0 : x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32 = 0#32 := by
      rw [hhd, hh0]; exact hok.arena.unit0
    have htn : (BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
        BitVec.setWidth 8 s.regs.rdi.toBitVec) = false :=
      tag_unit_zero_ne hu0 hhdr.fld_tag_ne_zero
    xrun hk
    xcut (.chk d)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
        ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
        hz32, fun h => absurd hs h⟩
    · rw [hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells]
      xsep hm
    · omega
  ·
    obtain ⟨v', hv', hin', hh1, hhl, hhw, hlow⟩ := hg.occupied hok.wf hwl hs
    obtain ⟨ent', hent', hev'⟩ := node?_eq_some hv'
    have hspan := hok.wf2.span _ ent' hent'
    have hsm : v'.small = false := inGen_not_small2 hin'
    have hu4 : 4 ≤ v'.units := by
      have := gen_two_le_words v'; unfold Node.units; rw [hsm]; simp only [Bool.false_eq_true, ite_false]; omega
    rw [hev'] at hspan
    obtain ⟨-, hspan⟩ := hspan
    simp only [Handle] at hspan
    have hW4 : (s.regs.r11.toBitVec >>> 32).toNat + 4 ≤ x.img.us.length := by
      rw [hhd]; omega
    have hW32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by
      rw [hhd]; exact hhl
    have hval : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r11.toBitVec >>> 32))).toNat =
        x.g.hdl (x.slotAt d) := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hhd]; omega
    have hlt : x.g.hdl (x.slotAt d) < x.img.top := by rw [hok.top]; omega
    xrun hk
    ·
      have htne : (BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
          BitVec.setWidth 8 s.regs.rdi.toBitVec) = false := by assumption
      rw [hhd] at htne
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v := by
        refine hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inl fun he => ?_))
        rw [fld_hdrAt_tag, ← hhdr.tag] at he
        exact tag_unit_ne htne he
      xcut (.chk d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
          ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
          hz32, fun _ => hne⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · omega
    ·
      have hw1ne : (u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) ==
          s.regs.rsi.toBitVec) = false := by assumption
      rw [hhd, hrsi] at hw1ne
      have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v := by
        refine hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inr (Or.inl fun he => ?_)))
        rw [he] at hw1ne; simp at hw1ne
      xcut (.chk d)
      · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
          ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
          hz32, fun _ => hne⟩
      · rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm
      · omega
    ·
      have htE : BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
          BitVec.setWidth 8 s.regs.rdi.toBitVec := by assumption
      have hw1E : u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) = s.regs.rsi.toBitVec := by assumption
      have hr9n : (s.regs.r9.toBitVec == 0#64) = false := by assumption
      rw [hhd] at htE hw1E
      rw [hrsi] at hw1E
      have hk3 := key3_of_r9 hr9 hr9n
      have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us (x.g.hdl (x.slotAt d))) 0 8 = tagOf x.v :=
        ((fld_hdrAt_tag _ _).trans (tag_unit_eq htE)).trans hhdr.tag
      have h4 : v'.words = 4 := words4_of_tag hk3 ((tag_of_live2 hok.arena hv').symm.trans htag)
      have hu8 : v'.units = 8 := by unfold Node.units; rw [hsm, h4]; rfl
      have hW8 : (s.regs.r11.toBitVec >>> 32).toNat + 8 ≤ x.img.us.length := by
        rw [hhd]; omega
      xrun hk
      ·
        have he3 : (u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 6) ==
            s.regs.rdx.toBitVec) = false := by assumption
        rw [hhd, hrdx] at he3
        have hne : x.st.node? (x.g.hdl (x.slotAt d)) ≠ some x.v :=
          hg.next_fix2 hok.wf hok.arena hp hfx hwl hs (Or.inr (Or.inr (Or.inr ⟨hk3, by
            intro he; rw [he] at he3; simp at he3⟩)))
        xcut (.chk d)
        · exact ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩,
            ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrcx, hr10, hrax, hd, hprev⟩,
            hz32, fun _ => hne⟩
        · rw [hsp, h14, h15, hrcx] at hm
          simp only [StoreCells2, HotCells, GenCells]
          xsep hm
        · omega
      ·
        have he3 : u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 6) = s.regs.rdx.toBitVec := by
          assumption
        rw [hhd, hrdx] at he3
        have hv := hg.hit_fix2 hok.wf hok.arena hp hfx hb hwl hs hh htag hw1E (fun _ => he3)
        xend
        refine fix_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
          ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_, AppKeep.refl _⟩ ?_
        · rw [hval]; exact intern2_hit hok.wf hv
        · intro w _ hle
          rw [hval] at hle
          exact absurd hle (Nat.not_le.mpr hlt)
        · intro hgt
          rw [hval] at hgt
          exact absurd hgt (Nat.lt_asymm hlt)
        · show m ⊨ _
          rw [hsp, h14, h15, hrcx] at hm
          simp only [StoreCells2, HotCells, GenCells]
          xsep hm
    ·
      have htE : BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
          BitVec.setWidth 8 s.regs.rdi.toBitVec := by assumption
      have hw1E : u64At x.img.us ((s.regs.r11.toBitVec >>> 32).toNat + 2) = s.regs.rsi.toBitVec := by assumption
      have hr9z : s.regs.r9.toBitVec = 0#64 := by assumption
      rw [hhd] at htE hw1E
      rw [hrsi] at hw1E
      have hk3f := nokey3_of_r9 hr9 hr9z
      have htag : ConLecheX86.Prove.Store.fld (hdrAt x.img.us (x.g.hdl (x.slotAt d))) 0 8 = tagOf x.v :=
        ((fld_hdrAt_tag _ _).trans (tag_unit_eq htE)).trans hhdr.tag
      have hv := hg.hit_fix2 hok.wf hok.arena hp hfx hb hwl hs hh htag hw1E
        (fun hk => by rw [hk3f] at hk; cases hk)
      xend
      refine fix_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, ?_, AppKeep.refl _⟩ ?_
      · rw [hval]; exact intern2_hit hok.wf hv
      · intro w _ hle
        rw [hval] at hle
        exact absurd hle (Nat.not_le.mpr hlt)
      · intro hgt
        rw [hval] at hgt
        exact absurd hgt (Nat.lt_asymm hlt)
      · show m ⊨ _
        rw [hsp, h14, h15, hrcx] at hm
        simp only [StoreCells2, HotCells, GenCells]
        xsep hm

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genFixRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfl, hfit⟩, hregs, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
    hrcx, hr10, hrax, hd, hprev⟩, hz⟩ := hpre
  have hfx := fixed_of_entered hfl
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15, ← hsp, ← hrcx]
  have hG' : WrOK s.regs.rcx.toBitVec (8 * x.g.n) := by rw [hrcx]; exact hG
  have hwl : x.slotAt d < x.g.n := x.g.walk_lt _ _
  have hlen : x.g.slots.length = x.g.n := hg.len
  have hi : s.regs.rax.toBitVec.toNat / 8 = x.slotAt d := by omega
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  have hin : inGen x.v = true := by simp [inGen, hfx]
  have hun : x.v.units = 2 * x.v.words := gen_units2 hin
  have hwd := genFixed_words hfx
  have hu6 : 6 ≤ x.v.units := by omega
  have hu8 : x.v.units ≤ 8 := by omega
  have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
  have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; omega
  have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
  xrun hk
  ·
    xend; exact fix_exh hsp h14 h15 hdf hkept hm
  ·
    xend; exact fix_exh hsp h14 h15 hdf hkept hm
  · have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    have hroom := ‹(BitVec.ofNat 64 x.img.limit).ult _ = false›
    have hroomU : x.img.top + x.img.top % 2 + x.v.units ≤ x.img.us.length := by
      have h := GenChunkMk.ult_false hroom
      simp only [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, hr8] at h
      omega
    have htl : x.img.top < x.img.us.length := by omega
    have hplace := GenChunkMk.place_code (top := x.img.top) (by omega)
    xrun hk
    rw [hplace]
    have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
    have hPl : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_ofNat]; omega
    have hsm : x.v.small = false := inGen_not_small2 hin
    have hplS : placeU x.st.top x.v = x.st.top + x.st.top % 2 := by
      unfold placeU; rw [hsm]; rfl
    have hpl : placeU x.img.top x.v = x.img.top + x.img.top % 2 := by
      unfold placeU; rw [hsm]; rfl
    have habs := hg.absent hok.wf hin (notLet_of_entered hfl) hz (fun e he => (hprev e he).2)
    have hroom' : placeU x.st.top x.v + x.v.units ≤ x.st.cap := by
      rw [hplS]; have := hok.top; have := hok.limit; omega
    have hlim : x.g.count < x.g.limit := by
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcnt
      omega
    obtain ⟨st', hint, hok', hg', hp'⟩ := StoreImgOK2.miss_fix hok hg hp hfx hkids hfit habs hroom'
      (HdrOK.or_high hdi hhdr (hash32 x.v) (hash32_lt _)) (FvrW.or_high hdi hfv (hash32 x.v) (hash32_lt _))
      (NatBitOK.or_high hdi hnb (hash32 x.v) (hash32_lt _))
      hd hz (fun e he => (hprev e he).1) hlim
    have hg'' : GenOKx st' (x.g.put (x.slotAt d) (slotWord x.v (x.img.top + x.img.top % 2))) := by
      rw [hok.top, ← hplS]; exact hg'
    have hrx : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat =
        x.img.top + x.img.top % 2 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have h32 : x.img.top + x.img.top % 2 < 2 ^ 32 := by omega
    have h9 : BitVec.ofNat 64 x.img.top + s.regs.r8.toBitVec + 1#64 &&& 18446744073709551614#64 =
        BitVec.ofNat 64 (x.img.top + x.img.top % 2 + x.v.units) := by
      apply BitVec.eq_of_toNat_eq
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, hr8]
      omega
    have hc1 : BitVec.ofNat 64 x.g.count + 1#64 = BitVec.ofNat 64 (x.g.count + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hg.limit_lt; have := hg.limit
      have hn : x.g.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hg.lg_le
      omega
    have hfresh : ∀ w ∈ freshW x.v, Fresh02 x.img
        (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat w := by
      intro w hw _
      rw [hrx, ← hpl]
      rcases freshW_cases hfx hw with rfl | ⟨rfl, h4', hk3'⟩
      · exact fixWs2_w2 (by rw [hpl]; omega)
      · show u64At (fixWs2 x.img.us x.img.top x.v _) (placeU x.img.top x.v + 6) = 0
        rw [fixWs2_w3 h4' (by rw [hpl]; omega), genW3_of_not_key hk3']
        rfl
    have hpad : Pad02 x.img (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat := by
      intro hlt
      have hlt' : x.img.top < placeU x.img.top x.v := by rw [hpl, ← hrx]; exact hlt
      exact fixWs2_pad hlt' htl
    have hint' : x.st.intern2 x.v = some ((BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat, st') := by
      rw [hrx, hok.top, ← hplS]; exact hint
    have e3 : x.img.top + x.img.top % 2 + 2 + 1 = x.img.top + x.img.top % 2 + 3 := rfl
    have e5 : x.img.top + x.img.top % 2 + 4 + 1 = x.img.top + x.img.top % 2 + 5 := rfl
    have e7 : x.img.top + x.img.top % 2 + 6 + 1 = x.img.top + x.img.top % 2 + 7 := rfl
    xrun hk
    ·
      have h88 : s.regs.r8.toBitVec = 8#64 := by assumption
      have hu8' : x.v.units = 8 := by rw [← hr8, h88]; rfl
      have h4w : x.v.words = 4 := by omega
      xrun hk
      xend
      refine fix_ret st' (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (x.g.put (x.slotAt d) (slotWord x.v (x.img.top + x.img.top % 2)))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨hint', hok', hg'', hp', Grow2.fix _ _ _ hfx, rfl, rfl, hfresh, hpad, ⟨rfl, rfl⟩⟩ ?_
      show m ⊨ _
      rw [hT, hPl, hi, hr10, slot_or h32, ofNat_shl32, hrsi, hrdx, h9, hc1, hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells, GenImg.put_n]
      simp only [fixImg2, fixWs2, GenImg.put, h4w, ite_true]
      rw [hpl, hu8']
      rw [e3, e5, e7, hu8'] at hm
      xsep hm
    ·
      have h88 : (s.regs.r8.toBitVec == 8#64) = false := by assumption
      have h3w : x.v.words = 3 := by
        rcases hwd with h | h
        · exact h
        · exfalso
          have hr8'' : s.regs.r8.toBitVec = 8#64 := by
            apply BitVec.eq_of_toNat_eq; rw [hr8, hun, h]; rfl
          rw [hr8''] at h88; simp at h88
      have hn4 : ¬ x.v.words = 4 := by omega
      have hu6' : x.v.units = 6 := by omega
      xend
      refine fix_ret st' (fixImg2 x.img x.v (s.regs.rdi.toBitVec ||| BitVec.ofNat 64 (hash32 x.v * 2 ^ 32)))
        (x.g.put (x.slotAt d) (slotWord x.v (x.img.top + x.img.top % 2)))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨hint', hok', hg'', hp', Grow2.fix _ _ _ hfx, rfl, rfl, hfresh, hpad, ⟨rfl, rfl⟩⟩ ?_
      show m ⊨ _
      rw [hT, hPl, hi, hr10, slot_or h32, ofNat_shl32, hrsi, h9, hc1, hsp, h14, h15, hrcx] at hm
      simp only [StoreCells2, HotCells, GenCells, GenImg.put_n]
      simp only [fixImg2, fixWs2, GenImg.put, hn4, ite_false]
      rw [hpl, hu6']
      rw [e3, e5, hu6'] at hm
      xsep hm

theorem st_gen_fix_room_code {k : Nat} (hk : XInfixAt code k) :
    genFixRC.Meets 0 (Kraken.Labels.label! "st_gen_fix") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .probe d => r_probe hk x R ra t d
         | .chk d => r_chk hk x R ra t d
         | .tag d => r_tag hk x R ra t d
         | .miss d => r_miss hk x R ra t d)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- The first contract of `st_gen_fix`, at every placement of its code. -/
theorem st_gen_fix_meets_code {k : Nat} (hk : XInfixAt code k) :
    genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix") :=
  meets_weaken (st_gen_fix_room_code hk) fun _ _ _ => GenMadeRPost2.weaken

theorem st_gen_fix_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_fix k) :
    genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix") :=
  st_gen_fix_meets_code (by rw [← code_eq_text] at hk; exact hk.append_left)

/-- **`st_gen_fix`, with T_APP's limit and count kept.** -/
theorem st_gen_fix_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_fix k) :
    genFixRC.Meets 0 (Kraken.Labels.label! "st_gen_fix") :=
  st_gen_fix_room_code (by rw [← code_eq_text] at hk; exact hk.append_left)

end ConLecheX86.F2.Prove.Store.GenFix

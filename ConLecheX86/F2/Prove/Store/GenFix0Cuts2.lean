import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.F2.Prove.Store.AppKeepGen
import ConLecheX86.F2.Prove.Store.GenFix0
import ConLecheX86.F2.Prove.Store.GenFix0Code2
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
import ConLecheX86.F2.Store.GenWayRegs
import ConLecheX86.F2.Store.GenNext2
import ConLecheX86.F2.Store.Tag2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Gen.OpenIf
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenFix0
open_if_ns ConLecheX86.Prove.Store.GenFix ConLecheX86.Prove.Store ConLecheX86.Prove

variable [XHost]

inductive Cut | entry | probe (d : Nat) | look (d : Nat) | chk (d : Nat) | next (d : Nat) | tag (d : Nat) | miss (d : Nat)

abbrev slotAt0 (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (d : Nat) : Nat := x.g.way x.v d

/-- The facts of the ghost values alone. -/
def ArgsOK (x : ConLecheX86.F2.Prove.Store.GenFix.Args) : Prop :=
  StoreImgOK2 x.st x.img ∧ GenOKx x.st x.g ∧ PayloadOK2 x.st x.img.us ∧ x.st.KidsOK x.v ∧
    genFixed x.v = true ∧ x.v.fits = true

/-- The registers of the call, but for `r8`: the node's units with the count of the steps above them. -/
def CntRegs (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (d : Nat) (t : MachineData) : Prop :=
  t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ HdrOK t.regs.rdi.toBitVec x.v (hdrOf x.st x.v) (x.st.resOf x.v) ∧
  NatBitOK t.regs.rdi.toBitVec x.v ∧ FvrW t.regs.rdi.toBitVec x.img.us x.v ∧
  t.regs.rsi.toBitVec = genW1 x.v ∧ genW3 x.v = 0#64 ∧
  t.regs.r8.toBitVec = BitVec.setWidth 64 (up x.v.units d) ∧
  genKey3 x.v = false

def ProbeRegs (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  ArgsOK x ∧ CntRegs x d s ∧ genFix0RC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.rcx.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  s.regs.rax.toBitVec.toNat = 8 * (slotAt0 x d) ∧ d < x.g.seqLen ∧
  ∀ e, e < d → x.g.slot ((slotAt0 x e)) ≠ 0#64 ∧ x.st.node? (x.g.hdl ((slotAt0 x e))) ≠ some x.v

def cuts (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_gen_fix0" | .probe _ => "st_gen_fix0__probe" | .look _ => "st_gen_fix0__look" | .next _ => "st_gen_fix0__next" | .chk _ => "st_gen_fix0__chk"
    | .tag _ => "st_gen_fix0__tag" | .miss _ => "st_gen_fix0__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        genFix0RC.args x s ∧ genFix0RC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe d => ProbeRegs x t d
    | .look d => ProbeRegs x t d
    | .next d => fun s => ProbeRegs x t d s ∧ x.g.slot (slotAt0 x d) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt0 x d)) ≠ some x.v
    | .chk d => fun s => ProbeRegs x t d s ∧ (s.regs.r11.toBitVec = 0#64 ↔ x.g.slot ((slotAt0 x d)) = 0#64) ∧
        (x.g.slot ((slotAt0 x d)) ≠ 0#64 → x.st.node? (x.g.hdl ((slotAt0 x d))) ≠ some x.v)
    | .tag d => fun s => ProbeRegs x t d s ∧ s.regs.r11.toBitVec = x.g.slot ((slotAt0 x d)) ∧
        (x.g.slot ((slotAt0 x d))).toNat % 2 ^ 32 = hash32 x.v
    | .miss d => fun s => ProbeRegs x t d s ∧ x.g.slot ((slotAt0 x d)) = 0#64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (genFix0RC.pre x t.noMem ∗ R))
    | .probe _ | .look _ | .chk _ | .next _ | .tag _ | .miss _ => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => 4 * (x.g.seqLen - d) + 4
    | .look d => fun _ => 4 * (x.g.seqLen - d) + 3
    | .tag d => fun _ => 4 * (x.g.seqLen - d) + 2
    | .chk d => fun _ => 4 * (x.g.seqLen - d) + 1
    | .next d => fun _ => 4 * (x.g.seqLen - d)
    | .miss _ => fun _ => 0

theorem genFix0RC_pre_eq (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t : MachineData) :
    genFix0RC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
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

/-- The hash word the entry block computes when word 3 is 0: `st_gen_fix`'s at `rdx = 0`, whose first round
`0 * K ^ rsi` is `rsi`. -/
theorem h64_ok0 {v : Node} {rdi rsi : BitVec 64} (hvar : genVar v = false) (htag : fld rdi 0 8 = tagOf v)
    (hrsi : rsi = genW1 v) (hw3 : genW3 v = 0#64) :
    (rsi ^^^ BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 rdi))) * 11400714819323198485#64 =
      genH64 v := by
  have h := h64_ok (rdx := 0#64) hvar htag hrsi hw3.symm
  rwa [BitVec.zero_mul, BitVec.zero_xor] at h

omit [XHost] in
/-- A node of fixed size has 6 or 8 units: the count stands above them. -/
theorem units_lt {v : Node} (hfx : genFixed v = true) : v.units < 16 := by
  have h1 := gen_units2 (show inGen v = true by simp [inGen, hfx])
  have h2 := genFixed_words hfx
  omega

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (genFix0RC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit, hregs⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs⟩ :=
    hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [genFix0RC_pre_eq]
  simp only [StoreCells2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hvar := gen_genFixed_genVar hfx
  obtain ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, hr8, hr9⟩ := hregs
  xrun hk
  rw [xorb_low, h64_ok0 hvar hhdr.tag hrsi hrdx]
  xcut (.probe 0)
  · refine ⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, ⟨hok, hg, hp, hkids, hfx, hfit⟩,
      ⟨hdi, hhdr, hnb, hfv, hrsi, hrdx, up_start hr8 (units_lt hfx), hr9⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, rfl, ?_, ?_, Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _), ?_⟩
    · exact hash32_reg hvar
    · exact hg.first_rax _
    · intro e he; omega
  · rw [hsp, h14, h15] at hm
    simp only [StoreCells2, HotCells, GenCells]
    xsep hm
  · have hn := hg.seqLen_lt
    show 4 * (x.g.seqLen - 0) + 4 < 2 ^ 64
    omega

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem fix_exh {x : ConLecheX86.F2.Prove.Store.GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    genFix0RC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh (t := t.noMem) (s := st.noMem) hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_gen_fix0`: what the contract's outcome asks, from the result and the memory. -/
theorem fix_ret {x : ConLecheX86.F2.Prove.Store.GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (g' : GenImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.intern2 x.v = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ GenOKx st' g' ∧
      PayloadOK2 st' img'.us ∧ Grow2 x.img img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg ∧
      (∀ w ∈ freshW x.v, Fresh02 x.img img' st.regs.rax.toBitVec.toNat w) ∧
      Pad02 x.img img' st.regs.rax.toBitVec.toNat ∧ AppKeep x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ R)) :
    genFix0RC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [genFix0RC, withPost, genFix0C, GenMadeRPost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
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
/-- At `st_gen_fix0__tag` and after it, `r11 >>> 32` is the slot's handle: 0 exactly when the slot is empty (an
occupied slot's handle is at least 1). -/
theorem hdl_zero_iff {x : ConLecheX86.F2.Prove.Store.GenFix.Args} (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) {i : Nat} (hi : i < x.g.n)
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

end ConLecheX86.F2.Prove.Store.GenFix0

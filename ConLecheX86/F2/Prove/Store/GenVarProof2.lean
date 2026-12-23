import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.AppKeepGen
import ConLecheX86.F2.Prove.Store.GenVarCode2
import ConLecheX86.F2.Prove.Store.GenVarLemmas2
import ConLecheX86Text.F2
import ConLecheX86.Prove.Store.GenVarProof
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.GenProbe
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenVar
open_if_ns ConLecheX86.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

inductive Cut | entry | hash (j : Nat) | probe (d : Nat) | chk (d : Nat) | next (d : Nat) | tag (d : Nat)
  | cmp (d j : Nat) | miss (d : Nat)

/-- The slot the probe is at after `d` steps. -/
abbrev slotAt (x : GenFix.Args) (d : Nat) : Nat := x.g.walk (x.g.home x.v) d

/-- The facts of the ghost values alone. -/
def ArgsOK (x : GenFix.Args) : Prop :=
  StoreImgOK2 x.st x.img ∧ GenOKx x.st x.g ∧ PayloadOK2 x.st x.img.us ∧ x.st.KidsOK x.v ∧
    genVar x.v = true ∧ x.v.fits = true ∧ x.img.top + x.v.units ≤ x.img.limit ∧ x.img.top % 2 = 0 ∧
    CandOK x.st x.img.us x.img.top x.v

/-- What holds at every cut after the entry. -/
def Base (x : GenFix.Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  ArgsOK x ∧ genVarRC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.rdi.toBitVec.toNat = x.v.words ∧ s.regs.rsi.toBitVec.toNat = genOff x.v ∧
  s.regs.r9.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64

def HashRegs (x : GenFix.Args) (t : MachineData) (j : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧ j < (genKeyWords x.v).length ∧
  s.regs.rax.toBitVec = hpart x.v j ∧ s.regs.r10.toBitVec = 11400714819323198485#64

/-- At the probe of step `d`: `rax` is the slot's byte offset; every slot before it on the chain holds another node. -/
def ProbeRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.r8.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  s.regs.rax.toBitVec.toNat = 8 * slotAt x d ∧ d < x.g.n ∧
  ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x e)) ≠ some x.v

/-- At `st_gen_var__chk`: `r11` is slot `d`'s word, whose low half is not `hash32`. -/
def ChkRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧
  (x.g.slot (slotAt x d)).toNat % 2 ^ 32 ≠ hash32 x.v

/-- At `st_gen_var__next`: slot `d` is occupied and holds another node. -/
def NextRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.g.slot (slotAt x d) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v

/-- At `st_gen_var__miss`: slot `d` is empty. -/
def MissRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.g.slot (slotAt x d) = 0#64

/-- At `st_gen_var__tag`: `r11` is slot `d`'s word, whose low half is `hash32`. -/
def TagRegs (x : GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ s.regs.r11.toBitVec = x.g.slot (slotAt x d) ∧
  (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v

/-- At `st_gen_var__cmp`, word `j` of the key: `r11` is the address `B + 4 h` of slot `d`'s node `h`. -/
def CmpRegs (x : GenFix.Args) (t : MachineData) (d j : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.g.slot (slotAt x d) ≠ 0#64 ∧
  (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v ∧
  fld (hdrAt x.img.us (x.g.hdl (slotAt x d))) 0 8 = fld (hdrAt x.img.us x.img.top) 0 8 ∧
  s.regs.r11.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (x.g.hdl (slotAt x d)) * 4#64 ∧
  s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧ genOff x.v + 1 + j < x.v.words ∧
  ∀ i, i < j → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
    u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i))

/-- The memory at a cut after the entry: the CALL state's registers. -/
def CutMem (x : GenFix.Args) (R : SepProp) (ra : Int64) (t : MachineData) : DataMem → Prop :=
  SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))

def cuts (x : GenFix.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_gen_var" | .hash _ => "st_gen_var__hash" | .probe _ => "st_gen_var__probe"
    | .chk _ => "st_gen_var__chk" | .next _ => "st_gen_var__next" | .tag _ => "st_gen_var__tag"
    | .cmp _ _ => "st_gen_var__cmp" | .miss _ => "st_gen_var__miss"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        genVarRC.args x s ∧ genVarRC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .hash j => HashRegs x t j
    | .probe d => ProbeRegs x t d
    | .chk d => ChkRegs x t d
    | .next d => NextRegs x t d
    | .tag d => TagRegs x t d
    | .cmp d j => CmpRegs x t d j
    | .miss d => MissRegs x t d
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (genVarRC.pre x t.noMem ∗ R))
    | .hash _ => fun _ => CutMem x R ra t
    | .probe _ => fun _ => CutMem x R ra t
    | .chk _ => fun _ => CutMem x R ra t
    | .next _ => fun _ => CutMem x R ra t
    | .tag _ => fun _ => CutMem x R ra t
    | .cmp _ _ => fun _ => CutMem x R ra t
    | .miss _ => fun _ => CutMem x R ra t
  meas
    | .entry => fun _ => 2 ^ 128
    | .hash j => fun _ => 2 ^ 100 + (x.v.words - j)
    | .probe d => fun _ => 2 ^ 40 * (x.g.n - d) + 2 ^ 38
    | .tag d => fun _ => 2 ^ 40 * (x.g.n - d) + 2 ^ 37
    | .cmp d j => fun _ => 2 ^ 40 * (x.g.n - d) + 2 ^ 36 + (x.v.words - j)
    | .chk d => fun _ => 2 ^ 40 * (x.g.n - d) + 2 ^ 35
    | .next d => fun _ => 2 ^ 40 * (x.g.n - d) + 2 ^ 34
    | .miss d => fun _ => 2 ^ 40 * (x.g.n - d)

theorem genVarRC_pre (x : GenFix.Args) (t : MachineData) :
    genVarRC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g) := rfl

/-! ## Unit indices in the forms the stepper leaves -/

omit [XHost] in
/-- A word of the candidate at the entry: `4 c + 8 r` bytes past the arena's base, unit `c + 2 r`. -/
theorem idx_c {r : BitVec 64} {c k : Nat} (hr : r.toNat = k) (h : c + 2 * k < 2 ^ 60) :
    (BitVec.ofNat 64 c * 4#64 + r * 8#64).toNat / 4 = c + 2 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  simp only [BitVec.toNat_ofNat]
  omega

/-- A word of the chunk at `r9 + 8 r`, `r9 = B + 4 c`: unit `c + 2 r`. -/
theorem idx_r9 {B r9 r : BitVec 64} {c k : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k < 2 ^ 60) : (r9 + r * 8#64 - B).toNat / 4 = c + 2 * k := by
  rw [h9, idx_off]
  exact idx_c hr h

omit [XHost] in
/-- `r9`'s value as a number (for the access checks of the stepper). -/
theorem r9_toNat {B r9 : BitVec 64} {c : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (_hc : c < 2 ^ 60) :
    r9.toNat = (B.toNat + 4 * c) % 2 ^ 64 := by
  rw [h9, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The unit after the candidate's header unit: `(r9 + 4 - B) / 4 = c + 1`. -/
theorem idx_r9_4 {B r9 : BitVec 64} {c : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hc : c < 2 ^ 60) :
    (r9 + 4#64 - B).toNat / 4 = c + 1 := by
  rw [h9, idx_off]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- A word of a node given by its unit handle `h`: unit `h + 2 r`. -/
theorem idx_hr2 {a r : BitVec 64} {h k : Nat} (ha : a.toNat = h) (hr : r.toNat = k) (hk : h + 2 * k < 2 ^ 60) :
    (a + r * 2#64).toNat = h + 2 * k := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, ha, hr, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The new top: `top + 2 nw` units (`leaq (%rdx,%rdi,2), %rcx`). -/
theorem top_units {v : Node} {c : Nat} (hu : v.units = 2 * v.words) :
    BitVec.ofNat 64 c + BitVec.ofNat 64 v.words * 2#64 = BitVec.ofNat 64 (c + v.units) := by
  apply BitVec.eq_of_toNat_eq
  rw [hu]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- The key tag byte loaded and zero-extended (`movzbl`), as a number. -/
theorem tag8u {us : List (BitVec 32)} {j n : Nat} (h : fld (hdrAt us j) 0 8 = n) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32))) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have e := toNat_unit_lowU us j 8
  rw [h] at e
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at e ⊢
  omega

omit [XHost] in
theorem hpart_zero2 {v : Node} {us : List (BitVec 32)} {j : Nat} (h : fld (hdrAt us j) 0 8 = genKeyTag v) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD j 0#32))) * 11400714819323198485#64 =
      hpart v 0 := by
  rw [tag8u h, BitVec.mul_comm]
  rfl

omit [XHost] in
/-- Two tag bytes of units compared equal (`cmpb %cl, 0(%r15,%r11,4)`). -/
theorem fld8_eqU {us : List (BitVec 32)} {i j : Nat}
    (h : BitVec.setWidth 8 (us.getD i 0#32) = BitVec.setWidth 8 (us.getD j 0#32)) :
    fld (hdrAt us i) 0 8 = fld (hdrAt us j) 0 8 := by
  rw [← toNat_unit_lowU, ← toNat_unit_lowU, h]

omit [XHost] in
theorem fld8_neU {us : List (BitVec 32)} {i j : Nat}
    (h : (BitVec.setWidth 8 (us.getD i 0#32) == BitVec.setWidth 8 (us.getD j 0#32)) = false) :
    fld (hdrAt us i) 0 8 ≠ fld (hdrAt us j) 0 8 := by
  intro he
  rw [← toNat_unit_lowU, ← toNat_unit_lowU] at he
  rw [BitVec.eq_of_toNat_eq he] at h
  simp at h

omit [XHost] in
/-- A slot whose low half is the `hash32` of a chunk is occupied: `hash32` of a chunk has bit 31 set. -/
theorem slot_ne_of_lowV {g : GenImg} {i : Nat} {v : Node} (hv : genVar v = true)
    (h : (g.slot i).toNat % 2 ^ 32 = hash32 v) : g.slot i ≠ 0#64 := by
  intro h0
  have hc : hash32 v / 2 ^ 31 = 1 := by rw [hash32_class]; exact hv
  rw [h0, BitVec.toNat_zero, Nat.zero_mod] at h
  omega

omit [XHost] in
/-- The slot's high half, loaded as 32 bits at byte 4 of the slot word and zero-extended (`movl 4(%r8,%rax), %eax`):
the handle. -/
theorem slot_hi32_toNat (S : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (S >>> 32))).toNat = S.toNat / 2 ^ 32 := by
  have := S.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- The handle of a slot word, shifted down (`shrq $32, %r11`), as a 64-bit value. -/
theorem slot_shr32_eq {S : BitVec 64} {h : Nat} (hS : S.toNat / 2 ^ 32 = h) : S >>> 32 = BitVec.ofNat 64 h := by
  apply BitVec.eq_of_toNat_eq
  have := S.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  omega

omit [XHost] in
/-- A word of the chunk at `r9 + 8 r + 8`, `r9 = B + 4 c`: unit `c + 2 r + 2`. -/
theorem idx_r9_8 {B r9 r : BitVec 64} {c k m : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k + 2 < 2 ^ 60) (hm : c + 2 * k + 2 = m) : (r9 + r * 8#64 + 8#64 - B).toNat / 4 = m := by
  subst h9
  have hB := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

omit [XHost] in
/-- The same word as a byte offset: `4 (c + 2 r + 2)`. -/
theorem off_r9_8 {B r9 r : BitVec 64} {c k m : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k + 2 < 2 ^ 60) (hm : c + 2 * k + 2 = m) : (r9 + r * 8#64 + 8#64 - B).toNat = 4 * m := by
  subst h9
  have hB := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  omega

/-- A fact kept away from the side-condition solvers of the stepper. Their `assumption` test unfolds every
equation of the context at default transparency: with the compare's outcome `u64At us a = u64At us b` in the
context, each frame match of the steps after it unfolds `u64At` and `List.getD`; the arithmetic facts are kept away
for the same reason. -/
structure Keep (p : Prop) : Prop where
  out : p

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hrdi, hrsi⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [genVarRC_pre]
  simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hkpos := var_klen_pos hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  xrun hk
  ·
    have hlt : BitVec.ult (s.regs.rsi.toBitVec + 2#64) (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec) = true := by
      assumption
    have hof := var_off hvar
    have h1L : 1 < (genKeyWords x.v).length := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hrsi, hrdi, BitVec.toNat_ofNat] at hlt
      omega
    rw [idx_c hrsi (by omega), hpart_zero2 (cand_tag hcand hvar),
      idx_r9_8 (r9 := s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) rfl hrsi (by omega)
        (m := x.img.top + 2 * (genOff x.v + 1 + 0)) (by omega),
      hcand.key 0 hkpos, hpart_succ x.v hkpos]
    xcut (.hash 1)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, ?_, hrsi, rfl⟩,
        ?_, h1L, rfl, rfl⟩
      · show (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec).toNat = x.v.words
        rw [BitVec.toNat_add, hrsi, hrdi]
        omega
      · show (s.regs.rsi.toBitVec + 2#64).toNat = genOff x.v + 1 + 1
        rw [BitVec.toNat_add, hrsi]
        simp only [BitVec.toNat_ofNat]
        omega
    · rw [hsp, h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 100 + (x.v.words - 1) < 2 ^ 128
      omega
  ·
    have hlt : BitVec.ult (s.regs.rsi.toBitVec + 2#64) (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec) = false := by
      assumption
    have hof := var_off hvar
    have hjL : 0 + 1 = (genKeyWords x.v).length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hrsi, hrdi, BitVec.toNat_ofNat] at hlt
      omega
    rw [idx_c hrsi (by omega), hpart_zero2 (cand_tag hcand hvar),
      idx_r9_8 (r9 := s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) rfl hrsi (by omega)
        (m := x.img.top + 2 * (genOff x.v + 1 + 0)) (by omega),
      hcand.key 0 hkpos, hpart_succ x.v hkpos, hjL, hpart_full hvar,
      hash32_reg_var hvar, rax0_ok hg.lg_pos hg.lg_le]
    xcut (.probe 0)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, ?_, hrsi, rfl⟩,
        rfl, rfl, ?_, n_pos _, ?_⟩
      · show (s.regs.rsi.toBitVec + s.regs.rdi.toBitVec).toNat = x.v.words
        rw [BitVec.toNat_add, hrsi, hrdi]
        omega
      · show (BitVec.ofNat 64 (8 * x.g.walk (x.g.home x.v) 0)).toNat = 8 * x.g.walk (x.g.home x.v) 0
        have hh := x.g.walk_lt (x.g.home x.v) 0
        have hn := n_le x.g hg.lg_le
        rw [BitVec.toNat_ofNat]
        omega
      · intro e he
        omega
    · rw [hsp, h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - 0) + 2 ^ 38 < 2 ^ 128
      have hn := n_le x.g hg.lg_le
      omega

set_option maxHeartbeats 4000000 in
theorem r_hash {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.hash j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hrcx, hj, hrax, hr10⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  xrun hk
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = true := by assumption
    rw [idx_r9 hr9 hrcx (by omega), hcand.key j hj, hrax, hr10, hpart_succ x.v hj]
    have hj1 : j + 1 < (genKeyWords x.v).length := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hrcx, hrdi, BitVec.toNat_ofNat] at hlt
      omega
    xcut (.hash (j + 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        ?_, hj1, rfl, hr10⟩
      show (s.regs.rcx.toBitVec + 1#64).toNat = genOff x.v + 1 + (j + 1)
      rw [BitVec.toNat_add, hrcx]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 100 + (x.v.words - (j + 1)) < 2 ^ 100 + (x.v.words - j)
      omega
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = false := by assumption
    have hjL : j + 1 = (genKeyWords x.v).length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hrcx, hrdi, BitVec.toNat_ofNat] at hlt
      omega
    rw [idx_r9 hr9 hrcx (by omega), hcand.key j hj, hrax, hr10, hpart_succ x.v hj, hjL, hpart_full hvar,
      hash32_reg_var hvar, rax0_ok hg.lg_pos hg.lg_le]
    xcut (.probe 0)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        rfl, rfl, ?_, n_pos _, ?_⟩
      · show (BitVec.ofNat 64 (8 * x.g.walk (x.g.home x.v) 0)).toNat = 8 * x.g.walk (x.g.home x.v) 0
        have hh := x.g.walk_lt (x.g.home x.v) 0
        have hn := n_le x.g hg.lg_le
        rw [BitVec.toNat_ofNat]
        omega
      · intro e he
        omega
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - 0) + 2 ^ 38 < 2 ^ 100 + (x.v.words - j)
      have hn := n_le x.g hg.lg_le
      omega

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem var_exh {x : GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    genVarRC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh (t := t.noMem) (s := st.noMem) hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_gen_var`: what the contract's outcome asks, from the result and the memory. -/
theorem var_ret {x : GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store)
    (img' : StoreImg2) (g' : GenImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.intern2 x.v = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ GenOKx st' g' ∧
      PayloadOK2 st' img'.us ∧ Grow2 x.img img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg ∧
      (∀ w ∈ freshW x.v, Fresh02 x.img img' st.regs.rax.toBitVec.toNat w) ∧
      Pad02 x.img img' (placeU x.img.top x.v) ∧ AppKeep x.img img')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ R)) :
    genVarRC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [genVarRC, withPost, genVarC, GenMadeRPost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro hres)))

/-- The pad fact of the post: the placement is the top (a chunk at an even top), so nothing is asked. -/
theorem pad_top {x : GenFix.Args} (hvar : genVar x.v = true) (hev : x.img.top % 2 = 0) (img' : StoreImg2) :
    Pad02 x.img img' (placeU x.img.top x.v) := by
  intro hlt
  rw [var_place hvar hev] at hlt
  exact absurd hlt (Nat.lt_irrefl _)

/-- A HIT gives `intern2`'s answer. -/
theorem intern2_hit {st : Store} (hwf : st.WF) {h : Handle} {v : Node} (hv : st.node? h = some v) :
    st.intern2 v = some (h, st) := by
  have hi : st.index[v]? = some h := (hwf.index _ _).mpr hv
  unfold Store.intern2
  rw [hi]

/-- The probe of step `d` reaches an empty slot only after slots that hold other nodes: once slot `d` holds another
node, `d + 1` is still below the table's size (an empty slot exists, `GenOKx.exists_empty`). -/
theorem probe_next_lt {x : GenFix.Args} {d : Nat} (hg : GenOKx x.st x.g)
    (hprev : ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x e)) ≠ some x.v)
    (hs : x.g.slot (slotAt x d) ≠ 0#64) : d + 1 < x.g.n := by
  refine Nat.lt_of_not_le fun hc => ?_
  obtain ⟨de, hde, hz⟩ := hg.exists_empty (x.g.home x.v)
  rcases Nat.lt_or_ge de d with h | h
  · exact (hprev de h).1 hz
  · have : de = d := by omega
    subst this; exact hs hz

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := n_le x.g hg.lg_le
  have hi : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  xrun hk
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    rw [hr10] at hlo
    have hlow : (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v := by
      have := low_eqV hlo
      rw [hi] at this
      exact this
    xcut (.tag d)
    · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, ?_, hlow⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slot (slotAt x d)
      rw [hi]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) + 2 ^ 37 < 2 ^ 40 * (x.g.n - d) + 2 ^ 38
      omega
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    rw [hr10] at hlne
    have hl := low_neV hlne
    rw [hi] at hl
    xcut (.chk d)
    · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, ?_, hl⟩
      show x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = x.g.slot (slotAt x d)
      rw [hi]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) + 2 ^ 35 < 2 ^ 40 * (x.g.n - d) + 2 ^ 38
      omega

set_option maxHeartbeats 4000000 in
theorem r_chk {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.chk d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩, hr11, hl⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  xrun hk
  ·
    have hz : s.regs.r11.toBitVec = 0#64 := by assumption
    xcut (.miss d)
    · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, ?_⟩
      rw [← hr11]; exact hz
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) < 2 ^ 40 * (x.g.n - d) + 2 ^ 35
      omega
  ·
    have hnz : (s.regs.r11.toBitVec == 0#64) = false := by assumption
    have hs : x.g.slot (slotAt x d) ≠ 0#64 := by
      intro h0; rw [hr11, h0] at hnz; exact absurd hnz (by decide)
    have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inl hl)
    xcut (.next d)
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) + 2 ^ 34 < 2 ^ 40 * (x.g.n - d) + 2 ^ 35
      omega

set_option maxHeartbeats 4000000 in
theorem r_next {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.next d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩, hs, hnot⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := n_le x.g hg.lg_le
  have hd1 : d + 1 < x.g.n := probe_next_lt hg hprev hs
  have hwl1 : slotAt x (d + 1) < x.g.n := x.g.walk_lt _ _
  have hw8 : ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat =
      8 * x.g.walk (x.g.home x.v) (d + 1) := by
    rw [wrap8 x.g hrax hwl hg.lg_le, GenImg.walk_succ]
  have hi1 : ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8 =
      slotAt x (d + 1) := by rw [hw8]; exact Nat.mul_div_cancel_left _ (by decide)
  have hprev1 : ∀ e, e < d + 1 → x.g.slot (slotAt x e) ≠ 0#64 ∧ x.st.node? (x.g.hdl (slotAt x e)) ≠ some x.v := by
    intro e he
    rcases Nat.lt_or_ge e d with h | h
    · exact hprev e h
    · have : e = d := by omega
      subst this; exact ⟨hs, hnot⟩
  xrun hk
  ·
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&&
        BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64) == BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by
      assumption
    rw [hr10] at hlne
    have hl := low_neV hlne
    rw [hi1] at hl
    xcut (.chk (d + 1))
    · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hw8, hd1, hprev1⟩, ?_, hl⟩
      show x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64 =
        x.g.slot (slotAt x (d + 1))
      rw [hi1]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - (d + 1)) + 2 ^ 35 < 2 ^ 40 * (x.g.n - d) + 2 ^ 34
      omega
  ·
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&&
        BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64) = BitVec.setWidth 32 s.regs.r10.toBitVec := by
      assumption
    rw [hr10] at hlo
    have hlow : (x.g.slot (slotAt x (d + 1))).toNat % 2 ^ 32 = hash32 x.v := by
      have := low_eqV hlo
      rw [hi1] at this
      exact this
    xcut (.tag (d + 1))
    · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hw8, hd1, hprev1⟩, ?_, hlow⟩
      show x.g.slots.getD (((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat / 8) 0#64 =
        x.g.slot (slotAt x (d + 1))
      rw [hi1]; rfl
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - (d + 1)) + 2 ^ 37 < 2 ^ 40 * (x.g.n - d) + 2 ^ 34
      omega

set_option maxHeartbeats 4000000 in
theorem r_tag {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.tag d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩, hr11, hlow⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hs : x.g.slot (slotAt x d) ≠ 0#64 := slot_ne_of_lowV hvar hlow
  obtain ⟨v', hv', hin', hh1, hh32, hhtop, hhlow⟩ := hg.occupied hok.wf hwl hs
  have hwlen : x.st.top ≤ x.img.us.length := by have := hok.wf2.top_le; have := hok.arena.len; omega
  have hw2 := gen_two_le_words v'
  have hr11n : (s.regs.r11.toBitVec >>> 32).toNat = x.g.hdl (slotAt x d) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hr11]; rfl
  have hb2 : (s.regs.r11.toBitVec >>> 32).toNat < x.img.us.length := by omega
  have hb32 : (s.regs.r11.toBitVec >>> 32).toNat < 2 ^ 32 := by omega
  have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  xstep 5
  ·
    have htne : (BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) ==
        BitVec.setWidth 8 (x.img.us.getD (BitVec.ofNat 64 x.img.top).toNat 0#32)) = false := by
      assumption
    rw [hr11n, hT] at htne
    have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inl (fld8_neU htne)))
    xrun hk
    xcut (.next d)
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) + 2 ^ 34 < 2 ^ 40 * (x.g.n - d) + 2 ^ 37
      omega
  ·
    have htE : BitVec.setWidth 8 (x.img.us.getD (s.regs.r11.toBitVec >>> 32).toNat 0#32) =
        BitVec.setWidth 8 (x.img.us.getD (BitVec.ofNat 64 x.img.top).toNat 0#32) := by
      assumption
    rw [hr11n, hT] at htE
    have htag := fld8_eqU htE
    clear htE
    have hk0 := var_klen_pos hvar
    have hjw : genOff x.v + 1 + 0 < x.v.words := by omega
    have hsh : s.regs.r11.toBitVec >>> 32 = BitVec.ofNat 64 (x.g.hdl (slotAt x d)) :=
      slot_shr32_eq (by rw [hr11]; rfl)
    have h11' : s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 =
        s.regs.r15.toBitVec + BitVec.ofNat 64 (x.g.hdl (slotAt x d)) * 4#64 := by rw [hsh]
    have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
    have hslen : x.g.slots.length = x.g.n := hg.len
    have hn := n_le x.g hg.lg_le
    have hcb := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag hjw (Or.inl rfl)
    have ht := hok.top
    have hjk : 0 < (genKeyWords x.v).length := hk0
    have hiA : (s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 + s.regs.rsi.toBitVec * 8#64 + 8#64 -
        s.regs.r15.toBitVec).toNat / 4 = x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0) :=
      idx_r9_8 h11' hrsi (by omega) (by omega)
    have hiB : (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 8#64 + 8#64 - s.regs.r15.toBitVec).toNat / 4 =
        x.img.top + 2 * (genOff x.v + 1 + 0) := idx_r9_8 hr9 hrsi (by omega) (by omega)
    have hnext : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v → d + 1 < x.g.n := fun _ => probe_next_lt hg hprev hs
    obtain ⟨i, hieq⟩ : ∃ i, slotAt x d = i := ⟨_, rfl⟩
    have hra : s.regs.rax.toBitVec.toNat = 8 * i := by rw [← hieq]; exact hrax
    have hin : i < x.g.n := by rw [← hieq]; exact hwl
    have hil : i < x.g.slots.length := by omega
    have hoA : (s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 + s.regs.rsi.toBitVec * 8#64 + 8#64 -
        s.regs.r15.toBitVec).toNat = 4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0)) :=
      off_r9_8 h11' hrsi (by omega) (by omega)
    have hbA : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + 0) + 1 < x.img.us.length := by omega
    have hoB : (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 8#64 + 8#64 - s.regs.r15.toBitVec).toNat =
        4 * (x.img.top + 2 * (genOff x.v + 1 + 0)) := off_r9_8 hr9 hrsi (by omega) (by omega)
    have hbB : x.img.top + 2 * (genOff x.v + 1 + 0) + 1 < x.img.us.length := by omega
    have hRdA : RdOK (s.regs.r15.toBitVec + (s.regs.r11.toBitVec >>> 32) * 4#64 + s.regs.rsi.toBitVec * 8#64 + 8#64)
        8 := RdOK.within_wr hB (by rw [hoA]; omega)
    have hRdB : RdOK (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 8#64 + 8#64) 8 :=
      RdOK.within_wr hB (by rw [hoB]; omega)
    replace hroom := Keep.mk hroom
    replace hev := Keep.mk hev
    replace hrdi := Keep.mk hrdi
    replace hrsi := Keep.mk hrsi
    replace hrax := Keep.mk hrax
    replace hd := Keep.mk hd
    replace hlow := Keep.mk hlow
    replace htag := Keep.mk htag
    replace hr11 := Keep.mk hr11
    replace hjw := Keep.mk hjw
    replace hs := Keep.mk hs
    replace hlenl := Keep.mk hlenl
    replace hlen32 := Keep.mk hlen32
    replace hspan := Keep.mk hspan
    replace hw33 := Keep.mk hw33
    replace hu := Keep.mk hu
    replace hwl := Keep.mk hwl
    replace hslen := Keep.mk hslen
    replace hwlen := Keep.mk hwlen
    replace hcb := Keep.mk hcb
    replace ht := Keep.mk ht
    replace hjk := Keep.mk hjk
    replace hiA := Keep.mk hiA
    replace hiB := Keep.mk hiB
    replace hnext := Keep.mk hnext
    replace hr9 := Keep.mk hr9
    replace hieq := Keep.mk hieq
    replace h9n := Keep.mk h9n
    replace hv' := Keep.mk hv'
    replace hin' := Keep.mk hin'
    replace hh1 := Keep.mk hh1
    replace hh32 := Keep.mk hh32
    replace hhtop := Keep.mk hhtop
    replace hhlow := Keep.mk hhlow
    replace hw2 := Keep.mk hw2
    replace hr11n := Keep.mk hr11n
    replace hb2 := Keep.mk hb2
    replace hb32 := Keep.mk hb32
    replace hT := Keep.mk hT
    replace hk0 := Keep.mk hk0
    replace hsh := Keep.mk hsh
    replace h11' := Keep.mk h11'
    xstep 4
    all_goals (rename_i hbr; replace hbr := Keep.mk hbr)
    xrun hk
    all_goals (
      replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out
      replace hrax := hrax.out; replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out
      replace hr11 := hr11.out; replace hjw := hjw.out; replace hs := hs.out
      replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out; replace hw33 := hw33.out
      replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
      replace hwlen := hwlen.out; replace hcb := hcb.out; replace ht := ht.out; replace hjk := hjk.out
      replace hiA := hiA.out; replace hiB := hiB.out; replace hnext := hnext.out; replace hr9 := hr9.out
      replace hieq := hieq.out; replace h11' := h11'.out)
    ·
      have hne := hbr.out
      rw [hiA, hiB] at hne
      have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
        GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨0, hjk, by
          intro he; rw [he] at hne; simp at hne⟩))
      clear hne hbr
      xcut (.next d)
      · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, hrax, hd, hprev⟩, hs, hnot⟩
      · rw [hsp, h14, h15, hr8] at hm
        simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm
      · show 2 ^ 40 * (x.g.n - d) + 2 ^ 34 < 2 ^ 40 * (x.g.n - d) + 2 ^ 37
        omega
    ·
      have heq := hbr.out
      have hlt : (s.regs.rsi.toBitVec + 2#64).ult s.regs.rdi.toBitVec = true := by assumption
      rw [hiA, hiB] at heq
      have hkw' : ∀ i, i < 1 → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
          u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i)) := by
        intro i hi
        have : i = 0 := by omega
        rw [this]; exact heq.symm
      clear heq hbr
      have hj1 : genOff x.v + 1 + 1 < x.v.words := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hrsi, hrdi, BitVec.toNat_ofNat] at hlt
        omega
      xcut (.cmp d 1)
      · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, hrax, hd, hprev⟩, hs, hlow, htag, h11', ?_, hj1, hkw'⟩
        show (s.regs.rsi.toBitVec + 2#64).toNat = genOff x.v + 1 + 1
        rw [BitVec.toNat_add, hrsi]
        simp only [BitVec.toNat_ofNat]
        omega
      · rw [hsp, h14, h15, hr8] at hm
        simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm
      · show 2 ^ 40 * (x.g.n - d) + 2 ^ 36 + (x.v.words - 1) < 2 ^ 40 * (x.g.n - d) + 2 ^ 37
        omega
    ·
      have heq := hbr.out
      have hlt : (s.regs.rsi.toBitVec + 2#64).ult s.regs.rdi.toBitVec = false := by assumption
      rw [hiA, hiB] at heq
      have hjL : 0 + 1 = (genKeyWords x.v).length := by
        simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hrsi, hrdi, BitVec.toNat_ofNat] at hlt
        omega
      have hall : ∀ i, i < (genKeyWords x.v).length →
          u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
            u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i)) := by
        intro i hi
        have : i = 0 := by omega
        rw [this]; exact heq.symm
      clear heq hbr
      have hbv := varBounds_of_kids hok.wf hkids
      have hv := GenOKx.hit_var hg hok.wf2 hok.arena hp hcand hvar hfit hbv hwl hs hlow htag hall
      xend
      have hrax' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD ((s.regs.rax.toBitVec.toNat + 4) / 8)
          0#64 >>> (8 * ((s.regs.rax.toBitVec.toNat + 4) % 8))))).toNat = x.g.hdl (slotAt x d) := by
        have h1 : (s.regs.rax.toBitVec.toNat + 4) / 8 = slotAt x d := by omega
        have h2 : (s.regs.rax.toBitVec.toNat + 4) % 8 = 4 := by omega
        rw [h1, h2]
        exact slot_hi32_toNat _
      refine var_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, pad_top hvar hev _, AppKeep.refl _⟩ ?_
      · rw [intern2_hit hok.wf hv, hrax']
      · intro w _ hle
        exfalso
        have hle' : x.img.top ≤ x.g.hdl (slotAt x d) := by rw [← hrax']; exact hle
        omega
      · show m ⊨ _
        rw [hsp, h14, h15, hr8] at hm
        simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.miss d) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩, hz'⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := n_le x.g hg.lg_le
  have hi : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  xrun hk
  ·
    xend; exact var_exh hsp h14 h15 hdf hkept hm
  ·
    have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    xend
    have hwf := hok.wf
    have hwf2 := hok.wf2
    have ht := hok.top
    have hli := hok.limit
    have hcap := hwf2.cap_le
    have htl := hwf2.top_le
    have hlenw := hok.arena.len
    have hroom' : x.st.top + x.v.units ≤ x.st.cap := by omega
    have htop32 : x.img.top < 2 ^ 32 := by omega
    have hlim : x.g.count < x.g.limit := by
      have hl := hg.limit_lt
      have hcl := hg.limit
      rw [ult_ofNat_iff (by omega) (by omega)] at hcnt
      simpa using hcnt
    have hin := var_inGen hvar
    have habs := hg.absent hwf hin (notLet_of_var hvar) hz' (fun e he => (hprev e he).2)
    obtain ⟨st', hint, hok', hg', hp'⟩ := StoreImgOK2.miss_var hok hg hp hvar hkids hfit hcand hev habs hroom'
      (BitVec.ofNat 32 (hash32 x.v)) hd hz' (fun e he => (hprev e he).1) hlim
    rw [← ht] at hg'
    have hrdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.v.words := by
      apply BitVec.eq_of_toNat_eq; rw [hrdi, BitVec.toNat_ofNat]; omega
    have hraxm : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.img.top))).toNat = x.img.top := by
      rw [rax32V (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine var_ret st' (varImg2 x.img x.v (BitVec.ofNat 32 (hash32 x.v)))
      (x.g.put (slotAt x d) (slotWord x.v x.img.top))
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, hok', hg', hp', Grow2.var _ _ _, rfl, rfl, ?_, pad_top hvar hev _, ⟨rfl, rfl⟩⟩ ?_
    · rw [hint, hraxm, ht]
    · rw [hraxm]; exact fresh_var hvar hcand _
    · show m ⊨ _
      rw [idx_r9_4 hr9 (by omega), hi, hr10, setWidth32_ofNatV (hash32_lt _), slot_orV htop32, hrdi',
        top_units hu, ofNat_add_ofNat, hsp, h14, h15, hr8] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells, GenCells, varImg2, gput_baseV, gput_lgV, gput_countV,
        gput_limitV, gput_slotsV, GenImg.put_n]
      xsep hm

/-- A word of the candidate at `r9 + 8 r`, `r9 = B + 4 c`, as a byte offset: `4 (c + 2 r)`. -/
theorem off_r9 {B r9 r : BitVec 64} {c k : Nat} (h9 : r9 = B + BitVec.ofNat 64 c * 4#64) (hr : r.toNat = k)
    (h : c + 2 * k < 2 ^ 60) : (r9 + r * 8#64 - B).toNat = 4 * (c + 2 * k) := by
  rw [h9, idx_off, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, hr]
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
theorem r_cmp {k : Nat} (hk : XInfixAt code k) (x : GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d j : Nat) :
    (cuts x R ra t).Region (genVarRC.Outcome 0 x R ra t) (.cmp d j) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩, hs, hlow, htag, hr11, hrcx,
    hjw, hkw⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := var_span hvar
  have hw33 := var_words_lt hvar hfit
  have hu := var_units hvar
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := n_le x.g hg.lg_le
  have hwlen : x.st.top ≤ x.img.us.length := by have := hok.wf2.top_le; have := hok.arena.len; omega
  have hcb := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag hjw (by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inl h
    · exact Or.inr (hkw 0 h))
  have ht := hok.top
  have hjk : j < (genKeyWords x.v).length := by omega
  have hiA : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat / 4 =
      x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + j) := idx_r9 hr11 hrcx (by omega)
  have hiB : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat / 4 =
      x.img.top + 2 * (genOff x.v + 1 + j) := idx_r9 hr9 hrcx (by omega)
  have hnext : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v → d + 1 < x.g.n := fun _ => probe_next_lt hg hprev hs
  obtain ⟨i, hieq⟩ : ∃ i, slotAt x d = i := ⟨_, rfl⟩
  have hra : s.regs.rax.toBitVec.toNat = 8 * i := by rw [← hieq]; exact hrax
  have hin : i < x.g.n := by rw [← hieq]; exact hwl
  have hil : i < x.g.slots.length := by omega
  have hoA : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat =
      4 * (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + j)) := off_r9 hr11 hrcx (by omega)
  have hbA : x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + j) + 1 < x.img.us.length := by omega
  have hoB : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat =
      4 * (x.img.top + 2 * (genOff x.v + 1 + j)) := off_r9 hr9 hrcx (by omega)
  have hbB : x.img.top + 2 * (genOff x.v + 1 + j) + 1 < x.img.us.length := by omega
  have hRdA : RdOK (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 :=
    RdOK.within_wr hB (by rw [hoA]; omega)
  have hRdB : RdOK (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64) 8 :=
    RdOK.within_wr hB (by rw [hoB]; omega)
  replace hroom := Keep.mk hroom
  replace hev := Keep.mk hev
  replace hrdi := Keep.mk hrdi
  replace hrsi := Keep.mk hrsi
  replace hrax := Keep.mk hrax
  replace hd := Keep.mk hd
  replace hlow := Keep.mk hlow
  replace htag := Keep.mk htag
  replace hr11 := Keep.mk hr11
  replace hrcx := Keep.mk hrcx
  replace hjw := Keep.mk hjw
  replace hs := Keep.mk hs
  replace hlenl := Keep.mk hlenl
  replace hlen32 := Keep.mk hlen32
  replace hspan := Keep.mk hspan
  replace hw33 := Keep.mk hw33
  replace hu := Keep.mk hu
  replace hwl := Keep.mk hwl
  replace hslen := Keep.mk hslen
  replace hwlen := Keep.mk hwlen
  replace hcb := Keep.mk hcb
  replace ht := Keep.mk ht
  replace hjk := Keep.mk hjk
  replace hiA := Keep.mk hiA
  replace hiB := Keep.mk hiB
  replace hnext := Keep.mk hnext
  replace hr9 := Keep.mk hr9
  replace hieq := Keep.mk hieq
  xstep 4
  all_goals (rename_i hbr; replace hbr := Keep.mk hbr)
  xrun hk
  all_goals (
    replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out
    replace hrax := hrax.out; replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out
    replace hr11 := hr11.out; replace hrcx := hrcx.out; replace hjw := hjw.out; replace hs := hs.out
    replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out; replace hw33 := hw33.out
    replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out
    replace hwlen := hwlen.out; replace hcb := hcb.out; replace ht := ht.out; replace hjk := hjk.out
    replace hiA := hiA.out; replace hiB := hiB.out; replace hnext := hnext.out; replace hr9 := hr9.out
    replace hieq := hieq.out)
  ·
    have hne := hbr.out
    rw [hiA, hiB] at hne
    have hnot : x.st.node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨j, hjk, by
        intro he; rw [he] at hne; simp at hne⟩))
    clear hne hbr
    xcut (.next d)
    · exact ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, hs, hnot⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) + 2 ^ 34 < 2 ^ 40 * (x.g.n - d) + 2 ^ 36 + (x.v.words - j)
      omega
  ·
    have heq := hbr.out
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = true := by assumption
    rw [hiA, hiB] at heq
    have hkw' : ∀ i, i < j + 1 → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
        u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i)) := by
      intro i hi
      rcases Nat.lt_or_ge i j with h | h
      · exact hkw i h
      · have : i = j := by omega
        rw [this]; exact heq.symm
    clear heq hbr
    have hj1 : genOff x.v + 1 + (j + 1) < x.v.words := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hrcx, hrdi, BitVec.toNat_ofNat] at hlt
      omega
    xcut (.cmp d (j + 1))
    · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, hs, hlow, htag, hr11, ?_, hj1, hkw'⟩
      show (s.regs.rcx.toBitVec + 1#64).toNat = genOff x.v + 1 + (j + 1)
      rw [BitVec.toNat_add, hrcx]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) + 2 ^ 36 + (x.v.words - (j + 1)) <
        2 ^ 40 * (x.g.n - d) + 2 ^ 36 + (x.v.words - j)
      omega
  ·
    have heq := hbr.out
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = false := by assumption
    rw [hiA, hiB] at heq
    have hjL : j + 1 = (genKeyWords x.v).length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, hrcx, hrdi, BitVec.toNat_ofNat] at hlt
      omega
    have hall : ∀ i, i < (genKeyWords x.v).length →
        u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
          u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i)) := by
      intro i hi
      rcases Nat.lt_or_ge i j with h | h
      · exact hkw i h
      · have : i = j := by omega
        rw [this]; exact heq.symm
    clear heq hbr
    have hbv := varBounds_of_kids hok.wf hkids
    have hv := GenOKx.hit_var hg hok.wf2 hok.arena hp hcand hvar hfit hbv hwl hs hlow htag hall
    xend
    have hrax' : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.g.slots.getD ((s.regs.rax.toBitVec.toNat + 4) / 8)
        0#64 >>> (8 * ((s.regs.rax.toBitVec.toNat + 4) % 8))))).toNat = x.g.hdl (slotAt x d) := by
      have h1 : (s.regs.rax.toBitVec.toNat + 4) / 8 = slotAt x d := by omega
      have h2 : (s.regs.rax.toBitVec.toNat + 4) % 8 = 4 := by omega
      rw [h1, h2]
      exact slot_hi32_toNat _
    refine var_ret x.st x.img x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hg, hp, Grow2.refl _, rfl, rfl, ?_, pad_top hvar hev _, AppKeep.refl _⟩ ?_
    · rw [intern2_hit hok.wf hv, hrax']
    · intro w _ hle
      exfalso
      have hle' : x.img.top ≤ x.g.hdl (slotAt x d) := by rw [← hrax']; exact hle
      omega
    · show m ⊨ _
      rw [hsp, h14, h15, hr8] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm

/-- **`st_gen_var` meets its contract** on every host that holds its code, at every placement `k`: the composition
of the eight regions. -/
theorem st_gen_var_room_code {k : Nat} (hk : XInfixAt code k) :
    genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .hash j => r_hash hk x R ra t j
         | .probe d => r_probe hk x R ra t d
         | .chk d => r_chk hk x R ra t d
         | .next d => r_next hk x R ra t d
         | .tag d => r_tag hk x R ra t d
         | .cmp d j => r_cmp hk x R ra t d j
         | .miss d => r_miss hk x R ra t d)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-- The first contract of `st_gen_var`, at every placement of its code. -/
theorem st_gen_var_meets_code {k : Nat} (hk : XInfixAt code k) :
    genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var") :=
  meets_weaken (st_gen_var_room_code hk) fun _ _ _ => GenMadeRPost2.weaken

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.st_gen_var := by rfl

/-- **`st_gen_var` meets `genVarC`.** The code the reader reads from the text's `st_gen_var.s`, placed anywhere
in any host program, meets `genVarC` (second form of the store): for every store image that stands for an M1 store
(`StoreImgOK2`), every T_GEN image that stands for its T_GEN part (`GenOKx`, `PayloadOK2`) and every variable-size
node `v` (a big natural literal, a level list, a string) whose candidate chunk is written at the arena's top, an even
unit (`CandOK`), with room for it in units, the call returns with the System V registers kept and `rax` = the handle
`h` with `Store.intern2 v = some (h, st')`, the images of `st'` in memory (old arena units kept, T_GEN's base and size
kept, the cache word of a new big literal zero, the pad fact at the placement); or it ends at `cl_exhausted` (T_GEN at
its load limit) with the caller's frame unchanged. No hypothesis beyond the placement of the code: `st_gen_var` calls
nothing. -/
theorem st_gen_var_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_var k) :
    genVarC.Meets 0 (Kraken.Labels.label! "st_gen_var") :=
  st_gen_var_meets_code (code_eq_text ▸ hk)

/-- **`st_gen_var`, with T_APP's limit and count kept.** -/
theorem st_gen_var_room_f2 {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_var k) :
    genVarRC.Meets 0 (Kraken.Labels.label! "st_gen_var") :=
  st_gen_var_room_code (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Store.GenVar

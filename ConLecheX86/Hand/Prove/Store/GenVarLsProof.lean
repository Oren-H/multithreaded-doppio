import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.Store.GenVarLs
import ConLecheX86.Hand.Prove.Store.GenVarLsCode
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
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

namespace ConLecheX86.Hand.Prove.Store.GenVarLs
open_if_ns ConLecheX86.F2.Prove.Store.GenVar ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

/-! ## The image of a find -/

/-- A chunk with no prefix has no fresh cache word. -/
theorem freshW_off0 {v : Node} (hv : genVar v = true) (ho : genOff v = 0) : freshW v = [] := by
  unfold freshW
  rw [ConLecheX86.Prove.Store.GenVar.var_not_fixed hv]
  rcases ConLecheX86.Prove.Store.GenVar.var_cases hv with ⟨n, rfl, -⟩ | ⟨us, rfl⟩ | ⟨y, rfl⟩ | ⟨b, rfl⟩
  · simp [genOff] at ho
  · rfl
  · rfl
  · rfl

theorem GenOKx.unpad {st : Store} {g : GenImg} {v : Node} (hg : GenOKx (st.padTop2 v) g) : GenOKx st g :=
  ⟨hg.lg_pos, hg.lg_le, hg.len, hg.count, hg.limit, hg.limit_lt, hg.sound, hg.complete, hg.lg_ge3, hg.al8,
    hg.nowrap⟩

theorem PayloadOK2.unpad {st : Store} {us : List (BitVec 32)} {v : Node} (hp : PayloadOK2 (st.padTop2 v) us) :
    PayloadOK2 st us :=
  ⟨hp.fixW2, hp.key2, hp.bigLink2, hp.natBit2⟩

/-- The image with the top word `t0` (the units, the limit and the hot tables of `img`). -/
abbrev unpadImg (img : StoreImg2) (t0 : Nat) : StoreImg2 := { img with top := t0 }

theorem StoreImgOK2.unpad {st : Store} {img : StoreImg2} {v : Node} (hok : StoreImgOK2 (st.padTop2 v) img)
    (hwf : st.WF2) : StoreImgOK2 st (unpadImg img st.top) :=
  ⟨hwf, ⟨hok.arena.len, hok.arena.unit0, hok.arena.unit1, hok.arena.node, hok.arena.fvr⟩, rfl, hok.limit, hok.tapp.congr (fun _ => rfl),
    hok.tlam.congr (fun _ => rfl), hok.tpi.congr (fun _ => rfl), ⟨fun y w hy hs hlt => hok.behind.three y w hy hs
      (Nat.lt_of_lt_of_le hlt (top_le_place st.top v)), fun y w hy hs hlt => (hok.behind.lets y w hy hs
      (Nat.lt_of_lt_of_le hlt (top_le_place st.top v))).imp id (fun h => ⟨h.1, fun ho hl => h.2 ho
        (Nat.lt_of_lt_of_le hl (top_le_place st.top v))⟩)⟩⟩

/-- `Grow2` from an image read at a lower top. -/
theorem Grow2.unpad {img img' : StoreImg2} {t0 : Nat} (h : Grow2 img img') (ht : t0 ≤ img.top) :
    Grow2 (unpadImg img t0) img' :=
  ⟨h.len, fun j hj => h.old j (Nat.lt_of_lt_of_le hj ht), Nat.le_trans ht h.top, h.tabs⟩

/-- The pad fact at the placement: the old top's unit is 0 in `img` and the image after keeps the units below the
placement. -/
theorem pad_unpad {img img' : StoreImg2} {t0 : Nat} (hg : Grow2 img img')
    (hpad : t0 < img.top → img.us.getD t0 0 = 0) : Pad02 (unpadImg img t0) img' img.top := by
  intro hlt
  show img'.us.getD t0 0 = 0
  rw [hg.old t0 hlt]; exact hpad hlt

variable [XHost]

inductive Cut | entry | hash (j : Nat) | probe (d : Nat) | cmp (d j : Nat)

/-- The facts of the ghost values alone. -/
def ArgsOK (x : ConLecheX86.F2.Prove.Store.GenFix.Args) : Prop :=
  StoreImgOK2 (x.st.padTop2 x.v) x.img ∧ GenOKx (x.st.padTop2 x.v) x.g ∧
    PayloadOK2 (x.st.padTop2 x.v) x.img.us ∧ (x.st.padTop2 x.v).KidsOK x.v ∧
    genVar x.v = true ∧ x.v.fits = true ∧ x.img.top + x.v.units ≤ x.img.limit ∧ x.img.top % 2 = 0 ∧
    ConLecheX86.F2.Prove.Store.GenVar.CandOK (x.st.padTop2 x.v) x.img.us x.img.top x.v ∧ genOff x.v = 0 ∧ x.st.WF2 ∧
    (x.st.top < x.img.top → x.img.us.getD x.st.top 0 = 0)

/-- What holds at every cut after the entry. -/
def Base (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  ArgsOK x ∧ genVarLsC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧
  s.regs.rdi.toBitVec.toNat = x.v.words ∧ s.regs.rsi.toBitVec.toNat = x.st.top ∧
  s.regs.r9.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64

def HashRegs (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t : MachineData) (j : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧ j < (genKeyWords x.v).length ∧
  s.regs.rax.toBitVec = GenVar.hpart x.v j ∧ s.regs.r10.toBitVec = 11400714819323198485#64

def ProbeRegs (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  Base x t s ∧ s.regs.r8.toBitVec = x.g.base ∧ s.regs.r10.toBitVec = BitVec.ofNat 64 (hash32 x.v) ∧
  s.regs.rax.toBitVec.toNat = 8 * slotAt x d ∧ d < x.g.n ∧
  ∀ e, e < d → x.g.slot (slotAt x e) ≠ 0#64 ∧ (x.st.padTop2 x.v).node? (x.g.hdl (slotAt x e)) ≠ some x.v

def CmpRegs (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t : MachineData) (d j : Nat) (s : MachineData) : Prop :=
  ProbeRegs x t d s ∧ x.g.slot (slotAt x d) ≠ 0#64 ∧
  (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v ∧
  fld (hdrAt x.img.us (x.g.hdl (slotAt x d))) 0 8 = fld (hdrAt x.img.us x.img.top) 0 8 ∧
  s.regs.r11.toBitVec.toNat = x.g.hdl (slotAt x d) ∧
  s.regs.rcx.toBitVec.toNat = genOff x.v + 1 + j ∧ genOff x.v + 1 + j < x.v.words ∧
  ∀ i, i < j → u64At x.img.us (x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + i)) =
    u64At x.img.us (x.img.top + 2 * (genOff x.v + 1 + i))

/-- The memory at a cut after the entry: the CALL state's registers. -/
def CutMem (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64) (t : MachineData) : DataMem → Prop :=
  SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ GenCells t.regs.r14.toBitVec x.g) ∗ R))

def cuts (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "st_gen_var_ls" | .hash _ => "st_gen_var_ls__hash" | .probe _ => "st_gen_var_ls__probe"
    | .cmp _ _ => "st_gen_var_ls__cmp"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        genVarLsC.args x s ∧ genVarLsC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .hash j => HashRegs x t j
    | .probe d => ProbeRegs x t d
    | .cmp d j => CmpRegs x t d j
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (genVarLsC.pre x t.noMem ∗ R))
    | .hash _ => fun _ => CutMem x R ra t
    | .probe _ => fun _ => CutMem x R ra t
    | .cmp _ _ => fun _ => CutMem x R ra t
  meas
    | .entry => fun _ => 2 ^ 128
    | .hash j => fun _ => 2 ^ 100 + (x.v.words - j)
    | .probe d => fun _ => 2 ^ 40 * (x.g.n - d) + 2 ^ 36
    | .cmp d j => fun _ => 2 ^ 40 * (x.g.n - d) + (x.v.words - j)

theorem genVarLsC_pre (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (t : MachineData) :
    genVarLsC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      GenCells t.regs.r14.toBitVec x.g) := rfl

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (genVarLsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept,
    ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0, hrdi, hrsi⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [genVarLsC_pre]
  simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := GenVar.var_span hvar
  have hkpos := GenVar.var_klen_pos hvar
  have hw33 := GenVar.var_words_lt hvar hfit
  have hu := var_units hvar
  have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
  have htag0 : fld (hdrAt x.img.us x.img.top) 0 8 = genKeyTag x.v := by
    have h := cand_tag hcand hvar
    rw [hoff, Nat.mul_zero, Nat.add_zero] at h
    exact h
  xrun hk
  rw [hT, hpart_zero2 htag0]
  xcut (.hash 0)
  · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
      ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs,
      hrdi, hrsi, rfl⟩, ?_, hkpos, rfl, rfl⟩
    show _ = genOff x.v + 1 + 0
    rw [hoff]
    rfl
  · rw [hsp, h14, h15] at hm
    simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
    xsep hm
  · show 2 ^ 100 + (x.v.words - 0) < 2 ^ 128
    omega

set_option maxHeartbeats 4000000 in
theorem r_hash {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (genVarLsC.Outcome 0 x R ra t) (.hash j) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hrcx, hj, hrax, hr10⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15]
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := GenVar.var_span hvar
  have hw33 := GenVar.var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  xrun hk
  ·
    have hlt : (s.regs.rcx.toBitVec + 1#64).ult s.regs.rdi.toBitVec = true := by assumption
    rw [idx_r9 hr9 hrcx (by omega), hcand.key j hj, hrax, hr10, GenVar.hpart_succ x.v hj]
    have hj1 : j + 1 < (genKeyWords x.v).length := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hrcx, hrdi, BitVec.toNat_ofNat] at hlt
      omega
    xcut (.hash (j + 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
        ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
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
    rw [idx_r9 hr9 hrcx (by omega), hcand.key j hj, hrax, hr10, GenVar.hpart_succ x.v hj, hjL, GenVar.hpart_full hvar,
      GenVar.hash32_reg_var hvar, GenVar.rax0_ok hg.lg_pos hg.lg_le]
    xcut (.probe 0)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
        ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        rfl, rfl, ?_, GenVar.n_pos _, ?_⟩
      · show (BitVec.ofNat 64 (8 * x.g.walk (x.g.home x.v) 0)).toNat = 8 * x.g.walk (x.g.home x.v) 0
        have hh := x.g.walk_lt (x.g.home x.v) 0
        have hn := GenVar.n_le x.g hg.lg_le
        rw [BitVec.toNat_ofNat]
        omega
      · intro e he
        omega
    · rw [h14, h15] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - 0) + 2 ^ 36 < 2 ^ 100 + (x.v.words - j)
      have hn := GenVar.n_le x.g hg.lg_le
      omega

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem var_exh {x : ConLecheX86.F2.Prove.Store.GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    genVarLsC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨MakerEnds.of_exh (t := t.noMem) (s := st.noMem) hsp h14 h15 hdf hkept, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_gen_var_ls`: what the contract's outcome asks, from the result and the memory. -/
theorem var_ret {x : ConLecheX86.F2.Prove.Store.GenFix.Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store)
    (img' : StoreImg2) (g' : GenImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.intern2 x.v = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ GenOKx st' g' ∧
      PayloadOK2 st' img'.us ∧ Grow2 (unpadImg x.img x.st.top) img' ∧ g'.base = x.g.base ∧ g'.lg = x.g.lg ∧
      (∀ w ∈ freshW x.v, Fresh02 (unpadImg x.img x.st.top) img' st.regs.rax.toBitVec.toNat w) ∧
      Pad02 (unpadImg x.img x.st.top) img' x.img.top)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ GenCells t.regs.r14.toBitVec g') ∗ R)) :
    genVarLsC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [genVarLsC, GenMadePost2, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right g'
    (SepProp.pure_intro hres)))

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) :
    (cuts x R ra t).Region (genVarLsC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := GenVar.var_span hvar
  have hw33 := GenVar.var_words_lt hvar hfit
  have hu := var_units hvar
  have h9n := r9_toNat hr9 (by omega)
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := GenVar.n_le x.g hg.lg_le
  have hi : s.regs.rax.toBitVec.toNat / 8 = slotAt x d := by omega
  have hnext : x.g.slot (slotAt x d) ≠ 0#64 → (x.st.padTop2 x.v).node? (x.g.hdl (slotAt x d)) ≠ some x.v →
      d + 1 < x.g.n := by
    intro hs _
    refine Nat.lt_of_not_le fun hc => ?_
    obtain ⟨de, hde, hz⟩ := hg.exists_empty (x.g.home x.v)
    rcases Nat.lt_or_ge de d with h | h
    · exact (hprev de h).1 hz
    · have : de = d := by omega
      subst this; exact hs hz
  xrun hk
  ·
    have hnz : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by assumption
    have hlo : BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) =
        BitVec.setWidth 32 s.regs.r10.toBitVec := by assumption
    have hs : x.g.slot (slotAt x d) ≠ 0#64 := by
      intro h0; unfold GenImg.slot at h0; rw [hi, h0] at hnz; exact absurd hnz (by decide)
    obtain ⟨v', hv', hin', hh1, hh32, hhtop, hhlow⟩ := hg.occupied hok.wf hwl hs
    have hwlen : (x.st.padTop2 x.v).top ≤ x.img.us.length := by have := hok.wf2.top_le; have := hok.arena.len; omega
    have hw2 := gen_two_le_words v'
    have hr11 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat = x.g.hdl (slotAt x d) := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hi]; rfl
    have hb2 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat < x.img.us.length := by
      omega
    have hb32 : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat < 2 ^ 32 := by omega
    have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
    have hlow : (x.g.slot (slotAt x d)).toNat % 2 ^ 32 = hash32 x.v := by
      rw [hr10] at hlo
      have := GenVar.low_eqV hlo
      rw [hi] at this
      exact this
    xrun hk
    ·
      have htE : BitVec.setWidth 8 (x.img.us.getD
          (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat 0#32) =
          BitVec.setWidth 8 (x.img.us.getD (BitVec.ofNat 64 x.img.top).toNat 0#32) := by
        assumption
      rw [hr11, hT] at htE
      have htag := fld8_eqU htE
      have hk0 := GenVar.var_klen_pos hvar
      xcut (.cmp d 0)
      · refine ⟨⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
          ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, hrax, hd, hprev⟩, hs, hlow, htag, ?_, ?_, ?_, ?_⟩
        · show (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat = x.g.hdl (slotAt x d)
          exact hr11
        · show _ = genOff x.v + 1 + 0
          rw [hoff]
          rfl
        · omega
        · intro i hi0
          omega
      · rw [hsp, h14, h15, hr8] at hm
        simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm
      · show 2 ^ 40 * (x.g.n - d) + (x.v.words - 0) < 2 ^ 40 * (x.g.n - d) + 2 ^ 36
        omega
    ·
      have htne : (BitVec.setWidth 8 (x.img.us.getD
          (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 >>> 32).toNat 0#32) ==
          BitVec.setWidth 8 (x.img.us.getD (BitVec.ofNat 64 x.img.top).toNat 0#32)) =
          false := by
        assumption
      rw [hr11, hT] at htne
      have hnot : (x.st.padTop2 x.v).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
        GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inl (fld8_neU htne)))
      have hd1 := hnext hs hnot
      xcut (.probe (d + 1))
      · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
          ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
          ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
          hr8, hr10, ?_, hd1, ?_⟩
        · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat =
            8 * x.g.walk (x.g.home x.v) (d + 1)
          rw [wrap8 x.g hrax hwl hg.lg_le, GenImg.walk_succ]
        · intro e he
          rcases Nat.lt_or_ge e d with h | h
          · exact hprev e h
          · have : e = d := by omega
            subst this; exact ⟨hs, hnot⟩
      · rw [hsp, h14, h15, hr8] at hm
        simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
        xsep hm
      · show 2 ^ 40 * (x.g.n - (d + 1)) + 2 ^ 36 < 2 ^ 40 * (x.g.n - d) + 2 ^ 36
        omega
  ·
    xend; exact var_exh hsp h14 h15 hdf hkept hm
  ·
    have hz : x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 = 0#64 := by assumption
    have hcnt : (BitVec.ofNat 64 x.g.count).ult (BitVec.ofNat 64 x.g.limit) = true := by assumption
    xend
    have hwf := hok.wf
    have hwf2 := hok.wf2
    have ht := hok.top
    have hli := hok.limit
    have hcap := hwf2.cap_le
    have htl := hwf2.top_le
    have hlenw := hok.arena.len
    have hroom' : (x.st.padTop2 x.v).top + x.v.units ≤ (x.st.padTop2 x.v).cap := by omega
    have htop32 : x.img.top < 2 ^ 32 := by omega
    have hlim : x.g.count < x.g.limit := by
      have hl := hg.limit_lt
      have hcl := hg.limit
      rw [ult_ofNat_iff (by omega) (by omega)] at hcnt
      simpa using hcnt
    have hz' : x.g.slot (slotAt x d) = 0#64 := by rw [← hi]; exact hz
    have hin := GenVar.var_inGen hvar
    have habs := hg.absent hwf hin (notLet_of_var hvar) hz' (fun e he => (hprev e he).2)
    obtain ⟨st', hint, hok', hg', hp'⟩ := StoreImgOK2.miss_var hok hg hp hvar hkids hfit hcand hev habs hroom'
      (BitVec.ofNat 32 (hash32 x.v)) hd hz' (fun e he => (hprev e he).1) hlim
    rw [← ht] at hg'
    have hrdi' : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.v.words := by
      apply BitVec.eq_of_toNat_eq; rw [hrdi, BitVec.toNat_ofNat]; omega
    have hraxm : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.img.top))).toNat = x.img.top := by
      rw [GenVar.rax32V (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hidx : x.st.index[x.v]? = none := by
      cases hx : x.st.index[x.v]? with
      | none => rfl
      | some g0 =>
        exfalso
        exact habs g0 ((hwf.index x.v g0).mp (by rw [Store.padTop2_index]; exact hx))
    have ht0 : x.st.top ≤ x.img.top := by
      rw [ht, Store.padTop2_top]; exact top_le_place x.st.top x.v
    refine var_ret st' (varImg2 x.img x.v (BitVec.ofNat 32 (hash32 x.v)))
      (x.g.put (slotAt x d) (slotWord x.v x.img.top))
      (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, hok', hg', hp', Grow2.unpad (Grow2.var _ _ _) ht0, rfl, rfl, ?_,
        pad_unpad (Grow2.var _ _ _) hpad0⟩ ?_
    · rw [← Store.internP2_miss hidx]
      show (x.st.padTop2 x.v).intern2 x.v = _
      rw [hint, hraxm, ht]
    · rw [freshW_off0 hvar hoff]; intro w hw; cases hw
    · show m ⊨ _
      rw [idx_r9_4 hr9 (by omega), hi, hr10, GenVar.setWidth32_ofNatV (hash32_lt _), GenVar.slot_orV htop32, hrdi',
        top_units hu, ofNat_add_ofNat, hsp, h14, h15, hr8] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells, GenCells, varImg2, GenVar.gput_baseV, GenVar.gput_lgV,
        GenVar.gput_countV, GenVar.gput_limitV, GenVar.gput_slotsV, GenImg.put_n]
      xsep hm
  ·
    have hnz : (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64 == 0#64) = false := by assumption
    have hlne : (BitVec.setWidth 32 (x.g.slots.getD (s.regs.rax.toBitVec.toNat / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.r10.toBitVec) = false := by assumption
    have hs : x.g.slot (slotAt x d) ≠ 0#64 := by
      intro h0; unfold GenImg.slot at h0; rw [hi, h0] at hnz; exact absurd hnz (by decide)
    rw [hr10] at hlne
    have hl := GenVar.low_neV hlne
    rw [hi] at hl
    have hnot : (x.st.padTop2 x.v).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inl hl)
    have hd1 := hnext hs hnot
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
        ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, ?_, hd1, ?_⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat =
          8 * x.g.walk (x.g.home x.v) (d + 1)
        rw [wrap8 x.g hrax hwl hg.lg_le, GenImg.walk_succ]
      · intro e he
        rcases Nat.lt_or_ge e d with h | h
        · exact hprev e h
        · have : e = d := by omega
          subst this; exact ⟨hs, hnot⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - (d + 1)) + 2 ^ 36 < 2 ^ 40 * (x.g.n - d) + 2 ^ 36
      omega

set_option maxHeartbeats 4000000 in
theorem r_cmp {k : Nat} (hk : XInfixAt code k) (x : ConLecheX86.F2.Prove.Store.GenFix.Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d j : Nat) :
    (cuts x R ra t).Region (genVarLsC.Outcome 0 x R ra t) (.cmp d j) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hsaved, hdf, hkept, ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
    ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩, hr8, hr10, hrax, hd, hprev⟩, hs, hlow, htag, hr11, hrcx,
    hjw, hkw⟩ := hpre
  have hG : WrOK x.g.base (8 * x.g.n) := hga
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
  rw [← h14, ← h15, ← hr8, ← hsp]
  have hG' : WrOK s.regs.r8.toBitVec (8 * x.g.n) := by rw [hr8]; exact hG
  have hlenl : x.img.us.length = x.img.limit := hok.arena.len.trans hok.limit.symm
  have hlen32 : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  have hspan := GenVar.var_span hvar
  have hw33 := GenVar.var_words_lt hvar hfit
  have hu := var_units hvar
  have hwl : slotAt x d < x.g.n := x.g.walk_lt _ _
  have hslen : x.g.slots.length = x.g.n := hg.len
  have hn := GenVar.n_le x.g hg.lg_le
  have hwlen : (x.st.padTop2 x.v).top ≤ x.img.us.length := by have := hok.wf2.top_le; have := hok.arena.len; omega
  have hcb := cmp_bound hg hok.wf2 hok.arena hp hcand hvar hfit hwl hs hlow htag hjw (by
    rcases Nat.eq_zero_or_pos j with h | h
    · exact Or.inl h
    · exact Or.inr (hkw 0 h))
  have ht := hok.top
  have hjk : j < (genKeyWords x.v).length := by omega
  have hiA : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 2#64).toNat =
      x.g.hdl (slotAt x d) + 2 * (genOff x.v + 1 + j) := by
    rw [idx_hr2 hr11 hrcx (by omega)]
  have hiB : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat / 4 =
      x.img.top + 2 * (genOff x.v + 1 + j) := by
    rw [idx_r9 hr9 hrcx (by omega)]
  have hnext : x.g.slot (slotAt x d) ≠ 0#64 → (x.st.padTop2 x.v).node? (x.g.hdl (slotAt x d)) ≠ some x.v →
      d + 1 < x.g.n := by
    intro hs _
    refine Nat.lt_of_not_le fun hc => ?_
    obtain ⟨de, hde, hz⟩ := hg.exists_empty (x.g.home x.v)
    rcases Nat.lt_or_ge de d with h | h
    · exact (hprev de h).1 hz
    · have : de = d := by omega
      subst this; exact hs hz
  have hbA : (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 2#64).toNat + 1 < x.img.us.length := by omega
  have hoB : (s.regs.r9.toBitVec + s.regs.rcx.toBitVec * 8#64 - s.regs.r15.toBitVec).toNat =
      4 * (x.img.top + 2 * (genOff x.v + 1 + j)) := off_r9 hr9 hrcx (by omega)
  have hbB : x.img.top + 2 * (genOff x.v + 1 + j) + 1 < x.img.us.length := by omega
  have hRdA : RdOK (s.regs.r15.toBitVec + (s.regs.r11.toBitVec + s.regs.rcx.toBitVec * 2#64) * 4#64) 8 :=
    RdOK.within_wr hB (by
      rw [bv_add_sub_cancel_left, BitVec.toNat_mul, hiA, BitVec.toNat_ofNat]
      omega)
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
  replace hn := Keep.mk hn
  replace hwlen := Keep.mk hwlen
  replace hcb := Keep.mk hcb
  replace ht := Keep.mk ht
  replace hjk := Keep.mk hjk
  replace hiA := Keep.mk hiA
  replace hiB := Keep.mk hiB
  replace hnext := Keep.mk hnext
  replace hr9 := Keep.mk hr9
  replace hoff := Keep.mk hoff
  replace hwf0 := Keep.mk hwf0
  replace hpad0 := Keep.mk hpad0
  xstep 5
  all_goals (rename_i hbr; replace hbr := Keep.mk hbr)
  xrun hk
  all_goals (
    replace hroom := hroom.out; replace hev := hev.out; replace hrdi := hrdi.out; replace hrsi := hrsi.out
    replace hrax := hrax.out; replace hd := hd.out; replace hlow := hlow.out; replace htag := htag.out
    replace hr11 := hr11.out; replace hrcx := hrcx.out; replace hjw := hjw.out; replace hs := hs.out
    replace hlenl := hlenl.out; replace hlen32 := hlen32.out; replace hspan := hspan.out; replace hw33 := hw33.out
    replace hu := hu.out; replace hwl := hwl.out; replace hslen := hslen.out; replace hn := hn.out
    replace hwlen := hwlen.out; replace hcb := hcb.out; replace ht := ht.out; replace hjk := hjk.out
    replace hiA := hiA.out; replace hiB := hiB.out; replace hnext := hnext.out; replace hr9 := hr9.out
    replace hoff := hoff.out; replace hwf0 := hwf0.out; replace hpad0 := hpad0.out)
  ·
    have hne := hbr.out
    rw [hiA, hiB] at hne
    have hnot : (x.st.padTop2 x.v).node? (x.g.hdl (slotAt x d)) ≠ some x.v :=
      GenOKx.next_var hg hok.wf2 hok.arena hp hcand hvar hwl hs (Or.inr (Or.inr ⟨j, hjk, by
        intro he; rw [he] at hne; simp at hne⟩))
    clear hne hbr
    have hd1 := hnext hs hnot
    xcut (.probe (d + 1))
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept,
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
        ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, ?_, hd1, ?_⟩
      · show ((s.regs.rax.toBitVec + 8#64) &&& BitVec.ofNat 64 ((x.g.n - 1) * 8)).toNat =
          8 * x.g.walk (x.g.home x.v) (d + 1)
        rw [wrap8 x.g hrax hwl hg.lg_le, GenImg.walk_succ]
      · intro e he
        rcases Nat.lt_or_ge e d with h | h
        · exact hprev e h
        · have : e = d := by omega
          subst this; exact ⟨hs, hnot⟩
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - (d + 1)) + 2 ^ 36 < 2 ^ 40 * (x.g.n - d) + (x.v.words - j)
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
        ⟨hok, hg, hp, hkids, hvar, hfit, hroom, hev, hcand, hoff, hwf0, hpad0⟩,
        ⟨⟨hS, hB, hA, hL, hP⟩, hga⟩, hrs, hrdi, hrsi, hr9⟩,
        hr8, hr10, hrax, hd, hprev⟩, hs, hlow, htag, hr11, ?_, hj1, hkw'⟩
      show (s.regs.rcx.toBitVec + 1#64).toNat = genOff x.v + 1 + (j + 1)
      rw [BitVec.toNat_add, hrcx]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [hsp, h14, h15, hr8] at hm
      simp only [CutMem, StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm
    · show 2 ^ 40 * (x.g.n - d) + (x.v.words - (j + 1)) < 2 ^ 40 * (x.g.n - d) + (x.v.words - j)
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
    have hbv := GenVar.varBounds_of_kids hok.wf hkids
    have hv := GenOKx.hit_var hg hok.wf2 hok.arena hp hcand hvar hfit hbv hwl hs hlow htag hall
    xend
    have hrax' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r11.toBitVec)).toNat = x.g.hdl (slotAt x d) := by
      rw [GenVar.rax32V (by omega), hr11]
    have hv0 : x.st.node? (x.g.hdl (slotAt x d)) = some x.v := by rw [← Store.padTop2_node? x.st x.v]; exact hv
    have hrsi' : s.regs.rsi.toBitVec = BitVec.ofNat 64 x.st.top := by
      apply BitVec.eq_of_toNat_eq; rw [hrsi, BitVec.toNat_ofNat]
      have := hwf0.top_le; have := hwf0.cap_le; omega
    refine var_ret x.st (unpadImg x.img x.st.top) x.g (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨?_, StoreImgOK2.unpad hok hwf0, GenOKx.unpad hg, PayloadOK2.unpad hp, Grow2.refl _, rfl, rfl, ?_,
        fun hlt => hpad0 hlt⟩ ?_
    · rw [intern2_hit hwf0.toWF hv0, hrax']
    · rw [freshW_off0 hvar hoff]; intro w hw; cases hw
    · show m ⊨ _
      rw [hsp, h14, h15, hr8, hrsi'] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells, GenCells]
      xsep hm

/-- **`st_gen_var_ls` meets `genVarLsC`** on every host that holds its code, at every placement `k`: the
composition of the four regions. -/
theorem st_gen_var_ls_meets_code {k : Nat} (hk : XInfixAt code k) :
    genVarLsC.Meets 0 (Kraken.Labels.label! "st_gen_var_ls") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .hash j => r_hash hk x R ra t j
         | .probe d => r_probe hk x R ra t d
         | .cmp d j => r_cmp hk x R ra t d j)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

omit [XHost] in
/-- The blocks `code` are the reader's reading of the text of `st_gen_var_ls`. -/
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.st_gen_var_ls := by rfl

/-- **`st_gen_var_ls` meets `genVarLsC`.** The code the reader reads from the text of `st_gen_var_ls`, placed
anywhere in any host program, meets `genVarLsC`: for every store `st` of the maker's call and every image whose top
is the placement of a chunk `v` with no prefix (its pad unit 0, the candidate chunk written there, `CandOK`), with
the T_GEN facts of the store at the placement and room in units, the call returns with the System V registers kept
and `rax` = the handle `h` with `st.intern2 v = some (h, st')` (a find: the old handle and `st`, the top word back at
`st.top`; an add: `intern2` at the placement), the images of `st'` in memory (the units below `st.top` kept, T_GEN's
base and size kept, the pad fact at the placement); or it ends at `cl_exhausted` (T_GEN at its load limit) with the
caller's frame unchanged. No hypothesis beyond the placement of the code: `st_gen_var_ls` calls nothing. -/
theorem st_gen_var_ls_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.st_gen_var_ls k) :
    genVarLsC.Meets 0 (Kraken.Labels.label! "st_gen_var_ls") :=
  st_gen_var_ls_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.Store.GenVarLs

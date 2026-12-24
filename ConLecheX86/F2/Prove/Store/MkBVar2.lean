import ConLecheX86.Prove.Store.MkBVar
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.FixLemmas2
import ConLecheX86.F2.Prove.Store.Insert
import ConLecheX86.F2.Prove.Store.BvarMk2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkBVar
open_if_ns ConLecheX86.Prove.Store.MkBVar ConLecheX86.Prove.Store ConLecheX86.Prove

/-- `st_mk_bvar:` (7 instructions). -/
def b0 : Program := ⸨prog|
st_mk_bvar:
  cmpq $65536, %rdi
  jae cl_exhausted
  movq 384(%r14), %r8
  movl (%r8,%rdi,4), %eax
  testl %eax, %eax
  je st_mk_bvar__miss
  retq⸩

/-- `st_mk_bvar__miss:` (25 instructions). -/
def b1 : Program := ⸨prog|
st_mk_bvar__miss:
  movq 72(%r14), %rcx
  leaq 6(%rcx), %r9
  addq $1, %r9
  andq $-2, %r9
  cmpq 80(%r14), %r9
  ja cl_exhausted
  movl $0, (%r15,%rcx,4)
  addq $1, %rcx
  andq $-2, %rcx
  movq %r9, 72(%r14)
  movl %ecx, (%r8,%rdi,4)
  leaq 1(%rdi), %rax
  movl $65535, %edx
  cmpq %rdx, %rax
  cmovaq %rdx, %rax
  shll $16, %eax
  orl $4097, %eax
  movq %rax, 0(%r15,%rcx,4)
  movq %rdi, 8(%r15,%rcx,4)
  xorl %eax, %eax
  subl %edi, %eax
  movl %eax, 4(%r15,%rcx,4)
  movq $0, 16(%r15,%rcx,4)
  movl %ecx, %eax
  retq⸩

def b2 : Program := ⸨prog|
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  movabsq $0, %rax
  xorl %eax, %eax
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1 ++ b2

/-- The ghost values of a call: the abstract store, its machine image (second form), the bvar table, the index. -/
structure Args where
  st : Store
  img : StoreImg2
  bv : BvarImg
  i : Nat

variable [XHost]

def mkBVarC : Contract Args where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ BvarCells t.regs.r14.toBitVec x.bv
  args x t := StoreImgOK2 x.st x.img ∧ BvarOK x.st x.bv ∧ t.regs.rdi.toBitVec.toNat = x.i
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ bv' : BvarImg,
    ⌜x.st.mkBVar2 x.i = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ BvarOK st' bv' ∧
      Grow2 x.img img' ∧ bv'.base = x.bv.base ∧ Fresh02 x.img img' s.regs.rax.toBitVec.toNat 2 ∧
      Pad02 x.img img' s.regs.rax.toBitVec.toNat⌝ ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ BvarCells t.regs.r14.toBitVec bv')
  ends _ t a s := ConLecheX86.Prove.F1.GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted" ∧
    s.regs.rsp = t.regs.rsp
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ BvarAcc x.bv

theorem mkBVarC_pre (x : Args) (t : MachineData) :
    mkBVarC.pre x t = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      BvarCells t.regs.r14.toBitVec x.bv) := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "st_mk_bvar"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkBVarC.args x s ∧ mkBVarC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkBVarC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem mk_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    mkBVarC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨⟨Or.inr (Or.inr rfl), h14, h15, hdf, hkept⟩, rfl, hsp⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_mk_bvar`: what the contract's outcome asks, from the result and the memory. -/
theorem mk_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg2)
    (bv' : BvarImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.mkBVar2 x.i = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ BvarOK st' bv' ∧
      Grow2 x.img img' ∧ bv'.base = x.bv.base ∧ Fresh02 x.img img' st.regs.rax.toBitVec.toNat 2 ∧
      Pad02 x.img img' st.regs.rax.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ BvarCells t.regs.r14.toBitVec bv') ∗ R)) :
    mkBVarC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [mkBVarC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right bv'
    (SepProp.pure_intro hres)))

/-! ## The miss path's units -/

def missUs (us : List (BitVec 32)) (top : Nat) (r : BitVec 64) : List (BitVec 32) :=
  (((((((us.set top 0#32).set (top + top % 2) ((hdrBVar r).extractLsb' 0 32)).set (top + top % 2 + 1)
    ((hdrBVar r).extractLsb' 32 32)).set (top + top % 2 + 2) (r.extractLsb' 0 32)).set (top + top % 2 + 2 + 1)
    (r.extractLsb' 32 32)).set (top + top % 2 + 1) (0#32 - r.setWidth 32)).set (top + top % 2 + 4) 0#32).set (top + top % 2 + 4 + 1) 0#32

/-- The image after the miss path: the units of `missUs`, the top six units above the placement. -/
def missImg2 (img : StoreImg2) (r : BitVec 64) : StoreImg2 :=
  { img with us := missUs img.us img.top r, top := img.top + img.top % 2 + 6 }

omit [XHost] in
theorem missUs_length (us : List (BitVec 32)) (top : Nat) (r : BitVec 64) :
    (missUs us top r).length = us.length := by
  simp only [missUs, List.length_set]

omit [XHost] in
theorem missUs_old {us : List (BitVec 32)} {top m : Nat} {r : BitVec 64} (hm : m < top) :
    (missUs us top r).getD m 0 = us.getD m 0 := by
  simp only [missUs]
  rw [getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia),
    getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia)]

omit [XHost] in
theorem missUs_hdr {us : List (BitVec 32)} {top : Nat} {r : BitVec 64} (hc : top + top % 2 + 1 < us.length) :
    (missUs us top r).getD (top + top % 2) 0 = (hdrBVar r).extractLsb' 0 32 := by
  simp only [missUs]
  rw [getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia),
    getD_set_ne2 (by lia), getD_set_ne2 (by lia)]
  exact getD_set_self2 (by simp only [List.length_set]; lia)

omit [XHost] in
theorem missUs_w1 {us : List (BitVec 32)} {top : Nat} {r : BitVec 64} (hc : top + top % 2 + 3 < us.length) :
    u64At (missUs us top r) (top + top % 2 + 2) = r := by
  simp only [missUs]
  rw [u64At_set_ne2 (by lia) (by lia), u64At_set_ne2 (by lia) (by lia), u64At_set_ne2 (by lia) (by lia)]
  exact u64At_set_halvesU _ _ _ (by simp only [List.length_set]; lia)

omit [XHost] in
theorem missUs_neg {us : List (BitVec 32)} {top : Nat} {r : BitVec 64} (hc : top + top % 2 + 1 < us.length) :
    (missUs us top r).getD (top + top % 2 + 1) 0 = 0#32 - r.setWidth 32 := by
  simp only [missUs]
  rw [getD_set_ne2 (by lia), getD_set_ne2 (by lia)]
  exact getD_set_self2 (by simp only [List.length_set]; lia)

omit [XHost] in
theorem missUs_w2 {us : List (BitVec 32)} {top : Nat} {r : BitVec 64} (hc : top + top % 2 + 5 < us.length) :
    u64At (missUs us top r) (top + top % 2 + 4) = 0 := by
  simp only [missUs]
  rw [u64At_pair_setU _ _ _ _ (by simp only [List.length_set]; lia)]
  rfl

omit [XHost] in
theorem missUs_pad {us : List (BitVec 32)} {top : Nat} {r : BitVec 64} (hp : top < top + top % 2)
    (ht : top < us.length) : (missUs us top r).getD top 0 = 0 := by
  simp only [missUs]
  rw [getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia),
    getD_set_ne2 (by lia), getD_set_ne2 (by lia), getD_set_ne2 (by lia)]
  exact getD_set_self2 ht

omit [XHost] in
/-- The new top the text writes: `(top + 7) & -2 = p + 6`. -/
theorem top_code {top : Nat} (h : top < 2 ^ 62) :
    (BitVec.ofNat 64 top + 7#64 &&& 18446744073709551614#64) = BitVec.ofNat 64 (top + top % 2 + 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-- Bit 11 of the bvar header the text writes (`hdrBVar`: tag 1, bit 12, the range from bit 16) is 0: the clause of a
bvar node. -/
theorem fvr_bvar_word {r : BitVec 64} (h : r.toNat < 65536) :
    decide (fld (((hdrBVar r).extractLsb' 0 32).setWidth 64) 11 1 = 1) = false := by
  rw [fld_low2 _ 11 1 (by lia)]
  apply decide_fld11_false
  rw [hdrBVar_toNat h]
  lia

/-- The bvar header the text writes has height class 1. -/
theorem cls_bvar_word {r : BitVec 64} (h : r.toNat < 65536) :
    fld (((hdrBVar r).extractLsb' 0 32).setWidth 64) 12 4 = 1 := by
  rw [fld_low2 _ 12 4 (by lia)]
  unfold ConLecheX86.Prove.Store.fld
  rw [hdrBVar_toNat h]
  lia

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkBVarC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hbv, hdi⟩, ⟨⟨hS, hB, hA, hL, hP⟩, hBv⟩, hrs⟩ := hpre
  have hBv' : WrOK x.bv.base (4 * 65536) := hBv
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkBVarC_pre]
  simp only [StoreCells2, HotCells, BvarCells]
  rw [← h14, ← h15]
  have hlen : x.bv.slots.length = 65536 := hbv.len
  xrun hk
  ·
    xend; exact mk_exh hsp h14 h15 hdf hkept hm
  · have hult : s.regs.rdi.toBitVec.ult 65536#64 = true := by assumption
    have hi : s.regs.rdi.toBitVec.toNat < 65536 := by
      simpa [BitVec.ult] using hult
    have hi32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by lia
    xrun hk
    ·
      have hnz : (x.bv.slots.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 == 0#32) = false := by
        assumption
      xend
      rw [idx4 hi32, hdi] at hnz
      have hs : x.bv.slot x.i ≠ 0 := by
        unfold BvarImg.slot; intro h0
        have h0' : x.bv.slots.getD x.i 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
        rw [h0'] at hnz; exact absurd hnz (by decide)
      have hv := hbv.hit2 hok.wf (by lia) hs
      have hlt : (BitVec.setWidth 64 (x.bv.slots.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32)).toNat <
          x.img.top := by
        obtain ⟨ent, hent, -⟩ := node?_eq_some (hbv.sound x.i (by lia) hs)
        have hlt : x.bv.slot x.i < x.st.top := lt_top_of_nodes hok.wf hent
        have hv32 := (x.bv.slots.getD x.i 0#32).isLt
        rw [idx4 hi32, hdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), hok.top]
        exact hlt
      refine mk_ret x.st x.img x.bv (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
        ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨?_, hok, hbv, Grow2.refl _, rfl, ?_, ?_⟩ ?_
      · rw [hv]
        show some ((x.bv.slots.getD x.i 0#32).toNat, x.st) =
          some ((BitVec.setWidth 64 (x.bv.slots.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32)).toNat, x.st)
        rw [idx4 hi32, hdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt
          (by have := (x.bv.slots.getD x.i 0#32).isLt; lia)]
      ·
        intro hle; exact absurd hle (Nat.not_le.mpr hlt)
      · intro hgt; exact absurd hgt (Nat.lt_asymm hlt)
      · show m ⊨ _
        simp only [StoreCells2, HotCells, BvarCells]
        rw [hsp, h14, h15] at hm
        xsep hm
    ·
      xend; exact mk_exh hsp h14 h15 hdf hkept hm
    ·
      have hz : x.bv.slots.getD ((s.regs.rdi.toBitVec * 4#64).toNat / 4) 0#32 = 0#32 := by assumption
      have hroom : (BitVec.ofNat 64 x.img.limit).ult (BitVec.ofNat 64 x.img.top + 7#64 &&& 18446744073709551614#64) =
          false := by assumption
      have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
      have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; lia
      have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
      have hroom6 : x.img.top + x.img.top % 2 + 6 ≤ x.img.us.length := by
        have h := GenChunkMk.ult_false hroom
        rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
        lia
      have htl : x.img.top < x.img.us.length := by lia
      have hplace := GenChunkMk.place_code (top := x.img.top) (by lia)
      have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
        exact hP.2.unit (i := BitVec.ofNat 64 x.img.top) (g := x.img.top) (by rw [BitVec.toNat_ofNat]; lia) hok.floor (by lia) hcap
      have hTP : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 (x.img.top + x.img.top % 2) * 4#64) (4 * (x.img.us.length - (x.img.top + x.img.top % 2))) := by
        exact hP.2.unit (i := BitVec.ofNat 64 (x.img.top + x.img.top % 2)) (g := x.img.top + x.img.top % 2) (by rw [BitVec.toNat_ofNat]; lia) (Nat.le_trans hok.floor (Nat.le_add_right _ _)) (by lia) hcap
      xrun hk
      rw [hplace]
      xrun hk
      xend
      have hwf := hok.wf
      have hwf2 := hok.wf2
      have ht := hok.top
      rw [idx4 hi32, hdi] at hz
      have hs : x.bv.slot x.i = 0 := by
        show (x.bv.slots.getD x.i 0#32).toNat = 0; rw [hz]; rfl
      have hi' : x.i < 65536 := by lia
      have htop32 : x.img.top + x.img.top % 2 < 2 ^ 32 := by lia
      have e0 : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by
        rw [BitVec.toNat_ofNat]; lia
      have e1 : (BitVec.ofNat 64 (x.img.top + x.img.top % 2)).toNat = x.img.top + x.img.top % 2 := by
        rw [BitVec.toNat_ofNat]; lia
      have erax : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat =
          x.img.top + x.img.top % 2 := by
        rw [setWidth32_ofNat htop32, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      rw [e0, e1, idx4 hi32, hdi, setWidth32_ofNat htop32, top_code (by lia), hsp, h14, h15] at hm
      have hP : placeU x.st.top (.e (.bvar x.i)) = x.img.top + x.img.top % 2 := by rw [← ht]; rfl
      have hroom' : placeU x.st.top (.e (.bvar x.i)) + 6 ≤ x.st.cap := by
        rw [hP, ← hok.limit]; lia
      have hlenU := missUs_length x.img.us x.img.top s.regs.rdi.toBitVec
      have hold : ∀ j, j < x.img.top → (missImg2 x.img s.regs.rdi.toBitVec).us.getD j 0 = x.img.us.getD j 0 :=
        fun j hj => missUs_old hj
      have harena : ArenaOK2 (ConLecheX86.Link.addNode2 x.st (.e (.bvar x.i)))
          (missImg2 x.img s.regs.rdi.toBitVec).us := by
        refine ArenaOK2.addNode hwf2 hok.arena hlenU (fun j hj => hold j (by lia)) ?_ ?_ trivial ?_
        · rw [hP]
          show HdrOK (((missUs x.img.us x.img.top s.regs.rdi.toBitVec).getD (x.img.top + x.img.top % 2) 0).setWidth 64)
            _ _ _
          rw [missUs_hdr (by lia), ← hdi]
          exact (hdrBVar_ok x.st hi).low2
        · rw [hP]
          refine ⟨?_, ?_⟩
          · show decide (fld (((missUs x.img.us x.img.top s.regs.rdi.toBitVec).getD (x.img.top + x.img.top % 2)
              0).setWidth 64) 11 1 = 1) = false
            rw [missUs_hdr (by lia)]
            exact fvr_bvar_word hi
          · show fld (((missUs x.img.us x.img.top s.regs.rdi.toBitVec).getD (x.img.top + x.img.top % 2)
              0).setWidth 64) 12 4 = 1
            rw [missUs_hdr (by lia)]
            exact cls_bvar_word hi
        · rw [hP]
          refine ⟨?_, ?_⟩
          · show u64At (missUs x.img.us x.img.top s.regs.rdi.toBitVec) (x.img.top + x.img.top % 2 + 2) =
              BitVec.ofNat 64 x.i
            rw [missUs_w1 (by lia), ← hdi]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s.regs.rdi.toBitVec.isLt]
          · show (missUs x.img.us x.img.top s.regs.rdi.toBitVec).getD (x.img.top + x.img.top % 2 + 1) 0 = -BitVec.ofNat 32 x.i
            rw [missUs_neg (by lia), ← hdi, BitVec.zero_sub]
            congr 1
      have hok' : StoreImgOK2 (ConLecheX86.Link.addNode2 x.st (.e (.bvar x.i))) (missImg2 x.img s.regs.rdi.toBitVec) :=
        StoreImgOK2.addNode_other hok trivial (hbv.index_none hwf hs)
          (by simp only [Node.fits]; exact decide_eq_true hi') hroom' harena
          (by show x.img.top + x.img.top % 2 + 6 = placeU x.st.top (.e (.bvar x.i)) + 6; rw [hP])
          rfl rfl rfl rfl rfl rfl rfl hlenU (fun j hj => hold j (by rw [hok.top]; exact hj)) (fun hp => by
            rw [hP] at hp
            rw [← hok.top] at hp ⊢
            show (missUs x.img.us x.img.top s.regs.rdi.toBitVec).getD x.img.top 0 = 0
            rw [missUs_pad hp (by lia)])
      have hbv' : BvarOK (ConLecheX86.Link.addNode2 x.st (.e (.bvar x.i)))
          (x.bv.put x.i (x.img.top + x.img.top % 2)) := by
        rw [← hP]; exact hbv.put2 hwf hi' hs (by rw [hP]; lia)
      refine mk_ret _ (missImg2 x.img s.regs.rdi.toBitVec) (x.bv.put x.i (x.img.top + x.img.top % 2))
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨?_, hok', hbv', Grow2.of_above hlenU hold (by show x.img.top ≤ x.img.top + x.img.top % 2 + 6; lia), rfl,
          ?_, ?_⟩ ?_
      · show x.st.mkBVar2 x.i =
          some ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat, _)
        rw [erax, mkBVar2_miss hwf hbv hi' hs hroom', hP]
      ·
        intro _
        show u64At (missUs x.img.us x.img.top s.regs.rdi.toBitVec)
          ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.img.top + x.img.top % 2)))).toNat + 2 * 2) = 0
        rw [erax]
        exact missUs_w2 (by lia)
      ·
        intro hlt
        show (missUs x.img.us x.img.top s.regs.rdi.toBitVec).getD x.img.top 0 = 0
        have hlt' : x.img.top < x.img.top + x.img.top % 2 := by
          have := hlt; simp only at this; rw [erax] at this; exact this
        exact missUs_pad hlt' htl
      · show m ⊨ _
        simp only [StoreCells2, HotCells, BvarCells, missImg2, missUs, BvarImg.put, hdrBVar]
        xsep hm

/-- **`st_mk_bvar` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem mkBVar_meets_code {k : Nat} (hk : XInfixAt code k) :
    mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hbv, hdi⟩ := hargs
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hbv, hdi⟩, hacc, hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.Store.MkBVar

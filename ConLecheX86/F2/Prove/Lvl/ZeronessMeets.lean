import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.Zeroness

open ConLecheX86.F2.Store.Given (wpS_rd rd_tag rd_unit acc_unit acc_unit0)
open ConLecheX86.Prove.Lvl.Zeroness (zclass comb comb_one comb_zero comb_max zclass_le zclass_zero zclass_succ
  zclass_param zclass_imax zclass_max split8 split24 any_of tagNe)

/-- `lvl_zeroness:` (16 instructions): the guard, then the two answers that need no frame. -/
def c0 : Program := ⸨prog|
lvl_zeroness:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movl %edi, %edi
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $17, %eax
  je lvl_zeroness__r0
  cmpl $18, %eax
  jne lvl_zeroness__full
  movl 8(%r15,%rdi,4), %ecx
  movzbl 0(%r15,%rcx,4), %eax
  cmpl $17, %eax
  jne lvl_zeroness__full
  leaq -32(%rsp), %rcx
  cmpq 56(%r14), %rcx
  jb cl_exhausted⸩

/-- `lvl_zeroness__r0:` (2 instructions). -/
def c1 : Program := ⸨prog|
lvl_zeroness__r0:
  xorl %eax, %eax
  retq⸩

/-- `lvl_zeroness__full:` (5 instructions). -/
def c2 : Program := ⸨prog|
lvl_zeroness__full:
  pushq %rbx
  pushq %rbp
  subq $8, %rsp
  movl %edi, %ebx
  movl $1, %ebp⸩

def codeL : Program := c0 ++ c1 ++ c2 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-- The tag of a level's node. -/
def ltag : Level → Nat
  | .zero => 16
  | .succ _ => 17
  | .max _ _ => 18
  | .imax _ _ => 19
  | .param _ => 20

theorem ltag_of {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat} {l : Level}
    (hd : st.decodeL h = some l) : h + 6 ≤ us.length ∧ fld (hdrAt us h) 0 8 = ltag l := by
  cases l with
  | zero =>
    have hv := decodeL_inv hd
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    exact ⟨hlen, htag⟩
  | succ l1 =>
    obtain ⟨a, hv, -, -⟩ := decodeL_inv hd
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    exact ⟨hlen, htag⟩
  | max l1 l2 =>
    obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hd
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    exact ⟨hlen, htag⟩
  | imax l1 l2 =>
    obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv hd
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    exact ⟨hlen, htag⟩
  | param p =>
    obtain ⟨nh, hv, -, -⟩ := decodeL_inv hd
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    exact ⟨hlen, htag⟩

variable [XHost]

/-- A give-up at `cl_exhausted` with `r14`, `r15`, DF and the kept fields as at the call. -/
theorem out_exh {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false) (hk : Kept t s)
    (hm : m ⊨ anyHeap ∗ R) :
    (zBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- The return of the function (`addq $8, %rsp; popq %rbp; popq %rbx; ret`), from the loop's frame at `r` (the
entry's `rsp - 24`): the System V return with the stack area whole again. -/
theorem z_ret {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (r : BitVec 64)
    (hr : t.regs.rsp.toBitVec = r + 24#64) (hrsp : st.regs.rsp.toBitVec = r + 32#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 (zclass x.l)) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r 8 ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (r.toNat - x.lo.toNat)) ∗ R)) :
    (zBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [zBelow, zC, Cells, MachineData.noMem]
  rw [memRegion_zero, split24 (by lia), hr]
  have e1 : r + 24#64 - 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r + 24#64 - 16#64 = r + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r + 24#64 - 24#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3]
  xsep hm

/-- The return with no frame (`xorl %eax, %eax; retq` at the entry's `rsp`). -/
theorem z_ret0 {n : Nat} {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = BitVec.ofNat 64 (zclass x.l))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 x.B x.us) ∗ ((x.S + 56#64) ↦₆₄ x.lim) ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    (zBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  simp only [zBelow, zC, Cells, MachineData.noMem]
  rw [memRegion_zero]
  xsep hm

/-! ## The cut table -/

inductive Cut | entry | full | loop

/-- At the loop head (`rsp` = the entry's `rsp - 24`): the handle `h` in `rbx` with its level `lh`, the
accumulated class `acc` in `rbp`, and `zclass l = comb acc (zclass lh)`. -/
def LoopRegs (n : Nat) (x : Args) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  s.df = false ∧ Kept t s ∧ s.regs.r14.toBitVec = x.S ∧ s.regs.r15.toBitVec = x.B ∧ Stat x ∧ x.u < n ∧
  RdOK x.B (4 * x.us.length) ∧ RdOK (x.S + 56#64) 8 ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ WrOK (s.regs.rsp.toBitVec - 8#64) 40 ∧
  x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
  ∃ (h : Nat) (lh : Level) (acc : Nat), s.regs.rbx.toBitVec.toNat = h ∧ s.regs.rbp.toBitVec.toNat = acc ∧
    h ≤ x.u ∧ x.st.decodeL h = some lh ∧ (acc = 1 ∨ acc = 2) ∧ zclass x.l = comb acc (zclass lh)

def cuts (n : Nat) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lvl_zeroness" | .full => "lvl_zeroness__full" | .loop => "lvl_zeroness__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (zBelow n).args x s ∧ (zBelow n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .full => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (zBelow n).args x s ∧ (zBelow n).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
    | .loop => fun s => LoopRegs n x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((zBelow n).pre x t.noMem ∗ R))
    | .full => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((zBelow n).pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        memRegion s.regs.rsp.toBitVec 8 ∗ (Cells x s.regs.rsp.toBitVec ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64 + 2
    | .full => fun _ => 2 ^ 64 + 1
    | .loop => fun s => s.regs.rbx.toBitVec.toNat

omit [XHost] in
/-- The two children of a `max` / `imax` node at units `h + 2`, `h + 3` (`FieldsOK2`'s packed word), each below
`2 ^ 32`, read whole into a 64-bit register. -/
theorem kids_units {us : List (BitVec 32)} {h a b : Nat} (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = a ∧ (BitVec.setWidth 64 (us.getD (h + 3) 0#32)).toNat = b := by
  obtain ⟨h1, h2⟩ := u64At_pack hf ha hb
  exact ⟨unit_val h1 ha, unit_val h2 hb⟩

/-! ## The entry: the guard and the two answers before the frame -/

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt codeL k) (n : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((zBelow n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hst⟩, hun⟩, ⟨hrB, hrS, hsa⟩, hstk⟩ := hpre
  simp only [zBelow, zC, Cells]
  rw [← h14, ← h15]
  rw [← h14] at hrS
  xstep 2
  xstep 1
  · xend
    exact out_exh (n := n) hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_of (by xent) hm)
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have hst0 := hst
    obtain ⟨hwf, har, hdl, hlim⟩ := hst
    have hcap := hwf.cap_le
    have hlenc := har.len
    have hu : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.u := by
      simp only [BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (a := s.regs.rdi.toBitVec.toNat % 2 ^ 32) (by lia)]
      exact hdi
    have hdi' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat % 2 ^ 32 = x.u := by
      rw [hu]; rw [← hu]; simp only [BitVec.toNat_setWidth]; lia
    obtain ⟨hlen, htag⟩ := ltag_of hwf har hdl
    replace htag : fld (hdrAt x.us (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat) 0 8 =
        ltag x.l := hu ▸ htag
    have hix : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.us.length := by
      rw [hu]; lia
    have hrB15 : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [h15]; exact hrB
    have hrR : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
    have hul : x.us.length ≤ 2 ^ 32 := by lia
    xnorm
    have a1 := acc_unit0 (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))) 1 hrB15 (by lia) (by lia)
    refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))) (us := x.us) (by xent) hix) (fun g1 => ?_)
    xstep 2
    rcases hl : x.l with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | p
    ·
      rw [hl] at htag
      have hX := tagXu (c := 16) htag
      have n17 := tagNe hX 17; have n18 := tagNe hX 18
      xstep 5
      all_goals bv_pruneK
      xcut .full
      · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi', hst0⟩, hun⟩, ⟨hrB, h14 ▸ hrS, hsa⟩, hstk, hg⟩
      · simp only [zBelow, zC, Cells, MachineData.noMem]; rw [← h14, ← h15]; xsep hm
    ·
      rw [hl] at htag
      have hX := tagXu (c := 17) htag
      xstep 5
      all_goals bv_pruneK
      xrun hk
      xend
      refine z_ret0 (by rw [hsp]) hdf hsaved hkept ?_ ?_
      · rw [hl, zclass_succ]
      · rw [← h14, ← h15]; rw [← hsp] at hm ⊢; xsep hm
    ·
      rw [hl] at hdl htag
      have hX := tagXu (c := 18) htag
      have n17 := tagNe hX 17
      obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdl
      have ha : @LT.lt Nat instLTNat a x.u := ha
      have hb : @LT.lt Nat instLTNat b x.u := hb
      obtain ⟨-, -, hfo⟩ := lnode hwf har hv
      replace hfo : u64At x.us (x.u + 2) = pack a b := hfo
      have hh : x.u < 2 ^ 32 := by lia
      obtain ⟨han, hbn⟩ := kids_units hfo (by lia) (by lia)
      rw [← hu] at han
      have hixa : (BitVec.setWidth 64 (x.us.getD
          ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32)).toNat < x.us.length := by
        rw [han]; lia
      obtain ⟨hlena, htaga⟩ := ltag_of hwf har hda
      replace htaga : fld (hdrAt x.us (BitVec.setWidth 64 (x.us.getD
          ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32)).toNat) 0 8 = ltag l1 :=
        han ▸ htaga
      have hix2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2 < x.us.length := by rw [hu]; lia
      have a2 := acc_unit (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))) 8 4 hrB15 (by lia) (by lia)
      have a3 := acc_unit0 (i := (BitVec.setWidth 64 (x.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32))) 1 hrB15 (by lia) (by lia)
      refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (x.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32))) (us := x.us) (by xent) hixa) (fun g3 => ?_)
      refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec))) (us := x.us) 8 2 (by xent) rfl hix2) (fun g2 => ?_)
      rcases hl1 : l1 with _ | l11 | ⟨l11, l12⟩ | ⟨l11, l12⟩ | p1
      · rw [hl1] at htaga
        have hXa := tagXu (c := 16) htaga
        have m17 := tagNe hXa 17
        xrun hk
        xcut .full
        · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi', hst0⟩, hun⟩, ⟨hrB, h14 ▸ hrS, hsa⟩, hstk, hg⟩
        · simp only [zBelow, zC, Cells, MachineData.noMem]; rw [← h14, ← h15]; xsep hm
      ·
        rw [hl1] at htaga
        have hXa := tagXu (c := 17) htaga
        xrun hk
        · xend
          exact Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUp.exhausted, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩,
            any_of (by xent) hm⟩
        · xend
          refine z_ret0 (by rw [hsp]) hdf hsaved hkept ?_ ?_
          · simp only [hl, hl1, zclass_max, zclass_succ]; rfl
          · rw [← h14, ← h15]; rw [← hsp] at hm ⊢; xsep hm
      · rw [hl1] at htaga
        have hXa := tagXu (c := 18) htaga
        have m17 := tagNe hXa 17
        xrun hk
        xcut .full
        · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi', hst0⟩, hun⟩, ⟨hrB, h14 ▸ hrS, hsa⟩, hstk, hg⟩
        · simp only [zBelow, zC, Cells, MachineData.noMem]; rw [← h14, ← h15]; xsep hm
      · rw [hl1] at htaga
        have hXa := tagXu (c := 19) htaga
        have m17 := tagNe hXa 17
        xrun hk
        xcut .full
        · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi', hst0⟩, hun⟩, ⟨hrB, h14 ▸ hrS, hsa⟩, hstk, hg⟩
        · simp only [zBelow, zC, Cells, MachineData.noMem]; rw [← h14, ← h15]; xsep hm
      · rw [hl1] at htaga
        have hXa := tagXu (c := 20) htaga
        have m17 := tagNe hXa 17
        xrun hk
        xcut .full
        · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi', hst0⟩, hun⟩, ⟨hrB, h14 ▸ hrS, hsa⟩, hstk, hg⟩
        · simp only [zBelow, zC, Cells, MachineData.noMem]; rw [← h14, ← h15]; xsep hm
    ·
      rw [hl] at htag
      have hX := tagXu (c := 19) htag
      have n17 := tagNe hX 17; have n18 := tagNe hX 18
      xstep 5
      all_goals bv_pruneK
      xcut .full
      · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi', hst0⟩, hun⟩, ⟨hrB, h14 ▸ hrS, hsa⟩, hstk, hg⟩
      · simp only [zBelow, zC, Cells, MachineData.noMem]; rw [← h14, ← h15]; xsep hm
    ·
      rw [hl] at htag
      have hX := tagXu (c := 20) htag
      have n17 := tagNe hX 17; have n18 := tagNe hX 18
      xstep 5
      all_goals bv_pruneK
      xcut .full
      · exact ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi', hst0⟩, hun⟩, ⟨hrB, h14 ▸ hrS, hsa⟩, hstk, hg⟩
      · simp only [zBelow, zC, Cells, MachineData.noMem]; rw [← h14, ← h15]; xsep hm

/-! ## The frame: `lvl_zeroness__full` to the loop -/

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt codeL k) (n : Nat) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((zBelow n).Outcome 0 x R ra t) .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hst⟩, hun⟩, ⟨hrB, hrS, hsa⟩, hstk, hg⟩ := hpre
  simp only [zBelow, zC, Cells]
  rw [← h14, ← h15]
  rw [← h14] at hrS
  obtain ⟨hwf, har, hdl, hlim⟩ := hst
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
  rw [← hsp, split24 (by lia)]
  xrun hk
  xcut .loop
  · obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    unfold LoopRegs
    refine ⟨?_, ?_, h12, h13, h14', h15', hdf, hkept, h14, h15, ⟨hwf, har, hdl, hlim⟩, hun, hrB, h14 ▸ hrS,
      hsp ▸ hsa, ?_, ?_, ?_, x.u, x.l, 1, ?_, rfl, Nat.le_refl _, hdl, Or.inl rfl,
      (comb_one (zclass_le _)).symm⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 + 24#64
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hr32
    · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hw32
    · rw [← hsp]; lia
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.u
      simp only [BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (a := s.regs.rdi.toBitVec.toNat % 2 ^ 32) (by lia)]
      exact hdi
  · obtain ⟨hbx, hbp, -, -, -, -⟩ := hsaved
    simp only [Cells]
    rw [← hbx, ← hbp, ← h14, ← h15]
    xsep hm
  · have := (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).isLt
    lia

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt codeL k) (n : Nat)
    (hrec : (zBelow n).Meets 0 (Kraken.Labels.label! "lvl_zeroness")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts (n + 1) x R ra t).Region ((zBelow (n + 1)).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hrB, hrS, hsa,
    hr40, hw40, hlo32, h, lh, acc, hbx, hbp, hhu, hdh, hacc, hinv⟩ := hpre
  simp only [Cells]
  rw [← hS, ← hB]
  rw [← hS] at hrS
  rw [← hB] at hrB
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hj0 : s.regs.rbx.toBitVec.toNat < x.us.length := by have := (ltag_of hwf har hdh).1; rw [hbx]; lia
  xnorm
  have a1 := acc_unit0 (i := s.regs.rbx.toBitVec) 1 hrB (by lia) (by lia)
  refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s.regs.rbx.toBitVec) (us := x.us) (by xent) hj0) (fun g1 => ?_)
  rcases lh with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | p
  ·
    have hv := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 16 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 16#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n20 := tagNe hX 20
    xrun hk
    xend
    refine z_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec) = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hbp]
      rw [hinv, zclass_zero]
      rcases hacc with rfl | rfl <;> decide
    · rw [← hS, ← hB]; exact hm
  ·
    obtain ⟨a, hv, -, -⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 17 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 17#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    xrun hk
    xend
    refine z_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · rw [hinv, zclass_succ, comb_zero]
    · rw [← hS, ← hB]; exact hm
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 18 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 18#32 :=
      tagXu htag
    have n19 := tagNe hX 19; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    replace hfo : u64At x.us (h + 2) = pack a b := hfo
    have hh : h < 2 ^ 32 := by lia
    obtain ⟨han, hbn⟩ := kids_units hfo (by lia) (by lia)
    rw [← hbx] at han hbn
    have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
      have := hsa.2.1; rw [hsp] at hlo32 this ⊢
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlo32 this ⊢; lia
    rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xnorm
    have hj2 : s.regs.rbx.toBitVec.toNat + 2 < x.us.length := by rw [hbx]; lia
    have a2 := acc_unit (i := s.regs.rbx.toBitVec) 8 4 hrB (by lia) (by lia)
    refine wpS_rd (rd_unit (B := s.regs.r15.toBitVec) (i := s.regs.rbx.toBitVec) (us := x.us) 8 2 (by xent) rfl hj2) (fun g2 => ?_)
    refine wpS_rd (rd_tag (B := s.regs.r15.toBitVec) (i := s.regs.rbx.toBitVec) (us := x.us) (by xent) hj0) (fun g3 => ?_)
    xrun hk
    xcallHe hrec with (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, a, l1⟩ : Args) (frame := F1)
    case hd => decide
    case hmem =>
      simp only [zBelow, zC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← hS, ← hB]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [zBelow, zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨⟨hS, hB, ?_, hwf, har, hda, hlim⟩, by lia⟩
      rw [han]; lia
    case hacc =>
      simp only [zBelow, zC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hB ▸ hrB, hS ▸ hrS, ?_⟩
      have h32 := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32
      exact h32
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [zBelow, zC, afterCall, MachineData.noMem] at hres
      simp only [zBelow, zC, Cells, sepConj_assoc]
      rw [← hS, ← hB]
      have hc := zclass_le l1
      have e1 : (BitVec.setWidth 32 s.regs.rbp.toBitVec).toNat = acc := by
        simp only [BitVec.toNat_setWidth, hbp]; lia
      have e2 : (BitVec.setWidth 32 s'.regs.rax.toBitVec).toNat = zclass l1 := by
        rw [hres]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      xrun hk
      ·
        have hc0 : zclass l1 ≠ 0 := by
          intro h0
          have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          rw [hres, h0] at h1
          exact absurd h1 (by decide)
        have hbp' : (BitVec.setWidth 64 (if (BitVec.setWidth 32 s.regs.rbp.toBitVec).ult
            (BitVec.setWidth 32 s'.regs.rax.toBitVec) = true then BitVec.setWidth 32 s'.regs.rax.toBitVec
            else BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = max acc (zclass l1) := by
          rw [BitVec.toNat_setWidth]
          split
          · rename_i hu
            simp only [BitVec.ult, e1, e2, decide_eq_true_eq] at hu
            rw [e2]; lia
          · rename_i hu
            simp only [BitVec.ult, e1, e2, decide_eq_true_eq] at hu
            rw [e1]; lia
        xcut .loop
        · unfold LoopRegs
          exact ⟨hsp, hal, h12, h13, h14, h15, rfl, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hB ▸ hrB,
            hS ▸ hrS, hsa, hr40, hw40, hlo32, b, l2, max acc (zclass l1), hbn, hbp', by lia, hdb,
            by lia, by rw [hinv, zclass_max, comb_max hc0]⟩
        · simp only [Cells, split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
          rw [← hS, ← hB]
          xsep hm
        · rw [hbn, hbx]; exact hb
      ·
        have hc0 : zclass l1 = 0 := by
          have h1 := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
          have h2 := congrArg BitVec.toNat h1
          rw [e2] at h2
          exact h2
        xend
        refine z_ret s.regs.rsp.toBitVec hsp rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
        · show s'.regs.rax.toBitVec = _
          rw [hres, hinv, zclass_max, hc0]
          simp only [true_or, ite_true, comb_zero]
        · simp only [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
          rw [← hS, ← hB]
          xsep hm
  ·
    obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hdh
    have ha : @LT.lt Nat instLTNat a h := ha
    have hb : @LT.lt Nat instLTNat b h := hb
    obtain ⟨hlen, htag, hfo⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 19 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 19#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n17 := tagNe hX 17; have n16 := tagNe hX 16; have n20 := tagNe hX 20
    replace hfo : u64At x.us (h + 2) = pack a b := hfo
    have hh : h < 2 ^ 32 := by lia
    obtain ⟨-, hbn⟩ := kids_units hfo (by lia) (by lia)
    rw [← hbx] at hbn
    xrun hk
    xcut .loop
    · unfold LoopRegs
      exact ⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hlim⟩, hun, hB ▸ hrB, hS ▸ hrS,
        hsa, hr40, hw40, hlo32, b, l2, acc, hbn, hbp, by lia, hdb, hacc, by rw [hinv, zclass_imax]⟩
    · simp only [Cells]; rw [← hS, ← hB]; xsep hm
    · rw [hbn, hbx]; exact hb
  ·
    obtain ⟨a, hv, -, -⟩ := decodeL_inv hdh
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    replace htag : fld (hdrAt x.us s.regs.rbx.toBitVec.toNat) 0 8 = 20 := hbx ▸ htag
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = 20#32 :=
      tagXu htag
    have n18 := tagNe hX 18; have n19 := tagNe hX 19; have n16 := tagNe hX 16; have n17 := tagNe hX 17
    xrun hk
    xend
    refine z_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · rw [hinv, zclass_param]
      rcases hacc with rfl | rfl <;> rfl
    · rw [← hS, ← hB]; exact hm

/-! ## The whole function, by induction on the handle -/

theorem meets_below {k : Nat} (hk : XInfixAt codeL k) :
    ∀ n, (zBelow n).Meets 0 (Kraken.Labels.label! "lvl_zeroness")
  | 0 => by
    intro x R ra t hcall hargs hacc hstk
    exact absurd hargs.2 (Nat.not_lt_zero _)
  | n + 1 => by
    intro x R ra t hcall hargs hacc hstk
    have hrec := meets_below hk n
    have hmem := sysv_call_heap (by decide) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts (n + 1) x R ra t).runs_label
      (fun | .entry => r_entry hk (n + 1) x R ra t | .full => r_full hk (n + 1) x R ra t
           | .loop => r_loop hk n hrec x R ra t) .entry rfl
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem zC_meets_code {k : Nat} (hk : XInfixAt codeL k) : zC.Meets 0 (Kraken.Labels.label! "lvl_zeroness") := by
  intro x R ra t hcall hargs hacc hstk
  exact meets_below hk (x.u + 1) x R ra t hcall ⟨hargs, Nat.lt_succ_self _⟩ hacc hstk

end ConLecheX86.F2.Prove.Lvl.Zeroness

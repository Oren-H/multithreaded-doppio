import ConLecheX86.F2.Prove.F5.Spine2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine

namespace ConLecheX86.Hand.Prove.F5.SpWalkR

/-! ## The blocks -/

/-- The walk under the label `SP`. -/
def spBlk (SP SP1 SP2 SP3 SP4 SPD GU : String) : Program := ⸨prog|
❰SP❱:
  subq $16, %rsp
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 12(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne ❰SP1❱
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 8(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne ❰SP2❱
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 4(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne ❰SP3❱
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 0(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne ❰SP4❱
  cmpq 56(%r14), %rsp
  jb ❰GU❱
  jmp ❰(RelRegOrMem.rel (.sub (.label SP) .after_current_instruction))❱
❰SP4❱:
  movq %rsp, %rsi
  jmp ❰(RelRegOrMem.rel (.sub (.label SPD) .after_current_instruction))❱⸩

def sp4Blk (SP4 SPD : String) : Program := ⸨prog|
❰SP4❱:
  movq %rsp, %rsi
  jmp ❰(RelRegOrMem.rel (.sub (.label SPD) .after_current_instruction))❱⸩

/-- The exit after three stores of a turn. -/
def sp3Blk (SP3 SPD : String) : Program := ⸨prog|
❰SP3❱:
  leaq 4(%rsp), %rsi
  jmp ❰(RelRegOrMem.rel (.sub (.label SPD) .after_current_instruction))❱⸩

/-- The exit after two stores of a turn. -/
def sp2Blk (SP2 SPD : String) : Program := ⸨prog|
❰SP2❱:
  leaq 8(%rsp), %rsi
  jmp ❰(RelRegOrMem.rel (.sub (.label SPD) .after_current_instruction))❱⸩

/-- The exit after one store of a turn: a fall-through into the block at `SPD`. -/
def sp1Blk (SP1 : String) : Program := ⸨prog|
❰SP1❱:
  leaq 12(%rsp), %rsi⸩

/-- The parser's reading of the blocks for concrete labels. -/
example : spBlk "a" "b" "c" "d" "g" "e" "f" = ⸨prog|
a:
  subq $16, %rsp
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 12(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne b
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 8(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne c
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 4(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne d
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, 0(%rsp)
  cmpb $5, 0(%r15,%rdi,4)
  jne g
  cmpq 56(%r14), %rsp
  jb f
  jmp a
g:
  movq %rsp, %rsi
  jmp e⸩ := rfl

example : sp3Blk "a" "b" = ⸨prog|
a:
  leaq 4(%rsp), %rsi
  jmp b⸩ := rfl

example : sp1Blk "a" = ⸨prog|
a:
  leaq 12(%rsp), %rsi⸩ := rfl

/-! ## The cut table -/

/-- What the walk does not write: every general register but `rax`, `rdi`, `rsi`, `rsp`, the vector registers,
`df` and `Kept`, as in `t0`. -/
def KeptSp (t0 s : MachineData) : Prop :=
  s.regs.rbx = t0.regs.rbx ∧ s.regs.rcx = t0.regs.rcx ∧ s.regs.rdx = t0.regs.rdx ∧ s.regs.rbp = t0.regs.rbp ∧
    s.regs.r8 = t0.regs.r8 ∧ s.regs.r9 = t0.regs.r9 ∧
    s.regs.r10 = t0.regs.r10 ∧ s.regs.r11 = t0.regs.r11 ∧ s.regs.r12 = t0.regs.r12 ∧
    s.regs.r13 = t0.regs.r13 ∧ s.regs.r14 = t0.regs.r14 ∧ s.regs.r15 = t0.regs.r15 ∧ s.zmms = t0.zmms ∧
    s.df = t0.df ∧ Kept t0 s

inductive SCut | loop (cur : Nat) (ws : List Handle)

variable [XHost]

/-- The cut table: at `SP`, `rdi = cur`, `rsp = T - 4 |ws|` (whole turns), the area `[lo, rsp)` free, the cells
`ws` at `rsp`, the limit `lim` at `56(%r14)`. -/
def spCuts (SP : String) (x : SpArgs) (lo lim : BitVec 64) (c T : Nat) (F : SepProp) (t0 : MachineData) :
    Cuts SCut where
  lab _ := SP
  pre
    | .loop cur ws => fun s => KeptSp t0 s ∧ s.regs.rdi.toBitVec.toNat = cur ∧
        s.regs.rsp.toBitVec.toNat + 4 * ws.length = T ∧ ws.length % 4 = 0 ∧
        Red.numArgsS x.st x.e 0 = Red.numArgsS x.st cur ws.length ∧
        Red.appArgsAccS x.st x.e [] = Red.appArgsAccS x.st cur ws ∧
        Red.appFnS x.st x.e = Red.appFnS x.st cur ∧
        (∃ f a, x.st.viewE? cur = some (.app f a)) ∧ ws.length + cur ≤ x.e ∧ StoreImgOK2 x.st x.img ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK s.regs.r14.toBitVec 4096 ∧
        lo.toNat + 32 ≤ lim.toNat ∧ lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat ∧ lim.toNat ≤ s.regs.rsp.toBitVec.toNat + c ∧ WrOK lo (T - lo.toNat) ∧ T < 2 ^ 64
  mem
    | .loop _ ws => fun s => SepProp.Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.rsp.toBitVec (ws.map (BitVec.ofNat 32))) ∗
          ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
            (((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F))))
  meas
    | .loop cur _ => fun _ => cur

/-- The exit labels of a turn by the number of its stores. -/
def exitLab (SP1 SP2 SP3 SP4 : String) : Nat → String
  | 1 => SP1
  | 2 => SP2
  | 3 => SP3
  | _ => SP4

def spPost (SP1 SP2 SP3 SP4 GU : String) (x : SpArgs) (lo lim : BitVec 64) (c T : Nat) (F : SepProp)
    (t0 : MachineData) (st : MachineState) : Prop :=
  KeptSp t0 st.data ∧
  ((st.pc = Kraken.Labels.label! GU ∧
      SepProp.Satisfies (memRegion lo (T - lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 t0.regs.r15.toBitVec x.img.us) ∗
          (((t0.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F))) st.data.dmem) ∨
    ∃ (i : Nat) (args : List Handle) (h : Nat) (q : BitVec 64),
      Red.appArgsAccS x.st x.e [] = some args ∧ Red.numArgsS x.st x.e 0 = some args.length ∧
      Red.appFnS x.st x.e = some h ∧ (x.st.viewE? h).isSome ∧ st.data.regs.rdi.toBitVec.toNat = h ∧
      args.length ≤ x.e ∧ q.toNat + 4 * args.length = T ∧ lo.toNat ≤ q.toNat ∧
      st.data.regs.rsp.toBitVec.toNat + 16 = q.toNat + 4 * i ∧ 1 ≤ i ∧ i ≤ 4 ∧ i ≤ args.length ∧
      (args.length - i) % 4 = 0 ∧ lim.toNat ≤ st.data.regs.rsp.toBitVec.toNat + 16 + c ∧
      st.pc = Kraken.Labels.label! (exitLab SP1 SP2 SP3 SP4 i) ∧
      SepProp.Satisfies (memRegion lo (q.toNat - lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 q (args.map (BitVec.ofNat 32))) ∗
          ((X86WP.Heap.pointsToWords32 t0.regs.r15.toBitVec x.img.us) ∗
            (((t0.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F)))) st.data.dmem)

/-! ## Cells and the area -/

theorem four_cell (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ : ∃ v : BitVec 32, bytesW .W32 v = bs := by
      refine ⟨BitVec.ofInt 32 (Int.ofBytes (bs.map UInt8.ofBitVec)), ?_⟩
      have hb' := Int.toBytes_bmod_ofBytes 4 (bs.map UInt8.ofBitVec) (by simp [hb.1])
      simp only [bytesW, Width.bytes, Width.bits, BitVec.toInt_ofInt]
      rw [show (2 : Nat) ^ 32 = 256 ^ 4 by decide, hb']
      simp [List.map_map, Function.comp_def]
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

/-- `n` u32 cells are `4 n` bytes. -/
theorem cells_area : ∀ (vs : List (BitVec 32)) (a : BitVec 64), 4 * vs.length ≤ 2 ^ 64 →
    X86WP.Heap.pointsToWords32 a vs ⊢ memRegion a (4 * vs.length)
  | [], a, _ => by rw [List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | v :: vs, a, hk => by
    rw [List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split a 4 (4 * vs.length) (by simp at hk; lia), four_cell]
    exact sepConj_mono (Entails.sepExists_intro (P := fun v => a ↦₃₂ v) v)
      (cells_area vs _ (by simp at hk; lia))

/-- The area below `p` and the cells at `p` are the area below `T`. -/
theorem fold_area {lo p : BitVec 64} {vs : List (BitVec 32)} {T : Nat} (hp : p.toNat + 4 * vs.length = T)
    (hlo : lo.toNat ≤ p.toNat) (hT : T < 2 ^ 64) :
    memRegion lo (p.toNat - lo.toNat) ∗ X86WP.Heap.pointsToWords32 p vs ⊢ memRegion lo (T - lo.toNat) := by
  rw [show T - lo.toNat = (p.toNat - lo.toNat) + 4 * vs.length by lia, memRegion_split lo _ _ (by lia)]
  have ep : lo + BitVec.ofNat 64 (p.toNat - lo.toNat) = p := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  rw [ep]
  exact sepConj_mono_right (cells_area vs p (by lia))

/-- The four bytes below the `n` bytes below `r` cut from the area. -/
theorem area_cut (lo r : BitVec 64) (n m : Nat) (hm : m = n + 4) (h : lo.toNat + m ≤ r.toNat) :
    memRegion lo (r.toNat - n - lo.toNat) =
      (memRegion (r - BitVec.ofNat 64 m) 4 ∗ memRegion lo (r.toNat - m - lo.toNat)) := by
  have hr := r.isLt
  have := memRegion_split lo (r.toNat - m - lo.toNat) 4 (by lia)
  rw [show r.toNat - m - lo.toNat + 4 = r.toNat - n - lo.toNat by lia] at this
  rw [this, sepConj_comm]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem subN (r : BitVec 64) (n : Nat) (h : n ≤ r.toNat) : (r - BitVec.ofNat 64 n).toNat = r.toNat - n := by
  have := r.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

theorem c4 (p : BitVec 64) (v : BitVec 32) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 (p - 4#64) (v :: vs) =
      (((p - 4#64) ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 p vs) := by
  rw [X86WP.Heap.pointsToWords32_cons, BitVec.sub_add_cancel]

theorem c8 (p : BitVec 64) (v : BitVec 32) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 (p - 8#64) (v :: vs) =
      (((p - 8#64) ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (p - 4#64) vs) := by
  rw [X86WP.Heap.pointsToWords32_cons, show p - 8#64 + 4#64 = p - 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem c12 (p : BitVec 64) (v : BitVec 32) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 (p - 12#64) (v :: vs) =
      (((p - 12#64) ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (p - 8#64) vs) := by
  rw [X86WP.Heap.pointsToWords32_cons, show p - 12#64 + 4#64 = p - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

theorem c16 (p : BitVec 64) (v : BitVec 32) (vs : List (BitVec 32)) :
    X86WP.Heap.pointsToWords32 (p - 16#64) (v :: vs) =
      (((p - 16#64) ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (p - 12#64) vs) := by
  rw [X86WP.Heap.pointsToWords32_cons, show p - 16#64 + 4#64 = p - 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The sixteen bytes below `r` as four cells and the area below them. -/
theorem area16 (lo r : BitVec 64) (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      (memRegion (r - 4#64) 4 ∗ (memRegion (r - 8#64) 4 ∗ (memRegion (r - 12#64) 4 ∗
        (memRegion (r - 16#64) 4 ∗ memRegion lo (r.toNat - 16 - lo.toNat))))) := by
  rw [memRegion_split_below (lo := lo) (r := r) (n := 4) (by lia),
    area_cut lo r 4 8 rfl (by lia), area_cut lo r 8 12 rfl (by lia), area_cut lo r 12 16 rfl (by lia)]

set_option maxHeartbeats 4000000 in
/-- **The region of the walk's cut**: a turn of up to four rounds. -/
theorem sp_loop {SP SP1 SP2 SP3 SP4 SPD GU : String} {k : Nat} (hk : XInfixAt (spBlk SP SP1 SP2 SP3 SP4 SPD GU) k)
    (x : SpArgs) (lo lim : BitVec 64) (c T : Nat) (F : SepProp) (t0 : MachineData) (cur : Nat) (ws : List Handle) :
    (spCuts SP x lo lim c T F t0).Region (spPost SP1 SP2 SP3 SP4 GU x lo lim c T F t0) (.loop cur ws) := by
  xenter hk
  obtain ⟨hK, hdi, hsp, hw4, hnum, hargs, hfn, ⟨f, a, hv⟩, hbd, hok, hacc, hwS, hlo16, hlim, hlc, hwr, hT⟩ := hpre
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := live_facts hok hv
  obtain ⟨hf, -, hlf, -⟩ := app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, h1f, h2f, h32f⟩ := live_facts hok hvf
  have hdi' : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by lia
  have hu1' : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  have hu2' : x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 a := hu2
  have hrspN := s.regs.rsp.toBitVec.isLt
  have hK14 : s.regs.r14 = t0.regs.r14 := hK.2.2.2.2.2.2.2.2.2.2.1
  have hK15 : s.regs.r15 = t0.regs.r15 := hK.2.2.2.2.2.2.2.2.2.2.2.1
  have s4 := subN s.regs.rsp.toBitVec 4 (by lia)
  have s8 := subN s.regs.rsp.toBitVec 8 (by lia)
  have s12 := subN s.regs.rsp.toBitVec 12 (by lia)
  have s16 := subN s.regs.rsp.toBitVec 16 (by lia)
  have hsplit := area16 lo s.regs.rsp.toBitVec (by lia)
  rw [hsplit]
  have hw1 : WrOK (s.regs.rsp.toBitVec - 4#64) 4 := hwr.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hw2 : WrOK (s.regs.rsp.toBitVec - 8#64) 4 := hwr.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hw3 : WrOK (s.regs.rsp.toBitVec - 12#64) 4 := hwr.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hw4' : WrOK (s.regs.rsp.toBitVec - 16#64) 4 := hwr.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  have hlim16 : lim.toNat ≤ s.regs.rsp.toBitVec.toNat - 16 + 16 + c := by lia
  xstep 6
  rw [hdi, hu1', hu2']
  generalize hr1 : BitVec.setWidth 64 (BitVec.ofNat 32 f) = r1
  generalize BitVec.setWidth 64 (BitVec.ofNat 32 a) = ax1
  have hr1N : r1.toNat = f := by rw [← hr1]; exact unit_zext (by lia)
  have hb1 : r1.toNat < x.img.us.length := by lia
  xstep 5
  ·
    rename_i hb
    rw [hr1N] at hb
    have hna := not_app_of_tag htagf hb
    xend
    refine ⟨hK, Or.inr ⟨1, a :: ws, f, s.regs.rsp.toBitVec - 4#64, ?_, ?_, ?_, hlf, hr1N, ?_, ?_, ?_, ?_,
      by lia, by lia, ?_, ?_, ?_, rfl, ?_⟩⟩
    · rw [hargs, appArgsAccS_app hv hf, appArgsAccS_other hvf hna]
    · rw [hnum, numArgsS_app hv hf, numArgsS_other hvf hna, List.length_cons]
    · rw [hfn, appFnS_app hv hf, appFnS_other hvf hna]
    · simp only [List.length_cons]; lia
    · rw [s4]; simp only [List.length_cons]; lia
    · rw [s4]; lia
    · show (s.regs.rsp.toBitVec - 16#64).toNat + 16 = _
      rw [s16, s4]; lia
    · simp only [List.length_cons]; lia
    · simp only [List.length_cons]; lia
    · show lim.toNat ≤ (s.regs.rsp.toBitVec - 16#64).toNat + 16 + c
      rw [s16]; exact hlim16
    · rw [s4, area_cut lo s.regs.rsp.toBitVec 4 8 rfl (by lia), area_cut lo s.regs.rsp.toBitVec 8 12 rfl (by lia),
        area_cut lo s.regs.rsp.toBitVec 12 16 rfl (by lia), List.map_cons, c4, ← hK15, ← hK14]
      xsep hm
  rename_i hb
  rw [hr1N] at hb
  obtain ⟨f2, a2, rfl⟩ := app_of_tag htagf hb
  obtain ⟨hw1f, hw2f⟩ := hflf
  have hw1f' : x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f2 := hw1f
  have hw2f' : x.img.us.getD (f + 2) 0#32 = BitVec.ofNat 32 a2 := hw2f
  obtain ⟨hf2, -, hlf2, -⟩ := app_kids hok.wf hvf
  obtain ⟨vf2, hvf2⟩ := Option.isSome_iff_exists.mp hlf2
  obtain ⟨htagf2, hflf2, h1f2, h2f2, h32f2⟩ := live_facts hok hvf2
  xrun hk
  rw [hr1N, hw1f', hw2f']
  generalize hr2 : BitVec.setWidth 64 (BitVec.ofNat 32 f2) = r2
  generalize BitVec.setWidth 64 (BitVec.ofNat 32 a2) = ax2
  have hr2N : r2.toNat = f2 := by rw [← hr2]; exact unit_zext (by lia)
  have hb2 : r2.toNat < x.img.us.length := by lia
  xstep 5
  ·
    rename_i hb
    rw [hr2N] at hb
    have hna := not_app_of_tag htagf2 hb
    xend
    refine ⟨hK, Or.inr ⟨2, a2 :: a :: ws, f2, s.regs.rsp.toBitVec - 8#64, ?_, ?_, ?_, hlf2, hr2N, ?_, ?_, ?_, ?_,
      by lia, by lia, ?_, ?_, ?_, rfl, ?_⟩⟩
    · rw [hargs, appArgsAccS_app hv hf, appArgsAccS_app hvf hf2, appArgsAccS_other hvf2 hna]
    · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf2, numArgsS_other hvf2 hna, List.length_cons,
        List.length_cons]
    · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf2, appFnS_other hvf2 hna]
    · simp only [List.length_cons]; lia
    · rw [s8]; simp only [List.length_cons]; lia
    · rw [s8]; lia
    · show (s.regs.rsp.toBitVec - 16#64).toNat + 16 = _
      rw [s16, s8]; lia
    · simp only [List.length_cons]; lia
    · simp only [List.length_cons]; lia
    · show lim.toNat ≤ (s.regs.rsp.toBitVec - 16#64).toNat + 16 + c
      rw [s16]; exact hlim16
    · rw [s8, area_cut lo s.regs.rsp.toBitVec 8 12 rfl (by lia), area_cut lo s.regs.rsp.toBitVec 12 16 rfl (by lia),
        List.map_cons, List.map_cons, c8, c4, ← hK15, ← hK14]
      xsep hm
  rename_i hb
  rw [hr2N] at hb
  obtain ⟨f3, a3, rfl⟩ := app_of_tag htagf2 hb
  obtain ⟨hw1f2, hw2f2⟩ := hflf2
  have hw1f2' : x.img.us.getD (f2 + 1) 0#32 = BitVec.ofNat 32 f3 := hw1f2
  have hw2f2' : x.img.us.getD (f2 + 2) 0#32 = BitVec.ofNat 32 a3 := hw2f2
  obtain ⟨hf3, -, hlf3, -⟩ := app_kids hok.wf hvf2
  obtain ⟨vf3, hvf3⟩ := Option.isSome_iff_exists.mp hlf3
  obtain ⟨htagf3, hflf3, h1f3, h2f3, h32f3⟩ := live_facts hok hvf3
  xrun hk
  rw [hr2N, hw1f2', hw2f2']
  generalize hr3 : BitVec.setWidth 64 (BitVec.ofNat 32 f3) = r3
  generalize BitVec.setWidth 64 (BitVec.ofNat 32 a3) = ax3
  have hr3N : r3.toNat = f3 := by rw [← hr3]; exact unit_zext (by lia)
  have hb3 : r3.toNat < x.img.us.length := by lia
  xstep 5
  ·
    rename_i hb
    rw [hr3N] at hb
    have hna := not_app_of_tag htagf3 hb
    xend
    refine ⟨hK, Or.inr ⟨3, a3 :: a2 :: a :: ws, f3, s.regs.rsp.toBitVec - 12#64, ?_, ?_, ?_, hlf3, hr3N, ?_, ?_,
      ?_, ?_, by lia, by lia, ?_, ?_, ?_, rfl, ?_⟩⟩
    · rw [hargs, appArgsAccS_app hv hf, appArgsAccS_app hvf hf2, appArgsAccS_app hvf2 hf3,
        appArgsAccS_other hvf3 hna]
    · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf2, numArgsS_app hvf2 hf3, numArgsS_other hvf3 hna,
        List.length_cons, List.length_cons, List.length_cons]
    · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf2, appFnS_app hvf2 hf3, appFnS_other hvf3 hna]
    · simp only [List.length_cons]; lia
    · rw [s12]; simp only [List.length_cons]; lia
    · rw [s12]; lia
    · show (s.regs.rsp.toBitVec - 16#64).toNat + 16 = _
      rw [s16, s12]; lia
    · simp only [List.length_cons]; lia
    · simp only [List.length_cons]; lia
    · show lim.toNat ≤ (s.regs.rsp.toBitVec - 16#64).toNat + 16 + c
      rw [s16]; exact hlim16
    · rw [s12, area_cut lo s.regs.rsp.toBitVec 12 16 rfl (by lia), List.map_cons, List.map_cons, List.map_cons,
        c12, c8, c4, ← hK15, ← hK14]
      xsep hm
  rename_i hb
  rw [hr3N] at hb
  obtain ⟨f4, a4, rfl⟩ := app_of_tag htagf3 hb
  obtain ⟨hw1f3, hw2f3⟩ := hflf3
  have hw1f3' : x.img.us.getD (f3 + 1) 0#32 = BitVec.ofNat 32 f4 := hw1f3
  have hw2f3' : x.img.us.getD (f3 + 2) 0#32 = BitVec.ofNat 32 a4 := hw2f3
  obtain ⟨hf4, -, hlf4, -⟩ := app_kids hok.wf hvf3
  obtain ⟨vf4, hvf4⟩ := Option.isSome_iff_exists.mp hlf4
  obtain ⟨htagf4, -, h1f4, h2f4, h32f4⟩ := live_facts hok hvf4
  xrun hk
  rw [hr3N, hw1f3', hw2f3']
  generalize hr4 : BitVec.setWidth 64 (BitVec.ofNat 32 f4) = r4
  generalize BitVec.setWidth 64 (BitVec.ofNat 32 a4) = ax4
  have hr4N : r4.toNat = f4 := by rw [← hr4]; exact unit_zext (by lia)
  have hb4 : r4.toNat < x.img.us.length := by lia
  xrun hk
  ·
    rename_i hb
    rw [hr4N] at hb
    have hna := not_app_of_tag htagf4 hb
    xend
    refine ⟨hK, Or.inr ⟨4, a4 :: a3 :: a2 :: a :: ws, f4, s.regs.rsp.toBitVec - 16#64, ?_, ?_, ?_, hlf4, hr4N, ?_,
      ?_, ?_, ?_, by lia, by lia, ?_, ?_, ?_, rfl, ?_⟩⟩
    · rw [hargs, appArgsAccS_app hv hf, appArgsAccS_app hvf hf2, appArgsAccS_app hvf2 hf3,
        appArgsAccS_app hvf3 hf4, appArgsAccS_other hvf4 hna]
    · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf2, numArgsS_app hvf2 hf3, numArgsS_app hvf3 hf4,
        numArgsS_other hvf4 hna]
      simp only [List.length_cons]
    · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf2, appFnS_app hvf2 hf3, appFnS_app hvf3 hf4,
        appFnS_other hvf4 hna]
    · simp only [List.length_cons]; lia
    · rw [s16]; simp only [List.length_cons]; lia
    · rw [s16]; lia
    · show (s.regs.rsp.toBitVec - 16#64).toNat + 16 = _
      lia
    · simp only [List.length_cons]; lia
    · simp only [List.length_cons]; lia
    · show lim.toNat ≤ (s.regs.rsp.toBitVec - 16#64).toNat + 16 + c
      rw [s16]; exact hlim16
    · rw [s16, List.map_cons, List.map_cons, List.map_cons, List.map_cons, c16, c12, c8, c4, ← hK15, ← hK14]
      xsep hm
  ·
    xend
    refine ⟨hK, Or.inl ⟨rfl, ?_⟩⟩
    have hm2 : SepProp.Satisfies ((memRegion lo ((s.regs.rsp.toBitVec - 16#64).toNat - lo.toNat) ∗
        (X86WP.Heap.pointsToWords32 (s.regs.rsp.toBitVec - 16#64) ((a4 :: a3 :: a2 :: a :: ws).map (BitVec.ofNat 32)))) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ (((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F))) m := by
      rw [s16, List.map_cons, List.map_cons, List.map_cons, List.map_cons, c16, c12, c8, c4]
      xsep hm
    rw [← hK15, ← hK14]
    exact SepProp.Satisfies.mono (sepConj_mono_left (fold_area (by rw [List.length_map, s16]; simp only [List.length_cons]; lia) (by rw [s16]; lia) hT)) hm2
  ·
    rename_i hb hroom
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hroom
    have hroom' : lim.toNat ≤ (s.regs.rsp.toBitVec - 16#64).toNat := hroom
    rw [hr4N] at hb
    obtain ⟨f5, a5, rfl⟩ := app_of_tag htagf4 hb
    xcut (.loop f4 (a4 :: a3 :: a2 :: a :: ws))
    · refine ⟨hK, hr4N, ?_, ?_, ?_, ?_, ?_, ⟨f5, a5, hvf4⟩, ?_, hok, hacc, hwS, hlo16, ?_, ?_, hwr, hT⟩
      · show (s.regs.rsp.toBitVec - 16#64).toNat + _ = T
        rw [s16]; simp only [List.length_cons]; lia
      · simp only [List.length_cons]; lia
      · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf2, numArgsS_app hvf2 hf3, numArgsS_app hvf3 hf4]
        simp only [List.length_cons]
      · rw [hargs, appArgsAccS_app hv hf, appArgsAccS_app hvf hf2, appArgsAccS_app hvf2 hf3,
          appArgsAccS_app hvf3 hf4]
      · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf2, appFnS_app hvf2 hf3, appFnS_app hvf3 hf4]
      · simp only [List.length_cons]; lia
      · show lo.toNat + 16 ≤ (s.regs.rsp.toBitVec - 16#64).toNat
        lia
      · show lim.toNat ≤ (s.regs.rsp.toBitVec - 16#64).toNat + c
        lia
    · show SepProp.Satisfies _ _
      rw [s16, List.map_cons, List.map_cons, List.map_cons, List.map_cons, c16, c12, c8, c4]
      xsep hm
    · show f4 < cur
      exact Nat.lt_trans hf4 (Nat.lt_trans hf3 (Nat.lt_trans hf2 hf))

/-! ## A site of the walk -/

theorem sp4_at {SP SP1 SP2 SP3 SP4 SPD GU : String} {k : Nat} (hk : XInfixAt (spBlk SP SP1 SP2 SP3 SP4 SPD GU) k) : ∃ k', XInfixAt (sp4Blk SP4 SPD) k' := by
  have e : spBlk SP SP1 SP2 SP3 SP4 SPD GU = (spBlk SP SP1 SP2 SP3 SP4 SPD GU).take 25 ++ sp4Blk SP4 SPD := rfl
  rw [e] at hk
  exact ⟨_, hk.append_right⟩

omit [XHost] in
theorem keptSp_refl (s : MachineData) (m : DataMem) : KeptSp s { s with dmem := m } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Kept.intro⟩

/-- The state after the walk, as `afterCall` is after a call: the registers of `s` but `rax`, `rdi`, `rsi`, `rsp`,
the flags and the memory of the walk's end state `s'`. -/
def spOut (s s' : MachineData) : MachineData :=
  { regs := { s.regs with rax := s'.regs.rax, rdi := s'.regs.rdi, rsi := s'.regs.rsi, rsp := s'.regs.rsp }
    zmms := s.zmms
    status := s'.status
    df := s.df
    dmem := s'.dmem }

omit [XHost] in
theorem spOut_with {s s' : MachineData} (hK : KeptSp s s') (m : DataMem) :
    { spOut s s' with dmem := m } = { s' with dmem := m } := by
  obtain ⟨hbx, hcx, hdx, hbp, h8, h9, h10, h11, h12, h13, h14, h15, hz, hdf, -⟩ := hK
  cases s' with
  | mk regs zmms status df dmem =>
    cases regs
    simp only at hbx hcx hdx hbp h8 h9 h10 h11 h12 h13 h14 h15 hz hdf
    simp only [spOut, hbx, hcx, hdx, hbp, h8, h9, h10, h11, h12, h13, h14, h15, hz, hdf]

theorem add_toNat64 {r : BitVec 64} {c n : Nat} (hc : c < 2 ^ 64) (h : r.toNat + c = n) (hn : n < 2 ^ 64) :
    (r + BitVec.ofNat 64 c).toNat = n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]; lia

set_option maxHeartbeats 1000000 in
theorem sp_exit {SP SP1 SP2 SP3 SP4 SPD GU : String} {bD : Program} {k k3 k2 k1 e : Nat}
    (hbW : XInfixAt (spBlk SP SP1 SP2 SP3 SP4 SPD GU) k) (h3 : XInfixAt (sp3Blk SP3 SPD) k3)
    (h2 : XInfixAt (sp2Blk SP2 SPD) k2) (h1 : XInfixAt (sp1Blk SP1) k1)
    (hbD : XInfixAt bD (k1 + (sp1Blk SP1).length)) (hlD : bD[0]? = some (.label SPD))
    (he : k1 + (sp1Blk SP1).length + bD.length = e)
    {T : MachineState → Prop} {s : MachineData} {M : DataMem → Prop} (x : SpArgs) (lo lim : BitVec 64)
    (c : Nat) (F : SepProp)
    (hdi : s.regs.rdi.toBitVec.toNat = x.e) (hcur : ∃ f a, x.st.viewE? x.e = some (.app f a))
    (hok : StoreImgOK2 x.st x.img) (hacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length))
    (hwS : WrOK s.regs.r14.toBitVec 4096) (hlo16 : lo.toNat + 32 ≤ lim.toNat)
    (hlim : lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat) (hlc : lim.toNat ≤ s.regs.rsp.toBitVec.toNat + c)
    (hwr : WrOK lo (s.regs.rsp.toBitVec.toNat - lo.toNat))
    (hmem : ∀ m, M m → SepProp.Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
      ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
        (((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F))) m)
    (hgu : ∀ s' : MachineData, KeptSp s s' →
      SepProp.Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
          (((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F))) s'.dmem →
      Runs (Kraken.Labels.label! GU) s' T)
    (hret : ∀ (s' : MachineData) (args : List Handle) (h : Nat), Red.appArgsAccS x.st x.e [] = some args →
      Red.numArgsS x.st x.e 0 = some args.length → Red.appFnS x.st x.e = some h → (x.st.viewE? h).isSome →
      s'.regs.rdi.toBitVec.toNat = h → args.length ≤ x.e →
      s'.regs.rsi.toBitVec.toNat + 4 * args.length = s.regs.rsp.toBitVec.toNat →
      lo.toNat ≤ s'.regs.rsi.toBitVec.toNat →
      s'.regs.rsp.toBitVec.toNat + 16 * ((args.length + 3) / 4) = s.regs.rsp.toBitVec.toNat →
      lim.toNat ≤ s'.regs.rsp.toBitVec.toNat + 16 + c →
      wpS bD (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (spOut s s')
        (SepProp.Satisfies (memRegion lo (s'.regs.rsi.toBitVec.toNat - lo.toNat) ∗
          ((X86WP.Heap.pointsToWords32 s'.regs.rsi.toBitVec (args.map (BitVec.ofNat 32))) ∗
            ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
              (((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F)))))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! SP) s M := by
  intro m hm
  have hlD' : Kraken.Labels.label! SPD = Host.addrOf (k1 + (sp1Blk SP1).length) := label_head hbD hlD
  obtain ⟨f, a, hv⟩ := hcur
  refine runs_trans ((spCuts SP x lo lim c s.regs.rsp.toBitVec.toNat F s).runs_label
    (fun | .loop cur ws => sp_loop hbW x lo lim c _ F s cur ws) (.loop x.e []) rfl
    ⟨keptSp_refl s m, hdi, by simp, by simp, rfl, rfl, rfl, ⟨f, a, hv⟩, by simp, hok, hacc, hwS, hlo16, hlim, hlc, hwr,
      s.regs.rsp.toBitVec.isLt⟩ ?_) ?_
  · show SepProp.Satisfies _ m
    simp only [List.map_nil, X86WP.Heap.pointsToWords32_nil, emp_sepConj]
    exact hmem m hm
  rintro st ⟨hK, (⟨hpc, hm'⟩ | ⟨i, args, h, q, hargs, hnum, hfn, hlh, hdih, hle, hq, hloq, hrsp, hi1, hi4, hil,
    hmod, hlimq, hpc, hm'⟩)⟩
  · rw [hpc]; exact hgu st.data hK hm'
  have hcont : ∀ s' : MachineData, KeptSp s s' → s'.regs.rdi = st.data.regs.rdi → s'.regs.rsi.toBitVec = q →
      s'.regs.rsp = st.data.regs.rsp →
      SepProp.Satisfies (memRegion lo (q.toNat - lo.toNat) ∗
        ((X86WP.Heap.pointsToWords32 q (args.map (BitVec.ofNat 32))) ∗
          ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
            (((s.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗ F)))) s'.dmem →
      Runs (Host.addrOf (k1 + (sp1Blk SP1).length)) s' T := by
    intro s' hK' hdi' hsi' hsp' hm2
    rw [← hsi'] at hm2
    have hr := runs_of_wpS_cont (post := T) hbD hm2 (by
      rw [he]
      exact hret s' args h hargs hnum hfn hlh (by rw [hdi']; exact hdih) hle (by rw [hsi']; exact hq)
        (by rw [hsi']; exact hloq) (by rw [hsp']; lia) (by rw [hsp']; exact hlimq))
    rw [spOut_with hK'] at hr
    exact hr
  have hsT := st.data.regs.rsp.toBitVec.isLt
  have hqT := q.isLt
  obtain _ | _ | _ | _ | _ | i := i
  · lia
  ·
    rw [hpc, show exitLab SP1 SP2 SP3 SP4 (0 + 1) = SP1 from rfl]
    refine region_enter (m := st.data.dmem) h1 (label_head h1 rfl) hm' ?_
    unfold sp1Blk
    xrun h1
    refine wpS_nil fun m2 hm2 => hcont _ ?_ ?_ ?_ ?_ ?_
    · exact hK
    · rfl
    · show st.data.regs.rsp.toBitVec + 12#64 = q
      exact BitVec.eq_of_toNat_eq (add_toNat64 (by decide) (by lia) hqT)
    · rfl
    · exact hm2
  ·
    rw [hpc, show exitLab SP1 SP2 SP3 SP4 (0 + 1 + 1) = SP2 from rfl]
    refine region_enter (m := st.data.dmem) h2 (label_head h2 rfl) hm' ?_
    xrun h2
    intro m2 hm2
    rw [hlD']
    refine hcont _ ?_ ?_ ?_ ?_ ?_
    · exact hK
    · rfl
    · show st.data.regs.rsp.toBitVec + 8#64 = q
      exact BitVec.eq_of_toNat_eq (add_toNat64 (by decide) (by lia) hqT)
    · rfl
    · exact hm2
  ·
    rw [hpc, show exitLab SP1 SP2 SP3 SP4 (0 + 1 + 1 + 1) = SP3 from rfl]
    refine region_enter (m := st.data.dmem) h3 (label_head h3 rfl) hm' ?_
    xrun h3
    intro m2 hm2
    rw [hlD']
    refine hcont _ ?_ ?_ ?_ ?_ ?_
    · exact hK
    · rfl
    · show st.data.regs.rsp.toBitVec + 4#64 = q
      exact BitVec.eq_of_toNat_eq (add_toNat64 (by decide) (by lia) hqT)
    · rfl
    · exact hm2
  ·
    rw [hpc, show exitLab SP1 SP2 SP3 SP4 (0 + 1 + 1 + 1 + 1) = SP4 from rfl]
    obtain ⟨k4, h4⟩ := sp4_at hbW
    refine region_enter (m := st.data.dmem) h4 (label_head h4 rfl) hm' ?_
    xrun h4
    intro m2 hm2
    rw [hlD']
    refine hcont _ ?_ ?_ ?_ ?_ ?_
    · exact hK
    · rfl
    · show st.data.regs.rsp.toBitVec = q
      exact BitVec.eq_of_toNat_eq (by lia)
    · rfl
    · exact hm2
  · lia

end ConLecheX86.Hand.Prove.F5.SpWalkR

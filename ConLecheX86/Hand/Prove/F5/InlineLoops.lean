import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.MkAppN2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine

namespace ConLecheX86.Hand.Prove.F5.InlineLoops

/-! ## A. The loop of `spine_fill`, under any label -/

def fillBlk (L : String) : Program := ⸨prog|
❰L❱:
  movl 8(%r15,%rdi,4), %eax
  movl 4(%r15,%rdi,4), %edi
  movl %eax, -4(%rsi,%rdx,4)
  subq $1, %rdx
  jne ❰L❱⸩

/-- What the loop does not write: every general register but `rax`, `rdi`, `rdx`, the vector registers, `df`
and `Kept`, as in `t0`. -/
def KeptFill (t0 s : MachineData) : Prop :=
  s.regs.rbx = t0.regs.rbx ∧ s.regs.rcx = t0.regs.rcx ∧ s.regs.rbp = t0.regs.rbp ∧
    s.regs.rsp = t0.regs.rsp ∧ s.regs.rsi = t0.regs.rsi ∧ s.regs.r8 = t0.regs.r8 ∧
    s.regs.r9 = t0.regs.r9 ∧ s.regs.r10 = t0.regs.r10 ∧ s.regs.r11 = t0.regs.r11 ∧
    s.regs.r12 = t0.regs.r12 ∧ s.regs.r13 = t0.regs.r13 ∧ s.regs.r14 = t0.regs.r14 ∧
    s.regs.r15 = t0.regs.r15 ∧ s.zmms = t0.zmms ∧ s.df = t0.df ∧ Kept t0 s

/-- The one cut of the loop: `j` arguments left, the current node `cur`, the arguments `suf` written. -/
inductive FillCut | loop (j cur : Nat) (suf : List Handle)

variable [XHost]

def fillCuts (L : String) (x : FillArgs) (F : SepProp) (t0 : MachineData) : Cuts FillCut where
  lab _ := L
  pre
    | .loop j cur suf => fun s => KeptFill t0 s ∧
        s.regs.rdi.toBitVec.toNat = cur ∧ s.regs.rdx.toBitVec.toNat = j ∧ s.regs.rsi.toBitVec = x.buf ∧
        1 ≤ j ∧ j + suf.length = x.k ∧ Red.numArgsS x.st cur 0 = some j ∧
        Red.appArgsAccS x.st x.e [] = Red.appArgsAccS x.st cur suf ∧ StoreImgOK2 x.st x.img ∧
        x.old.length = x.k ∧ x.buf.toNat + 4 * x.k ≤ 2 ^ 64 ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK s.regs.rsi.toBitVec (4 * x.k)
  mem
    | .loop j _ suf => fun s => SepProp.Satisfies
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
          (X86WP.Heap.pointsToWords32 s.regs.rsi.toBitVec (bufAt x j suf))) ∗ F)
  meas
    | .loop j _ _ => fun _ => j

/-- Where the loop ends: the fall-through of the block at `k`, the kept registers as at `t0`, the buffer holding
the `k` arguments of the spine of `e`. -/
def fillPost (L : String) (k : Nat) (x : FillArgs) (F : SepProp) (t0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + (fillBlk L).length) ∧ KeptFill t0 st.data ∧
    ∃ args : List Handle, Red.appArgsAccS x.st x.e [] = some args ∧ args.length = x.k ∧
      SepProp.Satisfies (((X86WP.Heap.pointsToWords32 t0.regs.r15.toBitVec x.img.us) ∗
        (X86WP.Heap.pointsToWords32 x.buf (args.map (BitVec.ofNat 32)))) ∗ F) st.data.dmem

/-- The end of the block, a fall-through: `post` there. -/
theorem nil_end {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {n e : Nat}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → post ⟨{ s with dmem := m }, Host.addrOf e⟩) :
    wpS [] (fun s' => Runs (Host.addrOf e) s' (C.Tgt post n)) E s M :=
  wpS_nil fun m hm => Runs.done (Or.inl (h m hm))

set_option maxHeartbeats 1000000 in
/-- **The region of the loop's cut**. -/
theorem fill_loop {L : String} {k : Nat} (hk : XInfixAt (fillBlk L) k) (x : FillArgs) (F : SepProp)
    (t0 : MachineData) (j cur : Nat) (suf : List Handle) :
    (fillCuts L x F t0).Region (fillPost L k x F t0) (.loop j cur suf) := by
  xenter hk
  obtain ⟨hK, hdi, hdx, hsi, hj1, hjk, hnum, hargs, hok, hol, hbuf, hacc, hwr⟩ := hpre
  obtain (⟨v, -, -, h0⟩ | ⟨f, a, hv, hf, -, hnf⟩) := numArgsS_cases hnum
  · omega
  obtain ⟨htag, ⟨hu1, hu2⟩, h1, h2, h32⟩ := live_facts hok hv
  have hu1' : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  have hu2' : x.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 a := hu2
  obtain ⟨-, ha, -, -⟩ := app_kids hok.wf hv
  have hdi' : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hlen : (bufAt x j suf).length = x.k := by
    simp only [bufAt, List.length_append, List.length_take, List.length_map]; omega
  have hsi' : s.regs.rsi.toBitVec.toNat + 4 * x.k ≤ 2 ^ 64 := by rw [hsi]; exact hbuf
  have hdx' : s.regs.rdx.toBitVec.toNat ≤ x.k := by omega
  have hdx1 : 1 ≤ s.regs.rdx.toBitVec.toNat := by omega
  generalize hc : bufAt x j suf = cells at hmem hlen
  have hj4 : 4 * s.regs.rdx.toBitVec.toNat ≤ 2 ^ 64 := by omega
  have hidx := idx4m hdx hj1 (by omega)
  have hval : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hdi, hu2']
  have hnew : cells.set (j - 1) (BitVec.ofNat 32 a) = bufAt x (j - 1) (a :: suf) := by
    rw [← hc]; exact bufAt_step x j suf a hj1 (by omega)
  xrun hk
  ·
    have hd1 : (s.regs.rdx.toBitVec == 1#64) = false := by assumption
    have hj2 : 2 ≤ j := by
      have : j ≠ 1 := by
        intro h1'; rw [← hdx] at h1'
        have : s.regs.rdx.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h1']; rfl)
        rw [this] at hd1; exact absurd hd1 (by decide)
      omega
    xcut (.loop (j - 1) f (a :: suf))
    · refine ⟨hK, ?_, ?_, hsi, by omega, by simp only [List.length_cons]; omega, hnf,
        hargs.trans (appArgsAccS_app hv hf suf), hok, hol, hbuf, hacc, hwr⟩
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f
        rw [hdi, hu1']
        exact unit_zext (by omega)
      · exact sub1_toNat hdx hj1
    · rw [hidx, hval, hnew] at hm
      xsep hm
    · show j - 1 < j
      omega
  ·
    have hd1 : s.regs.rdx.toBitVec = 1#64 := by assumption
    have hj : j = 1 := by rw [← hdx, hd1]; rfl
    subst hj
    obtain (⟨w, hw, hna, -⟩ | ⟨-, -, -, -, h, -⟩) := numArgsS_cases hnf
    · refine nil_end (fun m hm => ⟨rfl, hK, a :: suf, ?_, ?_, ?_⟩)
      · rw [hargs, appArgsAccS_app hv hf, appArgsAccS_other hw hna]
      · simp only [List.length_cons]; omega
      · show m ⊨ _
        rw [hidx, hval, hnew, hK.2.2.2.2.2.2.2.2.2.2.2.2.1, hsi] at hm
        simp only [bufAt, Nat.sub_self, List.take_zero, List.nil_append] at hm
        xsep hm
    · omega

/-- **The loop of `spine_fill` under the label `L`, from its first round**: from `L` with `rdi = e`,
`rdx = k ≥ 1` (`k = numArgsS st e 0`), `rsi = buf` and the memory `(arena ∗ (buf ↦ old)) ∗ F`, every run reaches
the block's fall-through with the buffer holding the `k` arguments `appArgsAccS st e []`, the arena and `F`
unchanged, and every register but `rax`, `rdi`, `rdx` as at `t0`. -/
theorem fill_runs {L : String} {k : Nat} (hk : XInfixAt (fillBlk L) k) (x : FillArgs) (F : SepProp)
    (t0 : MachineData) {s : MachineData} (hK : KeptFill t0 s)
    (hdi : s.regs.rdi.toBitVec.toNat = x.e) (hdx : s.regs.rdx.toBitVec.toNat = x.k)
    (hsi : s.regs.rsi.toBitVec = x.buf) (hk1 : 1 ≤ x.k) (hnum : Red.numArgsS x.st x.e 0 = some x.k)
    (hok : StoreImgOK2 x.st x.img) (hol : x.old.length = x.k) (hbuf : x.buf.toNat + 4 * x.k ≤ 2 ^ 64)
    (hacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length)) (hwr : WrOK x.buf (4 * x.k))
    (hm : SepProp.Satisfies (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
      (X86WP.Heap.pointsToWords32 x.buf x.old)) ∗ F) s.dmem) :
    Runs (Kraken.Labels.label! L) s (fillPost L k x F t0) := by
  have hall : bufAt x x.k [] = x.old := by
    simp only [bufAt, List.map_nil, List.append_nil]
    rw [← hol, List.take_length]
  refine (fillCuts L x F t0).runs_label (fun | .loop j cur suf => fill_loop hk x F t0 j cur suf)
    (.loop x.k x.e []) rfl
    ⟨hK, hdi, hdx, hsi, hk1, by simp, hnum, rfl, hok, hol, hbuf, hacc, by rw [hsi]; exact hwr⟩ ?_
  show SepProp.Satisfies _ s.dmem
  rw [hall, hsi]; exact hm

omit [XHost] in
theorem keptFill_refl (s : MachineData) (m : DataMem) : KeptFill s { s with dmem := m } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Kept.intro⟩

/-- The state after the loop, as `afterCall` is after a call: the registers of `s` but `rax`, `rdi`, `rdx`, the
flags and the memory of the loop's end state `s'`. -/
def fillOut (s s' : MachineData) : MachineData :=
  { regs := { s.regs with rax := s'.regs.rax, rdi := s'.regs.rdi, rdx := s'.regs.rdx }
    zmms := s.zmms
    status := s'.status
    df := s.df
    dmem := s'.dmem }

omit [XHost] in
theorem fillOut_eq {s s' : MachineData} (hK : KeptFill s s') : { fillOut s s' with dmem := s'.dmem } = s' := by
  obtain ⟨hbx, hcx, hbp, hsp, hsi, h8, h9, h10, h11, h12, h13, h14, h15, hz, hdf, -⟩ := hK
  cases s' with
  | mk regs zmms status df dmem =>
    cases regs
    simp only at hbx hcx hbp hsp hsi h8 h9 h10 h11 h12 h13 h14 h15 hz hdf
    simp only [fillOut, hbx, hcx, hbp, hsp, hsi, h8, h9, h10, h11, h12, h13, h14, h15, hz, hdf]

/-- **A site of the loop** (the form a caller's region meets): the caller's block is the loop followed by `rest`
(the code after the loop up to the block's end `e`). At the exit to the loop's label `L` (a jump, or a
fall-through into the block turned into an exit by `nil_exit`) with the loop's entry facts in the registers of
`s` and the memory `(arena ∗ (buf ↦ old)) ∗ F`, the caller goes on with `rest` from the state `fillOut s s'`
(every register but `rax`, `rdi`, `rdx` and the flags those of `s`) with the `k` arguments in the buffer. -/
theorem fill_exit {L : String} {rest : Program} {k e : Nat} (hb : XInfixAt (fillBlk L ++ rest) k)
    (he : k + (fillBlk L).length + rest.length = e) {T : MachineState → Prop} {s : MachineData}
    {M : DataMem → Prop} (x : FillArgs) (F : SepProp)
    (hdi : s.regs.rdi.toBitVec.toNat = x.e) (hdx : s.regs.rdx.toBitVec.toNat = x.k)
    (hsi : s.regs.rsi.toBitVec = x.buf) (hk1 : 1 ≤ x.k) (hnum : Red.numArgsS x.st x.e 0 = some x.k)
    (hok : StoreImgOK2 x.st x.img) (hol : x.old.length = x.k) (hbuf : x.buf.toNat + 4 * x.k ≤ 2 ^ 64)
    (hacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length)) (hwr : WrOK x.buf (4 * x.k))
    (hmem : ∀ m, M m → SepProp.Satisfies (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
      (X86WP.Heap.pointsToWords32 x.buf x.old)) ∗ F) m)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS x.st x.e [] = some args →
      args.length = x.k →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (fillOut s s')
        (SepProp.Satisfies (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
          (X86WP.Heap.pointsToWords32 x.buf (args.map (BitVec.ofNat 32)))) ∗ F))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s M := by
  intro m hm
  refine runs_trans (fill_runs (infix_append_left hb) x F s (keptFill_refl s m) hdi hdx hsi hk1 hnum hok hol
    hbuf hacc hwr (hmem m hm)) ?_
  rintro st ⟨hpc, hK, args, hargs, hlen, hm'⟩
  rw [hpc]
  have hr := runs_of_wpS_cont (post := T) (infix_append_right hb) hm'
    (by rw [he]; exact hret st.data args hargs hlen)
  rw [fillOut_eq hK] at hr
  exact hr

open ConLecheX86.F2.Prove.F5.MkAppN (Args)
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.F5.MkAppN (any_absorb drop_getD mkAppNW_cons step_mkApp step_refl liveE_of_decodeE wpS_open2)

/-- What the loop keeps (the System V callee-saved registers but `rbx`, the index, and `df = false`). -/
def KeptMk (t0 s : MachineData) : Prop :=
  s.regs.rsp = t0.regs.rsp ∧ s.regs.rbp = t0.regs.rbp ∧ s.regs.r12 = t0.regs.r12 ∧ s.regs.r13 = t0.regs.r13 ∧
    s.regs.r14 = t0.regs.r14 ∧ s.regs.r15 = t0.regs.r15 ∧ s.df = false ∧ Kept t0 s

/-- The one cut of the loop: the store `st` and its image `img` after `n` cells. -/
inductive MkCut | loop (st : Store) (img : StoreImg2) (n : Nat)

end ConLecheX86.Hand.Prove.F5.InlineLoops

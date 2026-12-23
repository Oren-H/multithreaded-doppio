import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.Hand.Prove.F5.InlineLoops
import ConLecheX86.Hand.Prove.F7.U79.FillK

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F5.Spine

namespace ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp
open ConLecheX86.Hand.Prove.F5.InlineLoops (FillCut nil_end)

def fillBlk (L : String) : Program := ⸨prog|
❰L❱:
  movl 8(%r15,%rbx,4), %eax
  movl 4(%r15,%rbx,4), %ebx
  movl %eax, -4(%rsp,%rdx,4)
  subq $1, %rdx
  jne ❰L❱⸩

/-- What the loop does not write: every general register but `rax`, `rbx`, `rdx`, the vector registers, `df`
and `Kept`, as in `t0`. -/
def KeptFill (t0 s : MachineData) : Prop :=
  s.regs.rdi = t0.regs.rdi ∧ s.regs.rcx = t0.regs.rcx ∧ s.regs.rbp = t0.regs.rbp ∧
    s.regs.rsi = t0.regs.rsi ∧ s.regs.rsp = t0.regs.rsp ∧ s.regs.r8 = t0.regs.r8 ∧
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
        s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rdx.toBitVec.toNat = j ∧ s.regs.rsp.toBitVec = x.buf ∧
        1 ≤ j ∧ j + suf.length = x.k ∧ Red.numArgsS x.st cur 0 = some j ∧
        Red.appArgsAccS x.st x.e [] = Red.appArgsAccS x.st cur suf ∧ StoreImgOK2 x.st x.img ∧
        x.old.length = x.k ∧ x.buf.toNat + 4 * x.k ≤ 2 ^ 64 ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK s.regs.rsp.toBitVec (4 * x.k)
  mem
    | .loop j _ suf => fun s => SepProp.Satisfies
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
          (X86WP.Heap.pointsToWords32 s.regs.rsp.toBitVec (bufAt x j suf))) ∗ F)
  meas
    | .loop j _ _ => fun _ => j

/-- Where the loop ends: the fall-through of the block at `k`, the kept registers as at `t0`, the buffer holding
the `k` arguments of the spine of `e`. -/
def fillPost (L : String) (k : Nat) (x : FillArgs) (F : SepProp) (t0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + (fillBlk L).length) ∧ KeptFill t0 st.data ∧
    ∃ args : List Handle, Red.appArgsAccS x.st x.e [] = some args ∧ args.length = x.k ∧
      SepProp.Satisfies (((X86WP.Heap.pointsToWords32 t0.regs.r15.toBitVec x.img.us) ∗
        (X86WP.Heap.pointsToWords32 x.buf (args.map (BitVec.ofNat 32)))) ∗ F) st.data.dmem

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
  have hdi' : s.regs.rbx.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hlen : (bufAt x j suf).length = x.k := by
    simp only [bufAt, List.length_append, List.length_take, List.length_map]; omega
  have hsi' : s.regs.rsp.toBitVec.toNat + 4 * x.k ≤ 2 ^ 64 := by rw [hsi]; exact hbuf
  have hdx' : s.regs.rdx.toBitVec.toNat ≤ x.k := by omega
  have hdx1 : 1 ≤ s.regs.rdx.toBitVec.toNat := by omega
  generalize hc : bufAt x j suf = cells at hmem hlen
  have hj4 : 4 * s.regs.rdx.toBitVec.toNat ≤ 2 ^ 64 := by omega
  have hidx := idx4m hdx hj1 (by omega)
  have hval : x.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hdi, hu2']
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
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f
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

/-- **The loop of `spine_fill` under the label `L`, from its first round**: from `L` with `rbx = e`,
`rdx = k ≥ 1` (`k = numArgsS st e 0`), `rsp = buf` and the memory `(arena ∗ (buf ↦ old)) ∗ F`, every run reaches
the block's fall-through with the buffer holding the `k` arguments `appArgsAccS st e []`, the arena and `F`
unchanged, and every register but `rax`, `rbx`, `rdx` as at `t0`. -/
theorem fill_runs {L : String} {k : Nat} (hk : XInfixAt (fillBlk L) k) (x : FillArgs) (F : SepProp)
    (t0 : MachineData) {s : MachineData} (hK : KeptFill t0 s)
    (hdi : s.regs.rbx.toBitVec.toNat = x.e) (hdx : s.regs.rdx.toBitVec.toNat = x.k)
    (hsi : s.regs.rsp.toBitVec = x.buf) (hk1 : 1 ≤ x.k) (hnum : Red.numArgsS x.st x.e 0 = some x.k)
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

/-- The state after the loop, as `afterCall` is after a call: the registers of `s` but `rax`, `rbx`, `rdx`, the
flags and the memory of the loop's end state `s'`. -/
def fillOut (s s' : MachineData) : MachineData :=
  { regs := { s.regs with rax := s'.regs.rax, rbx := s'.regs.rbx, rdx := s'.regs.rdx }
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
(every register but `rax`, `rbx`, `rdx` and the flags those of `s`) with the `k` arguments in the buffer. -/
theorem fill_exit {L : String} {rest : Program} {k e : Nat} (hb : XInfixAt (fillBlk L ++ rest) k)
    (he : k + (fillBlk L).length + rest.length = e) {T : MachineState → Prop} {s : MachineData}
    {M : DataMem → Prop} (x : FillArgs) (F : SepProp)
    (hdi : s.regs.rbx.toBitVec.toNat = x.e) (hdx : s.regs.rdx.toBitVec.toNat = x.k)
    (hsi : s.regs.rsp.toBitVec = x.buf) (hk1 : 1 ≤ x.k) (hnum : Red.numArgsS x.st x.e 0 = some x.k)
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

end ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp

namespace ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx
open ConLecheX86.Hand.Prove.F5.InlineLoops (FillCut nil_end)

def fillBlk (L : String) : Program := ⸨prog|
❰L❱:
  movl 8(%r15,%rbp,4), %eax
  movl 4(%r15,%rbp,4), %ebp
  movl %eax, -4(%rbx,%rdx,4)
  subq $1, %rdx
  jne ❰L❱⸩

/-- What the loop does not write: every general register but `rax`, `rbp`, `rdx`, the vector registers, `df`
and `Kept`, as in `t0`. -/
def KeptFill (t0 s : MachineData) : Prop :=
  s.regs.rsi = t0.regs.rsi ∧ s.regs.rcx = t0.regs.rcx ∧ s.regs.rdi = t0.regs.rdi ∧
    s.regs.rsp = t0.regs.rsp ∧ s.regs.rbx = t0.regs.rbx ∧ s.regs.r8 = t0.regs.r8 ∧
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
        s.regs.rbp.toBitVec.toNat = cur ∧ s.regs.rdx.toBitVec.toNat = j ∧ s.regs.rbx.toBitVec = x.buf ∧
        1 ≤ j ∧ j + suf.length = x.k ∧ Red.numArgsS x.st cur 0 = some j ∧
        Red.appArgsAccS x.st x.e [] = Red.appArgsAccS x.st cur suf ∧ StoreImgOK2 x.st x.img ∧
        x.old.length = x.k ∧ x.buf.toNat + 4 * x.k ≤ 2 ^ 64 ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ WrOK s.regs.rbx.toBitVec (4 * x.k)
  mem
    | .loop j _ suf => fun s => SepProp.Satisfies
        (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗
          (X86WP.Heap.pointsToWords32 s.regs.rbx.toBitVec (bufAt x j suf))) ∗ F)
  meas
    | .loop j _ _ => fun _ => j

/-- Where the loop ends: the fall-through of the block at `k`, the kept registers as at `t0`, the buffer holding
the `k` arguments of the spine of `e`. -/
def fillPost (L : String) (k : Nat) (x : FillArgs) (F : SepProp) (t0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + (fillBlk L).length) ∧ KeptFill t0 st.data ∧
    ∃ args : List Handle, Red.appArgsAccS x.st x.e [] = some args ∧ args.length = x.k ∧
      SepProp.Satisfies (((X86WP.Heap.pointsToWords32 t0.regs.r15.toBitVec x.img.us) ∗
        (X86WP.Heap.pointsToWords32 x.buf (args.map (BitVec.ofNat 32)))) ∗ F) st.data.dmem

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
  have hdi' : s.regs.rbp.toBitVec.toNat + 2 < x.img.us.length := by omega
  have hlen : (bufAt x j suf).length = x.k := by
    simp only [bufAt, List.length_append, List.length_take, List.length_map]; omega
  have hsi' : s.regs.rbx.toBitVec.toNat + 4 * x.k ≤ 2 ^ 64 := by rw [hsi]; exact hbuf
  have hdx' : s.regs.rdx.toBitVec.toNat ≤ x.k := by omega
  have hdx1 : 1 ≤ s.regs.rdx.toBitVec.toNat := by omega
  generalize hc : bufAt x j suf = cells at hmem hlen
  have hj4 : 4 * s.regs.rdx.toBitVec.toNat ≤ 2 ^ 64 := by omega
  have hidx := idx4m hdx hj1 (by omega)
  have hval : x.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hdi, hu2']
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
      · show (BitVec.setWidth 64 (x.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = f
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

/-- **The loop of `spine_fill` under the label `L`, from its first round**: from `L` with `rbp = e`,
`rdx = k ≥ 1` (`k = numArgsS st e 0`), `rbx = buf` and the memory `(arena ∗ (buf ↦ old)) ∗ F`, every run reaches
the block's fall-through with the buffer holding the `k` arguments `appArgsAccS st e []`, the arena and `F`
unchanged, and every register but `rax`, `rbp`, `rdx` as at `t0`. -/
theorem fill_runs {L : String} {k : Nat} (hk : XInfixAt (fillBlk L) k) (x : FillArgs) (F : SepProp)
    (t0 : MachineData) {s : MachineData} (hK : KeptFill t0 s)
    (hdi : s.regs.rbp.toBitVec.toNat = x.e) (hdx : s.regs.rdx.toBitVec.toNat = x.k)
    (hsi : s.regs.rbx.toBitVec = x.buf) (hk1 : 1 ≤ x.k) (hnum : Red.numArgsS x.st x.e 0 = some x.k)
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

/-- The state after the loop, as `afterCall` is after a call: the registers of `s` but `rax`, `rbp`, `rdx`, the
flags and the memory of the loop's end state `s'`. -/
def fillOut (s s' : MachineData) : MachineData :=
  { regs := { s.regs with rax := s'.regs.rax, rbp := s'.regs.rbp, rdx := s'.regs.rdx }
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
(every register but `rax`, `rbp`, `rdx` and the flags those of `s`) with the `k` arguments in the buffer. -/
theorem fill_exit {L : String} {rest : Program} {k e : Nat} (hb : XInfixAt (fillBlk L ++ rest) k)
    (he : k + (fillBlk L).length + rest.length = e) {T : MachineState → Prop} {s : MachineData}
    {M : DataMem → Prop} (x : FillArgs) (F : SepProp)
    (hdi : s.regs.rbp.toBitVec.toNat = x.e) (hdx : s.regs.rdx.toBitVec.toNat = x.k)
    (hsi : s.regs.rbx.toBitVec = x.buf) (hk1 : 1 ≤ x.k) (hnum : Red.numArgsS x.st x.e 0 = some x.k)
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

end ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx

namespace ConLecheX86.F2.Prove.F7.FillBxSp
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7

variable (V : KView) [XHost]

theorem exitS_fillK {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp.fillBlk L ++ rest) k)
    (he : k + (ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp.fillBlk L).length + rest.length = e)
    {T : MachineState → Prop} {s : MachineData} {P F : SepProp} {β : Type}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e0 : Handle) (buf : BitVec 64) (kk : Nat) (old : List (BitVec 32))
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (ConLecheX86.Prove.Store.pointsToWords32 buf old ∗ F))
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rbx.toBitVec.toNat = e0) (hrsi : s.regs.rsp.toBitVec = buf)
    (hrdx : s.regs.rdx.toBitVec.toNat = kk) (hk1 : 1 ≤ kk) (hk : Red.numArgsS σ.store e0 0 = some kk)
    (hold : old.length = kk) (hbuf : buf.toNat + 4 * kk ≤ 2 ^ 64) (hwr : WrOK buf (4 * kk))
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e0 [] = some args →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T)
        (ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp.fillOut s s')
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
          (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  let fa : FillArgs := { st := σ.store, img := x.img, e := e0, buf := buf, k := kk, old := old }
  refine ConLecheX86.Hand.Prove.F5.InlineLoops.BxSp.fill_exit hb he fa
    (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F)
    hrdi hrdx hrsi hk1 hk hrep.1 hold hbuf ?_ hwr ?_ ?_
  ·
    show RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
    rw [h15]
    exact RdOK.of_wr hacc.1.2.1
  ·
    intro m hm
    refine SepProp.Satisfies.mono (SepProp.entails_trans hmem ?_) hm
    simp only [fa, h15, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    xent
  ·
    intro s' args hargs _
    refine wpS_conseq (fun mm hmm => SepProp.Satisfies.mono ?_ hmm) (hret s' args hargs)
    simp only [fa, h15, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    xent

end ConLecheX86.F2.Prove.F7.FillBxSp

namespace ConLecheX86.F2.Prove.F7.FillBpBx
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7

variable (V : KView) [XHost]

theorem exitS_fillK {L : String} {rest : Program} {k e : Nat}
    (hb : XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx.fillBlk L ++ rest) k)
    (he : k + (ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx.fillBlk L).length + rest.length = e)
    {T : MachineState → Prop} {s : MachineData} {P F : SepProp} {β : Type}
    (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc : SepProp)
    (e0 : Handle) (buf : BitVec 64) (kk : Nat) (old : List (BitVec 32))
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec (ConLecheX86.Prove.Store.pointsToWords32 buf old ∗ F))
    (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rbp.toBitVec.toNat = e0) (hrsi : s.regs.rbx.toBitVec = buf)
    (hrdx : s.regs.rdx.toBitVec.toNat = kk) (hk1 : 1 ≤ kk) (hk : Red.numArgsS σ.store e0 0 = some kk)
    (hold : old.length = kk) (hbuf : buf.toNat + 4 * kk ≤ 2 ^ 64) (hwr : WrOK buf (4 * kk))
    (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (s' : MachineData) (args : List Handle), Red.appArgsAccS σ.store e0 [] = some args →
      wpS rest (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T)
        (ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx.fillOut s s')
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec
          (ConLecheX86.Prove.Store.pointsToWords32 buf (args.map (BitVec.ofNat 32)) ∗ F)))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  let fa : FillArgs := { st := σ.store, img := x.img, e := e0, buf := buf, k := kk, old := old }
  refine ConLecheX86.Hand.Prove.F5.InlineLoops.BpBx.fill_exit hb he fa
    (((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗
      ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
      ConLecheX86.Prove.Store.HotCellsApp2 y.S x.img.tapp ∗
      ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
      ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
      V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗
      ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗ V.keptCells y.S y.B x.kept ∗
      KnotWords y.S y.lim φ y.e ∗ xc ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ F)
    hrdi hrdx hrsi hk1 hk hrep.1 hold hbuf ?_ hwr ?_ ?_
  ·
    show RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
    rw [h15]
    exact RdOK.of_wr hacc.1.2.1
  ·
    intro m hm
    refine SepProp.Satisfies.mono (SepProp.entails_trans hmem ?_) hm
    simp only [fa, h15, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    xent
  ·
    intro s' args hargs _
    refine wpS_conseq (fun mm hmm => SepProp.Satisfies.mono ?_ hmm) (hret s' args hargs)
    simp only [fa, h15, KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    xent

end ConLecheX86.F2.Prove.F7.FillBpBx

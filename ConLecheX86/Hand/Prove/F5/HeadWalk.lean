import ConLecheX86.F2.Prove.F5.Spine2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F5.Spine

namespace ConLecheX86.Hand.Prove.F5.HeadWalk

/-! ## A. The counted walk -/

def walkcBlk (SL ONE : String) : Program := ⸨prog|
❰SL❱:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne ❰ONE❱
  movl 4(%r15,%rdx,4), %edx
  addq $2, %r9
  cmpb $5, 0(%r15,%rdx,4)
  je ❰SL❱⸩

/-- The odd exit of the counted walk: one argument more, to `K`. -/
def oneBlk (ONE K : String) : Program := ⸨prog|
❰ONE❱:
  addq $1, %r9
  jmp ❰(RelRegOrMem.rel (.sub (.label K) .after_current_instruction))❱⸩

/-- The odd exit's jump is the parser's reading of `jmp K` for a label `K`. -/
example : oneBlk "a" "b" = ⸨prog|
a:
  addq $1, %r9
  jmp b⸩ := rfl

/-- What the counted walk does not write: every general register but `rdx` and `r9`, the vector registers, `df`
and `Kept`, as in `t0`. -/
def KeptW9 (t0 s : MachineData) : Prop :=
  s.regs.rax = t0.regs.rax ∧ s.regs.rbx = t0.regs.rbx ∧ s.regs.rcx = t0.regs.rcx ∧ s.regs.rbp = t0.regs.rbp ∧
    s.regs.rsp = t0.regs.rsp ∧ s.regs.rsi = t0.regs.rsi ∧ s.regs.rdi = t0.regs.rdi ∧ s.regs.r8 = t0.regs.r8 ∧
    s.regs.r10 = t0.regs.r10 ∧ s.regs.r11 = t0.regs.r11 ∧ s.regs.r12 = t0.regs.r12 ∧
    s.regs.r13 = t0.regs.r13 ∧ s.regs.r14 = t0.regs.r14 ∧ s.regs.r15 = t0.regs.r15 ∧ s.zmms = t0.zmms ∧
    s.df = t0.df ∧ Kept t0 s

/-- The one cut of the loop: the current node `cur` (an APP node), the count `n`. -/
inductive WCut | loop (cur n : Nat)

variable [XHost]

def wcCuts (SL : String) (x : SpArgs) (F : SepProp) (t0 : MachineData) : Cuts WCut where
  lab _ := SL
  pre
    | .loop cur n => fun s => KeptW9 t0 s ∧ s.regs.rdx.toBitVec.toNat = cur ∧ s.regs.r9.toBitVec.toNat = n ∧
        Red.numArgsS x.st x.e 0 = Red.numArgsS x.st cur n ∧ Red.appFnS x.st x.e = Red.appFnS x.st cur ∧
        (∃ f a, x.st.viewE? cur = some (.app f a)) ∧ n + cur ≤ x.e ∧ StoreImgOK2 x.st x.img ∧
        RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
  mem
    | .loop _ _ => fun s => SepProp.Satisfies ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F)
  meas
    | .loop cur _ => fun _ => cur

/-- Where the loop ends: the head in `rdx`, and either the fall-through of the block at `k` with the count in
`r9`, or the jump to `ONE` with one argument less in `r9`. -/
def wcPost (SL ONE : String) (k : Nat) (x : SpArgs) (F : SepProp) (t0 : MachineData) (st : MachineState) :
    Prop :=
  KeptW9 t0 st.data ∧
    SepProp.Satisfies ((X86WP.Heap.pointsToWords32 t0.regs.r15.toBitVec x.img.us) ∗ F) st.data.dmem ∧
    ∃ kk h : Nat, Red.numArgsS x.st x.e 0 = some kk ∧ Red.appFnS x.st x.e = some h ∧ (x.st.viewE? h).isSome ∧
      st.data.regs.rdx.toBitVec.toNat = h ∧ kk ≤ x.e ∧
      ((st.pc = Host.addrOf (k + (walkcBlk SL ONE).length) ∧ st.data.regs.r9.toBitVec.toNat = kk) ∨
        (st.pc = Kraken.Labels.label! ONE ∧ st.data.regs.r9.toBitVec.toNat + 1 = kk))

/-- The end of the block, a fall-through: `post` there. -/
theorem walk_end {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {n e : Nat}
    {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → post ⟨{ s with dmem := m }, Host.addrOf e⟩) :
    wpS [] (fun s' => Runs (Host.addrOf e) s' (C.Tgt post n)) E s M :=
  wpS_nil fun m hm => Runs.done (Or.inl (h m hm))

set_option maxHeartbeats 1000000 in
/-- **The region of the loop's cut**. -/
theorem wc_loop {SL ONE : String} {k : Nat} (hk : XInfixAt (walkcBlk SL ONE) k) (x : SpArgs) (F : SepProp)
    (t0 : MachineData) (cur n : Nat) (he32 : @LT.lt Nat _ x.e (2 ^ 32)) :
    (wcCuts SL x F t0).Region (wcPost SL ONE k x F t0) (.loop cur n) := by
  xenter hk
  obtain ⟨hK, hdx, h9, hnum, hfn, ⟨f, a, hv⟩, hbd, hok, hacc⟩ := hpre
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := live_facts hok hvf
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hu1' : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  xrun hk
  have hfv : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      x.img.us.length := by omega
  xrun hk
  ·
    have hb : (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := not_app_of_tag htagf hb
    xend
    refine ⟨hK, ?_, n + 1, f, ?_, ?_, hlf, hfv, by omega, Or.inr ⟨rfl, ?_⟩⟩
    · rw [← hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm
    · rw [hnum, numArgsS_app hv hf, numArgsS_other hvf hna]
    · rw [hfn, appFnS_app hv hf, appFnS_other hvf hna]
    · show s.regs.r9.toBitVec.toNat + 1 = n + 1
      rw [h9]
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact unit_zext (by omega)
    have hb2 : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        x.img.us.length := by omega
    xrun hk
    ·
      have hb' : BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := app_of_tag htagf' hb'
      xcut (.loop f' (n + 1 + 1))
      · refine ⟨hK, hf'v, ?_, ?_, ?_, ⟨f'', a'', hvf'⟩, by omega, hok, hacc⟩
        · show (s.regs.r9.toBitVec + 2#64).toNat = n + 1 + 1
          rw [BitVec.toNat_add, h9, BitVec.toNat_ofNat]
          omega
        · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf']
        · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf']
      · xsep hm
      · show f' < cur
        exact Nat.lt_trans hf' hf
    ·
      have hb' : (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := not_app_of_tag htagf' hb'
      refine walk_end (fun m hm => ⟨hK, ?_, n + 1 + 1, f', ?_, ?_, hlf', hf'v, by omega, Or.inl ⟨rfl, ?_⟩⟩)
      · rw [← hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm
      · rw [hnum, numArgsS_app hv hf, numArgsS_app hvf hf', numArgsS_other hvf' hna]
      · rw [hfn, appFnS_app hv hf, appFnS_app hvf hf', appFnS_other hvf' hna]
      · show (s.regs.r9.toBitVec + 2#64).toNat = n + 1 + 1
        rw [BitVec.toNat_add, h9, BitVec.toNat_ofNat]
        omega

/-! ## B. The walk to the head, without the count -/

omit [XHost] in
/-- The walk to the head under the label `L`. -/
def walkBlk (L : String) : Program := ⸨prog|
❰L❱:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  je ❰L❱⸩

omit [XHost] in
/-- The tag test before the walk: an APP node goes into the walk, every other node is its own head (`H`). -/
def testBlk (H : String) : Program := ⸨prog|
  cmpb $5, 0(%r15,%rdx,4)
  jne ❰H❱⸩

/-- What the walk does not write: every general register but `rdx`, the vector registers, `df` and `Kept`, as in
`t0`. -/
def KeptD (t0 s : MachineData) : Prop :=
  s.regs.rax = t0.regs.rax ∧ s.regs.rbx = t0.regs.rbx ∧ s.regs.rcx = t0.regs.rcx ∧ s.regs.rbp = t0.regs.rbp ∧
    s.regs.rsp = t0.regs.rsp ∧ s.regs.rsi = t0.regs.rsi ∧ s.regs.rdi = t0.regs.rdi ∧ s.regs.r8 = t0.regs.r8 ∧
    s.regs.r9 = t0.regs.r9 ∧ s.regs.r10 = t0.regs.r10 ∧ s.regs.r11 = t0.regs.r11 ∧ s.regs.r12 = t0.regs.r12 ∧
    s.regs.r13 = t0.regs.r13 ∧ s.regs.r14 = t0.regs.r14 ∧ s.regs.r15 = t0.regs.r15 ∧ s.zmms = t0.zmms ∧
    s.df = t0.df ∧ Kept t0 s

/-- The one cut of the walk: the current node `cur` (an APP node). -/
inductive HCut | loop (cur : Nat)

/-- The cut table of the walk. -/
def wCuts (L : String) (x : SpArgs) (F : SepProp) (t0 : MachineData) : Cuts HCut where
  lab _ := L
  pre
    | .loop cur => fun s => KeptD t0 s ∧ s.regs.rdx.toBitVec.toNat = cur ∧
        Red.appFnS x.st x.e = Red.appFnS x.st cur ∧ (∃ f a, x.st.viewE? cur = some (.app f a)) ∧ cur ≤ x.e ∧
        StoreImgOK2 x.st x.img ∧ RdOK s.regs.r15.toBitVec (4 * x.img.us.length)
  mem
    | .loop _ => fun s => SepProp.Satisfies ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F)
  meas
    | .loop cur => fun _ => cur

/-- Where the walk ends: the fall-through of the block at `k`, the head in `rdx`. -/
def wPost (L : String) (k : Nat) (x : SpArgs) (F : SepProp) (t0 : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + (walkBlk L).length) ∧ KeptD t0 st.data ∧
    SepProp.Satisfies ((X86WP.Heap.pointsToWords32 t0.regs.r15.toBitVec x.img.us) ∗ F) st.data.dmem ∧
    ∃ h : Nat, Red.appFnS x.st x.e = some h ∧ (x.st.viewE? h).isSome ∧ st.data.regs.rdx.toBitVec.toNat = h

set_option maxHeartbeats 1000000 in
/-- **The region of the walk's cut.** -/
theorem w_loop {L : String} {k : Nat} (hk : XInfixAt (walkBlk L) k) (x : SpArgs) (F : SepProp)
    (t0 : MachineData) (cur : Nat) :
    (wCuts L x F t0).Region (wPost L k x F t0) (.loop cur) := by
  xenter hk
  obtain ⟨hK, hdx, hfn, ⟨f, a, hv⟩, hbd, hok, hacc⟩ := hpre
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := live_facts hok hvf
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hu1' : x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  xrun hk
  have hfv : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat <
      x.img.us.length := by omega
  xrun hk
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := app_of_tag htagf hb
    xcut (.loop f)
    · exact ⟨hK, hfv, by rw [hfn, appFnS_app hv hf], ⟨f', a', hvf⟩, by omega, hok, hacc⟩
    · xsep hm
    · show f < cur
      exact hf
  ·
    have hb : (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := not_app_of_tag htagf hb
    refine walk_end (fun m hm => ⟨rfl, hK, ?_, f, ?_, hlf, hfv⟩)
    · rw [← hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hm
    · rw [hfn, appFnS_app hv hf, appFnS_other hvf hna]

/-- **The walk from its first round.** -/
theorem walk_runs {L : String} {k : Nat} (hk : XInfixAt (walkBlk L) k) (x : SpArgs) (F : SepProp)
    (t0 : MachineData) {s : MachineData} (hK : KeptD t0 s) {cur : Nat}
    (hdx : s.regs.rdx.toBitVec.toNat = cur) (hfn : Red.appFnS x.st x.e = Red.appFnS x.st cur)
    (hcur : ∃ f a, x.st.viewE? cur = some (.app f a)) (hbd : cur ≤ x.e) (hok : StoreImgOK2 x.st x.img)
    (hacc : RdOK s.regs.r15.toBitVec (4 * x.img.us.length))
    (hm : SepProp.Satisfies ((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ F) s.dmem) :
    Runs (Kraken.Labels.label! L) s (wPost L k x F t0) :=
  (wCuts L x F t0).runs_label (fun | .loop cur => w_loop hk x F t0 cur) (.loop cur) rfl
    ⟨hK, hdx, hfn, hcur, hbd, hok, hacc⟩ hm

omit [XHost] in
theorem keptD_refl (s : MachineData) (m : DataMem) : KeptD s { s with dmem := m } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Kept.intro⟩

/-- The state after the walk: the registers of `s` but `rdx`, the flags and the memory of the walk's end state
`s'`. -/
def walkOutD (s s' : MachineData) : MachineData :=
  { regs := { s.regs with rdx := s'.regs.rdx }
    zmms := s.zmms
    status := s'.status
    df := s.df
    dmem := s'.dmem }

omit [XHost] in
theorem walkOutD_with {s s' : MachineData} (hK : KeptD s s') (m : DataMem) :
    { walkOutD s s' with dmem := m } = { s' with dmem := m } := by
  obtain ⟨hax, hbx, hcx, hbp, hsp, hsi, hdi, h8, h9, h10, h11, h12, h13, h14, h15, hz, hdf, -⟩ := hK
  cases s' with
  | mk regs zmms status df dmem =>
    cases regs
    simp only at hax hbx hcx hbp hsp hsi hdi h8 h9 h10 h11 h12 h13 h14 h15 hz hdf
    simp only [walkOutD, hax, hbx, hcx, hbp, hsp, hsi, hdi, h8, h9, h10, h11, h12, h13, h14, h15, hz, hdf]

/-- The caller's block after the walk, entered from any end state `s'` of the walk. -/
theorem walk_contD {bH : Program} {kb e : Nat} (hbH : XInfixAt bH kb) (he : kb + bH.length = e)
    {T : MachineState → Prop} {s s' : MachineData} {P : SepProp} (hK : KeptD s s')
    (hw : wpS bH (fun s'' => Runs (Host.addrOf e) s'' T) (fun a s'' => Runs a s'' T) (walkOutD s s')
      (SepProp.Satisfies P)) :
    ∀ m, SepProp.Satisfies P m → Runs (Host.addrOf kb) { s' with dmem := m } T := by
  intro m hm
  have hr := runs_of_wpS_cont (post := T) hbH hm (by rw [he]; exact hw)
  rw [walkOutD_with hK] at hr
  exact hr

end ConLecheX86.Hand.Prove.F5.HeadWalk

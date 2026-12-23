import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.KCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.SpineWalk

/-- The loop with the count in `c`: from `L` to its back jump. -/
def walkCode (L L1 : String) (c : Reg64) : Program := ⸨prog|
❰L❱:
  movl 4(%r15,%rdx,4), %edx
  cmpb $5, 0(%r15,%rdx,4)
  jne ❰L1❱
  movl 4(%r15,%rdx,4), %edx
  addq $2, %❰Reg.low c .W64❱
  cmpb $5, 0(%r15,%rdx,4)
  je ❰L❱⸩

/-- The end label `K` the loop falls through to. -/
def endCode (K : String) : Program := ⸨prog|
❰K❱:⸩

/-- The loop and the end label, as they sit in the caller's text. -/
def walkK (L L1 K : String) (c : Reg64) : Program := walkCode L L1 c ++ endCode K

/-- The odd exit: one more argument, then the end. -/
def oneCode (L1 K : String) (c : Reg64) : Program := ⸨prog|
❰L1❱:
  addq $1, %❰Reg.low c .W64❱
  jmp ❰RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label K) .after_current_instruction)❱⸩

variable [XHost]

/-- The end of the walk: at `K`, `rdx` = `h`, `c` = `k`, some status flags, a memory that `M` admits, every other
register, `df` and the vector registers as in `s`. -/
def WalkEnd (K : String) (c : Reg64) (M : SepProp) (s : MachineData) (k h : Nat) (st : MachineState) : Prop :=
  ∃ (fl : StatusFlags) (x y : BitVec 64) (m : DataMem), x.toNat = h ∧ y.toNat = k ∧ m ⊨ M ∧
    st = ⟨{ s with regs := (s.regs.set64 .rdx x).set64 c y, status := fl, dmem := m }, Kraken.Labels.label! K⟩

/-- What the walk from `cur` with `n` arguments counted gives: the count and the head `spine_len` returns. -/
def WalkOut (st : Store) (K : String) (c : Reg64) (M : SepProp) (s : MachineData) (cur n : Nat)
    (t : MachineState) : Prop :=
  ∃ k h v, Red.numArgsS st cur n = some k ∧ Red.appFnS st cur = some h ∧ st.viewE? h = some v ∧
    (∀ f a, v ≠ .app f a) ∧ WalkEnd K c M s k h t

/-- An exit whose runs reach `T` is an exit whose runs reach anything `T` implies. -/
theorem exitS_mono {T T' : MachineState → Prop} {a : Int64} {s : MachineData} {M : DataMem → Prop}
    (h : ExitS (fun a s' => Runs a s' T) a s M) (hT : ∀ t, T t → T' t) :
    ExitS (fun a s' => Runs a s' T') a s M := fun m hm => Runs.mono (h m hm) hT

/-- **The odd exit**: `c` one more, then `K`. -/
theorem one_runs {L1 K : String} {c : Reg64} {k1 : Nat} (hk1 : XInfixAt (oneCode L1 K c) k1)
    (hc : c = .rax ∨ c = .r9 ∨ c = .r12 ∨ c = .r13) (M : SepProp) (T : MachineState → Prop) (s : MachineData)
    (hT : ∀ (m' : DataMem), m' ⊨ M →
      T ⟨{ s with
             regs := s.regs.set64 c (s.regs.get64 c + BitVec.ofNat 64 1)
             status := Flags.add (BitVec.ofNat 64 1) (s.regs.get64 c)
             dmem := m' }, Kraken.Labels.label! K⟩) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L1) s (SepProp.Satisfies M) := by
  intro d hm
  rcases hc with rfl | rfl | rfl | rfl <;>
  · xgoto hk1 hm
    xrun hk1 stops [K]
    exact fun m' hm' => Runs.done (hT m' hm')

set_option maxHeartbeats 4000000 in
/-- **The walk with the count in `c`**: from `L`, `rdx` an application node `cur` of the store, `c` = `n`; every run
reaches `K` with the count and the head `spine_len` gives for `cur` from `n`. -/
theorem walk_runs {L L1 K : String} {c : Reg64} {k k1 : Nat}
    (hk : XInfixAt (walkK L L1 K c) k) (hk1 : XInfixAt (oneCode L1 K c) k1)
    (hc : c = .rax ∨ c = .r9 ∨ c = .r12 ∨ c = .r13)
    {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (F : SepProp) (s : MachineData) (hB : RdOK s.regs.r15.toBitVec (4 * img.us.length))
    (cur n : Nat) (hdx : s.regs.rdx.toBitVec.toNat = cur) (hcx : (s.regs.get64 c).toNat = n)
    (hcv : ∃ a b, st.viewE? cur = some (.app a b)) (hbd : n + cur < 2 ^ 64) :
    ExitS (fun a s' => Runs a s' (WalkOut st K c (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F) s cur n))
      (Kraken.Labels.label! L) s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F)) := by
  rcases hc with rfl | rfl | rfl | rfl <;>
  · induction cur using Nat.strongRecOn generalizing n s with
    | _ cur ih =>
    obtain ⟨fc, ac, hv⟩ := hcv
    obtain ⟨-, ⟨hu1, -⟩, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
    obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
    obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
    obtain ⟨htagf, hflf, -, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
    have hu1' : img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 fc := hu1
    have hdx' : s.regs.rdx.toBitVec.toNat + 1 < img.us.length := by omega
    intro d hm
    xgoto hk hm
    xrun hk stops [K, L1]
    have hfv : (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = fc := by
      rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb1 : (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
        img.us.length := by omega
    xrun hk stops [K, L1]
    ·
      have hb : (BitVec.setWidth 8 (img.us.getD
          (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
          false := by
        assumption
      rw [hfv] at hb
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
      refine one_runs hk1 (by decide) _ _ _ (fun m' hm' => ?_)
      refine ⟨n + 1, fc, vf, ?_, ?_, hvf, hna, ?_⟩
      · rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna]
      · rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
      · refine ⟨_, _, _, m', hfv, ?_, hm', rfl⟩
        simp only [Reg64s.get64, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at hcx ⊢
        omega
    ·
      have hb : BitVec.setWidth 8 (img.us.getD
          (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hfv] at hb
      obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
      obtain ⟨hw1, -⟩ := hflf
      have hw1' : img.us.getD (fc + 1) 0#32 = BitVec.ofNat 32 f' := hw1
      obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
      obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
      obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
      have hf'v : (BitVec.setWidth 64 (img.us.getD
          ((BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
        rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
      have hb2 : (BitVec.setWidth 64 (img.us.getD
          ((BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
          img.us.length := by omega
      xrun hk stops [K, L1, L]
      ·
        have hb' : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD
            ((BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
              0#32)).toNat 0#32) = 5#8 := by
          assumption
        rw [hf'v] at hb'
        have hvf'2 : ∃ f'' a'', st.viewE? f' = some (.app f'' a'') := by
          obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
          exact ⟨f'', a'', hvf'⟩
        refine exitS_mono (ih f' (Nat.lt_trans hf' hf) _ (by exact hB) (n + 1 + 1) (by exact hf'v) hvf'2 (by omega) ?_) ?_
        · simp only [Reg64s.get64, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at hcx ⊢
          omega
        · rintro t ⟨kk, hh, v, hnum, hfn, hvv, hna, fl, x, y, m', hx, hy, hm', rfl⟩
          refine ⟨kk, hh, v, ?_, ?_, hvv, hna, fl, x, y, m', hx, hy, hm', rfl⟩
          · rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
              ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', hnum]
          · rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf,
              ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf', hfn]
      ·
        have hb' : (BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD
            ((BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
              0#32)).toNat 0#32) == 5#8) = false := by
          assumption
        rw [hf'v] at hb'
        have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
        refine exit_runs (fun m' hm' => Runs.done ?_)
        refine ⟨n + 1 + 1, f', vf', ?_, ?_, hvf', hna, _, _, _, m', hf'v, ?_, hm', rfl⟩
        · rw [ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna]
        · rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
        · simp only [Reg64s.get64, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at hcx ⊢
          omega

/-- The loop and its end label inside the caller's text, where the end label's block follows the loop's. -/
theorem walkK_of {L L1 K : String} {c : Reg64} {rest : Program} {k : Nat}
    (h : XInfixAt (walkCode L L1 c ++ (endCode K ++ rest)) k) : XInfixAt (walkK L L1 K c) k := by
  rw [← List.append_assoc] at h
  exact XInfixAt.append_left h

/-! ## The walk with no count -/

/-- The loop with no count, the node in `h`: from `L` to its back jump. -/
def headCode (L : String) (h : Reg64) : Program := ⸨prog|
❰L❱:
  movl 4(%r15,%❰h❱,4), %❰Reg.low h .W32❱
  cmpb $5, 0(%r15,%❰h❱,4)
  je ❰L❱⸩

/-- The loop with no count and the end label, as they sit in the caller's text. -/
def headK (L K : String) (h : Reg64) : Program := headCode L h ++ endCode K

theorem headK_of {L K : String} {h : Reg64} {rest : Program} {k : Nat}
    (hk : XInfixAt (headCode L h ++ (endCode K ++ rest)) k) : XInfixAt (headK L K h) k := by
  rw [← List.append_assoc] at hk
  exact XInfixAt.append_left hk

/-- The end of the walk with no count: at `K`, `h` = `hd`, some status flags, a memory that `M` admits. -/
def HeadEnd (st : Store) (K : String) (h : Reg64) (M : SepProp) (s : MachineData) (cur : Nat) (t : MachineState) :
    Prop :=
  ∃ hd v, Red.appFnS st cur = some hd ∧ st.viewE? hd = some v ∧ (∀ f a, v ≠ .app f a) ∧
    ∃ (fl : StatusFlags) (x : BitVec 64) (m : DataMem), x.toNat = hd ∧ m ⊨ M ∧
      t = ⟨{ s with regs := s.regs.set64 h x, status := fl, dmem := m }, Kraken.Labels.label! K⟩

set_option maxHeartbeats 4000000 in
/-- The walk with no count, the node in `rdx`. -/
theorem head_runs_rdx {L K : String} {k : Nat} (hk : XInfixAt (headK L K .rdx) k)
    {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (F : SepProp) (s : MachineData) (hB : RdOK s.regs.r15.toBitVec (4 * img.us.length))
    (cur : Nat) (hdx : s.regs.rdx.toBitVec.toNat = cur) (hcv : ∃ a b, st.viewE? cur = some (.app a b)) :
    ExitS (fun a s' => Runs a s' (HeadEnd st K .rdx (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F) s cur))
      (Kraken.Labels.label! L) s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F)) := by
  induction cur using Nat.strongRecOn generalizing s with
  | _ cur ih =>
  obtain ⟨fc, ac, hv⟩ := hcv
  obtain ⟨-, ⟨hu1, -⟩, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, -, -, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hu1' : img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 fc := hu1
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < img.us.length := by omega
  intro d hm
  xgoto hk hm
  xrun hk stops [K, L]
  have hfv : (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = fc := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat < img.us.length := by
    omega
  xrun hk stops [K, L]
  ·
    have hb : BitVec.setWidth 8 (img.us.getD
        (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    have hvf2 : ∃ f' a', st.viewE? fc = some (.app f' a') := by
      obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
      exact ⟨f', a', hvf⟩
    refine exitS_mono (ih fc hf _ (by exact hB) (by exact hfv) hvf2) ?_
    rintro t ⟨hd, v, hfn, hvv, hna, fl, x, m', hx, hm', rfl⟩
    exact ⟨hd, v, by rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, hfn], hvv, hna, fl, x, m', hx, hm', rfl⟩
  ·
    have hb : (BitVec.setWidth 8 (img.us.getD
        (BitVec.setWidth 64 (img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) = false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    refine exit_runs (fun m' hm' => Runs.done ?_)
    refine ⟨fc, vf, ?_, hvf, hna, _, _, m', hfv, hm', rfl⟩
    rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]

set_option maxHeartbeats 4000000 in
/-- The walk with no count, the node in `rdi`. -/
theorem head_runs_rdi {L K : String} {k : Nat} (hk : XInfixAt (headK L K .rdi) k)
    {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (F : SepProp) (s : MachineData) (hB : RdOK s.regs.r15.toBitVec (4 * img.us.length))
    (cur : Nat) (hdx : s.regs.rdi.toBitVec.toNat = cur) (hcv : ∃ a b, st.viewE? cur = some (.app a b)) :
    ExitS (fun a s' => Runs a s' (HeadEnd st K .rdi (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F) s cur))
      (Kraken.Labels.label! L) s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F)) := by
  induction cur using Nat.strongRecOn generalizing s with
  | _ cur ih =>
  obtain ⟨fc, ac, hv⟩ := hcv
  obtain ⟨-, ⟨hu1, -⟩, -, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, -, -, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hu1' : img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 fc := hu1
  have hdx' : s.regs.rdi.toBitVec.toNat + 1 < img.us.length := by omega
  intro d hm
  xgoto hk hm
  xrun hk stops [K, L]
  have hfv : (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = fc := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat < img.us.length := by
    omega
  xrun hk stops [K, L]
  ·
    have hb : BitVec.setWidth 8 (img.us.getD
        (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    have hvf2 : ∃ f' a', st.viewE? fc = some (.app f' a') := by
      obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
      exact ⟨f', a', hvf⟩
    refine exitS_mono (ih fc hf _ (by exact hB) (by exact hfv) hvf2) ?_
    rintro t ⟨hd, v, hfn, hvv, hna, fl, x, m', hx, hm', rfl⟩
    exact ⟨hd, v, by rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, hfn], hvv, hna, fl, x, m', hx, hm', rfl⟩
  ·
    have hb : (BitVec.setWidth 8 (img.us.getD
        (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) = false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    refine exit_runs (fun m' hm' => Runs.done ?_)
    refine ⟨fc, vf, ?_, hvf, hna, _, _, m', hfv, hm', rfl⟩
    rw [ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]

/-- **The walk with no count**: from `L`, `h` an application node `cur`; every run reaches `K` with `h` = the head of
`cur`'s spine. -/
theorem head_runs {L K : String} {h : Reg64} {k : Nat} (hk : XInfixAt (headK L K h) k)
    (hh : h = .rdx ∨ h = .rdi)
    {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (F : SepProp) (s : MachineData) (hB : RdOK s.regs.r15.toBitVec (4 * img.us.length))
    (cur : Nat) (hdx : (s.regs.get64 h).toNat = cur) (hcv : ∃ a b, st.viewE? cur = some (.app a b)) :
    ExitS (fun a s' => Runs a s' (HeadEnd st K h (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F) s cur))
      (Kraken.Labels.label! L) s (SepProp.Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us ∗ F)) := by
  rcases hh with rfl | rfl
  · exact head_runs_rdx hk hok F s hB cur hdx hcv
  · exact head_runs_rdi hk hok F s hB cur hdx hcv

section Knot

variable (V : KView)

/-- The cells of the knot form at a call (`KAt`) without the arena's units. -/
def KAtRest {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    SepProp :=
  ((y.S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((y.S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((y.S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    ConLecheX86.Prove.Store.HotCellsApp2 y.S x.img.tapp ∗
    ConLecheX86.Prove.Store.HotCellsLam2 y.S x.img.tlam ∗
    ConLecheX86.Prove.Store.HotCellsPi2 y.S x.img.tpi ∗
    V.T.cells y.S x.tv ∗ V.envCells y.S y.B x.env ∗ ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) x.hs ∗
    V.keptCells y.S y.B x.kept ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim φ y.e ∗ xc ∗
    memRegion y.lo (r.toNat - y.lo.toNat) ∗ F

omit [XHost] in
theorem kat_split {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    KAt V y x φ xc r F ⊢ X86WP.Heap.pointsToWords32 y.B x.img.us ∗ KAtRest V y x φ xc r F := by
  simp only [KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, KAtRest]
  xent

omit [XHost] in
theorem kat_join {β : Type} (y : KArgs V β) (x : KImg V) (φ : Nat) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    X86WP.Heap.pointsToWords32 y.B x.img.us ∗ KAtRest V y x φ xc r F ⊢ KAt V y x φ xc r F := by
  simp only [KAt, KCells, ConLecheX86.Prove.Store.StoreCells2, KAtRest]
  xent

theorem walk_knot {L L1 K : String} {c : Reg64} {k k1 : Nat}
    (hk : XInfixAt (walkK L L1 K c) k) (hk1 : XInfixAt (oneCode L1 K c) k1)
    (hc : c = .rax ∨ c = .r9 ∨ c = .r12 ∨ c = .r13)
    {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F P : SepProp) (e : Handle)
    (s : MachineData) (T : MachineState → Prop)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdx : s.regs.rdx.toBitVec.toNat = e) (hc0 : (s.regs.get64 c).toNat = 0)
    (he : ∃ a b, σ.store.viewE? e = some (.app a b)) (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (fl : StatusFlags) (vh vk : BitVec 64) (kk hh : Nat),
      Red.numArgsS σ.store e 0 = some kk → Red.appFnS σ.store e = some hh → (σ.store.viewE? hh).isSome →
      vh.toNat = hh → vk.toNat = kk →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! K)
        { s with regs := (s.regs.set64 .rdx vh).set64 c vk, status := fl }
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  intro m hm
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hm' : m ⊨ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗
      KAtRest V y x φ xc s.regs.rsp.toBitVec F) := by
    rw [h15]; exact SepProp.Satisfies.mono (SepProp.entails_trans hmem (kat_split V y x φ xc _ F)) hm
  have he64 : 0 + e < 2 ^ 64 := by
    have h := s.regs.rdx.toBitVec.isLt
    rw [hrdx] at h
    exact (Nat.zero_add e).symm ▸ h
  refine runs_trans (walk_runs hk hk1 hc hrep.1 _ s hB e 0 hrdx hc0 he he64 m hm') ?_
  rintro t ⟨kk, hh, v, hnum, hfn, hv, -, fl, vh, vk, m', hx, hy, hm'', rfl⟩
  refine hret fl vh vk kk hh hnum hfn (by rw [hv]; rfl) hx hy m' ?_
  rw [h15] at hm''
  exact SepProp.Satisfies.mono (kat_join V y x φ xc _ F) hm''

theorem head_knot {L K : String} {h : Reg64} {k : Nat} (hk : XInfixAt (headK L K h) k) (hh : h = .rdx ∨ h = .rdi)
    {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F P : SepProp) (e : Handle)
    (s : MachineData) (T : MachineState → Prop)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdx : (s.regs.get64 h).toNat = e)
    (he : ∃ a b, σ.store.viewE? e = some (.app a b)) (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (fl : StatusFlags) (vh : BitVec 64) (hd : Handle) (v : _),
      Red.appFnS σ.store e = some hd → σ.store.viewE? hd = some v → (∀ f a, v ≠ .app f a) → vh.toNat = hd →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! K) { s with regs := s.regs.set64 h vh, status := fl }
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  intro m hm
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hm' : m ⊨ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗
      KAtRest V y x φ xc s.regs.rsp.toBitVec F) := by
    rw [h15]; exact SepProp.Satisfies.mono (SepProp.entails_trans hmem (kat_split V y x φ xc _ F)) hm
  refine runs_trans (head_runs hk hh hrep.1 _ s hB e hrdx he m hm') ?_
  rintro t ⟨hd, v, hfn, hv, hna, fl, vh, m', hx, hm'', rfl⟩
  refine hret fl vh hd v hfn hv hna hx m' ?_
  rw [h15] at hm''
  exact SepProp.Satisfies.mono (kat_join V y x φ xc _ F) hm''

end Knot

end ConLecheX86.F2.Prove.F7.SpineWalk

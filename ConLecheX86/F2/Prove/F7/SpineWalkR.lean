import ConLecheX86.F2.Prove.F7.SpineWalk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.SpineWalk.InDi
open ConLecheX86.F2.Prove.F7.SpineWalk (endCode oneCode exitS_mono one_runs KAtRest kat_split kat_join)

/-- The loop with the count in `c`: from `L` to its back jump. -/
def walkCode (L L1 : String) (c : Reg64) : Program := ⸨prog|
❰L❱:
  movl 4(%r15,%rdi,4), %edi
  cmpb $5, (%r15,%rdi,4)
  jne ❰L1❱
  movl 4(%r15,%rdi,4), %edi
  addq $2, %❰Reg.low c .W64❱
  cmpb $5, (%r15,%rdi,4)
  je ❰L❱⸩

/-- The loop and the end label, as they sit in the caller's text. -/
def walkK (L L1 K : String) (c : Reg64) : Program := walkCode L L1 c ++ endCode K

variable [XHost]

/-- The end of the walk: at `K`, `rdi` = `h`, `c` = `k`, some status flags, a memory that `M` admits, every other
register, `df` and the vector registers as in `s`. -/
def WalkEnd (K : String) (c : Reg64) (M : SepProp) (s : MachineData) (k h : Nat) (st : MachineState) : Prop :=
  ∃ (fl : StatusFlags) (x y : BitVec 64) (m : DataMem), x.toNat = h ∧ y.toNat = k ∧ m ⊨ M ∧
    st = ⟨{ s with regs := (s.regs.set64 .rdi x).set64 c y, status := fl, dmem := m }, Kraken.Labels.label! K⟩

/-- What the walk from `cur` with `n` arguments counted gives: the count and the head `spine_len` returns. -/
def WalkOut (st : Store) (K : String) (c : Reg64) (M : SepProp) (s : MachineData) (cur n : Nat)
    (t : MachineState) : Prop :=
  ∃ k h v, Red.numArgsS st cur n = some k ∧ Red.appFnS st cur = some h ∧ st.viewE? h = some v ∧
    (∀ f a, v ≠ .app f a) ∧ WalkEnd K c M s k h t

set_option maxHeartbeats 4000000 in
/-- **The walk with the count in `c`**: from `L`, `rdi` an application node `cur` of the store, `c` = `n`; every run
reaches `K` with the count and the head `spine_len` gives for `cur` from `n`. -/
theorem walk_runs {L L1 K : String} {c : Reg64} {k k1 : Nat}
    (hk : XInfixAt (walkK L L1 K c) k) (hk1 : XInfixAt (oneCode L1 K c) k1)
    (hc : c = .rax ∨ c = .r9 ∨ c = .r12 ∨ c = .r13)
    {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (F : SepProp) (s : MachineData) (hB : RdOK s.regs.r15.toBitVec (4 * img.us.length))
    (cur n : Nat) (hdx : s.regs.rdi.toBitVec.toNat = cur) (hcx : (s.regs.get64 c).toNat = n)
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
    have hdx' : s.regs.rdi.toBitVec.toNat + 1 < img.us.length := by omega
    intro d hm
    xgoto hk hm
    xrun hk stops [K, L1]
    have hfv : (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = fc := by
      rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb1 : (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat + 1 <
        img.us.length := by omega
    xrun hk stops [K, L1]
    ·
      have hb : (BitVec.setWidth 8 (img.us.getD
          (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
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
          (BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hfv] at hb
      obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
      obtain ⟨hw1, -⟩ := hflf
      have hw1' : img.us.getD (fc + 1) 0#32 = BitVec.ofNat 32 f' := hw1
      obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
      obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
      obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
      have hf'v : (BitVec.setWidth 64 (img.us.getD
          ((BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
        rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
      have hb2 : (BitVec.setWidth 64 (img.us.getD
          ((BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
          img.us.length := by omega
      xrun hk stops [K, L1, L]
      ·
        have hb' : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD
            ((BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat + 1)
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
            ((BitVec.setWidth 64 (img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat + 1)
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

section Knot
variable (V : KView)

theorem walk_knot {L L1 K : String} {c : Reg64} {k k1 : Nat}
    (hk : XInfixAt (walkK L L1 K c) k) (hk1 : XInfixAt (oneCode L1 K c) k1)
    (hc : c = .rax ∨ c = .r9 ∨ c = .r12 ∨ c = .r13)
    {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F P : SepProp) (e : Handle)
    (s : MachineData) (T : MachineState → Prop)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F) (h15 : s.regs.r15.toBitVec = y.B)
    (hrdi : s.regs.rdi.toBitVec.toNat = e) (hc0 : (s.regs.get64 c).toNat = 0)
    (he : ∃ a b, σ.store.viewE? e = some (.app a b)) (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (fl : StatusFlags) (vh vk : BitVec 64) (kk hh : Nat),
      Red.numArgsS σ.store e 0 = some kk → Red.appFnS σ.store e = some hh → (σ.store.viewE? hh).isSome →
      vh.toNat = hh → vk.toNat = kk →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! K)
        { s with regs := (s.regs.set64 .rdi vh).set64 c vk, status := fl }
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  intro m hm
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hm' : m ⊨ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗
      KAtRest V y x φ xc s.regs.rsp.toBitVec F) := by
    rw [h15]; exact SepProp.Satisfies.mono (SepProp.entails_trans hmem (kat_split V y x φ xc _ F)) hm
  have he64 : 0 + e < 2 ^ 64 := by
    have h := s.regs.rdi.toBitVec.isLt
    rw [hrdi] at h
    exact (Nat.zero_add e).symm ▸ h
  refine runs_trans (walk_runs hk hk1 hc hrep.1 _ s hB e 0 hrdi hc0 he he64 m hm') ?_
  rintro t ⟨kk, hh, v, hnum, hfn, hv, -, fl, vh, vk, m', hx, hy, hm'', rfl⟩
  refine hret fl vh vk kk hh hnum hfn (by rw [hv]; rfl) hx hy m' ?_
  rw [h15] at hm''
  exact SepProp.Satisfies.mono (kat_join V y x φ xc _ F) hm''

end Knot

end ConLecheX86.F2.Prove.F7.SpineWalk.InDi

namespace ConLecheX86.F2.Prove.F7.SpineWalk.InSi
open ConLecheX86.F2.Prove.F7.SpineWalk (endCode oneCode exitS_mono one_runs KAtRest kat_split kat_join)

/-- The loop with the count in `c`: from `L` to its back jump. -/
def walkCode (L L1 : String) (c : Reg64) : Program := ⸨prog|
❰L❱:
  movl 4(%r15,%rsi,4), %esi
  cmpb $5, (%r15,%rsi,4)
  jne ❰L1❱
  movl 4(%r15,%rsi,4), %esi
  addq $2, %❰Reg.low c .W64❱
  cmpb $5, (%r15,%rsi,4)
  je ❰L❱⸩

/-- The loop and the end label, as they sit in the caller's text. -/
def walkK (L L1 K : String) (c : Reg64) : Program := walkCode L L1 c ++ endCode K

variable [XHost]

/-- The end of the walk: at `K`, `rsi` = `h`, `c` = `k`, some status flags, a memory that `M` admits, every other
register, `df` and the vector registers as in `s`. -/
def WalkEnd (K : String) (c : Reg64) (M : SepProp) (s : MachineData) (k h : Nat) (st : MachineState) : Prop :=
  ∃ (fl : StatusFlags) (x y : BitVec 64) (m : DataMem), x.toNat = h ∧ y.toNat = k ∧ m ⊨ M ∧
    st = ⟨{ s with regs := (s.regs.set64 .rsi x).set64 c y, status := fl, dmem := m }, Kraken.Labels.label! K⟩

/-- What the walk from `cur` with `n` arguments counted gives: the count and the head `spine_len` returns. -/
def WalkOut (st : Store) (K : String) (c : Reg64) (M : SepProp) (s : MachineData) (cur n : Nat)
    (t : MachineState) : Prop :=
  ∃ k h v, Red.numArgsS st cur n = some k ∧ Red.appFnS st cur = some h ∧ st.viewE? h = some v ∧
    (∀ f a, v ≠ .app f a) ∧ WalkEnd K c M s k h t

set_option maxHeartbeats 4000000 in
/-- **The walk with the count in `c`**: from `L`, `rsi` an application node `cur` of the store, `c` = `n`; every run
reaches `K` with the count and the head `spine_len` gives for `cur` from `n`. -/
theorem walk_runs {L L1 K : String} {c : Reg64} {k k1 : Nat}
    (hk : XInfixAt (walkK L L1 K c) k) (hk1 : XInfixAt (oneCode L1 K c) k1)
    (hc : c = .rax ∨ c = .r9 ∨ c = .r12 ∨ c = .r13)
    {st : Store} {img : ConLecheX86.Prove.Store.StoreImg2} (hok : ConLecheX86.Prove.Store.StoreImgOK2 st img)
    (F : SepProp) (s : MachineData) (hB : RdOK s.regs.r15.toBitVec (4 * img.us.length))
    (cur n : Nat) (hdx : s.regs.rsi.toBitVec.toNat = cur) (hcx : (s.regs.get64 c).toNat = n)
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
    have hdx' : s.regs.rsi.toBitVec.toNat + 1 < img.us.length := by omega
    intro d hm
    xgoto hk hm
    xrun hk stops [K, L1]
    have hfv : (BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat = fc := by
      rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb1 : (BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 1 <
        img.us.length := by omega
    xrun hk stops [K, L1]
    ·
      have hb : (BitVec.setWidth 8 (img.us.getD
          (BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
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
          (BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hfv] at hb
      obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
      obtain ⟨hw1, -⟩ := hflf
      have hw1' : img.us.getD (fc + 1) 0#32 = BitVec.ofNat 32 f' := hw1
      obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
      obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
      obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
      have hf'v : (BitVec.setWidth 64 (img.us.getD
          ((BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
        rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
      have hb2 : (BitVec.setWidth 64 (img.us.getD
          ((BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
          img.us.length := by omega
      xrun hk stops [K, L1, L]
      ·
        have hb' : BitVec.setWidth 8 (img.us.getD (BitVec.setWidth 64 (img.us.getD
            ((BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 1)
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
            ((BitVec.setWidth 64 (img.us.getD (s.regs.rsi.toBitVec.toNat + 1) 0#32)).toNat + 1)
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

section Knot
variable (V : KView)

theorem walk_knot {L L1 K : String} {c : Reg64} {k k1 : Nat}
    (hk : XInfixAt (walkK L L1 K c) k) (hk1 : XInfixAt (oneCode L1 K c) k1)
    (hc : c = .rax ∨ c = .r9 ∨ c = .r12 ∨ c = .r13)
    {β : Type} (y : KArgs V β) (x : KImg V) (σ : RState) (φ : Nat) (xc F P : SepProp) (e : Handle)
    (s : MachineData) (T : MachineState → Prop)
    (hmem : P ⊢ KAt V y x φ xc s.regs.rsp.toBitVec F) (h15 : s.regs.r15.toBitVec = y.B)
    (hrsi : s.regs.rsi.toBitVec.toNat = e) (hc0 : (s.regs.get64 c).toNat = 0)
    (he : ∃ a b, σ.store.viewE? e = some (.app a b)) (hrep : KRep V y.fe x σ) (hacc : KAcc V y.S y.B x)
    (hret : ∀ (fl : StatusFlags) (vh vk : BitVec 64) (kk hh : Nat),
      Red.numArgsS σ.store e 0 = some kk → Red.appFnS σ.store e = some hh → (σ.store.viewE? hh).isSome →
      vh.toNat = hh → vk.toNat = kk →
      ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! K)
        { s with regs := (s.regs.set64 .rsi vh).set64 c vk, status := fl }
        (SepProp.Satisfies (KAt V y x φ xc s.regs.rsp.toBitVec F))) :
    ExitS (fun a s' => Runs a s' T) (Kraken.Labels.label! L) s (SepProp.Satisfies P) := by
  intro m hm
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hm' : m ⊨ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us ∗
      KAtRest V y x φ xc s.regs.rsp.toBitVec F) := by
    rw [h15]; exact SepProp.Satisfies.mono (SepProp.entails_trans hmem (kat_split V y x φ xc _ F)) hm
  have he64 : 0 + e < 2 ^ 64 := by
    have h := s.regs.rsi.toBitVec.isLt
    rw [hrsi] at h
    exact (Nat.zero_add e).symm ▸ h
  refine runs_trans (walk_runs hk hk1 hc hrep.1 _ s hB e 0 hrsi hc0 he he64 m hm') ?_
  rintro t ⟨kk, hh, v, hnum, hfn, hv, -, fl, vh, vk, m', hx, hy, hm'', rfl⟩
  refine hret fl vh vk kk hh hnum hfn (by rw [hv]; rfl) hx hy m' ?_
  rw [h15] at hm''
  exact SepProp.Satisfies.mono (kat_join V y x φ xc _ F) hm''

end Knot

end ConLecheX86.F2.Prove.F7.SpineWalk.InSi

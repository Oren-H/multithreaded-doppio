import ConLecheX86Text.Version9
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.UnfoldCode2
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.UwWalk

open ConLecheX86.F2.Prove.F7.UnfoldCode (w0w w0n w0o w0b)

/-- The walk's text: the four blocks, contiguous in `unfold_whnf_c` (an infix of its `w0`). -/
def codeWalk : Program := w0w ++ w0n ++ w0o ++ w0b

/-! ## Addresses and regions -/

theorem addr_sub4 {r : BitVec 64} {j : Nat} (hj : j + 1 ≤ 256) (hr : r.toNat + 1024 < 2 ^ 64) :
    r + BitVec.ofNat 64 (1024 - 4 * (j + 1)) = r + BitVec.ofNat 64 (1024 - 4 * j) - 4#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem addr_sub8 {r : BitVec 64} {j : Nat} (hj : j + 1 + 1 ≤ 256) (hr : r.toNat + 1024 < 2 ^ 64) :
    r + BitVec.ofNat 64 (1024 - 4 * (j + 1 + 1)) = r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The test `cmpq %rsp, %r9` after the second store: equal exactly when 256 arguments are stored. -/
theorem back_len {r : BitVec 64} {j : Nat} (hj : j ≤ 254) (hr : r.toNat + 1024 < 2 ^ 64)
    (h : r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 = r) : j = 254 := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h'
  omega

theorem back_eq (r : BitVec 64) : r + BitVec.ofNat 64 (1024 - 4 * 254) - 8#64 = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem addr_m8p4 (A : BitVec 64) : A - 8#64 + 4#64 = A - 4#64 := by bv_omega

theorem addr_m4p4 (A : BitVec 64) : A - 4#64 + 4#64 = A := by bv_omega

/-- The two cells a turn writes, split off the top of the free part of the reservation. -/
theorem walk_split {r : BitVec 64} {j : Nat} (hj : j ≤ 254) (hr : r.toNat + 1024 < 2 ^ 64) :
    memRegion r (1024 - 4 * j) = memRegion r (1016 - 4 * j) ∗
      (memRegion (r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64) 4 ∗
        memRegion (r + BitVec.ofNat 64 (1024 - 4 * j) - 4#64) 4) := by
  have e1 := memRegion_split r (1016 - 4 * j) 8 (by omega)
  have e2 := memRegion_split (r + BitVec.ofNat 64 (1016 - 4 * j)) 4 4 (by omega)
  rw [show 1016 - 4 * j + 8 = 1024 - 4 * j by omega] at e1
  rw [show (4 : Nat) + 4 = 8 by rfl] at e2
  rw [e1, e2]
  have a2 : r + BitVec.ofNat 64 (1016 - 4 * j) + BitVec.ofNat 64 4 =
      r + BitVec.ofNat 64 (1024 - 4 * j) - 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have a1 : r + BitVec.ofNat 64 (1016 - 4 * j) = r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [a2, a1]

/-- One more cell of the free part: the free part after one store. -/
theorem walk_join1 {r : BitVec 64} {j : Nat} (hj : j ≤ 254) (hr : r.toNat + 1024 < 2 ^ 64) :
    memRegion r (1024 - 4 * (j + 1)) =
      memRegion r (1016 - 4 * j) ∗ memRegion (r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64) 4 := by
  have e1 := memRegion_split r (1016 - 4 * j) 4 (by omega)
  rw [show 1016 - 4 * j + 4 = 1024 - 4 * (j + 1) by omega] at e1
  rw [e1]
  have a1 : r + BitVec.ofNat 64 (1016 - 4 * j) = r + BitVec.ofNat 64 (1024 - 4 * j) - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [a1]

theorem cells_two (A : BitVec 64) (x y : BitVec 32) (vs : List (BitVec 32)) :
    ((A - 8#64) ↦₃₂ x) ∗ (((A - 4#64) ↦₃₂ y) ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs) =
      ConLecheX86.Prove.Store.pointsToWords32 (A - 8#64) (x :: y :: vs) := by
  rw [ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, addr_m8p4,
    addr_m4p4]

/-- 256 stored: the cells, the empty free part and the stored list are the reservation again. -/
theorem back_ent {A r9 : BitVec 64} {X Y : BitVec 32} {vs : List (BitVec 32)} {n : Nat} {P F : SepProp}
    (hA : r9 - 8#64 = A) (hn : n = 254) (hv : vs.length = n) :
    ((r9 - 8#64) ↦₃₂ X) ∗ (((r9 - 4#64) ↦₃₂ Y) ∗ (P ∗ (memRegion A (1016 - 4 * n) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 r9 vs ∗ F)))) ⊢ P ∗ (memRegion A 1024 ∗ F) := by
  subst hn
  rw [show (1016 - 4 * 254 : Nat) = 0 from rfl, memRegion_zero, SepProp.emp_sepConj]
  have e1 : ((r9 - 8#64) ↦₃₂ X) ∗ (((r9 - 4#64) ↦₃₂ Y) ∗ (P ∗ (ConLecheX86.Prove.Store.pointsToWords32 r9 vs ∗ F))) =
      (((r9 - 8#64) ↦₃₂ X) ∗ (((r9 - 4#64) ↦₃₂ Y) ∗ ConLecheX86.Prove.Store.pointsToWords32 r9 vs)) ∗ (P ∗ F) := by
    ac_rfl
  rw [e1, cells_two]
  have hr : ConLecheX86.Prove.Store.pointsToWords32 (r9 - 8#64) (X :: Y :: vs) ⊢ memRegion A 1024 := by
    have h := ConLecheX86.F2.Prove.F7.UnfoldDef.words32_region (r9 - 8#64) (X :: Y :: vs) (by simp [hv])
    rw [show 4 * (X :: Y :: vs).length = 1024 by simp [hv]] at h
    rw [← hA]; exact h
  refine SepProp.entails_trans (sepConj_mono_left hr) ?_
  exact Entails.of_eq (by ac_rfl)

/-! ## The cut table -/

variable [XHost]

/-- The ghost of the walk: the store and its image, the arena's base, the spine `e`, the frame `F` (the rest of
the memory: the caller's frame, the 80 bytes above the reservation, ...), the state at the walk's first entry. -/
structure WalkG where
  st : Store
  img : StoreImg2
  B : BitVec 64
  e : Handle
  F : SepProp
  s0 : MachineData

/-- What holds at the loop head: `rdx = cur` an app node, the last `|L|` arguments of `e` stored at
`[r9, rsp + 1024)` (`|L|` even, at most 254), `cur` the function below them. -/
def WalkInv (g : WalkG) (cur : Nat) (L : List Handle) (s : MachineData) : Prop :=
  s.regs.r15.toBitVec = g.B ∧ s.regs.rdx.toBitVec.toNat = cur ∧
    s.regs.r9.toBitVec = g.s0.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * L.length) ∧
    L.length % 2 = 0 ∧ L.length ≤ 254 ∧
    (∃ f a, g.st.viewE? cur = some (.app f a)) ∧
    Red.appArgsAccS g.st g.e [] = Red.appArgsAccS g.st cur L ∧
    Red.numArgsS g.st g.e 0 = Red.numArgsS g.st cur L.length ∧
    Red.appFnS g.st g.e = Red.appFnS g.st cur ∧
    StoreImgOK2 g.st g.img ∧ RdOK g.B (4 * g.img.us.length) ∧ WrOK g.s0.regs.rsp.toBitVec 1024 ∧
    g.s0.regs.rsp.toBitVec.toNat + 1024 < 2 ^ 64 ∧
    s.regs.rsp = g.s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs g.s0 s ∧ s.df = g.s0.df ∧ s.df = false

/-- The memory at the loop head (and at the end `unfold_whnf_c__w_done` with all the arguments): the arena, the
free part of the reservation, the stored arguments, the frame. -/
def WalkMem (g : WalkG) (L : List Handle) : SepProp :=
  X86WP.Heap.pointsToWords32 g.B g.img.us ∗
    (memRegion g.s0.regs.rsp.toBitVec (1024 - 4 * L.length) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (g.s0.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * L.length))
        (L.map (BitVec.ofNat 32)) ∗ g.F))

/-- Where every run of the walk ends: `unfold_whnf_c__w_done` with all `m` arguments stored (`1 ≤ m ≤ 255`, `rdx`
the head, not an app node), or `unfold_whnf_c__w_back` (256 stored: the reservation a region again). -/
def WalkOut (g : WalkG) (st : MachineState) : Prop :=
  (st.pc = Kraken.Labels.label! "unfold_whnf_c__w_done" ∧ ∃ args : List Handle,
    Red.appArgsAccS g.st g.e [] = some args ∧ 1 ≤ args.length ∧ args.length ≤ 255 ∧
    Red.numArgsS g.st g.e 0 = some args.length ∧
    Red.appFnS g.st g.e = some st.data.regs.rdx.toBitVec.toNat ∧
    (∃ v, g.st.viewE? st.data.regs.rdx.toBitVec.toNat = some v ∧ ∀ f a, v ≠ .app f a) ∧
    st.data.regs.r9.toBitVec = g.s0.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * args.length) ∧
    st.data.regs.r15.toBitVec = g.B ∧ st.data.regs.rsp = g.s0.regs.rsp ∧
    Kraken.X64.SysV.SavedRegs g.s0 st.data ∧ st.data.df = g.s0.df ∧
    SepProp.Satisfies (WalkMem g args) st.data.dmem) ∨
  (st.pc = Kraken.Labels.label! "unfold_whnf_c__w_back" ∧ st.data.regs.r15.toBitVec = g.B ∧
    st.data.regs.rsp = g.s0.regs.rsp ∧ Kraken.X64.SysV.SavedRegs g.s0 st.data ∧ st.data.df = g.s0.df ∧
    SepProp.Satisfies (X86WP.Heap.pointsToWords32 g.B g.img.us ∗
      (memRegion g.s0.regs.rsp.toBitVec 1024 ∗ g.F)) st.data.dmem)

inductive WCut | w2 (cur : Nat) (L : List Handle)

/-- The one cut: the loop head, measure `256 - |L|`. -/
def cutsW (g : WalkG) : Cuts WCut where
  lab | .w2 _ _ => "unfold_whnf_c__w2"
  pre | .w2 cur L => WalkInv g cur L
  mem | .w2 _ L => fun _ => SepProp.Satisfies (WalkMem g L)
  meas | .w2 _ L => fun _ => 256 - L.length

set_option maxHeartbeats 4000000 in
theorem r_walk {k : Nat} (hk : XInfixAt codeWalk k) (g : WalkG) (cur : Nat) (L : List Handle) :
    (cutsW g).Region (WalkOut g) (.w2 cur L) := by
  xenter hk
  obtain ⟨h15, hdx, hr9, hev, hle, ⟨f, a, hv⟩, hargs, hnum, hfn, hok, hrd, hwr, hnw, hsp, hsaved, hdf0, hdf⟩ :=
    hpre
  have hB : RdOK s.regs.r15.toBitVec (4 * g.img.us.length) := by rw [h15]; exact hrd
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, hla⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have ha32 : a < 2 ^ 32 := (ConLecheX86.F2.Prove.F5.Spine.live_facts hok hva).2.2.2.2
  have hu1' : g.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  have hu2' : g.img.us.getD (cur + 2) 0#32 = BitVec.ofNat 32 a := hu2
  have hd2 : s.regs.rdx.toBitVec.toNat + 2 < g.img.us.length := by omega
  have hd1 : s.regs.rdx.toBitVec.toNat + 1 < g.img.us.length := by omega
  have hval1 : g.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hdx]; exact hu2'
  have hfv : (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb0 : (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat <
      g.img.us.length := by omega
  have hb1 : (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      g.img.us.length := by omega
  have hb2 : (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 2 <
      g.img.us.length := by omega
  have hw4 : WrOK (s.regs.r9.toBitVec - 4#64) 4 := by
    refine hwr.within ?_
    rw [hr9]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw8 : WrOK (s.regs.r9.toBitVec - 8#64) 4 := by
    refine hwr.within ?_
    rw [hr9]; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [WalkMem]
  rw [walk_split hle hnw, ← hr9, ← h15]
  xrun hk stops ["unfold_whnf_c__w_done", "unfold_whnf_c__w_back"]
  ·
    rename_i _ hback
    have hback' : g.s0.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * L.length) - 8#64 =
        g.s0.regs.rsp.toBitVec := by
      rw [← hr9, hback, hsp]
    have hj : L.length = 254 := back_len hle hnw hback'
    refine exit_end (fun m' hm' => Or.inr ⟨rfl, h15, hsp, hsaved, hdf0, ?_⟩)
    rw [h15] at hm'
    refine SepProp.Satisfies.mono (back_ent ?_ hj (by simp)) hm'
    rw [hr9]; exact hback'
  ·
    rename_i htag5 hne
    have hb : BitVec.setWidth 8 (g.img.us.getD f 0#32) = 5#8 := by rw [← hfv]; exact htag5
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, hw2⟩ := hflf
    have hw1' : g.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    have hw2' : g.img.us.getD (f + 2) 0#32 = BitVec.ofNat 32 a' := hw2
    obtain ⟨hf', ha', hlf', hla'⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', hflf', hf'1, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (g.img.us.getD
        ((BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb3 : (BitVec.setWidth 64 (g.img.us.getD
        ((BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        g.img.us.length := by omega
    have hval2 : g.img.us.getD ((BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 2)
        0#32 = BitVec.ofNat 32 a' := by rw [hfv]; exact hw2'
    have hj : L.length ≠ 254 := by
      intro hj
      have e : s.regs.r9.toBitVec - 8#64 = s.regs.rsp.toBitVec := by
        rw [hr9, hj, hsp]; exact back_eq _
      simp [e] at hne
    have hj2 : L.length + 1 + 1 ≤ 254 := by omega
    have hr9' : s.regs.r9.toBitVec - 8#64 =
        g.s0.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * (L.length + 1 + 1)) := by
      rw [hr9, addr_sub8 (by omega) hnw]
    xrun hk stops ["unfold_whnf_c__w_done", "unfold_whnf_c__w_back"]
    ·
      rename_i htag5'
      have hb' : BitVec.setWidth 8 (g.img.us.getD f' 0#32) = 5#8 := by rw [← hf'v]; exact htag5'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      xcut (.w2 f' (a' :: a :: L))
      · refine ⟨h15, hf'v, hr9', ?_, ?_, ⟨f'', a'', hvf'⟩, ?_, ?_, ?_, hok, hrd, hwr, hnw, hsp, hsaved, hdf0, hdf⟩
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
        · rw [hargs, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hvf hf']
        · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
            ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf']
          rfl
        · rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
      · simp only [WalkMem, List.length_cons, List.map_cons]
        rw [addr_sub8 (by omega) hnw, show 1024 - 4 * (L.length + 1 + 1) = 1016 - 4 * L.length by omega, ← hr9,
          ← cells_two, ← h15, ← hval1, ← hval2]
        xsep hm
      all_goals (first | omega | (simp only [List.length_cons]; omega))
    ·
      rename_i hn5'
      have hb' : (BitVec.setWidth 8 (g.img.us.getD f' 0#32) == 5#8) = false := by rw [← hf'v]; exact hn5'
      have hna' := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      refine exit_end (fun m' hm' => Or.inl ⟨rfl, a' :: a :: L, ?_, ?_, ?_, ?_, ?_, ⟨vf', ?_, hna'⟩, hr9', h15,
        hsp, hsaved, hdf0, ?_⟩)
      · rw [hargs, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf,
          ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hvf' hna']
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf,
          ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna']
        rfl
      · show Red.appFnS g.st g.e = some (BitVec.setWidth 64 (g.img.us.getD
          ((BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat
        rw [hf'v, hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf,
          ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf', ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna']
      · show g.st.viewE? (BitVec.setWidth 64 (g.img.us.getD
          ((BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = some vf'
        rw [hf'v]; exact hvf'
      · simp only [WalkMem, List.length_cons, List.map_cons]
        rw [addr_sub8 (by omega) hnw, show 1024 - 4 * (L.length + 1 + 1) = 1016 - 4 * L.length by omega, ← hr9,
          ← cells_two, ← h15, ← hval1, ← hval2]
        xsep hm'
  ·
    rename_i hn5
    have hb : (BitVec.setWidth 8 (g.img.us.getD f 0#32) == 5#8) = false := by rw [← hfv]; exact hn5
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    have hr9' : s.regs.r9.toBitVec - 4#64 =
        g.s0.regs.rsp.toBitVec + BitVec.ofNat 64 (1024 - 4 * (L.length + 1)) := by
      rw [hr9, addr_sub4 (by omega) hnw]
    refine exit_end (fun m' hm' => Or.inl ⟨rfl, a :: L, ?_, ?_, ?_, ?_, ?_, ⟨vf, ?_, hna⟩, hr9', h15,
      hsp, hsaved, hdf0, ?_⟩)
    · rw [hargs, ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_app hv hf,
        ConLecheX86.F2.Prove.F5.Spine.appArgsAccS_other hvf hna]
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
    · rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna]
      rfl
    · show Red.appFnS g.st g.e = some (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat
      rw [hfv, hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    · show g.st.viewE? (BitVec.setWidth 64 (g.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = some vf
      rw [hfv]; exact hvf
    · simp only [WalkMem, List.length_cons, List.map_cons]
      rw [walk_join1 hle hnw, addr_sub4 (by omega) hnw, ← hr9, ConLecheX86.Prove.Store.pointsToWords32_cons,
        addr_m4p4, ← h15, ← hval1]
      xsep hm'

/-- **The storing walk at its blocks**: every run from the loop head reaches `WalkOut`. -/
theorem walk_runs_code {k : Nat} (hk : XInfixAt codeWalk k) (g : WalkG) {s : MachineData}
    (hpre : WalkInv g g.e [] s) (hmem : SepProp.Satisfies (WalkMem g []) s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__w2") s (WalkOut g) :=
  (cutsW g).runs_label (fun i => match i with | .w2 cur L => r_walk hk g cur L) (.w2 g.e []) rfl hpre hmem

/-- **The storing walk of `unfold_whnf_c`**: from `unfold_whnf_c__w2` with `rdx = e` an app
node of the store `st` (image `img` at `B = r15`, `StoreImgOK2`), `r9 = rsp + 1024` and the reservation
`[rsp, rsp + 1024)` a writable region, every run reaches `WalkOut` for the ghost `⟨st, img, B, e, F, s⟩`: at
`unfold_whnf_c__w_done` all `m` arguments (`1 ≤ m ≤ 255`) stored at `[r9, rsp + 1024)`, or at
`unfold_whnf_c__w_back` the reservation a region again. -/
theorem walk_runs {k : Nat} (hk : XInfixAt codeWalk k) {st : Store} {img : StoreImg2} {B : BitVec 64}
    {e : Handle} {F : SepProp} {s : MachineData} (hok : StoreImgOK2 st img) (hrd : RdOK B (4 * img.us.length))
    (h15 : s.regs.r15.toBitVec = B) (hdx : s.regs.rdx.toBitVec.toNat = e)
    (hv : ∃ f a, st.viewE? e = some (.app f a))
    (hr9 : s.regs.r9.toBitVec = s.regs.rsp.toBitVec + 1024#64) (hwr : WrOK s.regs.rsp.toBitVec 1024)
    (hnw : s.regs.rsp.toBitVec.toNat + 1024 < 2 ^ 64) (hdf : s.df = false)
    (hmem : SepProp.Satisfies (X86WP.Heap.pointsToWords32 B img.us ∗ (memRegion s.regs.rsp.toBitVec 1024 ∗ F))
      s.dmem) :
    Runs (Kraken.Labels.label! "unfold_whnf_c__w2") s (WalkOut ⟨st, img, B, e, F, s⟩) := by
  refine walk_runs_code hk ⟨st, img, B, e, F, s⟩ ⟨h15, hdx, ?_, rfl, by simp, hv, rfl, rfl, rfl, hok, hrd, hwr,
    hnw, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hdf⟩ ?_
  · rw [hr9]; rfl
  · simp only [WalkMem, List.length_nil, List.map_nil, ConLecheX86.Prove.Store.pointsToWords32_nil, Nat.mul_zero,
      Nat.sub_zero, SepProp.emp_sepConj]
    exact hmem

end ConLecheX86.Hand.Prove.F7.UwWalk

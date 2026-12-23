import ConLecheX86.F2.Prove.Store.GenFix2
import ConLecheX86.Prove.Store.GenMk
import ConLecheX86.F2.Store.GenView2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk
open_if_ns ConLecheX86.Prove.Store.GenMk ConLecheX86.Prove.Store ConLecheX86.Prove

set_option linter.unusedSectionVars false

variable [XHost]

/-! ## The generic part: one entry cut, the tail jump -/

inductive Cut | entry

/-- The one cut of a maker: its entry. -/
def cuts {A : Type} (lab : String) (C : Contract A) (x : A) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => lab
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ C.args x s ∧ C.acc x s ∧ StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (C.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

omit [XHost] in
/-- A tail jump's entry state is a call state of the callee with no grant. -/
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- `MakerEnds` of the jump state is `MakerEnds` of the maker's entry, when the jump state keeps the entry's
stack pointer, `r14`, `r15` and machine constants. -/
theorem makerEnds_entry {t s : MachineData} {a : Int64} {u : MachineData} (hsp : s.regs.rsp = t.regs.rsp)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (h : MakerEnds s.noMem a u) : MakerEnds t.noMem a u := by
  obtain ⟨⟨hg, h14', h15', hdf', hk'⟩, ha, hsp'⟩ := h
  refine ⟨⟨hg, ?_, ?_, hdf', ?_⟩, ha, ?_⟩
  · simp only [MachineData.noMem] at h14' ⊢; rw [h14', h14]
  · simp only [MachineData.noMem] at h15' ⊢; rw [h15', h15]
  · obtain ⟨k1, k2, k3, k4⟩ := hk'
    obtain ⟨j1, j2, j3, j4⟩ := hkept
    exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · simp only [MachineData.noMem] at hsp' ⊢; rw [hsp', hsp]

/-- **The tail jump**: an outcome of `st_gen_fix` entered at the jump state `s` with the frame `F ∗ R` is an
outcome of the maker entered at `t` with the frame `R`, when `s` keeps `t`'s stack pointer, callee-saved
registers and machine constants, `st_gen_fix`'s post with `F` gives the maker's post, and the maker's ends are
`MakerEnds`. -/
theorem tail {A : Type} {C : Contract A} {x : A} {xf : GenFix.Args} {F R : SepProp} {ra : Int64}
    {t s : MachineData} {st : MachineState}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hpost : ∀ u, GenFix.genFixC.post xf s.noMem u ∗ F ⊢ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    (h : GenFix.genFixC.Outcome 0 xf (F ∗ R) ra s st) : C.Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, hres _⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [hsp] at hm
      refine Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun m0 hm0 => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m hm' => ?_) hm0) hm
      rw [← sepConj_assoc] at hm'
      exact Satisfies.mono (sepConj_mono_left (hpost _)) hm'
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · refine Or.inr ⟨hends _ _ (makerEnds_entry hsp h14 h15 hkept he), ?_⟩
    rw [← sepConj_assoc] at hm
    exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- **The jump to `st_gen_fix`**: at a state `s` that keeps the maker's entry `t` (stack pointer, callee-saved
registers, DF, machine constants), with `st_gen_fix`'s memory beside the frame `F ∗ R` and its arguments, every run
from `st_gen_fix` reaches an outcome of the maker, when `st_gen_fix`'s post with `F` gives the maker's post. -/
theorem fix_jump {A : Type} {C : Contract A} {x : A} {xf : GenFix.Args} {F R : SepProp} {ra : Int64}
    {t s : MachineData}
    (hgf : GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix"))
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (GenFix.genFixC.pre xf s.noMem ∗ (F ∗ R)))
    (hargs : GenFix.genFixC.args xf s.noMem) (hacc : GenFix.genFixC.acc xf s.noMem) (hstk : StackOK 0 s)
    (hpost : ∀ u, GenFix.genFixC.post xf s.noMem u ∗ F ⊢ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    {Q : MachineState → Prop} (hQ : ∀ st, C.Outcome 0 x R ra t st → Q st) :
    Runs (Kraken.Labels.label! "st_gen_fix") s Q :=
  Contract.Meets.use hgf (call0_of_sat hal hdf hm) hargs hacc hstk
    (fun _ hst => Eventually.done _ (hQ _ (tail hsp hsaved hkept hpost hres hends hst)))

/-- **The exit to `cl_exhausted`**: the maker's give-up end, with the frame unchanged. -/
theorem exh_out {A : Type} {C : Contract A} {x : A} {R : SepProp} {ra : Int64} {t st : MachineData}
    {P Q : SepProp} (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ P ∗ (Q ∗ R)) :
    C.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨hends _ _ (MakerEnds.of_exh hsp h14 h15 hdf hkept), ?_⟩
  rw [← sepConj_assoc] at hm
  exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- A live handle lies inside the arena and below `2^32`. -/
theorem live_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hv : st.node? h = some v) : h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  omega

/-- The header unit of a live node stands for its derived header and its F_RES bit. -/
theorem live_hdr {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hv : st.node? h = some v) : HdrOK (hdrAt img.us h) v (st.hdrD h) (st.resBit h) := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have H := (hok.arena.node h ent hent).1
  have hd : st.hdrD h = ent.hdr := by unfold Store.hdrD Store.hdr?; rw [hent]; rfl
  rw [hd, ← he]
  exact H

/-- A live name node's six units lie inside the arena. -/
theorem name_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeN}
    (hv : st.node? h = some (.n v)) : h + 6 ≤ img.us.length := by
  obtain ⟨ent, hent, he⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h2 := hok.wf2.top_le
  have h4 := hok.arena.len
  have h5 : 6 ≤ ent.node.units := by rw [he]; cases v <;> simp [Node.units, Node.small, Node.words]
  simp only [Handle] at h1
  omega

omit [XHost] in
/-- A 32-bit unit zero-extended and cut back is itself. -/
theorem sw32 (u : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]; have := u.isLt; omega

end ConLecheX86.F2.Prove.Store.GenMk

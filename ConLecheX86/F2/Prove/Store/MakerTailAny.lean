import ConLecheX86.F2.Prove.Store.GenMkTail2
import ConLecheX86.F2.Prove.Store.GenChunkMkLemmas2
import ConLecheX86.F2.Prove.Store.AppKeepGen

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.GenMk

variable [XHost]

/-- **The tail jump**: an outcome of a callee entered at the jump state `s` with the frame `F ∗ R` is an outcome of the maker entered at `t`
with the frame `R`. -/
theorem tail_any {A B : Type} {C : Contract A} {cf : Contract B} {x : A} {xf : B} {F R : SepProp} {ra : Int64}
    {t s : MachineData} {st : MachineState}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hcf : ∀ a u, cf.ends xf s.noMem a u → MakerEnds s.noMem a u)
    (hpost : ∀ u, cf.post xf s.noMem u ∗ F ⊢ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    (h : cf.Outcome 0 xf (F ∗ R) ra s st) : C.Outcome 0 x R ra t st := by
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
  · refine Or.inr ⟨hends _ _ (makerEnds_entry hsp h14 h15 hkept (hcf _ _ he)), ?_⟩
    rw [← sepConj_assoc] at hm
    exact Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- **The jump**: every run from the callee's label reaches an outcome of the maker. -/
theorem jump_any {A B : Type} {C : Contract A} {cf : Contract B} {L : Int64} {x : A} {xf : B} {F R : SepProp} {ra : Int64}
    {t s : MachineData} (hgf : cf.Meets 0 L)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hdf : s.df = false)
    (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (cf.pre xf s.noMem ∗ (F ∗ R)))
    (hargs : cf.args xf s.noMem) (hacc : cf.acc xf s.noMem) (hstk : StackOK 0 s)
    (hcf : ∀ a u, cf.ends xf s.noMem a u → MakerEnds s.noMem a u)
    (hpost : ∀ u, cf.post xf s.noMem u ∗ F ⊢ C.post x t.noMem u)
    (hres : ∀ u, C.res x t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends x t.noMem a u)
    {Q : MachineState → Prop} (hQ : ∀ st, C.Outcome 0 x R ra t st → Q st) : Runs L s Q :=
  Contract.Meets.use hgf (call0_of_sat hal hdf hm) hargs hacc hstk
    (fun _ hst => Eventually.done _ (hQ _ (tail_any hsp hsaved hkept hcf hpost hres hends hst)))

/-- An outcome of a find over T_GEN that runs inside a maker entered at `t` is the maker's outcome. -/
theorem find_out {A B : Type} {C : Contract A} {cf : Contract B} {y : A} {xf : B} {R : SepProp}
    {ra : Int64} {t : MachineData} {r : MachineState}
    (hcf : ∀ a u, cf.ends xf t.noMem a u → MakerEnds t.noMem a u)
    (hpost : ∀ u, cf.post xf t.noMem u ⊢ C.post y t.noMem u)
    (hres : ∀ u, C.res y t.noMem u)
    (hends : ∀ a u, MakerEnds t.noMem a u → C.ends y t.noMem a u)
    (h : cf.Outcome 0 xf R ra t r) : C.Outcome 0 y R ra t r :=
  tail_any (F := emp) (xf := xf) (s := t) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hcf
    (fun u => by rw [sepConj_emp]; exact hpost u) hres hends (by rw [emp_sepConj]; exact h)

end ConLecheX86.F2.Prove.Store.GenMk

namespace ConLecheX86.F2.Prove.Store.GenChunkMk

variable [XHost]

/-- **`st_gen_var`'s post at the candidate image is the maker's post at the old image**, with the pad and T_APP kept: the candidate
image is the old units with the pad and the candidate written at and above the old top, its top word at the
placement `p`; the returned handle is an old node or at or above `p`. -/
theorem genMadeRPost2_cand {m : Option (Handle × Store)} {img : StoreImg2} {L : List (BitVec 32)} {g : GenImg}
    {fw : List Nat} {p p' : Nat} {t s u : MachineData} (hlen : L.length = img.us.length)
    (hag : ∀ j, j < img.top → L.getD j 0 = img.us.getD j 0) (htp : img.top ≤ p)
    (hpad : img.top < p → L.getD img.top 0 = 0)
    (hh : ∀ (h : Handle) (st' : Store), m = some (h, st') → h < img.top ∨ p ≤ h)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) :
    GenMadeRPost2 m { img with us := L, top := p } g fw p' s u ⊢ GenMadeRPost2 m img g fw p t u := by
  delta GenMadeRPost2
  rw [h14, h15]
  refine sepExists_elim fun st' => sepExists_elim fun img' => sepExists_elim fun g' => ?_
  refine entails_trans ?_ (sepExists_intro st')
  refine entails_trans ?_ (sepExists_intro img')
  refine entails_trans ?_ (sepExists_intro g')
  refine pure_elim fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩ => ?_
  refine pure_intro ⟨h1, h2, h3, h4, grow2_of_cand hlen hag htp h5, h6, h7, fun w hw hle => ?_, fun hlt => ?_, h10⟩
  · rcases hh _ _ h1 with hlt | hge
    · exact absurd hle (Nat.not_le.mpr hlt)
    · exact h8 w hw hge
  · have e := h5.old img.top (by show img.top < p; exact hlt)
    rw [e]; exact hpad hlt

end ConLecheX86.F2.Prove.Store.GenChunkMk

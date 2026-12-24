import ConLecheX86.F2.Prove.F7.Infer.WantSig
import ConLecheX86.F2.Prove.F7.Infer.BodyRet
import ConLecheX86.F2.Roots.R02Dispatch
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import X86WP.Heap.Narrow
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.Infer.Body
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer

/-! ## Store facts at the node -/

theorem dsp_live {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 ∧ h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨ent, he, -⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have hs := hok.wf2.span h ent he
  have hs1 : 2 ≤ (h : Nat) := hs.1
  have hs2 : (h : Nat) + ent.node.units ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := two_le_words ent.node; omega
  have := hok.wf2.top_le
  have := hok.wf2.cap_le
  rw [hok.arena.len]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem dsp_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

section Disp

variable [XHost] (L : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)

/-- The one cut of the dispatch: `infer_body`'s entry. -/
inductive DCut | entry

def dcuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts DCut where
  lab | .entry => "infer_body"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (bodyC L W K n).args y s ∧ (bodyC L W K n).acc y s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- **The memory at an arm's label**, from the memory the dispatch leaves (the four pushes at `s.rsp - 8 .. - 32`,
the 56 bytes of locals, the entry's cells at `r14`, `r15`, the stack area below the frame). -/
theorem dsp_mem {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem}
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B) (h88 : 88 ≤ s.regs.rsp.toBitVec.toNat)
    (hm : m ⊨ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - 88#64) 56 ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) s.regs.r14.toBitVec s.regs.r15.toBitVec y.x ∗
        KnotWords s.regs.r14.toBitVec y.lim y.φ y.e ∗
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - 88 - y.lo.toNat)) ∗ R)) :
    m ⊨ ArmMem W y R ra t := by
  obtain ⟨c1, c2, c3, c4, -, -⟩ := hsaved
  simp only [ArmMem, BFrame]
  rw [← hsp, ← c1, ← c2, ← c3, ← c4, ← h14, ← h15, bret_sub88 h88]
  xsep hm

/-- **A jump to an arm's label** is an exit of the region that reaches `infer_body`'s outcome (by the arm's
`ArmGoal`). -/
theorem dsp_to_arm {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData}
    {lab : String} {v : NodeE} (harm : ArmGoal L W K lab n y R ra t v) {s' : MachineData} {M : DataMem → Prop}
    (hpre : ArmPre W n y t v s') (hm : ∀ m, M m → m ⊨ ArmMem W y R ra t) :
    ExitS (fun a s' => Runs a s' ((dcuts L W K n y R ra t).Tgt ((bodyC L W K n).Outcome 0 y R ra t) 0))
      (Kraken.Labels.label! lab) s' M :=
  exit_runs fun m hmm => Runs.mono (harm s' hpre m (hm m hmm)) (fun _ h => Or.inl h)

/-- The jump to `infer_body__lam`, whose arm also reads `rsi` (its upper half: the wanted type). -/
theorem dsp_to_lam {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64}
    {t : MachineData} {ty b : Handle} (harm : LamGoalB L W K n y R ra t ty b) {s' : MachineData} {M : DataMem → Prop}
    (hpre : ArmPre W n y t (.lam ty b) s') (hsi : s'.regs.rsi.toBitVec.toNat = y.a.f.toNat)
    (hm : ∀ m, M m → m ⊨ ArmMem W y R ra t) :
    ExitS (fun a s' => Runs a s' ((dcuts L W K n y R ra t).Tgt ((bodyC L W K n).Outcome 0 y R ra t) 0))
      (Kraken.Labels.label! "infer_body__lam") s' M :=
  exit_runs fun m hmm => Runs.mono (harm s' hpre hsi m (hm m hmm)) (fun _ h => Or.inl h)

set_option hygiene false in
/-- The dispatch to the arm of one node kind: the tag read (`movzbl`), the compare chain (the other kinds' branches
are refuted on the tag's literal), the jump to the arm's label, the arm's `ArmGoal`. -/
local macro "dsp_arm " h:term : tactic => `(tactic| (
  simp only [tagOf] at htag
  xstep 1
  rw [hidx, htag]
  xrun hk stops ["infer_body__app", "infer_body__const", "infer_body__sort", "infer_body__fvar",
    "infer_body__pi", "infer_body__lam", "infer_body__let", "infer_body__proj", "infer_body__natlit",
    "infer_body__strlit"]
  exact dsp_to_arm L W K $h
    ⟨hsp88, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hbx,
      hdx, h13, rfl, hentry, hvv, hrep, hacc⟩
    (fun m hm => dsp_mem W hsp hsaved h14 h15 h88' hm)))

set_option maxHeartbeats 4000000 in
/-- **The region of `infer_body`'s entry**: the guard (a give-up), the frame, the dispatch on the tag to the arms
(`ArmGoal` each), `bvar` to `cl_decline` (a give-up). -/
theorem disp_region {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hsort : ∀ y R ra t u, ArmGoal L W K "infer_body__sort" n y R ra t (.sort u))
    (hfvar : ∀ y R ra t i ty, ArmGoal L W K "infer_body__fvar" n y R ra t (.fvar i ty))
    (hconst : ∀ y R ra t c us, ArmGoal L W K "infer_body__const" n y R ra t (.const c us))
    (hnat : ∀ y R ra t m, ArmGoal L W K "infer_body__natlit" n y R ra t (.natLit m))
    (hstr : ∀ y R ra t s, ArmGoal L W K "infer_body__strlit" n y R ra t (.strLit s))
    (hlet : ∀ y R ra t ty v b, ArmGoal L W K "infer_body__let" n y R ra t (.letE ty v b))
    (hpi : ∀ y R ra t ty b, ArmGoal L W K "infer_body__pi" n y R ra t (.forallE ty b))
    (hlam : ∀ y R ra t ty b, LamGoalB L W K n y R ra t ty b)
    (happ : ∀ y R ra t f a, ArmGoal L W K "infer_body__app" n y R ra t (.app f a))
    (hproj : ∀ y R ra t sn i pe, ArmGoal L W K "infer_body__proj" n y R ra t (.proj sn i pe))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (dcuts L W K n y R ra t).Region ((bodyC L W K n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφn, hφt, hlo, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  simp only [KCells, StoreCells2, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell,
    ConLecheX86.Prove.F7.TowerCell]
  rw [← h14, ← h15]
  xrun hk
  ·
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (dsp_end_any hm (by xent))
  rename_i hg
  have hge : y.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by simpa [BitVec.ult] using hg
  have h88 : y.lo.toNat + 88 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  have h88' : 88 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 88) h88
  rw [memRegion_split_below (n := 88) h88]
  xstep 8
  obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨hi0, hi3, hwl, hil, hi32⟩ := dsp_live hrep.1 hlive
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i := zx32 hdi hi32
  have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i := hbx
  have h13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = y.a.f.toNat :=
    zx32 hsi (by cases y.a.f <;> decide)
  have hentry : EntryOK W n y t :=
    ⟨by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15, by rw [← hsp]; exact hal,
      by rw [← hsp]; exact hge, by rw [← hsp]; exact harea, hlo, hφn, hφt, by rw [← hdx]; exact BitVec.isLt _,
      hi32⟩
  have hsp88 : s.regs.rsp.toBitVec - 88#64 = t.regs.rsp.toBitVec - 88#64 := by rw [hsp]
  have htag := dsp_tag hrep.1.arena hvv
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := y.x.img.us) (by xent) hBw (fun hUd => ?_)
  obtain ⟨rd0, ad0⟩ := hUd.tag (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) (by rw [hbx]; omega)
  cases vv
  case bvar j =>
    simp only [tagOf] at htag
    xstep 1
    rw [hidx, htag]
    xrun hk stops ["infer_body__app", "infer_body__const", "infer_body__sort", "infer_body__fvar",
      "infer_body__pi", "infer_body__lam", "infer_body__let", "infer_body__proj", "infer_body__natlit",
      "infer_body__strlit"]
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end (ConLecheX86.F2.Prove.F7.KView.withEnv W) ConLecheX86.Prove.Exit.GiveUp.decline hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (dsp_end_any hm (by xent))
  case fvar i ty => dsp_arm (hfvar y R ra t i ty)
  case sort u => dsp_arm (hsort y R ra t u)
  case const c us => dsp_arm (hconst y R ra t c us)
  case app f a => dsp_arm (happ y R ra t f a)
  case lam ty b =>
    simp only [tagOf] at htag
    xstep 1
    rw [hidx, htag]
    xrun hk stops ["infer_body__app", "infer_body__const", "infer_body__sort", "infer_body__fvar",
    "infer_body__pi", "infer_body__lam", "infer_body__let", "infer_body__proj", "infer_body__natlit",
    "infer_body__strlit"]
    exact dsp_to_lam L W K (hlam y R ra t ty b)
      ⟨hsp88, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hbx, hdx, h13, rfl, hentry, hvv, hrep, hacc⟩ hsi
      (fun m hm => dsp_mem W hsp hsaved h14 h15 h88' hm)
  case forallE ty b => dsp_arm (hpi y R ra t ty b)
  case letE ty v b => dsp_arm (hlet y R ra t ty v b)
  case natLit v => dsp_arm (hnat y R ra t v)
  case strLit sx => dsp_arm (hstr y R ra t sx)
  case proj sn i pe => dsp_arm (hproj y R ra t sn i pe)

end Disp

/-! ## The theorem -/

/-- **`infer_body` meets its contract** on every host that holds its code, at every
placement `k`, for every view `W` and knot `K`, when each arm meets its interface at its label and the epilogue meets `RetGoal` (`hret`: used by the arms, not by the dispatch; it is proved as
`body_ret`). -/
theorem body_meets_of_arms [XHost] {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (L : Lim2) (W : ConLecheX86.F2.Prove.F7.KView)
    (K : EnvV → Nat → Bool → KnotH) (n : Nat)
    (_hret : ∀ y R ra t, RetGoal L W K n y R ra t)
    (hsort : ∀ y R ra t u, ArmGoal L W K "infer_body__sort" n y R ra t (.sort u))
    (hfvar : ∀ y R ra t i ty, ArmGoal L W K "infer_body__fvar" n y R ra t (.fvar i ty))
    (hconst : ∀ y R ra t c us, ArmGoal L W K "infer_body__const" n y R ra t (.const c us))
    (hnat : ∀ y R ra t m, ArmGoal L W K "infer_body__natlit" n y R ra t (.natLit m))
    (hstr : ∀ y R ra t s, ArmGoal L W K "infer_body__strlit" n y R ra t (.strLit s))
    (hlet : ∀ y R ra t ty v b, ArmGoal L W K "infer_body__let" n y R ra t (.letE ty v b))
    (hpi : ∀ y R ra t ty b, ArmGoal L W K "infer_body__pi" n y R ra t (.forallE ty b))
    (hlam : ∀ y R ra t ty b, LamGoalB L W K n y R ra t ty b)
    (happ : ∀ y R ra t f a, ArmGoal L W K "infer_body__app" n y R ra t (.app f a))
    (hproj : ∀ y R ra t sn i pe, ArmGoal L W K "infer_body__proj" n y R ra t (.proj sn i pe)) :
    (bodyC L W K n).Meets 0 (Kraken.Labels.label! "infer_body") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  have hm2 : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
      KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
  rw [emp_sepConj] at hm2
  exact (dcuts L W K n x R ra t).runs_label
    (fun | .entry => disp_region L W K hk n hsort hfvar hconst hnat hstr hlet hpi hlam happ hproj x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hm2

end ConLecheX86.F2.Prove.F7.Infer.Body

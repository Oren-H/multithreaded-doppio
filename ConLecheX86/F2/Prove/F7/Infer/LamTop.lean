import ConLecheX86.F2.Prove.F7.Infer.LamArm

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

section
variable [XHost] (L : Lim2) (W : ConLecheX86.F2.Prove.F7.KView) (K : EnvV → Nat → Bool → KnotH)

/-- The entry's cut with a wanted type (`dcuts` with `lamWC`'s registers). -/
def wcuts (P : Handle) (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts DCut where
  lab | .entry => "infer_body"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (lamWC W K P n).args y s ∧ (lamWC W K P n).acc y s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.S y.B y.x ∗ KnotWords y.S y.lim y.φ y.e ∗
          memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

/-- The jump to `infer_body__lam` with the wanted type still in `rsi`. -/
theorem dspW_to_lam {P : Handle} {n : Nat} {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp}
    {ra : Int64} {t : MachineData} {ty b : Handle} (harm : LamGoal L W K P n y R ra t ty b) {s' : MachineData}
    {M : DataMem → Prop} (hpre : ArmPre W n y t (.lam ty b) s') (hsi : s'.regs.rsi.toBitVec.toNat = P * 2 ^ 32)
    (hm : ∀ m, M m → m ⊨ ArmMem W y R ra t) :
    ExitS (fun a s' => Runs a s' ((wcuts W K P n y R ra t).Tgt ((lamWC W K P n).Outcome 0 y R ra t) 0))
      (Kraken.Labels.label! "infer_body__lam") s' M :=
  exit_runs fun m hmm => Runs.mono (harm s' hpre hsi m (hm m hmm)) (fun _ h => Or.inl h)

set_option maxHeartbeats 1600000 in
theorem dispW_region {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (P : Handle) (n : Nat)
    (h : ∀ y R ra t ty b, y.a.f = false → (P = 0 ∨ LiveE y.σ.store P) → LamGoal L W K P n y R ra t ty b)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (wcuts W K P n y R ra t).Region ((lamWC W K P n).Outcome 0 y R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hf, hlive, hP, ty, b, hvv⟩, hrep, hφn, hφt, hlo, -⟩,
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
  xrun hk
  obtain ⟨hi0, hi3, hwl, hil, hi32⟩ := dsp_live hrep.1 hlive
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i := zx32 hdi hi32
  have hidx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = y.a.i := hbx
  have h13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = y.a.f.toNat := by
    rw [hf, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsi, Nat.mul_mod_left]; rfl
  have hentry : EntryOK W n y t :=
    ⟨by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15, by rw [← hsp]; exact hal,
      by rw [← hsp]; exact hge, by rw [← hsp]; exact harea, hlo, hφn, hφt, by rw [← hdx]; exact BitVec.isLt _,
      hi32⟩
  have hsp88 : s.regs.rsp.toBitVec - 88#64 = t.regs.rsp.toBitVec - 88#64 := by rw [hsp]
  have htag := dsp_tag hrep.1.arena hvv
  simp only [tagOf] at htag
  xstep 1
  rw [hidx, htag]
  xrun hk stops ["infer_body__app", "infer_body__const", "infer_body__sort", "infer_body__fvar",
  "infer_body__pi", "infer_body__lam", "infer_body__let", "infer_body__proj", "infer_body__natlit",
  "infer_body__strlit"]
  exact dspW_to_lam L W K (h y R ra t ty b hf hP)
    ⟨hsp88, hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hbx, hdx, h13, rfl, hentry, hvv, hrep, hacc⟩ hsi
    (fun m hm => dsp_mem W hsp hsaved h14 h15 h88' hm)

/-- **`infer_body` with a wanted type**, relative to its λ arm. -/
theorem infer_body_w_meets_of {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (P : Handle) (n : Nat)
    (h : ∀ y R ra t ty b, y.a.f = false → (P = 0 ∨ LiveE y.σ.store P) → LamGoal L W K P n y R ra t ty b) :
    (lamWC W K P n).Meets 0 (Kraken.Labels.label! "infer_body") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  rw [memRegion_zero, emp_sepConj] at hmem
  have hm2 : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
      KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := hmem
  rw [emp_sepConj] at hm2
  exact (wcuts W K P n x R ra t).runs_label
    (fun | .entry => dispW_region L W K hk P n h x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hm2

include L in
/-- **`infer_body` called at a lambda with the wanted type `P` meets `lamWC W K P n`.** -/
theorem infer_body_w_meets {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k)
    {nfv : Nat} (hnfv : nfv + 512 ≤ cStackSlack)
    (hfv : (ctxOpenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nfv).Meets 0 (Kraken.Labels.label! "ctx_open"))
    {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hir : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nrc : Nat} (hnrc : nrc + 512 ≤ cStackSlack)
    (hrc : (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    {nab : Nat} (hnab : nab + 512 ≤ cStackSlack)
    (hab : (ctxCloseC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "ctx_close"))
    {npi : Nat} (hnpi : npi + 512 ≤ cStackSlack)
    (hpi : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) npi).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    {nlm : Nat} (hnlm : nlm + 512 ≤ cStackSlack)
    (hlm : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlm).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    {nso : Nat} (hnso : nso + 512 ≤ cStackSlack)
    (hso : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nso).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    {ndm : Nat} (hndm : ndm + 512 ≤ cStackSlack)
    (hdm : (ConLecheX86.Hand.Prove.F7.DomMatch.domMatchGo0FK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ndm).Meets 0 (Kraken.Labels.label! "dom_match_go0"))
    {probeT : EnvV → Bool → Handle → RM (Option Handle)} (hpU : ∀ fe e h σ, probeT fe e h σ = probeU fe e .infer h σ)
    {ngt : Nat} (hngt : ngt + 512 ≤ cStackSlack)
    (htg : (ConLecheX86.F2.Prove.F7.Infer.Entry.typeGetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) probeT ngt).Meets 0 (Kraken.Labels.label! "kr_type_get"))
    (n : Nat) (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hSt : ∀ fe e, KnotSt (K fe n e))
    (P : Handle) :
    (lamWC W K P n).Meets 0 (Kraken.Labels.label! "infer_body") :=
  infer_body_w_meets_of L W K hk P n fun y R ra t ty b hf hP =>
    lam0_goal L W K hk n P y R ra t ty b hf fun pw hpw =>
      Bind.binders_arm L W K hk hnfv hfv hnir hir hnrc hrc hnab hab hnpi hpi hnlm hlm hnso hso hndm hdm hpU hngt htg n hKM hcf hSt P pw y R ra t
        false ty b hf (fun _ => hpw) hP

end

end ConLecheX86.F2.Prove.F7.Infer.Body

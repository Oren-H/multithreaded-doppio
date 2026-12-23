import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.EnvFind

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.Hand.Lx.EnvFindP

open ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.EnvFind
open ConLecheX86.Prove.Env (EnvCells FuelCell EnvAcc CRecAt COVL visited_zero slot0_toNat ofNat_eq_zero)

variable [XHost]

/-- env_find's contract with one more result fact: outside a block phase (no overlay entry, `x.e.n = 0`) a found
constant's list base `rdx` is ENV's base. -/
def envFindPC : Contract FindArgs := { envFindC with
  res := fun x t s => envFindC.res x t s ∧ (x.e.n = 0 → x.V.findV x.st x.n ≠ none → s.regs.rdx.toBitVec = x.e.eb) }

/-- An outcome of `envFindC` is one of `envFindPC` when its result facts give `envFindPC`'s. -/
theorem outcome_p {x : FindArgs} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : envFindC.Outcome 0 x R ra t st)
    (hr : envFindC.res x t.noMem st.data.noMem → envFindPC.res x t.noMem st.data.noMem) :
    envFindPC.Outcome 0 x R ra t st := by
  rcases h with ⟨h1, h2, h3, h4⟩ | h
  · exact Or.inl ⟨h1, h2, h3, hr h4⟩
  · exact Or.inr h

/-- The cut table of `env_find` with the probe cut admitting no state. -/
def cutsP (x : FindArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.Env.EnvFind.Cut where
  lab | .entry => "env_find" | .probe _ _ => "env_find__probe"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.r9 = t.regs.r9 ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11 ∧
        envFindC.args x s ∧ envFindC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe _ _ => fun _ => False
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (envFindC.pre x t.noMem ∗ R))
    | .probe _ f => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ EnvCells s.regs.r14.toBitVec x.e ∗
          FuelCell s.regs.r14.toBitVec f) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe _ f => fun _ => f

set_option maxHeartbeats 4000000 in
/-- The entry region of `cutsP` when the overlay holds no entry: the prefix path and the empty path end with
`envFindPC`'s outcome; the path into the probe does not occur. -/
theorem r_entryP {k : Nat} (hk : XInfixAt code k) (x : FindArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (hN0 : x.e.n = 0) :
    (cutsP x R ra t).Region (envFindPC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdit, h9, h10, h11, ⟨⟨hok, hrep, ⟨v, hnv⟩, hdi⟩, hf64⟩, ⟨hsacc, heacc⟩, hrS⟩ :=
    hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc
  obtain ⟨hwE, hwO, hwM, hwR⟩ := heacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [pre_eq]
  simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
  rw [← h14, ← h15]
  have hnw := name_word_lt_nat hok hnv
  have hn0 := name_pos_nat hok hnv
  have hcap := ws_cap_nat hok
  have hdi4 : s.regs.rdi.toBitVec.toNat + 4 < x.img.us.length := by omega
  xrun hk
  ·
    have hne : (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 == 0#32) = false := by assumption
    rw [hdi] at hne
    have hw : nw x.img.us x.n ≠ 0 := by rw [nw_toNat]; exact u32_ne_zero hne
    obtain ⟨c, hfv, hc⟩ := findV_P hrep hnv hw
    have hrax : x.e.eb + BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32) * 8#64 =
          x.e.eb + BitVec.ofNat 64 (8 * nw x.img.us x.n) := by
      rw [hdi, sw64_u32_mul8, nw_toNat]
    xend
    refine outcome_p (ef_ret x.f (Nat.le_refl _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (res_some hfv ⟨nw x.img.us x.n, Or.inl ⟨hrax, rfl, hc⟩⟩ hdit h9 h10 h11) ?_)
      (fun hr => ⟨hr, fun _ _ => rfl⟩)
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [hsp, h14, h15] at hm
    xsep hm
  ·
    have hz : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    have hz' := hz
    rw [hdi] at hz'
    have hw : nw x.img.us x.n = 0 := by rw [nw_toNat]; exact u32_eq_zero hz'
    have hfv := findV_Z hrep hnv hw hN0
    xend
    refine outcome_p (ef_ret x.f (Nat.le_refl _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (res_none hfv (sw64_u32_zero hz) rfl hdit h9 h10 h11) ?_)
      (fun hr => ⟨hr, fun _ h => absurd hfv h⟩)
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
      rw [hsp, h14, h15] at hm
      xsep hm
  ·
    exfalso
    have hN : BitVec.ofNat 64 x.e.n = 0#64 := by rw [hN0]
    first
      | (have h : (BitVec.ofNat 64 x.e.n == 0#64) = false := by assumption
         rw [hN] at h; exact absurd h (by decide))
      | (have h : ¬ (BitVec.ofNat 64 x.e.n = 0#64) := by assumption
         exact h hN)
      | (have h : (0#64 == BitVec.ofNat 64 x.e.n) = false := by assumption
         rw [hN] at h; exact absurd h (by decide))

/-- The probe region of `cutsP`: its cut admits no state. -/
theorem r_probeP {k : Nat} (_hk : XInfixAt code k) (x : FindArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (d f : Nat) :
    (cutsP x R ra t).Region (envFindPC.Outcome 0 x R ra t) (.probe d f) := by
  intro s hpre
  exact False.elim hpre

theorem env_find_meets_p {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find k) :
    envFindPC.Meets 0 (Kraken.Labels.label! "env_find") := by
  intro x R ra t hcall hargs hacc hstk
  by_cases hN0 : x.e.n = 0
  · have hk' : XInfixAt code k := code_eq_text ▸ hk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨_, hdf, _⟩ := hcall
    exact (cutsP x R ra t).runs_label
      (fun | .entry => r_entryP hk' x R ra t hN0 | .probe d f => r_probeP hk' x R ra t d f)
      .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hargs, hacc,
        hstk.ret (by decide)⟩ hmem
  · exact eventually_weaken _ _ _ _ (fun st h => outcome_p h fun hr => ⟨hr, fun h0 => absurd h0 hN0⟩)
      (env_find_meets hk x R ra t hcall hargs hacc hstk)

end ConLecheX86.Hand.Lx.EnvFindP

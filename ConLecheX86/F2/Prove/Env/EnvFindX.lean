import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.Prove.F9.Exh

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Env

variable [XHost]

/-- **`envFindC` with the exit named**: a give-up of `env_find` is at `cl_exhausted` (the only
give-up of its text); its `ends` is `GiveUpAt t a s ∧ a = cl_exhausted`. -/
def envFindX : Contract FindArgs := ConLecheX86.Prove.F9.Exh.exh envFindC

end ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.Env.EnvFindX

open ConLecheX86.Prove.Env ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.EnvFind
open ConLecheX86.Prove.Env.EnvFind (any_frame)

variable [XHost]

/-- A return of `env_find` (as `EnvFind.ef_ret`), for `envFindX`. -/
theorem ef_retX {x : FindArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (f' : Nat) (hf' : f' ≤ x.f)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : envFindC.res x t st)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ EnvCells t.regs.r14.toBitVec x.e ∗
        FuelCell t.regs.r14.toBitVec f') ∗ R)) :
    envFindX.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [envFindX, ConLecheX86.Prove.F9.Exh.exh, envFindC, BitVec.sub_zero, memRegion_zero,
    SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right f' (SepProp.pure_intro hf')

/-- The end at `cl_exhausted` (as `EnvFind.ef_exh`), for `envFindX`: the give-up form AND the exit's name. -/
theorem ef_exhX {x : FindArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) :
    envFindX.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, rfl⟩, SepProp.Satisfies.mono hP hm⟩

set_option maxHeartbeats 4000000 in
theorem r_entryX {k : Nat} (hk : XInfixAt code k) (x : FindArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (envFindX.Outcome 0 x R ra t) .entry := by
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
    refine ef_retX x.f (Nat.le_refl _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (res_some hfv ⟨nw x.img.us x.n, Or.inl ⟨hrax, rfl, hc⟩⟩ hdit h9 h10 h11) ?_
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [hsp, h14, h15] at hm
    xsep hm
  ·
    have hz : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    have hN : BitVec.ofNat 64 x.e.n = 0#64 := by assumption
    have hz' := hz
    rw [hdi] at hz'
    have hw : nw x.img.us x.n = 0 := by rw [nw_toNat]; exact u32_eq_zero hz'
    have hN0 : x.e.n = 0 := ofNat_eq_zero hN (by have := hrep.n_le; simp only [COVL] at this; omega)
    have hfv := findV_Z hrep hnv hw hN0
    xend
    refine ef_retX x.f (Nat.le_refl _) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept (res_none hfv (sw64_u32_zero hz) rfl hdit h9 h10 h11) ?_
    · show m ⊨ _
      simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
      rw [hsp, h14, h15] at hm
      xsep hm
  ·
    have hz : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := by assumption
    have hz' := hz
    rw [hdi] at hz'
    have hw : nw x.img.us x.n = 0 := by rw [nw_toNat]; exact u32_eq_zero hz'
    xcut (.probe 0 x.f)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdit, h9, h10, h11, hdi, rfl, ?_,
        sw64_u32_zero hz, rfl, visited_zero _ _, Nat.le_refl _⟩,
        ⟨hok, hrep, ⟨v, hnv⟩, hw, hf64⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, ⟨hwE, hwO, hwM, hwR⟩, hrS⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec &&& 2097151#32)).toNat = _
      rw [slot0_toNat, hdi]
    · simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
      xsep hm
    · exact hf64

set_option maxHeartbeats 4000000 in
theorem r_probeX {k : Nat} (hk : XInfixAt code k) (x : FindArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (d f : Nat) :
    (cuts x R ra t).Region (envFindX.Outcome 0 x R ra t) (.probe d f) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdit, h9, h10, h11, hdi, hsi, hcx, hax, hdx, hvis, hff⟩,
    ⟨hok, hrep, ⟨v, hnv⟩, hw, hf64⟩, ⟨hsacc, heacc, hrS⟩⟩ := hpre
  have hnw := name_word_lt_nat hok hnv
  have hn0 := name_pos_nat hok hnv
  have hcap := ws_cap_nat hok
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc
  obtain ⟨hwE, hwO, hwM, hwR⟩ := heacc
  have hwM' : WrOK s.regs.rsi.toBitVec (8 * x.e.mws.length) := by rw [hsi]; exact hwM
  simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
  rw [← hsi]
  have hml := hrep.mws_len
  have hcl : s.regs.rcx.toBitVec.toNat < x.e.mws.length := by rw [hcx, hml]; exact chain_lt _ _
  have hn32 := name_lt32_nat hok hnv
  have hnz0 := name_ne_zero_nat hok hnv
  have hidx : (s.regs.rcx.toBitVec * 8#64).toNat / 8 = chain x.n d :=
    idx0 hcx (by have := chain_lt x.n d; simp only [SLOTS] at this; omega)
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  xrun hk
  ·
    xend
    exact ef_exhX hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 hdf hkept
  ·
    have hnz : (x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64 == 0#64) = false := by
      assumption
    have hne : (BitVec.setWidth 32 (x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64) ==
        BitVec.setWidth 32 s.regs.rdi.toBitVec) = false := by assumption
    have hcf : (BitVec.ofNat 64 f).ult 1#64 = false := by assumption
    rw [hidx] at hnz hne
    change (x.e.mws.getD (chain x.n d) 0 == 0#64) = false at hnz
    change (BitVec.setWidth 32 (x.e.mws.getD (chain x.n d) 0) == BitVec.setWidth 32 s.regs.rdi.toBitVec) = false
      at hne
    have h1 : x.e.mws.getD (chain x.n d) 0 ≠ 0#64 := by
      intro h; rw [h] at hnz; exact absurd hnz (by decide)
    have h2 : fld (x.e.mws.getD (chain x.n d) 0) 0 32 ≠ x.n := by
      intro h; rw [(low_eq_iff hdi hn32).mpr h] at hne; simp at hne
    have hf1 : 1 ≤ f := by
      refine Nat.le_of_not_lt fun h => ?_
      have h0 : f = 0 := by omega
      subst h0; exact absurd hcf (by decide)
    xcut (.probe (d + 1) (f - 1))
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdit, h9, h10, h11, hdi, hsi, slot_succ_toNat hcx, hax, hdx,
        hvis.succ h1 h2, by omega⟩, ⟨hok, hrep, ⟨v, hnv⟩, hw, hf64⟩,
        ⟨hwS, hwB, hwA, hwL, hwP⟩, ⟨hwE, hwO, hwM, hwR⟩, hrS⟩
    · rw [fuel_dec hf1 (by omega), hsi] at hm
      simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
      xsep hm
    · show f - 1 < f
      omega
  ·
    have hz : x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64 = 0#64 := by assumption
    rw [hidx] at hz
    change x.e.mws.getD (chain x.n d) 0 = 0#64 at hz
    have hfv := findV_O_none hrep hnv hw hnz0 hvis hz
    xend
    refine ef_retX f hff (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (res_none hfv hax hdx hdit h9 h10 h11) ?_
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [hsp, h14, h15, hsi] at hm
    xsep hm
  ·
    have heq : BitVec.setWidth 32 (x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64) =
        BitVec.setWidth 32 s.regs.rdi.toBitVec := by assumption
    rw [hidx] at heq
    have hl : fld (x.e.mws.getD (chain x.n d) 0) 0 32 = x.n := (low_eq_iff hdi hn32).mp heq
    obtain ⟨c, o, hfv, hslot, ho, hc⟩ := findV_O_hit hrep hnz0 hvis hl
    have hslot' : x.e.mws.getD (chain x.n d) 0#64 = pack x.n o := hslot
    have hrax : x.e.rb + (x.e.mws.getD (BitVec.toNat (s.regs.rcx.toBitVec * 8#64) / 8) 0#64 >>> 32) * 8#64 =
        x.e.rb + BitVec.ofNat 64 (8 * o) := by
      rw [hidx, hslot', pack_shr_mul8 hn32 ho]
    xend
    refine ef_retX f hff (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      (res_some hfv ⟨o, Or.inr ⟨hrax, rfl, hc⟩⟩ hdit h9 h10 h11) ?_
    show m ⊨ _
    simp only [StoreCells2, HotCellsApp2, HotCells, EnvCells, FuelCell]
    rw [hsp, h14, h15, hsi] at hm
    xsep hm

/-- `env_find`'s code meets `envFindX`: the two regions composed (as `EnvFind.envFind_meets_code`). -/
theorem envFind_meets_codeX {k : Nat} (hk : XInfixAt code k) :
    envFindX.Meets 0 (Kraken.Labels.label! "env_find") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entryX hk x R ra t | .probe d f => r_probeX hk x R ra t d f)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

theorem env_find_meetsX {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.env_find k) :
    envFindX.Meets 0 (Kraken.Labels.label! "env_find") :=
  envFind_meets_codeX (code_eq_text ▸ hk)

end ConLecheX86.F2.Prove.Env.EnvFindX

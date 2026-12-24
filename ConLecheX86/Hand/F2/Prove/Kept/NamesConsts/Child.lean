import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Arms
import ConLecheX86.Hand.F2.Prove.Kept.NamesConsts.Let

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Hand.Lp (UsedSpec LpInvU DictOK Claim stepU kidsU uAll cat2)
open ConLecheX86.Hand.Prove.Lpu (UArgs UCells RCells tOff tOff8 tWords uidx uslot idx_eq idx_eq32 slot_cells slot_rd lpuMC lpuC lpuQ)
open ConLecheX86.F2.Prove.Kept.Fresh (RArgs rwCells RwRes FreshW NameOK rd_unit64)
open ConLecheX86.F2.Prove.Kept.Fresh.E (Kid any_front SetRuns)
open ConLecheX86.Prove.Kept.Fresh (Bin nodes_of_viewE viewE_of_decodeE crGo_vis)

namespace ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

variable [XHost]

/-- The registers that a jump to another routine hands on. -/
structure Same (t s : MachineData) : Prop where
  rsp : s.regs.rsp = t.regs.rsp
  rdi : s.regs.rdi = t.regs.rdi
  sv : Kraken.X64.SysV.SavedRegs t s
  df : s.df = false

/-- Where a run stops that was entered by a jump. -/
theorem NOut.jump {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} (h : Same t s) {st : MachineState} (ho : NOut x R ra s st) : NOut x R ra t st := by
  obtain ⟨hrs, -, ⟨hbx, hbp, h12, h13, h14, h15⟩, -⟩ := h
  have hsave : ∀ {d : MachineData}, Kraken.X64.SysV.SavedRegs s d → Kraken.X64.SysV.SavedRegs t d := by
    rintro d ⟨a1, a2, a3, a4, a5, a6⟩
    exact ⟨a1.trans hbx, a2.trans hbp, a3.trans h12, a4.trans h13, a5.trans h14, a6.trans h15⟩
  unfold NOut NGot at ho ⊢
  rw [hrs, h13, h14, h15] at ho
  rcases ho with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h1, h2, hsave h3, h4, h5⟩
  · exact .inr (.inl ⟨h1, hsave h2, h3, h4⟩)
  · exact .inr (.inr ⟨⟨h1.1, h1.2.1.trans h14, h1.2.2.1.trans h15, h1.2.2.2.1, ⟨rfl, rfl, rfl, rfl⟩⟩, h2, h3⟩)

/-- What a call is given, handed on by a jump. -/
theorem NPre.jump {x : NArgs} {R : SepProp} {ra : Int64} {t s : MachineData} {m : Mem 64} (h : NPre x R ra t) (hs : Same t s)
    (hm : m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.st0 t.regs.rsp.toBitVec ∗ R)) : NPre x R ra { s with dmem := m } := by
  obtain ⟨hrs, hdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf⟩ := hs
  refine ⟨?_, h.good, ?_, ?_, h.dec, ?_, ?_, ?_, hdf, ?_⟩
  · show Fix x s.regs.r14.toBitVec s.regs.r15.toBitVec
    rw [h14, h15]; exact h.fix
  · show s.regs.rbx.toBitVec = _
    rw [hbx]; exact h.rbx
  · show s.regs.rdi.toBitVec.toNat = _
    rw [hdi]; exact h.rdi
  · show StackArea _ s.regs.rsp.toBitVec
    rw [hrs]; exact h.area
  · show _ ≤ s.regs.rsp.toBitVec.toNat
    rw [hrs]; exact h.room
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrs]; exact h.al
  · show m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x x.st0 s.regs.rsp.toBitVec ∗ R)
    rw [hrs, h14, h15]; exact hm

/-- **`lpu_go_m` for a node that is resolved**: its names, and no mark. -/
theorem lpm_runs (hlpm : lpuMC.Meets 0 (Kraken.Labels.label! "lpu_go_m")) {x : NArgs} {R : SepProp} {ra : Int64} {t : MachineData} (hp : NPre x R ra t) (hl : x.r.st.hasLP x.r.h = true)
    (hc : t.regs.rcx.toBitVec = uidx t.regs.rdi.toBitVec) (hv : x.r.vis.contains x.r.h = true) : Runs (Kraken.Labels.label! "lpu_go_m") t (NOut x R ra t) := by
  obtain ⟨hfix, hG, hbx, hdi, hdec, harea, hroom, hal, hdf, hmem⟩ := hp
  have hcell : ∀ v : NSt, v.vis = x.r.vis → v.us = x.r.us → NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v t.regs.rsp.toBitVec ∗ R =
      UCells (x.lp t.regs.r14.toBitVec t.regs.r15.toBitVec x.st0 x.r.h) v.D v.dw v.ws t.regs.rsp.toBitVec ∗ (((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.r.lit) ∗ R) := by
    intro v h1 h2
    have e : v = { x.st0 with D := v.D, dw := v.dw, ws := v.ws } := by cases v; cases h1; cases h2; rfl
    rw [e, ncells_lp (c := x.r.h), sepConj_assoc]
  rw [hcell x.st0 rfl rfl] at hmem
  have hcall : Kraken.X64.SysV.Call 0 (Satisfies (lpuMC.pre (x.lp t.regs.r14.toBitVec t.regs.r15.toBitVec x.st0 x.r.h) t.noMem ∗ (((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.r.lit) ∗ R))) ra t := by
    refine ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h) (sat_split_retCell (F := memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ _) ?_)⟩
    rw [memRegion_zero, emp_sepConj]
    exact hmem
  have hkn := kid_kind hdec
  refine Runs.mono (hlpm (x.lp t.regs.r14.toBitVec t.regs.r15.toBitVec x.st0 x.r.h) _ ra t hcall ⟨⟨rfl, rfl, hbx, hdi, wf2_marks hfix.wf x.r.vis, hG.ar, hkn, hfix.used, hG.inv, hG.dict, hG.len,
    (by have := hfix.lim; show x.r.lo.toNat + 32 ≤ x.r.lim.toNat; lia), hfix.rtop⟩, hl, hc, trivial⟩
    ⟨hfix.wrB, hfix.rdS.sub 56 8 (by decide), hfix.wrR, hfix.wrT, harea⟩ ?_) ?_
  · have := harea.guard (slack := 0) (by have := harea.1; lia)
    exact this
  · rintro st (⟨hpc, ⟨hrsp, hdf', hsv, hm⟩, -, -⟩ | ⟨⟨hg, ha⟩, hany⟩)
    · have hm2 := sat_join_owned (by decide) (Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_join_owned (by decide) h) hm)
      rw [memRegion_zero, emp_sepConj] at hm2
      simp only [lpuMC, ConLecheX86.Hand.Prove.Lpu.lpuMQ, lpuQ, sepExists_sepConj_left, sepExists_sepConj_right] at hm2
      obtain ⟨hh, hh1, hh2⟩ := hm2
      obtain ⟨D', dw', ws', hh1⟩ := hh1
      dsimp only at hh1
      rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, hh1⟩ := hh1
      refine .inl ⟨hpc, hrsp, hsv, hdf', { x.st0 with D := D', dw := dw', ws := ws' }, h5, crGo_vis hv, ⟨hG.ar, hG.fr, h1, h2, h3, h4⟩, ?_⟩
      rw [hcell _ rfl rfl]
      exact ⟨hh, hh1, hh2⟩
    · refine .inr (.inr ⟨hg, ha, any_front hany⟩)

/-! ## The child -/

inductive CCut
  | entry
  | kept (v : NSt)
  | go
  | lpm

/-- The table of `names_consts_child`'s cuts: the two routines it jumps to are cuts. -/
def ccuts (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CCut where
  lab
    | .entry => "names_consts_child" | .kept .. => "names_consts_child__kept" | .go => "names_consts_go" | .lpm => "lpu_go_m"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false ∧ NPre x R ra t
    | .kept v => fun s => (s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false) ∧ NPre x R ra t ∧ Kid x.r x.r.h x.r.vis = some (true, v.vis) ∧ Good x v ∧ s.regs.rcx.toBitVec = uidx t.regs.rdi.toBitVec ∧
        v.ws.getD (2 * uslot t.regs.rdi.toBitVec) 0#64 = t.regs.rdi.toBitVec
    | .go => fun s => Same t s ∧ NPre x R ra t ∧ x.r.st.hasLP x.r.h = true ∧ x.r.vis.contains x.r.h = false
    | .lpm => fun s => Same t s ∧ NPre x R ra t ∧ x.r.st.hasLP x.r.h = true ∧ x.r.vis.contains x.r.h = true ∧ s.regs.rcx.toBitVec = uidx t.regs.rdi.toBitVec
  mem
    | .entry | .go | .lpm => fun _ => Satisfies (OMem x R ra t x.st0)
    | .kept v => fun _ => Satisfies ((memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v (t.regs.rsp.toBitVec - 8#64) ∗ R))
  meas
    | .entry => fun _ => 2
    | .kept .. | .go | .lpm => fun _ => 1

/-- **The walk itself**: a jump. -/
theorem c_go (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hgo : ∀ s, NPre x R ra s → x.r.st.hasLP x.r.h = true → x.r.vis.contains x.r.h = false →
    Runs (Kraken.Labels.label! "names_consts_go") s (NOut x R ra s)) : (ccuts x R ra t).Region (NOut x R ra t) .go := by
  intro s hpre m hm
  obtain ⟨hs, hp, h1, h2⟩ := hpre
  exact Runs.mono (hgo _ (hp.jump hs hm) h1 h2) fun st h => .inl (NOut.jump (s := { s with dmem := m }) ⟨hs.rsp, hs.rdi, hs.sv, hs.df⟩ h)

/-- **A resolved child**: a jump to `lpu_go_m`. -/
theorem c_lpm (hlpm : lpuMC.Meets 0 (Kraken.Labels.label! "lpu_go_m")) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : (ccuts x R ra t).Region (NOut x R ra t) .lpm := by
  intro s hpre m hm
  obtain ⟨hs, hp, h1, h2, h3⟩ := hpre
  exact Runs.mono (lpm_runs hlpm (hp.jump hs hm) h1 (by show s.regs.rcx.toBitVec = uidx s.regs.rdi.toBitVec; rw [h3, hs.rdi]) h2) fun st h =>
    .inl (NOut.jump (s := { s with dmem := m }) ⟨hs.rsp, hs.rdi, hs.sv, hs.df⟩ h)

set_option maxHeartbeats 1000000 in
/-- **A kept mask is read**, and the call comes back. -/
theorem c_kept {k : Nat} (hk : XInfixAt childCode k) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (v : NSt) : (ccuts x R ra t).Region (NOut x R ra t) (.kept v) := by
  xenter hk
  obtain ⟨⟨hrs, hsv, hdf⟩, hp, h1, hG, hcx, hkey⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsv
  have hwT : WrOK (s.regs.rbx.toBitVec + tOff) (8 * tWords) := by rw [hbx, hp.rbx]; exact hp.fix.wrT
  have hcl := kept_claim hp.fix.wf hG (by rw [hp.rdi]; exact hp.dec) hkey
  rw [hp.rdi] at hcl
  obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) t.regs.rdi.toBitVec hwT
  have hroom := hp.room
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := hp.area.guard (slack := 0) (by lia)
    rw [hrs]; simpa using this.1
  show wpS _ _ _ _ (Satisfies ((memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v (t.regs.rsp.toBitVec - 8#64) ∗ R)))
  rw [ncells_eq (G := s.regs.rbx.toBitVec) (by rw [hbx, hp.rbx]), nopen_slot t.regs.rdi.toBitVec hG.len]
  rw [← hcx] at hKr hMr ⊢
  rw [← hrs, ← h14, ← h15]
  xrun hk
  xend
  refine .inl ⟨rfl, by show s.regs.rsp.toBitVec + 8#64 = _; rw [hrs], hsv, hdf, v, hcl, h1, hG, ?_⟩
  rw [ncells_eq (G := s.regs.rbx.toBitVec) (by rw [hbx, hp.rbx]), nopen_slot t.regs.rdi.toBitVec hG.len, ← hcx, ← hrs, ← h14, ← h15, area8 (by rw [hrs]; lia)]
  refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
  xsep hm

set_option maxHeartbeats 2000000 in
/-- **The child's bits and its slot.** -/
theorem c_entry {k : Nat} (hk : XInfixAt childCode k) (hset : ∀ n, SetRuns n) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) : (ccuts x R ra t).Region (NOut x R ra t) .entry := by
  xenter hk
  obtain ⟨hr, hdf, hp⟩ := hpre
  have hG := hp.good
  have hsame : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec → s2.regs.rdi = s.regs.rdi → Kraken.X64.SysV.SavedRegs s s2 → s2.df = false → Same t s2 := by
    intro s2 h1 h2 h3 h4
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3
    rw [hr] at h1 h2 a1 a2 a3 a4 a5 a6
    exact ⟨UInt64.toBitVec_inj.mp h1, h2, ⟨a1, a2, a3, a4, a5, a6⟩, h4⟩
  have hrs : s.regs.rsp = t.regs.rsp := by rw [hr]
  have hwB : RdOK s.regs.r15.toBitVec (4 * x.r.us.length) := by rw [hr]; exact hp.fix.wrB
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.r.us.length) := hwB
  have hwT : WrOK (s.regs.rbx.toBitVec + tOff) (8 * tWords) := by rw [hr, hp.rbx]; exact hp.fix.wrT
  have hgR : s.regs.rbx.toBitVec = x.R := by rw [hr, hp.rbx]
  have hroom := hp.room
  have hR0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := hp.area.guard (slack := 0) (by lia)
    rw [hrs]; simpa using this.1
  have hW8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := by
    have := (hp.area.guard (slack := 8) (by lia)).2
    rw [hrs]; exact this.within (by simp)
  have hR8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := RdOK.of_wr hW8
  obtain ⟨w, hw⟩ := viewE_of_decodeE hp.dec
  obtain ⟨hr1, hr2⟩ := unit_room hp.fix.wf hG.ar hw
  have hdi : s.regs.rdi.toBitVec.toNat = x.r.h := by rw [hr]; exact hp.rdi
  have hlp : (x.r.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 512#32 = 0#32) ↔ x.r.st.hasLP x.r.h = false := by rw [hdi]; exact kid_lp hG hp.dec
  have hrb : (x.r.us.getD s.regs.rdi.toBitVec.toNat 0#32 &&& 1024#32 = 0#32) ↔ x.r.vis.contains x.r.h = true := by rw [hdi]; exact kid_res hG hp.dec
  try simp only [Handle] at hr1 hr2 hdi
  have hix : s.regs.rdi.toBitVec.toNat < x.r.us.length := by lia
  obtain ⟨hKr, hMr⟩ := slot_rd (b := s.regs.rbx.toBitVec) s.regs.rdi.toBitVec hwT
  show wpS _ _ _ _ (Satisfies (OMem x R ra t x.st0))
  have hmem : ∀ v : NSt, OMem x R ra t v = (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (NOpen s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec x v s.regs.rsp.toBitVec ∗ R) :=
    fun v => omem_eq ⟨hrs, ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]⟩, hdf, by rw [hr]⟩ hp.rbx
  have hkmem : ∀ v : NSt, (memRegion (t.regs.rsp.toBitVec - 8#64) 8 ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) ∗ (NCells t.regs.r15.toBitVec t.regs.r14.toBitVec x v (t.regs.rsp.toBitVec - 8#64) ∗ R) =
      (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) ∗ (NOpen s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rbx.toBitVec x v (s.regs.rsp.toBitVec - 8#64) ∗ R) := by
    intro v
    rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, hr]
  have hsvt : Kraken.X64.SysV.SavedRegs t s := ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]⟩
  have hat : ∀ s2 : MachineData, s2.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 → s2.regs.rdi = s.regs.rdi → Kraken.X64.SysV.SavedRegs s s2 → s2.df = false → AtCall x x.st0 x.r.h s2 := by
    intro s2 h1 h2 h3 h4
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3
    have hN := sub8_toNat (p := s.regs.rsp.toBitVec) (lo := x.r.lo.toNat) (by rw [hrs]; lia)
    have hal := hp.al
    rw [← hrs] at hal hroom
    refine ⟨by rw [a5, a6, hr]; exact hp.fix, hG, by rw [a1, hgR], by rw [h2]; exact hdi, ?_, by rw [h1, hN]; lia, by rw [h1, hN]; lia, h4⟩
    have := hp.area.below (n := 16) (by rw [← hrs]; lia)
    rw [h1, hrs, show t.regs.rsp.toBitVec - 8#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact this
  have hmiss : ∀ (s' : MachineData) (v' : NSt) (a : Int64), AtMissing s.regs.r13.toBitVec ⟨s', a⟩ → Kraken.X64.SysV.SavedRegs s s' → s'.df = false → Kid x.r x.r.h x.r.vis = some (false, v'.vis) →
      Good x v' → s'.dmem ⊨ NCells s.regs.r15.toBitVec s.regs.r14.toBitVec x v' (s.regs.rsp.toBitVec - 8#64) ∗ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)) →
      NOut x R ra t ⟨s', a⟩ := by
    intro s' v' a hat' hsv' hdf' h1 hg' hm
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsv'
    rw [hr] at hat' a1 a2 a3 a4 a5 a6 hm
    refine .inr (.inl ⟨hat', ⟨a1, a2, a3, a4, a5, a6⟩, hdf', v', h1, hg', ?_⟩)
    show s'.dmem ⊨ _
    rw [ncells_push (x := x) (v := v') (p := t.regs.rsp.toBitVec) (by lia)]
    exact Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  rw [hmem, nopen_slot s.regs.rdi.toBitVec hG.len, area8 (by rw [hrs]; lia)]
  obtain ⟨H, hH⟩ : ∃ H, uidx s.regs.rdi.toBitVec = H := ⟨_, rfl⟩
  rw [hH] at hKr hMr ⊢
  simp only [NArgs.st0]
  xrun hk
  ·
    have hl1 := bit_true hlp (by assumption)
    rw [idx_eq, hH]
    xrun hk
    ·
      have hkey : x.ws.getD (2 * uslot s.regs.rdi.toBitVec) 0#64 = s.regs.rdi.toBitVec := by assumption
      xcut (.kept x.st0)
      · exact ⟨⟨hrs, hsvt, hdf⟩, hp, crGo_vis (hrb.1 (by assumption)), hG, by rw [← hr]; exact hH.symm, by rw [← hr]; exact hkey⟩
      · rw [hkmem, nopen_slot s.regs.rdi.toBitVec hG.len, hH]
        simp only [NArgs.st0]
        xsep hm
    ·
      have hkey : x.ws.getD (2 * uslot s.regs.rdi.toBitVec) 0#64 = s.regs.rdi.toBitVec := by assumption
      have hnc := bit_false hrb (by assumption)
      refine wpS_nset hset (x := x) (v := x.st0) (c := x.r.h) (F := ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ H) ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)) ?_ hp.dec hnc rfl (by xtgt) ?_ ?_ ?_ ?_
      · exact hat _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf
      · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, nopen_slot s.regs.rdi.toBitVec hG.len, hH]
        simp only [NArgs.st0]
        xent
      · intro s' v' h1 hg' _ _ hws _
        rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
        unfold NOpen
        xrun hk
        xcut (.kept v')
        · exact ⟨⟨hrs, hsvt, rfl⟩, hp, h1, hg', by rw [← hr]; exact hH.symm, by rw [← hr, hws]; exact hkey⟩
        · rw [hkmem]
          unfold NOpen
          xsep hm
      · intro s' v' h1 hg' hsv' hdf' hdx hm
        refine Runs.done (.inl (hmiss s' v' _ (.inl ⟨rfl, congrArg UInt64.toBitVec hdx⟩) hsv' hdf' h1 hg' ?_))
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ H))) hm
      · intro ra' a' s' hg ha hm
        exact Runs.done (.inl (out_give (ra' := ra') hsvt hg ha (any_front (any_front hm))))
    ·
      xcut (.go)
      · exact ⟨hsame _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hp, hl1, bit_false hrb (by assumption)⟩
      · rw [hmem, nopen_slot s.regs.rdi.toBitVec hG.len, hH, area8 (by rw [hrs]; lia)]
        simp only [NArgs.st0]
        xsep hm
    ·
      xcut (.lpm)
      · exact ⟨hsame _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf, hp, hl1, hrb.1 (by assumption), by rw [← hr]; exact hH.symm⟩
      · rw [hmem, nopen_slot s.regs.rdi.toBitVec hG.len, hH, area8 (by rw [hrs]; lia)]
        simp only [NArgs.st0]
        xsep hm
  ·
    have hl0 := hlp.1 (by assumption)
    have hnc := bit_false hrb (by assumption)
    refine wpS_nset hset (x := x) (v := x.st0) (c := x.r.h) (F := memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)) ?_ hp.dec hnc rfl (by xtgt) ?_ ?_ ?_ ?_
    · exact hat _ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hdf
    · rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR, nopen_slot s.regs.rdi.toBitVec hG.len, hH]
      simp only [NArgs.st0]
      xent
    · intro s' v' h1 hg' _ _ _ _
      rw [ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen
      xrun hk
      xend
      refine .inl ⟨rfl, by show s.regs.rsp.toBitVec + 8#64 = _; rw [hrs], hsvt, rfl, v', by rw [used_none hp.fix.used hp.dec hl0]; exact Claim.nil _, h1, hg', ?_⟩
      rw [← hr, ncells_eq (G := s.regs.rbx.toBitVec) hgR]
      unfold NOpen
      rw [area8 (by rw [hrs]; lia)]
      refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
      xsep hm
    · intro s' v' h1 hg' hsv' hdf' hdx hm
      exact Runs.done (.inl (hmiss s' v' _ (.inl ⟨rfl, congrArg UInt64.toBitVec hdx⟩) hsv' hdf' h1 hg' hm))
    · intro ra' a' s' hg ha hm
      exact Runs.done (.inl (out_give (ra' := ra') hsvt hg ha (any_front (any_front hm))))
  ·
    have hl0 := hlp.1 (by assumption)
    xend
    refine .inl ⟨rfl, by show s.regs.rsp.toBitVec + 8#64 = _; rw [hrs], hsvt, hdf, x.st0, by rw [used_none hp.fix.used hp.dec hl0]; exact Claim.nil _, crGo_vis (hrb.1 (by assumption)), hG, ?_⟩
    rw [← hr, ncells_eq (G := s.regs.rbx.toBitVec) hgR, nopen_slot s.regs.rdi.toBitVec hG.len, hH, area8 (by rw [hrs]; lia)]
    simp only [NArgs.st0]
    refine Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
    xsep hm

/-! ## Every run -/

/-- The mask walk's three routines and `res_walk_set`, which the walk calls. -/
structure Callees : Prop where
  set : ∀ n, SetRuns n
  lpu : lpuC.Meets 0 (Kraken.Labels.label! "lpu_go")
  lpm : lpuMC.Meets 0 (Kraken.Labels.label! "lpu_go_m")

/-- A run of `names_consts_go`, whose calls are runs of the two routines on smaller handles. -/
theorem go_run {k : Nat} (hk : XInfixAt goCode k) (hc : Callees) (x : NArgs) (hgo : GoRuns x.r.h) (hch : ChildRuns x.r.h) (R : SepProp) (ra : Int64) (t : MachineData) (hp : NPre x R ra t)
    (hl : x.r.st.hasLP x.r.h = true) (hn : x.r.vis.contains x.r.h = false) : Runs (Kraken.Labels.label! "names_consts_go") t (NOut x R ra t) := by
  have hreg : ∀ i : GCut, (gcuts x R ra t).Region (NOut x R ra t) i := fun i =>
    match i with
    | .entry => r_entry hk x R ra t
    | .two f a => r_two hk x R ra t f a
    | .awalk f a => r_awalk hk hc.lpm x hgo R ra t f a
    | .anone f a => r_anone hk hc.set x R ra t f a
    | .ares f a => r_ares hk hc.set x R ra t f a
    | .akept f a v => r_akept hk x R ra t f a v
    | .b f a v => r_b hk x R ra t f a v
    | .bwalk f a v => r_bwalk hk hc.lpm x hgo R ra t f a v
    | .bnone f a v => r_bnone hk hc.set x R ra t f a v
    | .bres f a v => r_bres hk hc.set x R ra t f a v
    | .bkept f a v w => r_bkept hk x R ra t f a v w
    | .put v => r_put hk x R ra t v
    | .const c us => r_const hk hc.lpu x R ra t c us
    | .sort u => r_sort hk hc.lpu x R ra t u
    | .proj sn i e => r_proj hk x R ra t sn i e
    | .lett ty w b => r_lett hk x hch R ra t ty w b
    | .one c => r_one hk x hch R ra t c
    | .missing v => r_missing x R ra t v
  obtain ⟨hfix, hG, hbx, hdi, hdec, harea, hroom, hal, hdf, hmem⟩ := hp
  exact (gcuts x R ra t).runs_label hreg .entry rfl ⟨rfl, hdf, fun hg => ⟨hfix, hG, hbx, hdi, hdec, harea, hg, hal, hl, hn⟩, harea.1, hfix.rdS, hfix.wrB, hfix.wf, hG.ar, hdec, hdi⟩ hmem

/-- A run of `names_consts_child`, whose jump is a run of `names_consts_go` on the same handle. -/
theorem child_run {k : Nat} (hk : XInfixAt childCode k) (hc : Callees) (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData) (hp : NPre x R ra t)
    (hgo : ∀ s, NPre x R ra s → x.r.st.hasLP x.r.h = true → x.r.vis.contains x.r.h = false → Runs (Kraken.Labels.label! "names_consts_go") s (NOut x R ra s)) :
    Runs (Kraken.Labels.label! "names_consts_child") t (NOut x R ra t) := by
  have hreg : ∀ i : CCut, (ccuts x R ra t).Region (NOut x R ra t) i := fun i =>
    match i with
    | .entry => c_entry hk hc.set x R ra t
    | .kept v => c_kept hk x R ra t v
    | .go => c_go x R ra t hgo
    | .lpm => c_lpm hc.lpm x R ra t
  exact (ccuts x R ra t).runs_label hreg .entry rfl ⟨rfl, hp.df, hp⟩ hp.mem

/-- **Every run of the two routines**, by induction on the handle. -/
theorem all_runs {k k' : Nat} (hk : XInfixAt goCode k) (hk' : XInfixAt childCode k') (hc : Callees) : ∀ n, GoRuns n ∧ ChildRuns n := by
  intro n
  induction n with
  | zero => exact ⟨fun x _ _ _ h => absurd h (Nat.not_lt_zero _), fun x _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hgo : ∀ (x : NArgs) (R : SepProp) (ra : Int64) (t : MachineData), x.r.h < n + 1 → NPre x R ra t → x.r.st.hasLP x.r.h = true → x.r.vis.contains x.r.h = false →
        Runs (Kraken.Labels.label! "names_consts_go") t (NOut x R ra t) := fun x R ra t hx hp hl hn =>
      go_run hk hc x (fun y R ra t hy => ih.1 y R ra t (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx))) (fun y R ra t hy => ih.2 y R ra t (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx))) R ra t hp hl hn
    exact ⟨hgo, fun x R ra t hx hp => child_run hk' hc x R ra t hp fun s hs hl hn => hgo x R ra s hx hs hl hn⟩

/-- Every run of `names_consts_child`. -/
theorem child_runs {k k' : Nat} (hk : XInfixAt goCode k) (hk' : XInfixAt childCode k') (hc : Callees) {x : NArgs} {R : SepProp} {ra : Int64} {t : MachineData} (hp : NPre x R ra t) :
    Runs (Kraken.Labels.label! "names_consts_child") t (NOut x R ra t) := (all_runs hk hk' hc (x.r.h + 1)).2 x R ra t (Nat.lt_succ_self _) hp

end ConLecheX86.Hand.F2.Prove.Kept.NamesConsts

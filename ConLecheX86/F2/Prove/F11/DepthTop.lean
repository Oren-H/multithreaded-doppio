import ConLecheX86.F2.Prove.F11.DepthGo
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.DepthGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.DepthGo

open ConLecheX86.F2.Prove.F11.WalkFuelCode
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)

variable [XHost]

/-! ## Frames -/

omit [XHost] in
/-- The top 16 bytes of the stack area, as two cells. -/
theorem area_top2 (lo r : BitVec 64) (h : lo.toNat + 16 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion lo ((r - 16#64).toNat - lo.toNat)) := by
  have hr := r.isLt
  have e : r.toNat - lo.toNat = ((r - 16#64).toNat - lo.toNat) + 8 + 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e, memRegion_split lo _ 8 (by lia), memRegion_split lo _ 8 (by lia)]
  have a1 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat) = r - 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have a2 : lo + BitVec.ofNat 64 ((r - 16#64).toNat - lo.toNat + 8) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [a1, a2]
  simp only [sepConj_assoc]
  rw [sepConj_comm (memRegion lo ((r - 16#64).toNat - lo.toNat))]
  simp only [sepConj_assoc]
  rw [sepConj_left_comm (memRegion (r - 16#64) 8) (memRegion (r - 8#64) 8)]

omit [XHost] in
/-- Opening a callee's post that is an existential without a pure fact. -/
theorem sat_openE {α : Type} {A B F : SepProp} {P : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, P a) ∗ F)) : ∃ a, m ⊨ A ∗ B ∗ (P a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists B, sepConj_sepExists A] at hh
  obtain ⟨a, hh⟩ := hh
  exact ⟨a, h, hh, hk⟩

theorem wpS_openE {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (Satisfies (A ∗ B ∗ (P a ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, P a) ∗ F))) :=
  fun m hm => let ⟨a, hm'⟩ := sat_openE hm; h a m hm'

/-! ## `ib_depth` -/

inductive TCut | entry | run (g : BitVec 32) (ws : List (BitVec 64))

/-- The two cuts of `ib_depth`: the entry, and `ib_depth__run` at the generation `g` and the area `ws` (every slot
dead, every other kind's live slots those of the entry). -/
def topCuts (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts TCut where
  lab
    | .entry => "ib_depth"
    | .run _ _ => "ib_depth__run"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ depthC.args x t ∧
        depthC.acc x t ∧ RdOK t.regs.rsp.toBitVec 8
    | .run g ws => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ depthC.args x t ∧
        depthC.acc x t ∧ RdOK t.regs.rsp.toBitVec 8 ∧ ws.length = aWords ∧
        MemoOK (DepthSlot x.st) depthKind g ws ∧ StampsLe g ws ∧
        ∀ j, j < 16 → j ≠ depthKind → LiveFrom j x.gen x.mws g ws
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (depthC.pre x t.noMem ∗ R))
    | .run g ws => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim g x.wbase ws ∗
          memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 1
    | .run _ _ => fun _ => 0

theorem top_post_intro {x : WalkArgs} {t : MachineData} (gen' : BitVec 32) (mws' : List (BitVec 64))
    (hφ : mws'.length = aWords ∧ StampsLe gen' mws' ∧
      ∀ j, j < 16 → j ≠ depthKind → LiveFrom j x.gen x.mws gen' mws') :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase mws' ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ⊢ TopPost x t :=
  fun h hp => ⟨gen', mws', (pure_intro hφ) h hp⟩

/-- **A return of `ib_depth`**: what the outcome asks, from the cells after the walk. -/
theorem top_ret {x : WalkArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (gen' : BitVec 32)
    (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : mws'.length = aWords ∧ StampsLe gen' mws' ∧
      ∀ j, j < 16 → j ≠ depthKind → LiveFrom j x.gen x.mws gen' mws')
    (hres : st.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase mws' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    depthC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (top_post_intro (t := t.noMem) gen' mws' hφ))) hm

set_option maxHeartbeats 1000000 in
theorem t_entry {k : Nat} (hk : XInfixAt code k) (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (topCuts x R ra t).Region (depthC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, h32, hve, hml, hst, hslack, hwb, hlo⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA hlo hal
  have hsp16' : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h16n : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [depthC, WalkCells]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  ·
    rename_i hc
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by simp only [decide_eq_false_iff_not] at hc; lia
    have hb := memo_bump hst hnc
    xcut (.run (x.gen + 1#32) x.mws)
    · exact ⟨hsp, hrdi, hsaved, hdf, hkept, by rw [← hsp]; exact hal, hargs, hacc, hrR, hml,
        hb.1 _ _ (by decide), hb.2.1, fun j hj _ => LiveFrom.bump hj hst hnc⟩
    · simp only [WalkCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
  ·
    have hwr := memo_wrap hml
    rw [area_top2 x.lo s.regs.rsp.toBitVec (by lia)]
    xcallHe hwrap with (⟨x.mws, x.wbase, x.gen + 1#32⟩ : WrapArgs) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) ∗
        (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.ws) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ R
    case hd => lia
    case hmem =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
      xent
    case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => xn hdf
    case hargs => exact ⟨hml, hwb⟩
    case hacc =>
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hW, h532, h928⟩
    case hstk =>
      simp only [Reg64s.get64]
      rw [hsp16']
      exact (hSA.below (n := 16) (by lia)).guard (by rw [h16n]; lia)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', -, -, -, -, -⟩ := hres
      simp only [wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
      xrun hk
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hdi'
      xcut (.run 1#32 (clearStamps x.mws))
      · exact ⟨hsp, hdi'.trans hrdi, ⟨hbx, hbp, h12, h13, h14, h15⟩, rfl, hkept, by rw [← hsp]; exact hal, hargs,
          hacc, hrR, (length_clearStamps _).trans hml, hwr.1 _ _ (by decide), hwr.2.1,
          fun j hj _ => LiveFrom.wrap hj hml⟩
      · simp only [WalkCells]
        rw [← h14, ← h15, ← hsp, area_top2 x.lo s.regs.rsp.toBitVec (by lia)]
        xsep hm

set_option maxHeartbeats 1000000 in
theorem t_run {k : Nat} (hk : XInfixAt code k) (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (ws : List (BitVec 64)) :
    (topCuts x R ra t).Region (depthC.Outcome 0 x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hwl, hmemo, hsg, hlive⟩ := hpre
  obtain ⟨hwf, har, h32, hve, hml, hst, hslack, hwb, hlo⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA hlo hal hrR
  rw [← hrdi] at h32 hve
  have hsp16' : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h16n : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [WalkCells]
  rw [← h14, ← h15, ← hsp, area_top2 x.lo s.regs.rsp.toBitVec (by lia)]
  xrun hk
  xcallHe (depthGo_meets hk (2 ^ 32)) with ({ x with gen := g, mws := ws } : WalkArgs) (frame := F)
  case F => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R
  case hd => lia
  case hmem =>
    simp only [depthGoC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [depthGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hwf, har, h32, h32, hve, hwl, hmemo, hsg, hslack, hwb⟩
  case hacc =>
    simp only [depthGoC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16']
    exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp16']
    exact (hSA.below (n := 16) (by lia)).guard (by rw [h16n]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    exact Runs.done (Or.inl (Or.inr ⟨hg, any_absorb (any_absorb hm')⟩))
  case hret =>
    intro s'' hres
    refine wpS_open1 (fun mws1 hφ => ?_)
    simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
    have hres' : s''.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat := by
      have h := hres
      simp only [depthGoC] at h
      xnorm_at h
      rw [hrdi] at h
      exact h
    xrun hk
    xend
    refine top_ret g mws1 (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) rfl
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨hφ.1, hφ.2.2.1, fun j hj hne => (hlive j hj hne).trans (hφ.2.2.2 j hj hne)⟩ hres' ?_
    simp only [WalkCells]
    rw [← h14, ← h15, ← hsp, area_top2 x.lo s.regs.rsp.toBitVec (by lia)]
    xsep hm

/-- **`ib_depth` meets its contract** on every host that holds the text at `k`, when `walk_wrap` meets `wrapC`. -/
theorem depth_meets {k : Nat} (hk : XInfixAt code k)
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    depthC.Meets 0 (Kraken.Labels.label! "ib_depth") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (topCuts x R ra t).runs_label (fun
    | .entry => t_entry hk hwrap x R ra t
    | .run g ws => t_run hk x R ra t g ws)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

/-! ## `ib_walk_fuel` -/

inductive FCut | entry

/-- The one cut of `ib_walk_fuel`: its entry. -/
def fuelCuts (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab
    | .entry => "ib_walk_fuel"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ walkFuelC.args x t ∧
        walkFuelC.acc x t ∧ RdOK t.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (walkFuelC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- **A return of `ib_walk_fuel`**. -/
theorem fuel_ret {x : WalkArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (gen' : BitVec 32)
    (mws' : List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : mws'.length = aWords ∧ StampsLe gen' mws' ∧
      ∀ j, j < 16 → j ≠ depthKind → LiveFrom j x.gen x.mws gen' mws')
    (hres : st.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat + ConLecheX86.Model.Ind.fuelSlack)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.ws) ∗ WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase mws' ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) :
    walkFuelC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (top_post_intro (t := t.noMem) gen' mws' hφ))) hm

set_option maxHeartbeats 1000000 in
theorem f_entry {k : Nat} (hk : XInfixAt code k) (hd : depthC.Meets 0 (Kraken.Labels.label! "ib_depth"))
    (x : WalkArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fuelCuts x R ra t).Region (walkFuelC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, h32, hve, hml, hst, hslack, hwb, hlo⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA hlo hal hrR
  rw [← hrdi] at h32 hve
  have hdle : depthP x.st t.regs.rdi.toBitVec.toNat ≤ t.regs.rdi.toBitVec.toNat := by
    rw [← hrdi]; exact depthP_le hwf.toWF hve
  have hsp16' : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h16n : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [walkFuelC, WalkCells]
  rw [← h14, ← h15, ← hsp, area_top2 x.lo s.regs.rsp.toBitVec (by lia)]
  xrun hk
  xcallHe hd with x (frame := F)
  case F => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R
  case hd => lia
  case hmem =>
    simp only [depthC, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [depthC, TopArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16', h16n]
    exact ⟨hwf, har, h32, hve, hml, hst, hslack, hwb, by lia⟩
  case hacc =>
    simp only [depthC, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16']
    exact ⟨hB, h56, h532, h928, hW, hSA.below (by lia)⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp16']
    exact (hSA.below (n := 16) (by lia)).guard (by rw [h16n]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    exact Runs.done (Or.inl (Or.inr ⟨hg, any_absorb (any_absorb hm')⟩))
  case hret =>
    intro s'' hres
    refine wpS_openE (fun gen' => wpS_open1 (fun mws1 hφ => ?_))
    simp only [WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
    have hres' : s''.regs.rax.toBitVec.toNat = depthP x.st t.regs.rdi.toBitVec.toNat := by
      have h := hres
      simp only [depthC] at h
      xnorm_at h
      rw [hrdi] at h
      exact h
    xrun hk
    xend
    refine fuel_ret gen' mws1 (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) rfl
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept hφ ?_ ?_
    · have h32t : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [← hrdi]; exact h32
      xnormt
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ConLecheX86.Model.Ind.fuelSlack]
      rw [hres']
      lia
    · simp only [WalkCells]
      rw [← h14, ← h15, ← hsp, area_top2 x.lo s.regs.rsp.toBitVec (by lia)]
      xsep hm

/-- **`ib_walk_fuel` meets its contract** on every host that holds the text at `k`, when `walk_wrap` meets
`wrapC`. -/
theorem walkFuel_meets {k : Nat} (hk : XInfixAt code k)
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    walkFuelC.Meets 0 (Kraken.Labels.label! "ib_walk_fuel") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fuelCuts x R ra t).runs_label (fun
    | .entry => f_entry hk (depth_meets hk hwrap) x R ra t)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc,
      hstk.ret (by decide)⟩ hmem

end ConLecheX86.F2.Prove.F11.DepthGo

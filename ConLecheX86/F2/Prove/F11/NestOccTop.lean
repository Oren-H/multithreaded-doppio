import ConLecheX86.Prove.F11.NestOccGo
import ConLecheX86.F2.Prove.F11.NestOccC
import ConLecheX86.F2.Prove.F11.NestOccCode
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9.LpsHas (lpsHasC)
open ConLecheX86.Prove.Walk.Wrap (wrapC WrapArgs)

namespace ConLecheX86.F2.Prove.F11.NestOccTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.F11.NestOccCode
open ConLecheX86.F2.Prove.F11.NestOccGo
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

/-- The walk words after the bump or the wrap: whole, (WG), every kind's invariant holds vacuously, every kind's
live slots those of the entry. -/
def Fresh (gen : BitVec 32) (mws : List (BitVec 64)) (g : BitVec 32) (m : List (BitVec 64)) : Prop :=
  m.length = aWords ∧ StampsLe g m ∧ (∀ (P : BitVec 64 → BitVec 32 → Prop) k, k < 16 → MemoOK P k g m) ∧
    ∀ j, j < 16 → LiveFrom j gen mws g m

/-- The memory at `ib_nest_occ__run`: the return cell, the contract's cells with the walk words `g m`, the frame. -/
def TopMem (x : NestOccArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32)
    (m : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
    WalkCells t.regs.r14.toBitVec x.w.lim g x.w.wbase m ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R)

/-- The registers of a cut: those of the entry. -/
def Same (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ s.regs.r8 = t.regs.r8 ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

inductive Cut | entry | run (g : BitVec 32) (m : List (BitVec 64))

def cuts (x : NestOccArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_nest_occ"
    | .run _ _ => "ib_nest_occ__run"
  pre
    | .entry => fun s => Same t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nestOccK.args x t ∧ nestOccK.acc x t ∧
        RdOK t.regs.rsp.toBitVec 8
    | .run g m => fun s => Same t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nestOccK.args x t ∧
        nestOccK.acc x t ∧ RdOK t.regs.rsp.toBitVec 8 ∧ Fresh x.w.gen x.w.mws g m
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (nestOccK.pre x t.noMem ∗ R))
    | .run g m => fun _ => SepProp.Satisfies (TopMem x R ra t g m)
  meas
    | .entry => fun _ => 1
    | .run _ _ => fun _ => 0

theorem cuts_pre_run (x : NestOccArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : BitVec 32)
    (m : List (BitVec 64)) :
    (cuts x R ra t).pre (.run g m) s = (Same t s ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ nestOccK.args x t ∧
        nestOccK.acc x t ∧ RdOK t.regs.rsp.toBitVec 8 ∧ Fresh x.w.gen x.w.mws g m) := rfl

theorem cuts_mem_run (x : NestOccArgs) (R : SepProp) (ra : Int64) (t s : MachineData) (g : BitVec 32)
    (m : List (BitVec 64)) (d : DataMem) :
    (cuts x R ra t).mem (.run g m) s d = SepProp.Satisfies (TopMem x R ra t g m) d := rfl

/-! ## The outcome -/

theorem top_post {x : NestOccArgs} {t st : MachineData} (gm : BitVec 32 × List (BitVec 64))
    (ha : WalkTopAfter noccKind x.w.gen x.w.mws gm.1 gm.2) :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ HsRO x.nA x.names ∗
      WalkCells t.regs.r14.toBitVec x.w.lim gm.1 x.w.wbase gm.2 ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ⊢ nestOccK.post x t st :=
  fun h hp => ⟨gm, (pure_intro ha) h hp⟩

/-- **A return of `ib_nest_occ`**: what the outcome asks, from the cells after the walk. -/
theorem top_ret {x : NestOccArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (gm : BitVec 32 × List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (ha : WalkTopAfter noccKind x.w.gen x.w.mws gm.1 gm.2)
    (hres : st.regs.rax.toBitVec = if noccP x.w.st x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat
        (t.regs.r8.toBitVec.setWidth 32).toNat then 1#64 else 0#64)
    (hm : st.dmem ⊨ TopMem x R ra t gm.1 gm.2) :
    nestOccK.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (top_post (st := st) gm ha))) hm

theorem top_end {x : NestOccArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) : nestOccK.Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

omit [XHost] in
/-- The names list opened: the cells of one `vs` with its pure facts (the list sits second in the contract's cells). -/
theorem sat_openT {α : Type} {A D G F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ ((D ∗ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ G) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ ((D ∗ C a ∗ G) ∗ F) := by
  have e : (D ∗ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ G) = ∃∗ a, ⌜φ a⌝ ∗ (D ∗ C a ∗ G) := by
    rw [sepExists_sepConj, sepConj_sepExists]
    congr
    funext a
    rw [sepConj_assoc, sepConj_pure_left_comm]
  rw [e] at hm
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

theorem wpS_openT {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A D G F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ ((D ∗ C a ∗ G) ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((D ∗ (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ G) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := sat_openT hm; h a hφ m hm'

omit [XHost] in
/-- The top 48 bytes of the stack area below `r` (four pushed words, the pad, the callee's return cell). -/
theorem area_top6 (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
          memRegion lo ((r - 48#64).toNat - lo.toNat)))))) := by
  have hr := r.isLt
  have h32 : lo.toNat + 16 ≤ (r - 32#64).toNat := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [ConLecheX86.Prove.F11.NestOccGo.area_top4 lo r (by omega), ConLecheX86.Prove.F11.NestOccGo.area_top2 lo (r - 32#64) h32]
  have e1 : r - 32#64 - 16#64 = r - 48#64 := by bv_omega
  have e2 : r - 32#64 - 8#64 = r - 40#64 := by bv_omega
  rw [e1, e2]

omit [XHost] in
theorem area_close (lo r : BitVec 64) (h : lo.toNat + 48 ≤ r.toNat) (v1 v2 v3 v4 : BitVec 64) :
    ((r - 8#64) ↦₆₄ v1) ∗ (((r - 16#64) ↦₆₄ v2) ∗ (((r - 24#64) ↦₆₄ v3) ∗
        (((r - 32#64) ↦₆₄ v4) ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
          memRegion lo ((r - 48#64).toNat - lo.toNat)))))) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [area_top6 lo r h]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))

/-- The names list handed back. -/
theorem topMem_close {x : NestOccArgs} {R : SepProp} {ra : Int64} {t : MachineData} {g : BitVec 32}
    {m : List (BitVec 64)} {vs : List (BitVec 32)}
    (hφ : vs.map BitVec.toNat = x.names ∧ RdOK x.nA (4 * vs.length)) {d : DataMem}
    (h : d ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ (x.nA ↦₃₂ᵣ* vs) ∗
      WalkCells t.regs.r14.toBitVec x.w.lim g x.w.wbase m ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R)) :
    d ⊨ TopMem x R ra t g m :=
  Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left
    (fun h hp => ⟨vs, (pure_intro hφ) h hp⟩))))) h

/-! ## The entry: the bump, or the wrap -/

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    (x : NestOccArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (nestOccK.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hrdi, hrsi, hrdx, hrcx, hr8, hsaved, hdf, hkept⟩, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, hnA, hlen, hlen60, hve, hml, hst, hslack, hlo48, hwb⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA hlo48
  simp only [nestOccK, WalkCells]
  rw [← h14, ← h15, ← hsp]
  have h532r : RdOK (s.regs.r14.toBitVec + 532#64) 4 := RdOK.of_wr h532
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  xrun hk
  ·
    rename_i hc
    have hnc : x.w.gen.toNat + 1 < 2 ^ 32 := by
      simp only [decide_eq_false_iff_not, Nat.not_le] at hc; omega
    obtain ⟨hmo, hst', -⟩ := memo_bump hst hnc
    xcutm (Cut.run (x.w.gen + 1#32) x.w.mws)
    · rw [cuts_pre_run]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hal, hargs, hacc, hrR,
        ⟨hml, hst', hmo, fun j hj => LiveFrom.bump hj hst hnc⟩⟩
      · xn hsp
      · xn hrdi
      · xn hrsi
      · xn hrdx
      · xn hrcx
      · xn hr8
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
      · xn hdf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · xn hkept.1
        · xn hkept.2.1
        · xn hkept.2.2.1
        · xn hkept.2.2.2
    · rw [cuts_mem_run]
      simp only [TopMem, WalkCells]
      rw [← hsp, ← h14, ← h15]
      xsep hm
    · show 0 < 1
      decide
  ·
    rename_i hc
    have hlo16 : x.w.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by omega
    rw [ConLecheX86.Prove.F11.NestOccGo.area_top2 x.w.lo s.regs.rsp.toBitVec hlo16]
    xcallHe hwrap with ({ area := x.w.mws, A := x.w.wbase, gen := x.w.gen + 1#32 } : WrapArgs) (frame := F)
    case hd => omega
    case hmem =>
      simp only [wrapC]
      xnormt
      xent
    case hal =>
      xnormt
      bv_omega
    case hdf => xn hdf
    case hargs =>
      simp only [wrapC]
      exact ⟨hml, hwb⟩
    case hacc =>
      simp only [wrapC]
      xnormt
      exact ⟨hW, h532, h928⟩
    case hstk =>
      xnormt
      exact (hSA.below (n := 16) (by omega)).guard (slack := 0) (by
        have e : (s.regs.rsp.toBitVec - BitVec.ofNat 64 16).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [e]; omega)
    case hend =>
      intro ra' a' s' hends _
      exact False.elim hends
    case hret =>
      intro s' hres
      obtain ⟨hrax, hdi, hsi, hdx, hcx, hr8', -⟩ := hres
      simp only [wrapC]
      xnorm_at hdi
      xnorm_at hsi
      xnorm_at hdx
      xnorm_at hcx
      xnorm_at hr8'
      obtain ⟨hmo, hst', -⟩ := memo_wrap hml
      xrun hk
      xcutm (Cut.run 1#32 (clearStamps x.w.mws))
      · rw [cuts_pre_run]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hal, hargs, hacc, hrR,
          ⟨by rw [length_clearStamps]; exact hml, hst', hmo, fun j hj => LiveFrom.wrap hj hml⟩⟩
        · xn hsp
        · xnormt
          rw [hdi]
          xexact hrdi
        · xnormt
          rw [hsi]
          xexact hrsi
        · xnormt
          rw [hdx]
          xexact hrdx
        · xnormt
          rw [hcx]
          xexact hrcx
        · xnormt
          rw [hr8']
          xexact hr8
        · xn hbx
        · xn hbp
        · xn h12
        · xn h13
        · xn h14
        · xn h15
        · first | xn hdf | (xnormt; rfl) | xnormt
        · refine ⟨?_, ?_, ?_, ?_⟩
          · xn hkept.1
          · xn hkept.2.1
          · xn hkept.2.2.1
          · xn hkept.2.2.2
      · rw [cuts_mem_run]
        simp only [TopMem, WalkCells]
        rw [← hsp, ← h14, ← h15, ConLecheX86.Prove.F11.NestOccGo.area_top2 x.w.lo s.regs.rsp.toBitVec hlo16]
        xsep hm
      · show 0 < 1
        decide

/-! ## `ib_nest_occ__run`: the globals, the call of the go, the return -/

/-- The go's ghost values at the call: the walk words after the bump or the wrap, the names list opened as `vs`,
the holes' bounds of the entry. -/
def goArgs (x : NestOccArgs) (t : MachineData) (g : BitVec 32) (mw : List (BitVec 64)) (vs : List (BitVec 32)) :
    NArgs :=
  { w := { x.w with gen := g, mws := mw }, p := x.nA, as := vs, flo := t.regs.rdx.toBitVec,
    fhi := t.regs.rcx.toBitVec }

set_option maxHeartbeats 1000000 in
theorem r_run {k : Nat} (hk : XInfixAt code k)
    (hgo : (noccGoC (2 ^ 32)).Meets 0 (Kraken.Labels.label! "ib_nest_occ_go"))
    (x : NestOccArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (mw : List (BitVec 64)) :
    (cuts x R ra t).Region (nestOccK.Outcome 0 x R ra t) (.run g mw) := by
  xenter hk
  obtain ⟨⟨hsp, hrdi, hrsi, hrdx, hrcx, hr8, hsaved, hdf, hkept⟩, hal, hargs, hacc, hrR, hfr⟩ := hpre
  obtain ⟨hwf, har, hnA, hlen, hlen60, hve, hml0, hst0, hslack, hlo48, hwb⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hml, hstg, hmo, hlv⟩ := id hfr
  rw [← h14] at h56 h532 h928
  rw [← h15] at hB
  rw [← hsp] at hSA hlo48 hrR
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 8 := by rw [hsp]; exact hal
  have hrlt := s.regs.rsp.toBitVec.isLt
  simp only [TopMem, HsRO]
  refine wpS_openT (fun vs hφ => ?_)
  simp only [WalkCells]
  rw [← hsp, ← h14, ← h15, area_top6 x.w.lo s.regs.rsp.toBitVec hlo48]
  have hWs : WrOK (s.regs.rsp.toBitVec - 32#64) 32 :=
    hSA.2.2.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
  have hRs : RdOK (s.regs.rsp.toBitVec - 32#64) 32 := RdOK.of_wr hWs
  have hvl : vs.length = x.names.length := by rw [← hφ.1, List.length_map]
  have hsp48' : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by bv_omega
  have h48n : (s.regs.rsp.toBitVec - 48#64).toNat = s.regs.rsp.toBitVec.toNat - 48 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hdi32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat =
      (BitVec.setWidth 32 t.regs.r8.toBitVec).toNat := by
    rw [hr8, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
  have hdi32' : (BitVec.setWidth 32 t.regs.r8.toBitVec).toNat < 2 ^ 32 := BitVec.isLt _
  xrun hk
  xcallHe hgo with (goArgs x t g mw vs) (frame := F)
  case hd => omega
  case hmem =>
    simp only [noccGoC, goArgs, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp48', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal =>
    xnormt
    bv_omega
  case hdf => xn hdf
  case hargs =>
    simp only [noccGoC, goArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hwf, har, ?_, ?_, ?_, ⟨hml, hmo _ _ (by decide), hstg, hslack, hwb⟩, by rw [hrdi, hnA],
      by rw [hrsi, hlen, hvl], by rw [hvl]; exact hlen60, by rw [hrdx], by rw [hrcx]⟩
    · rw [hdi32]; exact hdi32'
    · rw [hdi32]; exact hdi32'
    · rw [hdi32]; exact hve
  case hacc =>
    simp only [noccGoC, goArgs, WalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp48']
    exact ⟨⟨hB, h56, h532, h928, hW, hSA.below (by omega)⟩, hφ.2⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp48']
    exact (hSA.below (n := 48) (by omega)).guard (by rw [h48n]; omega)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15)
      ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩
    repeat (first | exact Runs.done (Or.inl (top_end hg hm')) | replace hm' := ConLecheX86.Prove.F11.NestOccGo.any_absorb hm')
  case hret =>
    intro s'' hres
    refine ConLecheX86.Prove.F11.NestOccGo.wpS_open1 (fun mws1 hφ1 => ?_)
    simp only [goArgs, WalkCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp48', memRegion_zero, SepProp.emp_sepConj]
    have hres' := hres
    simp only [noccGoC] at hres'
    xnorm_at hres'
    have hv : noccV (goArgs x t g mw vs) (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat =
        noccP x.w.st x.names t.regs.rdx.toBitVec.toNat t.regs.rcx.toBitVec.toNat
          (BitVec.setWidth 32 t.regs.r8.toBitVec).toNat := by
      simp only [noccV, goArgs, IbList.hs]
      rw [hφ.1, hdi32]
    have ha : WalkTopAfter noccKind x.w.gen x.w.mws (g, mws1).1 (g, mws1).2 :=
      ⟨hφ1.1, hφ1.2.2.1, fun j hj hjk => LiveFrom.trans (hlv j hj) (hφ1.2.2.2 j hj hjk)⟩
    xrun hk
    xend
    refine top_ret (g, mws1) ?_ ?_ ?_ ?_ ha ?_ ?_
    · xnormt
      rw [hsp]
    · first | xn hdf | (xnormt; rfl) | xnormt
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · xn hbx
      · xn hbp
      · xn h12
      · xn h13
      · xn h14
      · xn h15
    · refine ⟨?_, ?_, ?_, ?_⟩
      · xn hkept.1
      · xn hkept.2.1
      · xn hkept.2.2.1
      · xn hkept.2.2.2
    · xnormt
      rw [hres', hv]
    · xnormt
      apply topMem_close hφ
      rw [← hsp, ← h14, ← h15]
      apply Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (area_close x.w.lo s.regs.rsp.toBitVec hlo48 s.regs.rbx.toBitVec s.regs.rbp.toBitVec
          s.regs.r12.toBitVec s.regs.r13.toBitVec))))))
      simp only [WalkCells]
      xsep hm

end ConLecheX86.F2.Prove.F11.NestOccTop

namespace ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open ConLecheX86.F2.Prove.F11.NestOccTop

variable [XHost]

theorem ib_nest_occ_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_occ k)
    (hgo : (ConLecheX86.F2.Prove.F11.NestOccGo.noccGoC (2 ^ 32)).Meets 0 (Kraken.Labels.label! "ib_nest_occ_go"))
    (hwrap : wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    nestOccK.Meets 0 (Kraken.Labels.label! "ib_nest_occ") := by
  have hk' : XInfixAt ConLecheX86.F2.Prove.F11.NestOccCode.code k :=
    ConLecheX86.F2.Prove.F11.NestOccCode.code_eq_text ▸ hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (NestOccTop.cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk' hwrap x R ra t
      | .run g m => r_run hk' hgo x R ra t g m)
    .entry rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hal,
      hargs, hacc, hstk.ret (by decide)⟩
    hmem

end ConLecheX86.F2.Prove.F11

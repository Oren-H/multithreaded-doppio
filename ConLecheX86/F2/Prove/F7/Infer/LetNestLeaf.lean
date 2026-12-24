import ConLecheX86.F2.Prove.F7.Infer.LetNestCuts
import ConLecheX86.F2.Prove.F7.RangeCK
import ConLecheX86.F2.Prove.F7.Infer.BindLoop
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KCallX

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.LetNest
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind (StOK BRest bKCells_eq blive_facts bend_any peelFuel_val dn_join dn_words32 dn_frame
  cell_region)
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Loop (range_cells range_model dec_of_live dec_of_live32)

/-- The buffer of the nest (`r` its lowest byte, `rbp = r + 32`): the four cells, the array, the padding, as one region
of `c` bytes. -/
theorem lf_buf {r q : BitVec 64} {nm c : Nat} {v0 v1 v2 v3 : BitVec 64} {fw : List (BitVec 32)}
    (hq : q = r + 32#64) (hfw : fw.length = nm) (hc : 32 + 4 * nm ≤ c) (hc' : c ≤ 2 ^ 64) :
    (r ↦₆₄ v0) ∗ ((r + 8#64) ↦₆₄ v1) ∗ ((r + 16#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ X86WP.Heap.pointsToWords32 q fw ∗
      memRegion (q + BitVec.ofNat 64 (4 * nm)) (c - 32 - 4 * nm) ⊢ memRegion r c := by
  have hf := dn_words32 fw q (by omega)
  rw [hfw] at hf
  have j2 : memRegion q (4 * nm) ∗ memRegion (q + BitVec.ofNat 64 (4 * nm)) (c - 32 - 4 * nm) ⊢
      memRegion q (4 * nm + (c - 32 - 4 * nm)) := dn_join rfl (by omega)
  have c3 := cell_region (r + 24#64) q v3 (4 * nm + (c - 32 - 4 * nm)) (by rw [hq, BitVec.add_assoc]; rfl) (by omega)
  have c2 := cell_region (r + 16#64) (r + 24#64) v2 (8 + (4 * nm + (c - 32 - 4 * nm)))
    (by rw [BitVec.add_assoc]; rfl) (by omega)
  have c1 := cell_region (r + 8#64) (r + 16#64) v1 (8 + (8 + (4 * nm + (c - 32 - 4 * nm))))
    (by rw [BitVec.add_assoc]; rfl) (by omega)
  have c0 := cell_region r (r + 8#64) v0 (8 + (8 + (8 + (4 * nm + (c - 32 - 4 * nm))))) rfl (by omega)
  rw [show 8 + (8 + (8 + (8 + (4 * nm + (c - 32 - 4 * nm))))) = c by omega] at c0
  refine SepProp.entails_trans ?_ c0
  refine sepConj_mono_right (SepProp.entails_trans ?_ c1)
  refine sepConj_mono_right (SepProp.entails_trans ?_ c2)
  refine sepConj_mono_right (SepProp.entails_trans ?_ c3)
  exact sepConj_mono_right (SepProp.entails_trans (sepConj_mono_left hf) j2)

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- The memory at `infer_body__lets_leaf` is the memory at `infer_body__ret`: the buffer and the stack area below it are the stack
area below the frame. -/
theorem lmem_ret {y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD} {R : SepProp} {ra : Int64} {t : MachineData}
    {xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {φc : Nat} {r q : BitVec 64} {nm : Nat} {fw : List (BitVec 32)}
    {w16 w8 : BitVec 64} (hr : r.toNat + nOf nm + 88 = t.regs.rsp.toBitVec.toNat) (hq : q = r + 32#64)
    (hlo : y.lo.toNat ≤ r.toNat) (hfw : fw.length = nm) (hc : 32 + 4 * nm ≤ nOf nm) :
    NFMem W y R ra t xc φc r q nm fw w16 w8 ⊢ RetMem W y R ra t xc φc := by
  have ht := t.regs.rsp.toBitVec.isLt
  have hb := lf_buf (v0 := BitVec.ofNat 64 (nOf nm)) (v1 := BitVec.ofNat 64 nm) (v2 := w16) (v3 := w8) hq hfw hc (by omega)
  have hj : memRegion y.lo (r.toNat - y.lo.toNat) ∗ memRegion r (nOf nm) ⊢
      memRegion y.lo ((t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat) := by
    have e : (t.regs.rsp.toBitVec - 88#64).toNat - y.lo.toNat = r.toNat - y.lo.toNat + nOf nm := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e]
    refine dn_join ?_ (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine dn_frame (F := ?f1) hb ?e1 ?_
  case e1 =>
    simp only [NFMem]
    xent
  refine dn_frame (F := ?f2) hj ?e2 ?_
  case e2 => xent
  simp only [RetMem, bKCells_eq]
  xent

/-- `infer_body__lets_end_put`: the body `v1` with the values put in, in `rax`. -/
def EndPre (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (t : MachineData) (ty v b : Handle)
    (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 nm v1 : Nat) (s : MachineData) : Prop :=
  NBufRegs W y t nm s ∧ NBase W n y t ty v b s ∧ StOK W y σ1 x1 φ1 ∧ s.regs.rax.toBitVec.toNat = v1 ∧ LiveE σ1.store v1 ∧
    (∀ r σ2, (K y.fe n y.e).infer y.a.d v1 σ1 = .ok (r, σ2) → bodyM L K n y.a y.fe y.e y.σ = .ok (r, σ2)) ∧ 1 ≤ nm ∧ nm ≤ peelFuel + 1

/-- From there on. -/
def ecuts (n : Nat) (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData)
    (ty v b : Handle) (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 nm v1 : Nat) (fw : List (BitVec 32)) (w16 w8 : BitVec 64) : Cuts Unit where
  lab _ := "infer_body__lets_end_put"
  pre _ := EndPre L W K n y t ty v b σ1 x1 φ1 nm v1
  mem _ := fun s => SepProp.Satisfies (NFMem W y R ra t x1 φ1 s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm fw w16 w8)
  meas _ := fun _ => 0

set_option maxHeartbeats 1600000 in
/-- `infer_body__lets_end_put`: `infer`, the buffer given back, to `infer_body__ret`. -/
theorem r_end {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (hret : RetGoal L W K n y R ra t)
    (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 nm v1 : Nat) (fw : List (BitVec 32)) (hfw : fw.length = nm) (w16 w8 : BitVec 64) :
    (ecuts L W K n y R ra t ty v b σ1 x1 φ1 nm v1 fw w16 w8).Region ((bodyC L W K n).Outcome 0 y R ra t) () := by
  xenter hk
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep1, hG1, hX1, hφ1, hX1_pk⟩, hr1, hl1, hrun, hn1, hnF⟩ := hpre
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcO : nOf nm % 16 = 0 := by unfold nOf; omega
  have hc48 : 32 + 4 * nm ≤ nOf nm := by unfold nOf; omega
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 32 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo1 : y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hw1 : WrOK (s.regs.rbp.toBitVec - 32#64) 32 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * nm) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo1; omega)
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    refine ⟨?_, ?_, harea.2.2.within ?_⟩
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hfold := fun (x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ : Nat) =>
    lmem_ret W (y := y) (R := R) (ra := ra) (xc := x) (φc := φ) (w16 := w16) (w8 := w8) hsz hbp (by omega) hfw hc48
  have e0 : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  simp only [NFMem, KnotWords] at hfold ⊢
  rw [← hBs]
  xrun hk
  xcallK hKM.infer with ({ y with x := x1, σ := σ1, φ := φ1, a := ⟨v1, false, y.a.d⟩ } :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (frame := F2)
  case hmem =>
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xent
  case h14 => exact hSs
  case h15 => exact hBs
  case hregs => exact ⟨zx32 hr1 hv1, rfl, h12, hl1⟩
  case hrep => exact hrep1
  case hn => exact Nat.le_trans hφ1 hφn
  case htop => exact Nat.le_trans hφ1 hφt
  case hlo => exact hslack
  case hneed => exact hlo0
  case hacc => exact hacc.of_geom hG1
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
  case hret =>
    intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    simp only [Bool.false_eq_true, ↓reduceIte] at hm2
    obtain ⟨hr2, hl2⟩ := hres2
    replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
    have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hG1.trans hgeo2
    have hX2 : y.σ.store.Ext σ2.store := hX1.trans hext2
    have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 hext2 hX1_pk hext2_pk)
    simp only [KAt, KnotWords, bKCells_eq]
    rw [← hBs]
    xrun hk stops ["infer_body__ret"]
    have h0 : (s.regs.rbp.toBitVec - 32#64 - s.regs.rsp.toBitVec).toNat = 0 := by
      rw [e0]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    refine exit_runs (fun m hm' => runs_trans (hret v2 σ2 x2 φ2 _ ?_ m (SepProp.Satisfies.mono (hfold x2 φ2) ?_))
      (fun st hst => Runs.done (Or.inl hst)))
    · refine ⟨?_, by first | rfl | exact hdf, hkept, h14, h15, hr2, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
        hi32⟩, hrun _ _ hm2, hl2, hrep2, hG2, hX2, Nat.le_trans hφ2 hφ1, hX2_pk⟩
      first
      | (show BitVec.ofNat 64 (nOf nm) >>> (8 * (s.regs.rbp.toBitVec - 32#64 - s.regs.rsp.toBitVec).toNat) +
          s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64
         rw [h0, Nat.mul_zero, BitVec.ushiftRight_zero])
      | (show BitVec.ofNat 64 (nOf nm) + s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 88#64)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · rw [← hBs]
      xsep hm'

set_option maxHeartbeats 2400000 in
/-- `infer_body__lets_leaf`: the values are put into the body: `inst_rev_range_c` where the let's stored range, the word at `-8(%rbp)`, is 0 (then no value has a loose variable),
else `inst_rev_range_m`; on to `infer_body__lets_end_put`. -/
theorem r_leaf {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    (hKM : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    {nir : Nat} (hnir : nir + 512 ≤ cStackSlack)
    (hir : (instRevRangeK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nir).Meets 0 (Kraken.Labels.label! "inst_rev_range_m"))
    {nrc : Nat} (hnrc : nrc + 512 ≤ cStackSlack)
    (hrc : (ConLecheX86.F2.Prove.F7.instRevRangeCK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nrc).Meets 0 (Kraken.Labels.label! "inst_rev_range_c"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (ty v b : Handle)
    (hret : RetGoal L W K n y R ra t)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm tp : Nat) (vs : List Handle) (w16 w8 : BitVec 64) :
    (cuts L W K n y R ra t ty v b).Region ((bodyC L W K n).Outcome 0 y R ra t) (.leaf σc xc φc nm tp vs w16 w8) := by
  xenter hk
  obtain ⟨⟨hsz, hbp, hlimr⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx,
    h13, hmod, hvl, hvs, htp, hn1, hnF, hlow⟩ := hpre
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hnB : nm ≤ 16777217 := by rw [peelFuel_val] at hnF; omega
  have hwf := hrep.1.wf
  have htp32 : tp < 2 ^ 32 := htp.lt32 hwf
  have h32 : ∀ a ∈ vs, a < 2 ^ 32 := fun a ha => (hvs a ha).lt32 hwf
  have hrspL := s.regs.rsp.toBitVec.isLt
  have htrL := t.regs.rsp.toBitVec.isLt
  have hcO : nOf nm % 16 = 0 := by unfold nOf; omega
  have hc48 : 32 + 4 * nm ≤ nOf nm := by unfold nOf; omega
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 32 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo1 : y.lo.toNat + cStackSlack ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hw1 : WrOK (s.regs.rbp.toBitVec - 32#64) 32 := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega)
  have hw2 : WrOK s.regs.rbp.toBitVec (4 * nm) := harea.2.2.within (by
    simp only [BitVec.toNat_sub]; unfold cStackSlack at hlo1; omega)
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    refine ⟨?_, ?_, harea.2.2.within ?_⟩
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hlo1; omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hlo0 : y.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo1; omega
  have hlenm : (vs.map (BitVec.ofNat 32)).length = nm := by rw [List.length_map, hvl]
  have hxc := range_cells tp s.regs.rbp.toBitVec s.regs.r13.toBitVec (vs.map (BitVec.ofNat 32)) 0
    (by rw [hlenm, h13]) (by rw [hlenm]; omega)
  have hcl : w8 = 0#64 → ∀ q ∈ vs.map (BitVec.ofNat 32), σc.store.lbr q.toNat = 0 := by
    intro h q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h32 a ha)]
    exact hlow h a ha
  have hend : ∀ (s1 : MachineData) (v1 : Handle) (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat), s1.regs.rax.toBitVec.toNat = v1 → LiveE σ1.store v1 →
      instListRevHF2 tp vs.toArray 0 σc = .ok (v1, σ1) → KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.fe x1 σ1 → KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 → y.σ.store.Ext σ1.store → φ1 ≤ y.φ →
      ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ1.store y.x.img x1.img →
      ∀ m, m ⊨ NFMem W y R ra t x1 φ1 s.regs.rsp.toBitVec s.regs.rbp.toBitVec nm (vs.map (BitVec.ofNat 32)) w16 w8 →
        Runs (Kraken.Labels.label! "infer_body__lets_end_put") { (afterCall s s1) with dmem := m } ((bodyC L W K n).Outcome 0 y R ra t) := by
    intro s1 v1 σ1 x1 φ1 hr1 hl1 hm1' hrep1 hG1 hX1 hφ1 hX1_pk m hm
    exact (ecuts L W K n y R ra t ty v b σ1 x1 φ1 nm v1 (vs.map (BitVec.ofNat 32)) w16 w8).runs_label
      (fun _ => r_end L W K hk n hKM y R ra t ty v b hret σ1 x1 φ1 nm v1 _ hlenm w16 w8) () rfl
      (s := { (afterCall s s1) with dmem := m })
      ⟨⟨hsz, hbp, hlimr⟩, ⟨rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩, hf, hview, hacc⟩, ⟨hrep1, hG1, hX1, hφ1, hX1_pk⟩, hr1, hl1,
        fun r σ2 h2 => hmod.trans (leaf_run hm1' h2), hn1, hnF⟩ hm
  have e24 : s.regs.rsp.toBitVec + 24#64 = s.regs.rbp.toBitVec - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hbpN]
    omega
  simp only [NFMem, KnotWords]
  rw [← hBs, hxc, e24]
  xrun hk
  ·
    have hcl := hcl (by with_reducible assumption)
    xcallK hrc with ({ y with
        x := xc, σ := σc, φ := φc,
        a := (⟨tp, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
          KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨⟨zx32 hbx htp32, rfl, ?_, rfl, ?_, dec_of_live hrep.1.wf2 htp, dec_of_live32 hrep.1.wf2 hvs h32⟩, hcl, Or.inl rfl⟩
      · show s.regs.r13.toBitVec.toNat = _
        rw [hlenm, h13]
      · show 4 * (vs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [hlenm]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
        omega
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
    case htop => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nrc + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnrc; omega
    case hacc => exact hacc.of_geom hG
    case hxacc =>
      show RdOK _ (4 * (vs.map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      have hm1' : instListRevHF2 tp vs.toArray 0 σc = .ok (v1, σ1) := by
        rw [← range_model tp (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm1
      have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
      have hX1 : y.σ.store.Ext σ1.store := hX.trans hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk)
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      xrun hk stops ["infer_body__lets_end_put"]
      refine exit_runs (fun m hm' => runs_trans (hend s1 v1 σ1 x1 φ1 hr1 hl1 hm1' hrep1 hG1 hX1 (Nat.le_trans hφ1 hφ) hX1_pk m ?_) (fun st hst => Runs.done (Or.inl hst)))
      simp only [NFMem, KnotWords]
      rw [← hBs, hxc, e24]
      xsep hm'
  ·
    xcallK hir with ({ y with
        x := xc, σ := σc, φ := φc,
        a := (⟨tp, s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64, vs.map (BitVec.ofNat 32), 0⟩ : RangeA) } :
          KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RangeA) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨zx32 hbx htp32, rfl, ?_, rfl, ?_, dec_of_live hrep.1.wf2 htp, dec_of_live32 hrep.1.wf2 hvs h32⟩
      · show s.regs.r13.toBitVec.toNat = _
        rw [hlenm, h13]
      · show 4 * (vs.map (BitVec.ofNat 32)).length ≤ (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64).toNat
        rw [hlenm]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
        omega
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
    case htop => show φc ≤ fuelTop; exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nir + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hlo1 hnir; omega
    case hacc => exact hacc.of_geom hG
    case hxacc =>
      show RdOK _ (4 * (vs.map (BitVec.ofNat 32)).length)
      refine RdOK.within_wr hw2 ?_
      rw [hlenm]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, h13, hbpN]
      omega
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      have hm1' : instListRevHF2 tp vs.toArray 0 σc = .ok (v1, σ1) := by
        rw [← range_model tp (s.regs.rbp.toBitVec + s.regs.r13.toBitVec * 4#64) h32]; exact hm1
      have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
      have hX1 : y.σ.store.Ext σ1.store := hX.trans hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext1 hX_pk hext1_pk)
      simp only [KAt, KnotWords, bKCells_eq]
      rw [← hBs]
      xrun hk stops ["infer_body__lets_end_put"]
      refine exit_runs (fun m hm' => runs_trans (hend s1 v1 σ1 x1 φ1 hr1 hl1 hm1' hrep1 hG1 hX1 (Nat.le_trans hφ1 hφ) hX1_pk m ?_) (fun st hst => Runs.done (Or.inl hst)))
      simp only [NFMem, KnotWords]
      rw [← hBs, hxc, e24]
      xsep hm'

end

end

end ConLecheX86.F2.Prove.F7.Infer.Body.LetNest

import ConLecheX86.F2.Prove.F11.G4.P3Nfs
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.G4T.MajorNfsESpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4T
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4T ConLecheX86.F2.Prove.F11.G4.P3
open ConLecheX86.Prove.F11.G4.P3.ClassesNfs hiding model nfsC
open ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfs
open ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof hiding code_eq_text cn_cons Done tmn_length G Cut rtAt LoopRegs cuts
  r_entry r_loop nfs_meets_code ib_classes_nfs_meets
open ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof

variable [XHost] (T : TierI)

noncomputable def majorNfsEnv (nd : Nat) : Contract (IArgs T G4T.MajorNfs.Args) :=
  ibEC T (G4T.MajorNfs.sig nd) (G4T.MajorNfs.model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

noncomputable def nfsEC (nd : Nat) : Contract (IArgs T ClassesNfs.Args) :=
  ibEC T (ClassesNfs.sig nd) (ClassesNfs.model T) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

/-- The class loop head's facts: `LoopRegs`, and the image's environment is the entry's. -/
def LoopRegsNfsE (nd : Nat) (a : IArgs T Args) (t s : MachineData) (g : ClassesNfsProof.G T) : Prop :=
  LoopRegs T nd a t s g ∧ g.x.env = a.x.env

def cutsNfsE (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (ClassesNfsProof.Cut T) where
  lab | .entry => "ib_classes_nfs" | .loop _ => "ib_classes_nfs__class"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (nfsC T nd).args a s ∧ (nfsC T nd).acc a s
    | .loop g => fun s => LoopRegsNfsE T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((nfsC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 40#64) 8 ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ a.rt) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ BitVec.ofNat 64 a.a.es.length) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.a.tA) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ a.a.ftA) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.pA) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb (rtAt T a g.i) a.rl ∗
        ShapeRO a.a.pA a.a.hdr a.a.mw ∗ HsRO a.a.ftA a.a.fts ∗
        ((a.a.rdA + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 a.a.ms.length) ∗ ((a.a.rdA + 24#64) ↦₆₄ᵣ a.a.msA) ∗
        msROw a.a.msA (a.a.ms.take g.i) (a.a.msw.take g.i) ∗
        msROw s.regs.rbx.toBitVec (a.a.ms.drop g.i) (a.a.msw.drop g.i) ∗
        ⌜a.a.tas.length = a.a.es.length ∧ RdOK a.a.tA (8 * a.a.tas.length)⌝ ∗ (a.a.tA ↦₆₄ᵣ* a.a.tas) ∗
        nfsCellsRO a.a.tas a.a.es ∗
        msMade a.a.tas a.a.es a.rt (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length)) a.a.es.length g.vs
          (a.a.msw.take g.i) ∗
        memRegion s.regs.r12.toBitVec (64 * (a.a.ms.length - g.i)) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.ms.length - g.i

/-! ## The regions -/

theorem r_entryNfsE {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.code k) (nd : Nat)
    (hal0 : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsNfsE T nd a R ra t).Region ((nfsEC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, h8, hnms, hnes, hrest⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hr4, hr24⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 80) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  simp only [nfsC, sig]
  delta ibC MachineData.noMem
  dsimp only
  unfold ClassesNfs.cells
  rw [← hsp, frame9 h72, ← h8]
  rw [← h8] at hr4 hr24
  xrun hk
  have hr := s.regs.rsp.toBitVec.isLt
  have e72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have e80 : (s.regs.rsp.toBitVec - 72#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 80 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 72#64 - 8#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 72#64 - 8#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), e72, e80,
      show s.regs.rsp.toBitVec.toNat - 72 - 8 - a.lo.toNat = s.regs.rsp.toBitVec.toNat - 80 - a.lo.toNat by omega]
  rw [hsplit]
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hn := hnms
  have hdi' := rdi_val _ hnms
  refine wpS_callA (F := ?F) (by xtgt) hal0 ⟨a.rb, a.rt, a.rl⟩ a.S ?hmem ?h14 hroom hra ?hal ?hdf ?hstk ?hret ?hend
  case hmem => xent
  case h14 => exact h14
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; rw [e72]; omega
  case hdf => exact hdf
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 72#64 - 8#64)
    have h1 := harea.below (n := 80) (by omega)
    rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by bv_omega] at h1
    exact StackArea.guard (slack := 0) h1 (by rw [e80]; omega)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · iterate 9 apply any_absorb
      exact hm'
  case hret =>
    intro s1 hax hle
    have hle' : 64 * a.a.ms.length ≤ a.rl.toNat - a.rt.toNat := by rw [← hdi']; exact hle
    rw [show (BitVec.setWidth 64 (BitVec.ofNat 32 a.a.ms.length) <<< 6).toNat = 64 * a.a.ms.length from hdi',
      round8_64]
    xrun hk
    have hle2 := hroom.le2
    have hrl := a.rl.isLt
    have hrt64 : (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length)).toNat = a.rt.toNat + 64 * a.a.ms.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 * a.a.ms.length < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    have rt0 : rtAt T a 0 = a.rt + BitVec.ofNat 64 (64 * a.a.ms.length) := by
      unfold rtAt; rw [Nat.mul_zero, Nat.add_zero]
    have hjoin : memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗
        memRegion a.lo ((s.regs.rsp.toBitVec - 80#64).toNat - a.lo.toNat) =
        memRegion a.lo ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) := by
      rw [hsplit, show s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 by bv_omega]
    have hcx' : s.regs.rcx.toBitVec = BitVec.ofNat 64 a.a.es.length := by
      apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    xcut (.loop ⟨0, a.σ, a.x, a.φ, []⟩)
    · unfold LoopRegsNfsE LoopRegs
      refine ⟨⟨?_, ?_, ?_, Nat.zero_le _, ?_, h13, h14', h15', ?_, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof.Done.zero _ _ _ _ _ _ _ _, rfl, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka,
        ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl, ?_, ?_⟩, rfl⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 + 72#64
        rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show a.a.msA = a.a.msA + BitVec.ofNat 64 (64 * 0); simp
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 a.a.ms.length)).toNat = a.a.ms.length - 0
        rw [rbp_val _ hnms]; rfl
      · show s1.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (64 * 0); rw [hax]; simp
      · first | rfl | exact hdf
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · rw [rt0, hrt64, Nat.mul_zero, Nat.add_zero]
      · rw [rt0]
        exact ⟨by rw [hrt64]; have := hroom.le1; omega, by rw [hrt64]; omega,
          by rw [hrt64]; have := hroom.al_top; omega, hroom.al_lim⟩
    · rw [hax, hcx', hdx, hsi, hdi, h12, hbp, hbx, h8] at hm
      show m ⊨ _
      simp only [List.take_zero, List.drop_zero, msROw, msMade, Nat.sub_zero, rt0, hax]
      rw [← hjoin]
      xsep hm
    · show a.a.ms.length - 0 < 2 ^ 64; omega

set_option maxHeartbeats 4000000 in
theorem r_loopNfsE {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.code k) (nd : Nat)
    (hmn : (majorNfsEnv T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs"))
    (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : ClassesNfsProof.G T) :
    (cutsNfsE T nd a R ra t).Region ((nfsEC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hi, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hdone,
    hlen, hrep, hgeo, hka, hext, hφ, hext_pk, hrtA, hroom⟩, henv⟩ := hpre
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, h8, hnms, hnes, hmswl, hhl, hshk, hshl, hmsn, hfl, hpl, hfts, hmsl, hesl⟩, -, hφt,
    hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hr4, hr24⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  xrun hk
  case ht =>
    have hz' : s.regs.rbp.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.ms.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz']; rfl
      omega
    have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
    rw [hts] at hsr hsw
    xrun hk
    xend
    have hd' : Done T.I a.a.mode a.fe a.a.p a.a.fts a.a.es a.a.ms a.σ a.a.ms.length g.σ g.vs := hiN ▸ hdone
    have hrtle : a.rt.toNat ≤ (rtAt T a g.i).toNat := by rw [hrtA]; omega
    have hout : (BitVec.ofNat 64 0 + a.rt = a.rt ∨ True) ∧
        (rtAt T a g.i).toNat = a.rt.toNat + 64 * a.a.ms.length + 8 * a.a.es.length * a.a.ms.length := by
      refine ⟨Or.inr trivial, ?_⟩; rw [hrtA, hiN]
    refine ibEC.out_ret T g.vs g.σ g.x g.φ (rtAt T a g.i) ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
      ⟨ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof.Done.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrtle, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (SepProp.pure_intro ⟨rfl, hout.2⟩ : msMade a.a.tas a.a.es a.rt (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length))
            a.a.es.length g.vs a.a.msw ⊢ ClassesNfs.out a.a g.vs _ a.rt (rtAt T a g.i))))))))) ?_
      have hwt : a.a.msw.take a.a.ms.length = a.a.msw := by rw [← hmswl]; exact List.take_length
      have hwd : a.a.msw.drop a.a.ms.length = [] := by rw [← hmswl]; exact List.drop_length
      simp only [hiN, Nat.sub_self, Nat.mul_zero, memRegion_zero, List.drop_length, List.take_length, hwt, hwd,
        msROw, emp_sepConj] at hm
      have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))) hm
      have hX : a.lo.toNat + 72 ≤ (s.regs.rsp.toBitVec + 72#64).toNat := by rw [← htsp]; omega
      rw [htsp, frame9 hX]
      have f0 : s.regs.rsp.toBitVec + 72#64 - 72#64 = s.regs.rsp.toBitVec := by bv_omega
      have f1 : s.regs.rsp.toBitVec + 72#64 - 64#64 = s.regs.rsp.toBitVec + 8#64 := by bv_omega
      have f2 : s.regs.rsp.toBitVec + 72#64 - 56#64 = s.regs.rsp.toBitVec + 16#64 := by bv_omega
      have f3 : s.regs.rsp.toBitVec + 72#64 - 48#64 = s.regs.rsp.toBitVec + 24#64 := by bv_omega
      have f4 : s.regs.rsp.toBitVec + 72#64 - 40#64 = s.regs.rsp.toBitVec + 32#64 := by bv_omega
      have f5 : s.regs.rsp.toBitVec + 72#64 - 32#64 = s.regs.rsp.toBitVec + 40#64 := by bv_omega
      have f6 : s.regs.rsp.toBitVec + 72#64 - 24#64 = s.regs.rsp.toBitVec + 48#64 := by bv_omega
      have f7 : s.regs.rsp.toBitVec + 72#64 - 16#64 = s.regs.rsp.toBitVec + 56#64 := by bv_omega
      have f8 : s.regs.rsp.toBitVec + 72#64 - 8#64 = s.regs.rsp.toBitVec + 64#64 := by bv_omega
      rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, hiN]
      show m ⊨ _ ∗ ((_ ∗ _ ∗ _ ∗ ClassesNfs.cells a.a ∗ _) ∗ R)
      unfold ClassesNfs.cells
      xsep hm'
  case h.hf.h.h.hf =>
    have hnz : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hnz
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : g.i < a.a.ms.length := by omega
    have hcs : a.a.ms.drop g.i = a.a.ms[g.i] :: a.a.ms.drop (g.i + 1) := List.drop_eq_getElem_cons hlt
    have hn1 : a.a.ms.length - g.i = (a.a.ms.length - (g.i + 1)) + 1 := by omega
    have hle2 := hroom.le2
    have hrl := a.rl.isLt
    have hw12 : WrOK s.regs.r12.toBitVec 64 := by
      rw [h12]
      refine hra.2.2.2.sub (64 * g.i) 64 ?_
      have : 64 * (g.i + 1) ≤ 64 * a.a.ms.length := Nat.mul_le_mul_left _ hlt
      omega
    have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
    rw [hts] at hsr hsw
    obtain ⟨tm, hcw⟩ : ∃ tm, a.a.msw.drop g.i = tm :: a.a.msw.drop (g.i + 1) :=
      ⟨_, List.drop_eq_getElem_cons (by omega)⟩
    have htm : a.a.msw.take (g.i + 1) = a.a.msw.take g.i ++ [tm] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      have h2 := hcw
      rw [List.drop_eq_getElem_cons (by omega)] at h2
      rw [(List.cons.inj h2).1]
    rw [hcs, hcw, msROw_cons, hn1, mr64 _ _ (by omega)]
    refine wpS_tmajw (A := s.regs.rbx.toBitVec) (M := a.a.ms[g.i]) (tm := tm) (F := ?F1) (by xent)
      (fun hok hrd => ?_)
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := tm8 hok
    refine wpS_slot (A := s.regs.r12.toBitVec) (F := ?F2) (by xent) (fun x0 x1 x2 x3 x4 x5 x6 x7 => ?_)
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xrun hk
    have hMm : a.a.ms[g.i] ∈ a.a.ms := List.getElem_mem hlt
    have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have := hsr
      have : (t.regs.rsp.toBitVec - 72#64).toNat = t.regs.rsp.toBitVec.toNat - 72 := by
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
      rw [hts] at this
      omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 80) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    have hrtle : a.rt.toNat ≤ (rtAt T a g.i).toNat := by rw [hrtA]; omega
    refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F3) (by xtgt) hmn
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, rtAt T a g.i, a.rl,
        ⟨a.a.mode, a.a.p, a.a.lv, a.a.pA, a.a.hdr, a.a.mw, a.a.ftA, a.a.fts, s.regs.rbx.toBitVec, a.a.ms[g.i],
          [w0, w1, w2, w3, w4, w5, w6, w7], a.a.tA, a.a.es, a.a.tas⟩⟩ : IArgs T MajorNfs.Args)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt MajorNfs.sig MajorNfs.cells
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, rfl, rfl, rfl, ?_, (by omega : a.a.es.length < 2 ^ 61), hhl, hshk, hshl, hmsn, hfl, paramLvls_ext hext hpl,
        ConLecheX86.Link.isSome_decodeLs_ext hext (hmsl _ hMm).1, allLive_ext hext hfts,
        allLive_ext hext (hmsl _ hMm).2.1, allLive_ext hext (hmsl _ hMm).2.2,
        fun e he => ⟨ConLecheX86.Link.isSome_decodeLs_ext hext (hesl e he).1, allLive_ext hext (hesl e he).2⟩⟩
      show (BitVec.ofNat 64 a.a.es.length).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    case hxargs => trivial
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrtle hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 25 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
      have henv1 : x1.env = a.x.env := Eq.trans hx1 henv
      delta IAt MajorNfs.sig MajorNfs.cells
      dsimp only
      refine wpS_mout (F := ?F4) (by xent) (fun as' hrt' hax hasl hsub => ?_)
      rw [pointsTo64_halves (s.regs.r12.toBitVec + 56#64) w7]
      xrun hk
      have hv : v.length ≤ a.a.es.length := tmn_length T.I a.a.mode a.fe a.a.p a.a.fts _ _ _ _ a.a.es g.σ σ1 v hM1
      have hrdx : s1.regs.rdx.toBitVec.toNat = v.length := hres
      have hd : (BitVec.setWidth 32 s1.regs.rdx.toBitVec).toNat = v.length := by
        rw [BitVec.toNat_setWidth, hrdx, Nat.mod_eq_of_lt (by omega)]
      have hax' : s1.regs.rax.toBitVec.toNat = (rtAt T a g.i).toNat + 8 * (a.a.es.length - v.length) := hax
      have hrt'' : rt1.toNat = (rtAt T a g.i).toNat + 8 * a.a.es.length := hrt'
      have hle1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
      have hsucc : 8 * a.a.es.length * (g.i + 1) = 8 * a.a.es.length * g.i + 8 * a.a.es.length := Nat.mul_succ _ _
      have hrtN : (rtAt T a (g.i + 1)).toNat = a.rt.toNat + 64 * a.a.ms.length + 8 * a.a.es.length * (g.i + 1) := by
        unfold rtAt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hrt1eq : rt1 = rtAt T a (g.i + 1) := BitVec.eq_of_toNat_eq (by omega)
      xcut (.loop ⟨g.i + 1, σ1, x1, φ1, g.vs ++ [{ a.a.ms[g.i] with nfs := v }]⟩)
      · unfold LoopRegsNfsE LoopRegs
        refine ⟨⟨htsp, ?_, ?_, show g.i + 1 ≤ _ by omega, ?_, h13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
          hal, ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof.Done.step hlt hdone hM1, by simp [hlen], hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1,
          ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
            hext1.cap.trans hext.cap⟩, Nat.le_trans hφ1 hφ,
            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrtN, hrt1eq ▸ hroom1⟩, henv1⟩
        · show s.regs.rbx.toBitVec + 64#64 = _
          rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show (s.regs.rbp.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rbp.toBitVec.isLt
          omega
        · show s.regs.r12.toBitVec + 64#64 = _
          rw [h12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · first | rfl | exact hdf
      · have ht : a.a.ms.take (g.i + 1) = a.a.ms.take g.i ++ [a.a.ms[g.i]] := List.take_succ_eq_append_getElem hlt
        have hlt' : (a.a.ms.take g.i).length = g.i := by rw [List.length_take]; omega
        have hq : a.rt + BitVec.ofNat 64 (64 * a.a.ms.length) + BitVec.ofNat 64 (8 * a.a.es.length * g.i) =
            rtAt T a g.i := by
          unfold rtAt; rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        rw [hrt1eq] at hm
        have hm2 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left
          (tmaj_undup s.regs.rbx.toBitVec a.a.ms[g.i] w0 w1 w2 w3 w4 w5 w6 w7))) hm
        have hm3 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left
          (tmaj_made_intro s.regs.r12.toBitVec (rtAt T a g.i) a.a.es.length a.a.ms[g.i] v a.a.tas a.a.es
            w0 w1 w2 w3 w4 w6 w7 s1.regs.rax.toBitVec (BitVec.setWidth 32 s1.regs.rdx.toBitVec) as' hok hd hax' hasl
            hsub))) hm2
        show m ⊨ _
        have hwl : (a.a.msw.take g.i).length = g.i := by rw [List.length_take]; omega
        have hl1 : (a.a.ms.take g.i).length = (a.a.msw.take g.i).length := by rw [hlt', hwl]
        have hl2 : g.vs.length = (a.a.msw.take g.i).length := by rw [hwl, hlen]
        rw [ht, htm, msROw_append a.a.msA (a.a.ms.take g.i) [a.a.ms[g.i]] (a.a.msw.take g.i)
            [[w0, w1, w2, w3, w4, w5, w6, w7]] hl1,
          msMade_append a.a.tas a.a.es a.rt (a.rt + BitVec.ofNat 64 (64 * a.a.ms.length)) a.a.es.length g.vs
            { a.a.ms[g.i] with nfs := v } (a.a.msw.take g.i) [w0, w1, w2, w3, w4, w5, w6, w7] hl2,
          hlt', hlen, ← hrbx, ← h12, hq]
        simp only [msROw, sepConj_emp]
        xsep hm3
      · show a.a.ms.length - (g.i + 1) < a.a.ms.length - (g.i + 1) + 1; omega

/-- **`ib_classes_nfs`'s code meets `nfsEC T nd`**, at every placement, relative to its two callees. -/
theorem nfs_meets_codeE {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.G4.P3.ClassesNfsProof.code k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmn : (majorNfsEnv T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs")) :
    (nfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsNfsE T nd x R ra t).runs_label
    (fun | .entry => r_entryNfsE T hk nd halloc x R ra t | .loop g => r_loopNfsE T hk nd hmn x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

/-- **`ib_classes_nfs` meets `nfsEC T nd` (THE RESULT, the environment image kept).** Under the hypotheses of
`ClassesNfsProof.ib_classes_nfs_meets`, with
`ib_target_major_nfs`'s contract in its environment-keeping form `majorNfsEnv T nd`: `nfsC T nd`'s outcome, and at
the return the new image's environment words are the entry's (`x'.env = a.x.env`). -/
theorem ib_classes_nfs_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_classes_nfs k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmn : (majorNfsEnv T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs")) :
    (nfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") :=
  nfs_meets_codeE T (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsProof.code_eq_text ▸ hk) nd halloc hmn

theorem majorNfsEnv_eq (nd : Nat) : majorNfsEnv T nd = G4T.MajorNfs.majorNfsEC T nd := rfl

theorem ib_classes_nfs_meetsEC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_classes_nfs k) (nd : Nat)
    (halloc : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hmn : (G4T.MajorNfs.majorNfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_target_major_nfs")) :
    (nfsEC T nd).Meets 0 (Kraken.Labels.label! "ib_classes_nfs") :=
  ib_classes_nfs_meetsE T hk nd halloc (by rw [majorNfsEnv_eq]; exact hmn)

end ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfsE

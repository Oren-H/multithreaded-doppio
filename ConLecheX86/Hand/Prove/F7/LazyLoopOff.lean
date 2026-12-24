import ConLecheX86.Hand.Prove.F7.LazyArms441
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.Lazy
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open_if_ns ConLecheX86.F2.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.Loop

section LoopRegions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-- **The return** of `lazy_delta` from a loop cut's frame (the three saved words and the 80 bytes of slots given
back to the stack area). -/
theorem ld_ret80 {n : Nat} {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t st : MachineData} {b w0 w8 : BitVec 64}
    (v : LazyResH) (σ' : RState) (x' : KImg V) (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 104#64) (h1 : x.lo.toNat ≤ b.toNat) (h2 : b.toNat + 112 ≤ 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hM : full V K UW n x x.σ = .ok (v, σ')) (hres : resLazyH v σ' st.noMem)
    (hrep : KRep V x.fe x' σ') (hgeo : KGeom V x.x x') (hext : x.σ.store.Ext σ'.store) (hφ : φ' ≤ x.φ)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    (hm : st.dmem ⊨ ((b + 104#64) ↦₆₄ ra.toBitVec) ∗ ((b + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      (b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w8) ∗ memRegion (b + 16#64) 64 ∗
      ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ memRegion x.lo (b.toNat - x.lo.toNat)) ∗ R)) :
    (lazyLC V K UW n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  rw [lazyLC.outcome]
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret V v σ' x' φ' hrsp hdf hsaved hkept
    ⟨hM, hres, hrep, hgeo, hext, hφ, hext_pk⟩ ?_
  rw [hb, ConLecheX86.F2.Prove.F7.Step.frame_region h1 h2]
  replace hm := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (slots_join b w0 w8 _))))) hm
  rw [slots80 b] at hm
  have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))) hm
  dsimp only
  simp only [emp_sepConj]
  xsep hm'

theorem code_off {k : Nat} (hk : XInfixAt code k) : XInfixAt b3 (k + b0.length + b1.length + b2.length) := by
  unfold code at hk
  iterate 45 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

set_option maxHeartbeats 16000000 in
/-- **The call of `defeq_offset` and the tests after it**, from any state with the loop's registers and memory at `g`,
whose fuels are those after the loop's own step. -/
theorem off_runs {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hc : Callees V K UW nu n) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G V) {s : MachineData} {μ : Nat} (hLR : LoopRegs V n x t g s)
    (hfull : full V K UW n x x.σ = lazyLoopHF2 x.e (K x.fe n x.e) x.fe (UW x.e (K x.fe n x.e) x.fe) (codedH x.fe) x.a.d
      (g.m + 1) g.a g.b g.σ) (hslw : LoopSl V g) (hμ : 2 ^ 36 * (3 * g.φ + 2) + 3 < μ) :
    ExitS (fun a s' => Runs a s' ((cuts V K UW n x R ra t).Tgt ((lazyLC V K UW n).Outcome 0 x R ra t) μ))
      (Kraken.Labels.label! "lazy_delta__off") s (SepProp.Satisfies (LoopMem V x R ra t g s)) := by
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩ := id hLR
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc.1.1
  have hsl : cStackSlack = 331776 := rfl
  have hA2 := harea.2.1
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    lia
  have hr1240 : X86WP.RdOK (s.regs.r14.toBitVec + 1240#64) 8 := X86WP.RdOK.of_wr (hSw.sub 1240 8 (by lia))
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have := (harea.guard (slack := 104) (by lia)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hbO := code_off hk
  refine X86WP.Loop.exit_goto_at hbO (X86WP.Loop.label_head hbO rfl) rfl ?_
  simp only [LoopMem, knotWords_unf, kCells_unf, storeCells_unf]
  rw [← hS', ← hB']
  xstep 4
  xcallK2 hc.offset with { x with x := g.xi, σ := g.σ, φ := g.φ, a := (⟨g.a, g.b, x.a.d⟩ : HHD) } (frame := F1)
  case hmem =>
    simp only [kAt_unf, knotWords_unf, kCells_unf, storeCells_unf]
    rw [← hS', ← hB']
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs =>
    exact (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hbx, hbp, h12, hla, hlb⟩)
  case hrep => exact hrep
  case hn => show g.φ ≤ n; lia
  case htop => show g.φ ≤ fuelTop; lia
  case hlo => exact hlim
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hacc0
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (lazyLC.out_end_of V K UW hg' h14 h15 hkept ?_))
    repeat (first | with_reducible exact hm' | replace hm' := any_absorb hm')
  case hret =>
    intro s1 v1 σ1 x1 φ1 hq1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    dsimp only at hq1 hres1 hrep1 hgeo1 hext1 hφ1' hext1_pk
    simp only [kAt_unf, knotWords_unf, kCells_unf, storeCells_unf]
    rw [← hS', ← hB']
    have hG1 : KGeom V x.x x1 := hgeo.trans hgeo1
    have hX1 : x.σ.store.Ext σ1.store := hext.trans hext1
    have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hacc1 : KAcc V x.S x.B x1 := hacc.of_geom hG1
    obtain ⟨⟨-, hwB1, -, -, -⟩, -, -, -, -⟩ := id hacc1
    have hwB1' : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB' ▸ hwB1
    have hBr1 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hwB1'
    have hla1 : LiveE σ1.store g.a := hla.ext hext1
    have hlb1 : LiveE σ1.store g.b := hlb.ext hext1
    obtain ⟨va1, hva1⟩ := Option.isSome_iff_exists.mp hla1
    obtain ⟨vb1, hvb1⟩ := Option.isSome_iff_exists.mp hlb1
    have hspa1 := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep1.1 hva1
    have hspb1 := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep1.1 hvb1
    have hbwa1 : s.regs.rbx.toBitVec.toNat < x1.img.us.length := by rw [hbx]; lia
    have hbwb1 : s.regs.rbp.toBitVec.toNat < x1.img.us.length := by rw [hbp]; lia
    have hfvA1 := hasFV_bit hrep1.1.arena hva1
    have hfvB1 := hasFV_bit hrep1.1.arena hvb1
    have hres1' : s1.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F7.Arm.obCode v1 := hres1
    have hφ1m : φ1 + 1 ≤ g.m := by lia
    xrun hk
    case ht.h.h.h.h =>
      rename_i hne2
      obtain ⟨b1, rfl, hb1⟩ := ob_some hres1' hne2
      xend
      refine ld_ret80 V K UW (w0 := g.w0) (w8 := g.w8) (.verdict b1) σ1 x1 φ1 hsp (by lia) (by lia)
        (by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl ⟨rfl, rfl, rfl, h13, h14, h15⟩
        hkept ?_ hb1 hrep1 hG1 hX1 (by lia) hX1_pk ?_
      · rw [hfull]; exact ld_off hq1
      · simp only [kCells_unf, storeCells_unf, knotWords_unf]
        rw [← hS', ← hB']
        xsep hm
    all_goals
      first
      |
        (
          rename_i h2 he _ _ hfv
          have hv1 := ob_none hres1' h2
          subst hv1
          have hnf : foldB x.e σ1 g.a g.b = false := by
            rw [foldB, tower_eq he, Bool.false_or, hfvA1, hfvB1, ← fv_test32, ← hbx, ← hbp]; exact hfv
          xcut (.step ⟨g.a, g.b, σ1, x1, φ1, g.m, g.w0, g.w8⟩)
          · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl rfl hkept hrep1 hgeo1 hext1
              (by lia) hext1_pk hla1 hlb1 hφ1m, ?_, hslw.1.ext hext1, hslw.2.ext hext1⟩
            rw [hfull]; exact ld_nofold hq1 hnf
          · show m ⊨ LoopMem V x R ra t _ _
            simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
            rw [← hS', ← hB']
            xsep hm
          · show 2 ^ 36 * (3 * φ1 + 1) < μ; lia
        )
      |
        (
          have h2 : BitVec.setWidth 32 s1.regs.rax.toBitVec = 2#32 := by assumption
          have hv1 := ob_none hres1' h2
          subst hv1
          have hfo : foldB x.e σ1 g.a g.b = true := by
            first
            | (have he : (BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) == 0#8) = false := by assumption
               rw [foldB, tower_ne he, Bool.true_or])
            | (have he : BitVec.setWidth 8 (BitVec.ofNat 64 x.e.toNat) = 0#8 := by assumption
               rename_i hfv
               rw [foldB, tower_eq he, Bool.false_or, hfvA1, hfvB1, ← fv_test32, ← hbx, ← hbp]; exact fv_eq_zero hfv)
          xcut (.folda ⟨g.a, g.b, σ1, x1, φ1, g.m, g.w0, g.w8⟩)
          · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl rfl hkept hrep1 hgeo1 hext1
              (by lia) hext1_pk hla1 hlb1 hφ1m, ?_, hslw.1.ext hext1, hslw.2.ext hext1⟩
            rw [hfull]; exact ld_fold hq1 hfo
          · show m ⊨ LoopMem V x R ra t _ _
            simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
            rw [← hS', ← hB']
            xsep hm
          · show 2 ^ 36 * (3 * φ1 + 2) + 3 < μ; lia
        )

end LoopRegions

end ConLecheX86.F2.Prove.F7.Lazy

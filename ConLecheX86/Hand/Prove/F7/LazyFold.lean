import ConLecheX86.Hand.Prove.F7.LazyArms441
import ConLecheX86.F2.Prove.F7.NatTest
import ConLecheX86.F2.Prove.F7.ReduceNatBinBase
import ConLecheX86.Prove.F7.ReduceNatBinEntry
import ConLecheX86.Hand.Prove.F7.ProjLazyAppBase
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.F2.Store.GivenSlots
import ConLecheX86.F2.Store.GivenHSlots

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

section FoldRegions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

/-- The block `lazy_delta__ra_one` stands in the routine's code. -/
theorem code_raOne {k : Nat} (hk : XInfixAt code k) : ∃ j, XInfixAt b47 j := by
  unfold code at hk
  exact ⟨_, X86WP.infix_append_right (X86WP.infix_append_left hk)⟩

/-- The block `lazy_delta__rb_one` stands in the routine's code. -/
theorem code_rbOne {k : Nat} (hk : XInfixAt code k) : ∃ j, XInfixAt b48 j := by
  unfold code at hk
  exact ⟨_, X86WP.infix_append_right hk⟩

set_option maxHeartbeats 16000000 in
/-- **The tests of `a`'s head**: to the call of `reduce_nat` on `a`, or past it. -/
theorem r_folda {k : Nat} (hk : XInfixAt code k) {n : Nat} (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G V) :
    (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) (.folda g) := by
  xenter hk
  obtain ⟨hLR, hfull, hslw⟩ := hpre
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩ := id hLR
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  obtain ⟨⟨hSw, hBw, -, -, -⟩, -, -, hrH0, -⟩ := id hacc0
  have hBr : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [hB']; exact hBw
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * g.xi.hs.length) := by rw [hS']; exact hrH0
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨-, hfl, -, hv3, hv32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hi3 : s.regs.rbx.toBitVec.toNat + 3 ≤ g.xi.img.us.length := by rw [hbx]; exact hv3
  simp only [LoopMem, knotWords_unf, kCells_unf, storeCells_unf] at hmem ⊢
  rw [← hS', ← hB'] at hmem ⊢
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := g.xi.img.us) (by xent) hBr (fun hU => ?_)
  have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx,
    hla, hlb, hφm, hS', hB', hok, hv, hfl, hv3, hv32⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hRn hmem hLR hfull hslw hsp hal hbx hbp h12 h13 h14 h15 hdf hkept hS hB hφn hφt hlim hge harea hacc hrep
    hgeo hext hφx hext_pk hla hlb hφm hS' hB' hok hacc0 hSw hBw hrH0 hv hfl hv3 hv32
  obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rbx.toBitVec (by omega)
  obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rbx.toBitVec 4 1 rfl (by omega)
  xstep 4
  all_goals (refine match hid () with
    | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS', hB',
      hok, hv, hfl, hv3, hv32⟩ => ?_; clear hid)
  ·
    have h5 : (BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) == 5#8) = false := by assumption
    rw [hbx] at h5
    have hne : ∀ f a, ev ≠ .app f a := by
      intro f a he
      exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mpr ⟨f, a, he⟩)
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv h5)
    xcut (.foldb g)
    · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
        (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fo_na (ConLecheX86.F2.Prove.F7.ReduceNat.rn_notapp hv hne)), hslw⟩
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
      rw [← hS', ← hB']
      xsep hm
    · show mB * (3 * g.φ + 2) + 1 < mB * (3 * g.φ + 2) + 3; omega
  ·
    have h5 : BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) = 5#8 := by assumption
    rw [hbx] at h5
    obtain ⟨f1, bb, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mp
      (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv h5)
    have hkid : g.xi.img.us.getD (g.a + 1) 0 = BitVec.ofNat 32 f1 ∧ g.xi.img.us.getD (g.a + 2) 0 = BitVec.ofNat 32 bb := hfl
    obtain ⟨-, -, hf1l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
    obtain ⟨ev1, hv1⟩ := Option.isSome_iff_exists.mp hf1l
    obtain ⟨-, hfl1, -, hf13, hf132⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv1
    have hr1 : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
      rw [hbx]; exact unit_val hkid.1 hf132
    generalize BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32) = r1 at hr1 ⊢
    have hr13 : r1.toNat + 3 ≤ g.xi.img.us.length := by omega
    have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep,
      hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hv1, hfl1, hf13, hf132, hr1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 h5 hv
      hfl hkid hf1l hv1 hfl1 hf13 hf132 hr1
    obtain ⟨rd2, ra2⟩ := hU.tag r1 (by omega)
    obtain ⟨rd3, ra3⟩ := hU.unit r1 4 1 rfl (by omega)
    xstep 3
    all_goals (refine match hid () with
      | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS', hB',
        hok, hv3, hv32, hv, hv1, hfl1, hf13, hf132, hr1⟩ => ?_; clear hid)
    rotate_left
    ·
      have h5e : BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) = 5#8 := by assumption
      rw [hr1] at h5e
      obtain ⟨f2, aa, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h5e)
      have hkid1 : g.xi.img.us.getD (f1 + 1) 0 = BitVec.ofNat 32 f2 ∧ g.xi.img.us.getD (f1 + 2) 0 = BitVec.ofNat 32 aa := hfl1
      obtain ⟨-, -, hf2l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv1
      obtain ⟨ev2, hv2⟩ := Option.isSome_iff_exists.mp hf2l
      obtain ⟨-, -, -, hf23, hf232⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv2
      have hr2 : (BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 1) 0#32)).toNat = f2 := by
        rw [hr1]; exact unit_val hkid1.1 hf232
      generalize BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 1) 0#32) = r2 at hr2 ⊢
      have hr23 : r2.toNat + 3 ≤ g.xi.img.us.length := by omega
      obtain ⟨rd4, ra4⟩ := hU.tag r2 (by omega)
      xstep 2
      ·
        have h4 : (BitVec.setWidth 8 (g.xi.img.us.getD r2.toNat 0#32) == 4#8) = false := by assumption
        rw [hr2] at h4
        have hnc : ∀ c us, ev2 ≠ .const c us := by
          intro c us he
          exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev2).mpr ⟨c, us, he⟩)
            (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv2 h4)
        xcut (.foldb g)
        · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
            (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fo_na (ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_head hv hv1 hv2 hnc)), hslw⟩
        · show m ⊨ LoopMem V x R ra t _ _
          simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
          rw [← hS', ← hB']
          xsep hm
        · show mB * (3 * g.φ + 2) + 1 < mB * (3 * g.φ + 2) + 3; omega
      ·
        have h4 : BitVec.setWidth 8 (g.xi.img.us.getD r2.toNat 0#32) = 4#8 := by assumption
        rw [hr2] at h4
        obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev2).mp
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv2 h4)
        obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv2
        obtain ⟨-, hcn6, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.name_facts hok hcn
        obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hus
        have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
        have hend := (ConLecheX86.Prove.Store.live_facts2 hok hv2).2.2.2.1
        have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
        rw [hu8] at hend
        have hr28 : r2.toNat + 8 ≤ g.xi.img.us.length := by omega
        obtain ⟨rd5, ra5⟩ := hU.unit r2 12 3 rfl (by omega)
        xstep 1
        have hrU : (BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 3) 0#32)).toNat = us := by
          rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
        generalize BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 3) 0#32) = rU at hrU ⊢
        have hrU4 : rU.toNat + 4 ≤ g.xi.img.us.length := by omega
        have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge,
          hrep, hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2, h4,
          hv2, hcn, hus, hcn32, hus32, hpk2, hcn6, hus4, hu23, hend, hu8, hrU⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
        clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 hv
          hf13 hf132 hr1 h5e hv1 hfl1 hkid1 hf2l hf23 hf232 hr2 h4 hv2 hcn hus hcn32 hus32 hpk2 hcn6 hus4 hu23 hend
          hu8 hrU
        obtain ⟨rd6, ra6⟩ := hU.pair rU 8 2 rfl (by omega)
        obtain ⟨rd7, ra7⟩ := hU.unit r2 8 2 rfl (by omega)
        xstep 3
        all_goals (refine match hid () with
          | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS',
            hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2, h4, hv2, hcn, hus, hcn32, hus32,
            hpk2, hcn6, hus4, hu23, hend, hu8, hrU⟩ => ?_; clear hid)
        ·
          rename_i hz0
          have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
          clear hz0
          have hnn : g.σ.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
          xrun hk
          xcut (.foldb g)
          · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
              (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fo_na (ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_lv hv hv1 hv2 hnn)), hslw⟩
          · show m ⊨ LoopMem V x R ra t _ _
            simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
            rw [← hS', ← hB']
            xsep hm
          · show mB * (3 * g.φ + 2) + 1 < mB * (3 * g.φ + 2) + 3; omega
        ·
          rename_i hz0
          have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
          clear hz0
          subst hnil
          have hF := hRn x.fe g.xi g.σ hrep
          have hrC : (BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 2) 0#32)).toNat = c := by
            rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
          generalize BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 2) 0#32) = rC at hrC ⊢
          have hrC6 : rC.toNat + 6 ≤ g.xi.img.us.length := by omega
          have hz64 := ConLecheX86.F2.Prove.F7.ReduceNat.be_flag_eq (us := g.xi.img.us) hrC
          have hF32 : (u64At g.xi.img.us (rC.toNat + 4) >>> 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
          have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge,
            hrep, hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2,
            h4, hv2, hcn, hcn32, hus32, hpk2, hcn6, hus4, hu23, hend, hu8, hrU, hus, hF, hrC, hz64, hF32⟩ : _ ∧ _ ∧
            _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
            _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
          clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32
            hv hf13 hf132 hr1 h5e hv1 hf23 hf232 hr2 h4 hv2 hcn hcn32 hus32 hpk2 hcn6 hus4 hu23 hend hu8 hrU hus hF
            hrC hz64 hF32
          obtain ⟨rd8, ra8⟩ := hU.low8 rC 20 5 rfl (by omega)
          xrun hk
          all_goals (refine match hid () with
            | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS',
              hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2, h4, hv2, hcn, hcn32, hus32,
              hpk2, hcn6, hus4, hu23, hend, hu8, hrU, hus, hF, hrC, hz64, hF32⟩ => ?_; clear hid)
          ·
            rename_i hjbe
            simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe
            have h8 := ConLecheX86.Prove.F7.ReduceNat.fl_le8 hF32 hjbe
            xcut (.foldb g)
            · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fo_na (ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_flag hF hv hv1 hv2 hus hcn (by omega))), hslw⟩
            · show m ⊨ LoopMem V x R ra t _ _
              simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
              rw [← hS', ← hB']
              xsep hm
            · show mB * (3 * g.φ + 2) + 1 < mB * (3 * g.φ + 2) + 3; omega
          ·
            xcut (.raCall g)
            · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull, hslw⟩
            · show m ⊨ LoopMem V x R ra t _ _
              simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
              rw [← hS', ← hB']
              xsep hm
            · show mB * (3 * g.φ + 2) + 2 < mB * (3 * g.φ + 2) + 3; omega
    obtain ⟨jO, hbO⟩ := code_raOne hk
    refine X86WP.Loop.exit_goto_at hbO (X86WP.Loop.label_head hbO rfl) rfl ?_
    have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep,
      hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hv1, hf13, hf132, hr1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 hv hv1
      hfl1 hf13 hf132 hr1 hbO
    obtain ⟨rd9, ra9⟩ := hU.tag r1 (by omega)
    xstep 3
    all_goals (refine match hid () with
      | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS', hB',
        hok, hv3, hv32, hv, hv1, hf13, hf132, hr1⟩ => ?_; clear hid)
    ·
      have h5e : (BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) == 5#8) = false := by assumption
      have h4 : (BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) == 4#8) = false := by assumption
      rw [hr1] at h5e h4
      have hna : ∀ f a, ev1 ≠ .app f a := by
        intro f a he
        exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mpr ⟨f, a, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h5e)
      have hnc : ∀ c us, ev1 ≠ .const c us := by
        intro c us he
        exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mpr ⟨c, us, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h4)
      xcut (.foldb g)
      · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
          (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fo_na (ConLecheX86.F2.Prove.F7.ReduceNat.rn_head_other hv hv1 hnc hna)), hslw⟩
      · show m ⊨ LoopMem V x R ra t _ _
        simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
        rw [← hS', ← hB']
        xsep hm
      · show mB * (3 * g.φ + 2) + 1 < mB * (3 * g.φ + 2) + 3; omega
    ·
      have h4 : BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) = 4#8 := by assumption
      rw [hr1] at h4
      obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h4)
      obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv1
      obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hus
      have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
      have hend := (ConLecheX86.Prove.Store.live_facts2 hok hv1).2.2.2.1
      have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      rw [hu8] at hend
      have hr18 : r1.toNat + 8 ≤ g.xi.img.us.length := by omega
      obtain ⟨rd10, ra10⟩ := hU.unit r1 12 3 rfl (by omega)
      xstep 1
      have hrU : (BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 3) 0#32)).toNat = us := by
        rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
      generalize BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 3) 0#32) = rU at hrU ⊢
      have hrU4 : rU.toNat + 4 ≤ g.xi.img.us.length := by omega
      have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep,
        hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hf13, hf132, hr1, hv1, hus, hcn32, hus32, hus4, hu23,
        hend, hrU⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 hv
        hf13 hf132 hr1 h4 hv1 hcn hus hcn32 hus32 hpk2 hus4 hu23 hend hu8 hrU
      obtain ⟨rd11, ra11⟩ := hU.pair rU 8 2 rfl (by omega)
      obtain ⟨rd12, ra12⟩ := hU.unit r1 8 2 rfl (by omega)
      xstep 3
      all_goals (refine match hid () with
        | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS',
          hB', hok, hv3, hv32, hv, hf13, hf132, hr1, hv1, hus, hcn32, hus32, hus4, hu23, hend,
          hrU⟩ => ?_; clear hid)
      ·
        rename_i hz0
        have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
        clear hz0
        have hnn : g.σ.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
        xrun hk
        xcut (.foldb g)
        · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
            (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fo_na (ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_lv hv hv1 hnn)), hslw⟩
        · show m ⊨ LoopMem V x R ra t _ _
          simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
          rw [← hS', ← hB']
          xsep hm
        · show mB * (3 * g.φ + 2) + 1 < mB * (3 * g.φ + 2) + 3; omega
      ·
        rename_i hz0
        have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
        clear hz0
        subst hnil
        have hF := hRn x.fe g.xi g.σ hrep
        have hrC : (BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 2) 0#32)).toNat = c := by
          rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
        generalize BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 2) 0#32) = rC at hrC ⊢
        have h5s := @id ((g.xi.hs.getD 5 0).toNat = x.fe.wk.get .natSuccName) hF.1
        obtain ⟨us0, hz70, -⟩ := hF.2.1
        have h70 := @id (70 < g.xi.hs.length) (ConLecheX86.Prove.F7.ReduceNat.slot70 hok.wf hz70)
        have hR5 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 :=
          RdOK.within hHr (by rw [ConLecheX86.Prove.F7.ReduceNat.hs_off5]; omega)
        xstep 1
        refine ConLecheX86.F2.Store.Given.wpS_hslot (s.regs.r14.toBitVec) (g.xi.hs) 8212 5 (by xent) hHr rfl (by omega) (by decide) (fun rd13 ra13 => ?_)
        xstep 2
        ·
          xcut (.raCall g)
          · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
              (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull, hslw⟩
          · show m ⊨ LoopMem V x R ra t _ _
            simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
            rw [← hS', ← hB']
            xsep hm
          · show mB * (3 * g.φ + 2) + 2 < mB * (3 * g.φ + 2) + 3; omega
        ·
          rename_i hne5
          have hc5 := @id (c ≠ (g.xi.hs.getD 5 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hne5)
          have hs := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false h5s hc5
          have h101 := @id (101 < g.xi.hs.length) hF.2.2.2.2.2
          have hR101 : RdOK (s.regs.r14.toBitVec + 8596#64) 4 :=
            RdOK.within hHr (by rw [ConLecheX86.Hand.Prove.F7.ProjLazy.ap_hs_off101]; omega)
          have hsz := @id ((g.xi.hs.getD 101 0).toNat = x.fe.wk.get .byteArraySizeName) hF.2.2.2.2.1
          clear rd13 ra13
          refine ConLecheX86.F2.Store.Given.wpS_hslot (s.regs.r14.toBitVec) (g.xi.hs) 8596 101 (by xent) hHr rfl (by omega) (by decide) (fun rd14 ra14 => ?_)
          xrun hk
          all_goals first
            | (rename_i hneS
               have hcS := @id (c ≠ (g.xi.hs.getD 101 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hneS)
               have hz := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false hsz hcS
               xcut (.foldb g)
               · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                   (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fo_na (ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_other hv hv1 hus hs hz)), hslw⟩
               · show m ⊨ LoopMem V x R ra t _ _
                 simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
                 rw [← hS', ← hB']
                 xsep hm
               · show mB * (3 * g.φ + 2) + 1 < mB * (3 * g.φ + 2) + 3; omega)
            | (
               xcut (.raCall g)
               · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                   (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull, hslw⟩
               · show m ⊨ LoopMem V x R ra t _ _
                 simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
                 rw [← hS', ← hB']
                 xsep hm
               · show mB * (3 * g.φ + 2) + 2 < mB * (3 * g.φ + 2) + 3; omega)

set_option maxHeartbeats 16000000 in
/-- **The tests of `b`'s head**: to the call of `reduce_nat` on `b`, or past it. -/
theorem r_foldb {k : Nat} (hk : XInfixAt code k) {n : Nat} (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (g : G V) :
    (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) (.foldb g) := by
  xenter hk
  obtain ⟨hLR, hfull, hslw⟩ := hpre
  obtain ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩ := id hLR
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  obtain ⟨⟨hSw, hBw, -, -, -⟩, -, -, hrH0, -⟩ := id hacc0
  have hBr : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [hB']; exact hBw
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * g.xi.hs.length) := by rw [hS']; exact hrH0
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.mp hlb
  obtain ⟨-, hfl, -, hv3, hv32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hi3 : s.regs.rbp.toBitVec.toNat + 3 ≤ g.xi.img.us.length := by rw [hbp]; exact hv3
  simp only [LoopMem, knotWords_unf, kCells_unf, storeCells_unf] at hmem ⊢
  rw [← hS', ← hB'] at hmem ⊢
  xnorm
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := g.xi.img.us) (by xent) hBr (fun hU => ?_)
  have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx,
    hla, hlb, hφm, hS', hB', hok, hv, hfl, hv3, hv32⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
    _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
  clear hRn hmem hLR hfull hslw hsp hal hbx hbp h12 h13 h14 h15 hdf hkept hS hB hφn hφt hlim hge harea hacc hrep
    hgeo hext hφx hext_pk hla hlb hφm hS' hB' hok hacc0 hSw hBw hrH0 hv hfl hv3 hv32
  obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rbp.toBitVec (by omega)
  obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rbp.toBitVec 4 1 rfl (by omega)
  xstep 4
  all_goals (refine match hid () with
    | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS', hB',
      hok, hv, hfl, hv3, hv32⟩ => ?_; clear hid)
  ·
    have h5 : (BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) == 5#8) = false := by assumption
    rw [hbp] at h5
    have hne : ∀ f a, ev ≠ .app f a := by
      intro f a he
      exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mpr ⟨f, a, he⟩)
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv h5)
    xcut (.step g)
    · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
        (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fb_n (ConLecheX86.F2.Prove.F7.ReduceNat.rn_notapp hv hne)), hslw⟩
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
      rw [← hS', ← hB']
      xsep hm
    · show 2 ^ 36 * (3 * g.φ + 1) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
  ·
    have h5 : BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) = 5#8 := by assumption
    rw [hbp] at h5
    obtain ⟨f1, bb, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mp
      (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv h5)
    have hkid : g.xi.img.us.getD (g.b + 1) 0 = BitVec.ofNat 32 f1 ∧ g.xi.img.us.getD (g.b + 2) 0 = BitVec.ofNat 32 bb := hfl
    obtain ⟨-, -, hf1l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
    obtain ⟨ev1, hv1⟩ := Option.isSome_iff_exists.mp hf1l
    obtain ⟨-, hfl1, -, hf13, hf132⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv1
    have hr1 : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
      rw [hbp]; exact unit_val hkid.1 hf132
    generalize BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32) = r1 at hr1 ⊢
    have hr13 : r1.toNat + 3 ≤ g.xi.img.us.length := by omega
    have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep,
      hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hv1, hfl1, hf13, hf132, hr1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 h5 hv
      hfl hkid hf1l hv1 hfl1 hf13 hf132 hr1
    obtain ⟨rd2, ra2⟩ := hU.tag r1 (by omega)
    obtain ⟨rd3, ra3⟩ := hU.unit r1 4 1 rfl (by omega)
    xstep 3
    all_goals (refine match hid () with
      | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS', hB',
        hok, hv3, hv32, hv, hv1, hfl1, hf13, hf132, hr1⟩ => ?_; clear hid)
    rotate_left
    ·
      have h5e : BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) = 5#8 := by assumption
      rw [hr1] at h5e
      obtain ⟨f2, aa, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h5e)
      have hkid1 : g.xi.img.us.getD (f1 + 1) 0 = BitVec.ofNat 32 f2 ∧ g.xi.img.us.getD (f1 + 2) 0 = BitVec.ofNat 32 aa := hfl1
      obtain ⟨-, -, hf2l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv1
      obtain ⟨ev2, hv2⟩ := Option.isSome_iff_exists.mp hf2l
      obtain ⟨-, -, -, hf23, hf232⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv2
      have hr2 : (BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 1) 0#32)).toNat = f2 := by
        rw [hr1]; exact unit_val hkid1.1 hf232
      generalize BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 1) 0#32) = r2 at hr2 ⊢
      have hr23 : r2.toNat + 3 ≤ g.xi.img.us.length := by omega
      obtain ⟨rd4, ra4⟩ := hU.tag r2 (by omega)
      xstep 2
      ·
        have h4 : (BitVec.setWidth 8 (g.xi.img.us.getD r2.toNat 0#32) == 4#8) = false := by assumption
        rw [hr2] at h4
        have hnc : ∀ c us, ev2 ≠ .const c us := by
          intro c us he
          exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev2).mpr ⟨c, us, he⟩)
            (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv2 h4)
        xcut (.step g)
        · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
            (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fb_n (ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_head hv hv1 hv2 hnc)), hslw⟩
        · show m ⊨ LoopMem V x R ra t _ _
          simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
          rw [← hS', ← hB']
          xsep hm
        · show 2 ^ 36 * (3 * g.φ + 1) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
      ·
        have h4 : BitVec.setWidth 8 (g.xi.img.us.getD r2.toNat 0#32) = 4#8 := by assumption
        rw [hr2] at h4
        obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev2).mp
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv2 h4)
        obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv2
        obtain ⟨-, hcn6, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.name_facts hok hcn
        obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hus
        have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
        have hend := (ConLecheX86.Prove.Store.live_facts2 hok hv2).2.2.2.1
        have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
        rw [hu8] at hend
        have hr28 : r2.toNat + 8 ≤ g.xi.img.us.length := by omega
        obtain ⟨rd5, ra5⟩ := hU.unit r2 12 3 rfl (by omega)
        xstep 1
        have hrU : (BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 3) 0#32)).toNat = us := by
          rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
        generalize BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 3) 0#32) = rU at hrU ⊢
        have hrU4 : rU.toNat + 4 ≤ g.xi.img.us.length := by omega
        have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge,
          hrep, hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2, h4,
          hv2, hcn, hus, hcn32, hus32, hpk2, hcn6, hus4, hu23, hend, hu8, hrU⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
        clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 hv
          hf13 hf132 hr1 h5e hv1 hfl1 hkid1 hf2l hf23 hf232 hr2 h4 hv2 hcn hus hcn32 hus32 hpk2 hcn6 hus4 hu23 hend
          hu8 hrU
        obtain ⟨rd6, ra6⟩ := hU.pair rU 8 2 rfl (by omega)
        obtain ⟨rd7, ra7⟩ := hU.unit r2 8 2 rfl (by omega)
        xstep 3
        all_goals (refine match hid () with
          | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS',
            hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2, h4, hv2, hcn, hus, hcn32, hus32,
            hpk2, hcn6, hus4, hu23, hend, hu8, hrU⟩ => ?_; clear hid)
        ·
          rename_i hz0
          have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
          clear hz0
          have hnn : g.σ.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
          xrun hk
          xcut (.step g)
          · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
              (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fb_n (ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_lv hv hv1 hv2 hnn)), hslw⟩
          · show m ⊨ LoopMem V x R ra t _ _
            simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
            rw [← hS', ← hB']
            xsep hm
          · show 2 ^ 36 * (3 * g.φ + 1) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
        ·
          rename_i hz0
          have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
          clear hz0
          subst hnil
          have hF := hRn x.fe g.xi g.σ hrep
          have hrC : (BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 2) 0#32)).toNat = c := by
            rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
          generalize BitVec.setWidth 64 (g.xi.img.us.getD (r2.toNat + 2) 0#32) = rC at hrC ⊢
          have hrC6 : rC.toNat + 6 ≤ g.xi.img.us.length := by omega
          have hz64 := ConLecheX86.F2.Prove.F7.ReduceNat.be_flag_eq (us := g.xi.img.us) hrC
          have hF32 : (u64At g.xi.img.us (rC.toNat + 4) >>> 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
          have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge,
            hrep, hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2,
            h4, hv2, hcn, hcn32, hus32, hpk2, hcn6, hus4, hu23, hend, hu8, hrU, hus, hF, hrC, hz64, hF32⟩ : _ ∧ _ ∧
            _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
            _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
          clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32
            hv hf13 hf132 hr1 h5e hv1 hf23 hf232 hr2 h4 hv2 hcn hcn32 hus32 hpk2 hcn6 hus4 hu23 hend hu8 hrU hus hF
            hrC hz64 hF32
          obtain ⟨rd8, ra8⟩ := hU.low8 rC 20 5 rfl (by omega)
          xrun hk
          all_goals (refine match hid () with
            | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS',
              hB', hok, hv3, hv32, hv, hf13, hf132, hr1, h5e, hv1, hf23, hf232, hr2, h4, hv2, hcn, hcn32, hus32,
              hpk2, hcn6, hus4, hu23, hend, hu8, hrU, hus, hF, hrC, hz64, hF32⟩ => ?_; clear hid)
          ·
            rename_i hjbe
            simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe
            have h8 := ConLecheX86.Prove.F7.ReduceNat.fl_le8 hF32 hjbe
            xcut (.step g)
            · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fb_n (ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_flag hF hv hv1 hv2 hus hcn (by omega))), hslw⟩
            · show m ⊨ LoopMem V x R ra t _ _
              simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
              rw [← hS', ← hB']
              xsep hm
            · show 2 ^ 36 * (3 * g.φ + 1) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
          ·
            xcut (.rbCall g)
            · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull, hslw⟩
            · show m ⊨ LoopMem V x R ra t _ _
              simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
              rw [← hS', ← hB']
              xsep hm
            · show 2 ^ 36 * (3 * g.φ + 2) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
    obtain ⟨jO, hbO⟩ := code_rbOne hk
    refine X86WP.Loop.exit_goto_at hbO (X86WP.Loop.label_head hbO rfl) rfl ?_
    have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep,
      hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hv1, hf13, hf132, hr1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 hv hv1
      hfl1 hf13 hf132 hr1 hbO
    obtain ⟨rd9, ra9⟩ := hU.tag r1 (by omega)
    xstep 3
    all_goals (refine match hid () with
      | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS', hB',
        hok, hv3, hv32, hv, hv1, hf13, hf132, hr1⟩ => ?_; clear hid)
    ·
      have h5e : (BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) == 5#8) = false := by assumption
      have h4 : (BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) == 4#8) = false := by assumption
      rw [hr1] at h5e h4
      have hna : ∀ f a, ev1 ≠ .app f a := by
        intro f a he
        exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mpr ⟨f, a, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h5e)
      have hnc : ∀ c us, ev1 ≠ .const c us := by
        intro c us he
        exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mpr ⟨c, us, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h4)
      xcut (.step g)
      · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
          (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fb_n (ConLecheX86.F2.Prove.F7.ReduceNat.rn_head_other hv hv1 hnc hna)), hslw⟩
      · show m ⊨ LoopMem V x R ra t _ _
        simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
        rw [← hS', ← hB']
        xsep hm
      · show 2 ^ 36 * (3 * g.φ + 1) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
    ·
      have h4 : BitVec.setWidth 8 (g.xi.img.us.getD r1.toNat 0#32) = 4#8 := by assumption
      rw [hr1] at h4
      obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h4)
      obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv1
      obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hus
      have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
      have hend := (ConLecheX86.Prove.Store.live_facts2 hok hv1).2.2.2.1
      have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      rw [hu8] at hend
      have hr18 : r1.toNat + 8 ≤ g.xi.img.us.length := by omega
      obtain ⟨rd10, ra10⟩ := hU.unit r1 12 3 rfl (by omega)
      xstep 1
      have hrU : (BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 3) 0#32)).toNat = us := by
        rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
      generalize BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 3) 0#32) = rU at hrU ⊢
      have hrU4 : rU.toNat + 4 ≤ g.xi.img.us.length := by omega
      have hid := fun (_ : Unit) => (⟨@hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep,
        hφx, hla, hlb, hφm, hS', hB', hok, hv3, hv32, hv, hf13, hf132, hr1, hv1, hus, hcn32, hus32, hus4, hu23,
        hend, hrU⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      clear hRn hLR hfull hslw hal hbx hbp hdf hkept hφn hφt hlim hge hrep hφx hla hlb hφm hS' hB' hok hv3 hv32 hv
        hf13 hf132 hr1 h4 hv1 hcn hus hcn32 hus32 hpk2 hus4 hu23 hend hu8 hrU
      obtain ⟨rd11, ra11⟩ := hU.pair rU 8 2 rfl (by omega)
      obtain ⟨rd12, ra12⟩ := hU.unit r1 8 2 rfl (by omega)
      xstep 3
      all_goals (refine match hid () with
        | ⟨hRn, hLR, hfull, hslw, hal, hbx, hbp, hdf, hkept, hφn, hφt, hlim, hge, hrep, hφx, hla, hlb, hφm, hS',
          hB', hok, hv3, hv32, hv, hf13, hf132, hr1, hv1, hus, hcn32, hus32, hus4, hu23, hend,
          hrU⟩ => ?_; clear hid)
      ·
        rename_i hz0
        have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
        clear hz0
        have hnn : g.σ.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
        xrun hk
        xcut (.step g)
        · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
            (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fb_n (ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_lv hv hv1 hnn)), hslw⟩
        · show m ⊨ LoopMem V x R ra t _ _
          simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
          rw [← hS', ← hB']
          xsep hm
        · show 2 ^ 36 * (3 * g.φ + 1) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
      ·
        rename_i hz0
        have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
        clear hz0
        subst hnil
        have hF := hRn x.fe g.xi g.σ hrep
        have hrC : (BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 2) 0#32)).toNat = c := by
          rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
        generalize BitVec.setWidth 64 (g.xi.img.us.getD (r1.toNat + 2) 0#32) = rC at hrC ⊢
        have h5s := @id ((g.xi.hs.getD 5 0).toNat = x.fe.wk.get .natSuccName) hF.1
        obtain ⟨us0, hz70, -⟩ := hF.2.1
        have h70 := @id (70 < g.xi.hs.length) (ConLecheX86.Prove.F7.ReduceNat.slot70 hok.wf hz70)
        have hR5 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 :=
          RdOK.within hHr (by rw [ConLecheX86.Prove.F7.ReduceNat.hs_off5]; omega)
        xstep 1
        refine ConLecheX86.F2.Store.Given.wpS_hslot (s.regs.r14.toBitVec) (g.xi.hs) 8212 5 (by xent) hHr rfl (by omega) (by decide) (fun rd13 ra13 => ?_)
        xstep 2
        ·
          xcut (.rbCall g)
          · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
              (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull, hslw⟩
          · show m ⊨ LoopMem V x R ra t _ _
            simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
            rw [← hS', ← hB']
            xsep hm
          · show 2 ^ 36 * (3 * g.φ + 2) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega
        ·
          rename_i hne5
          have hc5 := @id (c ≠ (g.xi.hs.getD 5 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hne5)
          have hs := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false h5s hc5
          have h101 := @id (101 < g.xi.hs.length) hF.2.2.2.2.2
          have hR101 : RdOK (s.regs.r14.toBitVec + 8596#64) 4 :=
            RdOK.within hHr (by rw [ConLecheX86.Hand.Prove.F7.ProjLazy.ap_hs_off101]; omega)
          have hsz := @id ((g.xi.hs.getD 101 0).toNat = x.fe.wk.get .byteArraySizeName) hF.2.2.2.2.1
          clear rd13 ra13
          refine ConLecheX86.F2.Store.Given.wpS_hslot (s.regs.r14.toBitVec) (g.xi.hs) 8596 101 (by xent) hHr rfl (by omega) (by decide) (fun rd14 ra14 => ?_)
          xrun hk
          all_goals first
            | (rename_i hneS
               have hcS := @id (c ≠ (g.xi.hs.getD 101 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hneS)
               have hz := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false hsz hcS
               xcut (.step g)
               · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                   (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull.trans (fb_n (ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_other hv hv1 hus hs hz)), hslw⟩
               · show m ⊨ LoopMem V x R ra t _ _
                 simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
                 rw [← hS', ← hB']
                 xsep hm
               · show 2 ^ 36 * (3 * g.φ + 1) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega)
            | (
               xcut (.rbCall g)
               · exact ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep
                   (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) hla hlb hφm, hfull, hslw⟩
               · show m ⊨ LoopMem V x R ra t _ _
                 simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
                 rw [← hS', ← hB']
                 xsep hm
               · show 2 ^ 36 * (3 * g.φ + 2) < 2 ^ 36 * (3 * g.φ + 2) + 1; omega)

end FoldRegions

end ConLecheX86.F2.Prove.F7.Lazy

import ConLecheX86.F2.Prove.F7.WhnfCuts2
import ConLecheX86.Prove.F7.ReduceNatBinEntry

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche

namespace ConLecheX86.F2.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove.F7.Whnf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

variable (V : KView) (K : EnvV → Nat → Bool → KnotH) [XHost]

set_option maxHeartbeats 4000000 in
theorem r_wc {k : Nat} (hk : XInfixAt code k) (hRn : ConLecheX86.F2.Prove.F7.ReduceNat.RnView V) (probeW : EnvV → Bool → Handle → RM (Option Handle))
    (putW : EnvV → Bool → Handle → Handle → RM Unit)
    (n : Nat) (y : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (f : Nat) (σc : RState) (cur mf : Nat) (σ1 : RState) (x1 : KImg V) (φ1 v1 : Nat) :
    (cuts V K probeW putW n y R ra t).Region ((whnfC V K n).Outcome 0 y R ra t) (.wc f σc cur mf σ1 x1 φ1 v1) := by
  xenter hk
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, h12, hax, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1,
    hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩ := hpre
  have hok := hrep1.1
  obtain ⟨ev, hv⟩ := Option.isSome_iff_exists.1 hl1
  obtain ⟨-, hfl, -, hv3, hv32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hSr : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hBw : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB ▸ hacc1.1.2.1
  have h13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = v1 := zext32 hax hv32
  have h13l : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 3 ≤ x1.img.us.length := by
    omega
  rw [KCells_eq_at V _ hB.symm]
  simp only [KRest]
  rw [hSr]
  xstep 5
  ·
    have h5 : (BitVec.setWidth 8 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        0#32) == 5#8) = false := by assumption
    rw [h13] at h5
    have hne : ∀ g a, ev ≠ .app g a := by
      intro g a hga
      exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mpr ⟨g, a, hga⟩)
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv h5)
    xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
    · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo,
        htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_notapp hv hne, hrep1, hgeo1, hext1, hφ,
        hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
    · rw [KCells_eq_at V _ hB.symm]
      simp only [KRest]
      rw [hSr]
      xsep hm
    · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
  ·
    have h5 : BitVec.setWidth 8 (x1.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat
        0#32) = 5#8 := by assumption
    rw [h13] at h5
    obtain ⟨f1, bb, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev).mp
      (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv h5)
    have hkid : x1.img.us.getD (v1 + 1) 0 = BitVec.ofNat 32 f1 ∧ x1.img.us.getD (v1 + 2) 0 = BitVec.ofNat 32 bb :=
      hfl
    obtain ⟨-, -, hf1l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
    obtain ⟨ev1, hv1⟩ := Option.isSome_iff_exists.mp hf1l
    obtain ⟨-, hfl1, -, hf13, hf132⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv1
    have hrcx : (BitVec.setWidth 64 (x1.img.us.getD
        ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 1) 0#32)).toNat = f1 := by
      rw [h13]; exact unit_val hkid.1 hf132
    generalize BitVec.setWidth 64 (x1.img.us.getD
      ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat + 1) 0#32) = r1 at hrcx ⊢
    have hr1 := hrcx
    have hr13 : r1.toNat + 3 ≤ x1.img.us.length := by omega
    have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by
      rw [← hSr]; exact hacc1.2.2.2.1
    xstep 3
    rotate_left
    ·
      have h5e : BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) = 5#8 := by assumption
      rw [hr1] at h5e
      obtain ⟨f2, aa, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h5e)
      have hkid1 : x1.img.us.getD (f1 + 1) 0 = BitVec.ofNat 32 f2 ∧ x1.img.us.getD (f1 + 2) 0 = BitVec.ofNat 32 aa := hfl1
      obtain ⟨-, -, hf2l, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv1
      obtain ⟨ev2, hv2⟩ := Option.isSome_iff_exists.mp hf2l
      obtain ⟨-, -, -, hf23, hf232⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv2
      have hr2 : (BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 1) 0#32)).toNat = f2 := by
        rw [hr1]; exact unit_val hkid1.1 hf232
      generalize BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 1) 0#32) = r2 at hr2 ⊢
      have hr23 : r2.toNat + 3 ≤ x1.img.us.length := by omega
      xstep 2
      ·
        have h4 : (BitVec.setWidth 8 (x1.img.us.getD r2.toNat 0#32) == 4#8) = false := by assumption
        rw [hr2] at h4
        have hnc : ∀ c us, ev2 ≠ .const c us := by
          intro c us he
          exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev2).mpr ⟨c, us, he⟩)
            (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv2 h4)
        xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_head hv hv1 hv2 hnc, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
        · rw [KCells_eq_at V _ hB.symm]
          simp only [KRest]
          rw [hSr]
          xsep hm
        · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
      ·
        have h4 : BitVec.setWidth 8 (x1.img.us.getD r2.toNat 0#32) = 4#8 := by assumption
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
        have hr28 : r2.toNat + 8 ≤ x1.img.us.length := by omega
        xstep 1
        have hrU : (BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 3) 0#32)).toNat = us := by
          rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
        generalize BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 3) 0#32) = rU at hrU ⊢
        have hrU4 : rU.toNat + 4 ≤ x1.img.us.length := by omega
        xstep
        ·
          rename_i hz0
          have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
          clear hz0
          have hnn : σ1.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
          xrun hk
          xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
          · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_lv hv hv1 hv2 hnn, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
          · rw [KCells_eq_at V _ hB.symm]
            simp only [KRest]
            rw [hSr]
            xsep hm
          · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
        ·
          rename_i hz0
          have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
          clear hz0
          subst hnil
          have hF := hRn y.fe x1 σ1 hrep1
          have hrC : (BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 2) 0#32)).toNat = c := by
            rw [hr2]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
          generalize BitVec.setWidth 64 (x1.img.us.getD (r2.toNat + 2) 0#32) = rC at hrC ⊢
          have hrC6 : rC.toNat + 6 ≤ x1.img.us.length := by omega
          have hz64 := ConLecheX86.F2.Prove.F7.ReduceNat.be_flag_eq (us := x1.img.us) hrC
          have hF32 : (u64At x1.img.us (rC.toNat + 4) >>> 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
          xrun hk
          ·
            rename_i hjbe
            simp only [ConLecheX86.F2.Prove.F7.ReduceNat.flag_val] at hjbe
            have h8 := ConLecheX86.Prove.F7.ReduceNat.fl_le8 hF32 hjbe
            xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
            · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_b_flag hF hv hv1 hv2 hus hcn (by omega), hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
            · rw [KCells_eq_at V _ hB.symm]
              simp only [KRest]
              rw [hSr]
              xsep hm
            · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
          ·
            xcut (.rn f σc cur mf σ1 x1 φ1 v1)
            · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
            · rw [KCells_eq_at V _ hB.symm]
              simp only [KRest]
              rw [hSr]
              xsep hm
            · show 3 * φ1 + 2 < 3 * φ1 + 3; omega
    xrun hk
    ·
      have h5e : (BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) == 5#8) = false := by assumption
      have h4 : (BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) == 4#8) = false := by assumption
      rw [hr1] at h5e h4
      have hna : ∀ f a, ev1 ≠ .app f a := by
        intro f a he
        exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff ev1).mpr ⟨f, a, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h5e)
      have hnc : ∀ c us, ev1 ≠ .const c us := by
        intro c us he
        exact absurd ((ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mpr ⟨c, us, he⟩)
          (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_ne hok.arena hv1 h4)
      xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
      · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_head_other hv hv1 hnc hna, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
      · rw [KCells_eq_at V _ hB.symm]
        simp only [KRest]
        rw [hSr]
        xsep hm
      · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
    ·
      have h4 : BitVec.setWidth 8 (x1.img.us.getD r1.toNat 0#32) = 4#8 := by assumption
      rw [hr1] at h4
      obtain ⟨c, us, rfl⟩ := (ConLecheX86.Prove.F7.ReduceNat.tag_const_iff ev1).mp
        (ConLecheX86.F2.Prove.F7.ReduceNat.tag8_eq hok.arena hv1 h4)
      obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩, hcn32, hus32, hpk2⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hv1
      obtain ⟨-, hus4, -, -, -⟩ := ConLecheX86.F2.Prove.F7.ReduceNat.ls_facts hok hus
      have hu23 := ConLecheX86.Prove.Store.u64At_pack hpk2 hcn32 hus32
      have hend := (ConLecheX86.Prove.Store.live_facts2 hok hv1).2.2.2.1
      have hu8 : (Node.e (NodeE.const c us)).units = 8 := by simp [Node.units, Node.small, Node.words]
      rw [hu8] at hend
      have hr18 : r1.toNat + 8 ≤ x1.img.us.length := by omega
      xstep 1
      have hrU : (BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 3) 0#32)).toNat = us := by
        rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.2 hus32
      generalize BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 3) 0#32) = rU at hrU ⊢
      have hrU4 : rU.toNat + 4 ≤ x1.img.us.length := by omega
      xstep
      ·
        rename_i hz0
        have hlsne : ls ≠ [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_ne_nil_of_nz hok hus hrU hz0
        clear hz0
        have hnn : σ1.store.viewLs? us ≠ some [] := by rw [hus]; exact fun he => hlsne (Option.some.inj he)
        xrun hk
        xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
        · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_lv hv hv1 hnn, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
        · rw [KCells_eq_at V _ hB.symm]
          simp only [KRest]
          rw [hSr]
          xsep hm
        · show 3 * φ1 + 1 < 3 * φ1 + 3; omega
      ·
        rename_i hz0
        have hnil : ls = [] := ConLecheX86.F2.Prove.F7.ReduceNat.ls_nil_of_zero hok hus hrU hz0
        clear hz0
        subst hnil
        have hF := hRn y.fe x1 σ1 hrep1
        have hrC : (BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 2) 0#32)).toNat = c := by
          rw [hr1]; exact ConLecheX86.Prove.Store.unit_val hu23.1 hcn32
        generalize BitVec.setWidth 64 (x1.img.us.getD (r1.toNat + 2) 0#32) = rC at hrC ⊢
        have h5s := @id ((x1.hs.getD 5 0).toNat = y.fe.wk.get .natSuccName) hF.1
        obtain ⟨us0, hz70, -⟩ := hF.2.1
        have h70 := @id (70 < x1.hs.length) (ConLecheX86.Prove.F7.ReduceNat.slot70 hok.wf hz70)
        have hR5 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 :=
          RdOK.within hHr (by rw [ConLecheX86.Prove.F7.ReduceNat.hs_off5]; omega)
        xstep 1
        xstep
        ·
          xcut (.rn f σc cur mf σ1 x1 φ1 v1)
          · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
          · rw [KCells_eq_at V _ hB.symm]
            simp only [KRest]
            rw [hSr]
            xsep hm
          · show 3 * φ1 + 2 < 3 * φ1 + 3; omega
        ·
          rename_i hne5
          have hc5 := @id (c ≠ (x1.hs.getD 5 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hne5)
          have hs := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false h5s hc5
          have h101 := @id (101 < x1.hs.length) hF.2.2.2.2.2
          have hR101 : RdOK (s.regs.r14.toBitVec + 8596#64) 4 :=
            RdOK.within hHr (by rw [ConLecheX86.Hand.Prove.F7.ProjLazy.ap_hs_off101]; omega)
          have hsz := @id ((x1.hs.getD 101 0).toNat = y.fe.wk.get .byteArraySizeName) hF.2.2.2.2.1
          xrun hk
          all_goals first
            | (rename_i hneS
               have hcS := @id (c ≠ (x1.hs.getD 101 0).toNat) (ConLecheX86.Prove.F7.ReduceNat.slot_ne hrC hcn32 hneS)
               have hz := ConLecheX86.F2.Prove.F7.ReduceNat.wk_false hsz hcS
               xcut (.unf f σc cur mf σ1 v1 σ1 x1 φ1)
               · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, ConLecheX86.F2.Prove.F7.ReduceNat.rn_s_other hv hv1 hus hs hz, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
               · rw [KCells_eq_at V _ hB.symm]
                 simp only [KRest]
                 rw [hSr]
                 xsep hm
               · show 3 * φ1 + 1 < 3 * φ1 + 3; omega)
            | (
               xcut (.rn f σc cur mf σ1 x1 φ1 v1)
               · exact ⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, h12, h13, hS14, hB15, hal, hlo1, harea, hlo, htop, rfl, hmod, hm1, hrep1, hgeo1, hext1, hφ, hext1_pk, hφm, hl1, hi, hacc1, hφf⟩
               · rw [KCells_eq_at V _ hB.symm]
                 simp only [KRest]
                 rw [hSr]
                 xsep hm
               · show 3 * φ1 + 2 < 3 * φ1 + 3; omega)

end ConLecheX86.F2.Prove.F7.Whnf

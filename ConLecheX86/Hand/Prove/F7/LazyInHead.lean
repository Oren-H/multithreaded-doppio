import ConLecheX86.F2.Prove.F7.Lazy
import ConLecheX86.Hand.Prove.F7.LazyInCode
import ConLecheX86.F2.Prove.F7.StepHead2
import ConLecheX86.F2.Prove.F7.StepHeadB2
import ConLecheX86.F2.Prove.F7.StepUnf2
import ConLecheX86.F2.Prove.F7.StepDisp2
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
open ConLecheX86.F2.Prove.F7.Step hiding b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b16c b16n b17 b18 b19 b20 code code_eq_text Callees Cut cuts CutMem FrameS r_entry r_ha r_haDone r_hbS r_hb r_hbDone r_disp r_unfA r_unfB r_same r_quick r_out

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem s_ha (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.ha sl cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, happ, hlc, hrep, hacc, f, x, hvc⟩, hz8⟩ := hpre
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have hfl : y.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f :=
    (ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE hrep.1.arena hvc).1
  obtain ⟨hha, hfc, hlf⟩ := head_app hwf hvc
  have hfc' : @LT.lt Nat instLTNat f cur := hfc
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  have hspf := span_of_viewE hrep.1 hvf
  have hf32 : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlf
  have hf64 : (BitVec.ofNat 64 f).toNat = f := by simp only [BitVec.toNat_ofNat]; omega
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  xstep 2
  refine ha_wpS_rax (v := BitVec.ofNat 64 f) ?_ ?_
  · exact ha_child hax hfl hf32
  xrunH hk
  ·
    have h5 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 5#8›
    have h5' : BitVec.setWidth 8 (y.x.img.us.getD f 0#32) = 5#8 := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    xcut (.s y g w u (.ha sl f))
    · exact ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, happ.trans hha, hlf, hrep, hacc, isApp_of_tag8 hrep.1.arena hlf h5'⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h5 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 5#8) = false›
    have h5' : (BitVec.setWidth 8 (y.x.img.us.getD f 0#32) == 5#8) = false := by
      first | (rw [hf64] at h5; exact h5) | (rw [Nat.mod_eq_of_lt (by omega)] at h5; exact h5) | exact h5
    have hna : ∀ g z, vf ≠ .app g z := fun g z he => notApp_of_tag8 hrep.1.arena hlf h5' g z (by rw [hvf, he])
    xcut (.s y g w u (.haDone sl f))
    · exact ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
        hf64, (happ.trans hha).trans (head_self hwf hvf hna), hlf, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega

end RegionsW

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem s_haDone (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (cur : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.haDone sl cur)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hax, hhd, hlc, hrep, hacc⟩, hz8⟩ := hpre
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hwf := hrep.1.wf
  obtain ⟨vc, hvc⟩ := Option.isSome_iff_exists.mp hlc
  have hspc := span_of_viewE hrep.1 hvc
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hb32 : @LT.lt Nat instLTNat y.a.b (2 ^ 32) := hlb.lt32 hwf
  have hslot0 : s.regs.rax.toBitVec = BitVec.ofNat 64 cur := by
    apply BitVec.eq_of_toNat_eq; rw [hax]; simp only [BitVec.toNat_ofNat]; omega
  have harea' : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  xrunH hk
  ·
    have h4 := ‹(BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) == 4#8) = false›
    rw [hax] at h4
    have hn4 : tagOf (.e vc) ≠ 4 := tag8_ne hrep.1.arena hvc h4
    have hnc : ∀ nm us, vc ≠ .const nm us := by rintro nm us rfl; exact hn4 rfl
    obtain ⟨hu, hh⟩ := head_nonconst (fe := y.fe) (σ := y.σ) (hhd) hvc hnc
    xcut (.s y g w u (.hbS ([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec)
      false .opaque cur y.φ))
    · exact ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, rfl, hbx, hbp,
        ⟨hhd, hlc, hu, hh, by decide⟩,
        (slotsL_false hslot0),
        Nat.le_refl _, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
    · simp only [CutMemL, FrameL, KCells, StoreCells2]; rw [← hsp, ← h15s]; xsep hm
    all_goals omega
  ·
    have h4 := ‹BitVec.setWidth 8 (y.x.img.us.getD _ 0#32) = 4#8›
    rw [hax] at h4
    replace h4 := tag8_eq hrep.1.arena hvc (by decide : 4 < 32) h4
    obtain ⟨nm, us, rfl⟩ : ∃ nm us : Nat, vc = .const nm us := by
      cases vc <;> first | exact ⟨_, _, rfl⟩ | (exfalso; simp only [tagOf] at h4 <;> omega)
    obtain ⟨-, -, hnm32, hus32, hfl⟩ := ha_viewE_const2 hrep.1 hvc
    obtain ⟨hnmlt, ⟨nv, hnmN⟩, ⟨l, hl⟩⟩ := ha_const_parts hwf hvc
    have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
    have hrdi : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm :=
      ha_unit_lo hax hfl hnm32 hus32
    have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hrep.1 hnmN
    have hdi4 : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat + 4 <
        y.x.img.us.length := by rw [hrdi]; omega
    have h14s : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
    have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [h14s]; exact RdOK.of_wr hacc.1.1
    have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
      refine RdOK.within hSt ?_
      rw [X86WP.bv_add_sub_cancel_left]
      simp only [BitVec.toNat_ofNat]; omega
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
    simp only [Env.EnvCells]
    rw [← h14s]
    xrunH hk
    ·
      rename_i hnz
      rw [hrdi] at hnz
      obtain ⟨c, hfv, hcr⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt her hnmN rfl hnz
      xcut (.s y g w u (.efA ([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec) cur nm us c y.φ))
      · refine ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp, hslot0, hhd, hlc, hvc, hfv, ?_, Nat.le_refl _, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        refine FoundAt.of ?_
        first | exact hcr | (simp only [hrdi]; exact hcr)
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h14s]
        xsep hm
      all_goals omega
    ·
      refine F2.Prove.F7.wpS_callEnvFind W (F := ?F2) (by xtgt) hc.stepc.find y y.x y.σ y.φ emp nm ?hmem ?h14
        ?h15 ?hrdi ⟨nv, hnmN⟩ hrep ?hφ hacc ?harea ?hlo8 ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl]
        simp only [Env.EnvCells]
        rw [← h15s, ← h14s]; xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB15
      case hrdi => exact hrdi
      case hφ => have : fuelTop = 4611686018427387904 := rfl; omega
      case harea => exact harea'
      case hlo8 => show y.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept
          (by first | exact any_absorb hm' | exact any_absorb (any_absorb hm') |
            exact any_absorb (any_absorb (any_absorb hm')))))
      case hret =>
        intro s2 φ' hφ' hfa hrdi2 h9 h10 h11
        simp only [KAt, KCells, StoreCells2]
        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S y.B y.x.env = Env.EnvCells y.S y.x.env from rfl, ← h15s]
        cases hfv : y.fe.findV y.σ.store nm with
        | none =>
          simp only [FindAns, hfv] at hfa
          obtain ⟨hr0, hd0⟩ := hfa
          obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) (hhd) hvc
            (by intro cv val h hh; rw [hfv] at hh; cases hh)
          rw [ha_regs_eq hr0 hd0]
          xrunH hk
          xcut (.s y g w u (.hbS ([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec)
            false .opaque cur φ'))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
                hlb⟩, rfl, hbx, hbp,
              ⟨hhd, hlc, hu, hh, by decide⟩,
              (slotsL_false hslot0),
              hφ', hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            xsep hm
          all_goals omega
        | some c =>
          simp only [FindAns, hfv] at hfa
          have hne0 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero her hfa
          xrunH hk
          all_goals try (rename_i h0; exact absurd h0 hne0)
          xcut (.s y g w u (.efA ([v0, v1, v2, v3, v4, v5, v6, v7].set 0 s.regs.rax.toBitVec) cur nm us c φ'))
          · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
                hlb⟩, rfl, hbx, hbp, hslot0, hhd, hlc, hvc, hfv, FoundAt.of hfa, hφ', hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
          · simp only [CutMemL, FrameL, KCells, StoreCells2]
            rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
            xsep hm
          all_goals omega

end RegionsW

section RegionsW

variable [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 16000000 in
theorem s_efA (W : KView) {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hnu : nu + 112 ≤ cStackSlack)
    (hc : Callees (ConLecheX86.F2.Prove.F7.KView.withEnv W) K nu n) (xL : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData)
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (g : G (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (w u : BitVec 64) (sl : List (BitVec 64)) (cur nm us : Nat) (c : CInfoH) (φc : Nat) :
    (cuts (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n xL R ra t).Region ((lazyC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 xL R ra t)
      (.s y g w u (.efA sl cur nm us c φc)) := by
  xenter hk
  obtain ⟨hctx, h13, ⟨⟨hsp, hdf, hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla, hlb⟩, hlen, hbx, hbp,
    hs0, hhd, hlc, hvc, hfv, hfd, hφc, hrep, hacc⟩, hz8⟩ := hpre
  have hcr := FoundAt.get hfd
  have hsl : cStackSlack = 1048576 := rfl
  have ht104 : 104 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hsn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    rw [hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have h15s : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB15
  have hwf := hrep.1.wf
  have hspc := span_of_viewE hrep.1 hvc
  have hcur1 : 1 ≤ cur := hspc.1
  have hcur32 : cur < 2 ^ 32 := hspc.2.2.2
  have hcur64 : (BitVec.ofNat 64 cur).toNat = cur := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨-, hwB, -, -, -⟩, -, -, -, -⟩ := id hacc
  have hwB' : WrOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by rw [h15s]; exact hwB
  have htc := ConLecheX86.F2.Prove.F7.QuickDefeq.tag32 hrep.1.arena hvc
  have hb32 : @LT.lt Nat instLTNat y.a.b (2 ^ 32) := hlb.lt32 hwf
  obtain ⟨-, -, hnm32, hus32, hfl⟩ := ha_viewE_const2 hrep.1 hvc
  have hc8 : cur + 8 ≤ y.x.img.us.length := by
    have hcend := (ConLecheX86.Prove.Store.live_facts2 hrep.1 hvc).2.2.2.1
    have hu8 : (Node.e (NodeE.const nm us)).units = 8 := by simp [Node.units, Node.small, Node.words]
    rw [hu8] at hcend; exact hcend
  obtain ⟨hnmlt, ⟨nv, hnmN⟩, ⟨l, hl⟩⟩ := ha_const_parts hwf hvc
  have her : ConLecheX86.F2.Prove.Env.EnvRep y.σ.store y.fe y.x.img y.x.env := hrep.2.2.1.1
  have hwE : WrOK y.x.env.eb (8 * y.x.env.ews.length) := hacc.2.2.1.1
  have hwR : WrOK y.x.env.rb (8 * y.x.env.rws.length) := hacc.2.2.1.2.2.2
  have hlsw := ha_viewLs_len2 hrep.1 hl
  have hlw4 := ha_viewLs_len_lt2 hrep.1 hl
  have hus3 : us + 3 < y.x.img.us.length := by have := hlsw.2.1; have := hlsw.2.2; omega
  have hLs : y.σ.store.lsLen? us = some l.length := by simp [Store.lsLen?, hl]
  simp only [CutMemL, FrameL, KCells, StoreCells2] at hmem ⊢
  rw [← hsp, ← h15s] at hmem ⊢
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]] at hsr hsw
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := list8 hlen
  obtain ⟨o, ⟨hra, hrd, hok⟩ | ⟨hra, hrd, hok⟩⟩ := hcr
  ·
    obtain ⟨Rest, hsplit⟩ := ha_env_split_e y.S y.x.env
    rw [hsplit]
    have hlim : y.x.env.et ≤ y.x.env.ews.length := her.et_le
    have hgeo := her.eb_geom
    have ho6 := hok.1
    have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by
      simp only [BitVec.toNat_ofNat]; omega
    have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
    rw [ha_regs_eq hra hrd]
    xrunH hk
    ·
      rename_i hk2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
      have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
      obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) (hhd) hvc
        (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
      xcut (.s y g w u (.hbS [v0, v1, v2, v3, v4, v5, v6, v7]
        false .opaque cur φc))
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp,
          ⟨hhd, hlc, hu, hh, by decide⟩,
          (slotsL_false hs0),
          hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        rw [hsplit]
        xsep hm
      all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.ews.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hn2 : fld (y.x.env.ews.getD o 0#64) 8 8 ≠ 2 := fun h => by rw [h] at hh2; exact absurd hh2 (by decide)
      obtain rfl := ha_hint0 hH hn1 hn2
      have hht64 : hht ReducibilityHint.opaque < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 0#64 = sl3
      have hS3 : SlotsOfL sl3 0 false .opaque cur := by rw [← hL3]; exact slotsL_false hs0
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .opaque) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.opaque = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .opaque) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      have hz83 : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl3.getD 1 0#64) := by rw [← hL3]; exact hz8
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.ews.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.ews y.x.env.et p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.ews.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.ews.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.s y g w u (.hbS sl3 false .opaque cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.s y g w u (.hbS sl3 true .opaque cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, slotsL_true hS3.1 hR3 hH3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.ews.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hh2' : fld (y.x.env.ews.getD o 0#64) 8 8 = 2 :=
        (ConLecheX86.F2.Prove.F7.Step.ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh2
      obtain rfl := ha_hint2 hH hh2'
      have hht64 : hht (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) < 2 ^ 64 := BitVec.isLt _
      have hidx3 : (BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8 = o + 3 := by
        rw [BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
      generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 3 1#64).set 4 (y.x.env.ews.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64) = sl3
      have hS3 : SlotsOfL sl3 0 false (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) cur := by
        rw [← hL3]; exact slotsL_false hs0
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat)) := by
        rw [← hL3]; rfl
      have hH3 : hrank (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) = 1 →
          sl3.getD 4 0#64 = BitVec.ofNat 64 (hht (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat)) := by
        intro _
        rw [← hL3]
        show y.x.env.ews.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64 = _
        rw [hidx3]
        apply BitVec.eq_of_toNat_eq
        have := BitVec.isLt (y.x.env.ews.getD (o + 3) 0#64)
        simp only [hht, BitVec.toNat_ofNat]; omega
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      have hz83 : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl3.getD 1 0#64) := by rw [← hL3]; exact hz8
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.ews.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.ews y.x.env.et p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.ews.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.ews.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.s y g w u (.hbS sl3 false (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.s y g w u (.hbS sl3 true (.regular (y.x.env.ews.getD (o + 3) 0#64).toNat) cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, slotsL_true hS3.1 hR3 hH3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.ews.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1
      have hh1' : fld (y.x.env.ews.getD o 0#64) 8 8 = 1 :=
        (ConLecheX86.F2.Prove.F7.Step.ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh1
      obtain rfl := ha_hint1 hH hh1'
      have hht64 : hht ReducibilityHint.abbrev < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 2#64 = sl3
      have hS3 : SlotsOfL sl3 0 false .abbrev cur := by rw [← hL3]; exact slotsL_false hs0
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .abbrev) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.abbrev = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .abbrev) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      have hz83 : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl3.getD 1 0#64) := by rw [← hL3]; exact hz8
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.ews.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.ews y.x.env.et p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.ews.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.ews.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.s y g w u (.hbS sl3 false .abbrev cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.s y g w u (.hbS sl3 true .abbrev cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, slotsL_true hS3.1 hR3 hH3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
  ·
    obtain ⟨Rest, hsplit⟩ := ha_env_split_r y.S y.x.env
    rw [hsplit]
    have hlim : y.x.env.rt ≤ y.x.env.rws.length := her.rt_le
    have hgeo := her.rb_geom
    have ho6 := hok.1
    have h8o : (BitVec.ofNat 64 (8 * o)).toNat = 8 * o := by
      simp only [BitVec.toNat_ofNat]; omega
    have h8 : (BitVec.ofNat 64 (8 * o)).toNat / 8 = o := by rw [h8o]; omega
    rw [ha_regs_eq hra hrd]
    xrunH hk
    ·
      rename_i hk2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
      have hnd := ha_kind_ndefn hok.2.2.2.2 hk2'
      obtain ⟨hu, hh⟩ := head_nodefn (fe := y.fe) (σ := y.σ) (hhd) hvc
        (by intro cv val h hh; rw [hfv] at hh; exact hnd cv val h (Option.some.inj hh))
      xcut (.s y g w u (.hbS [v0, v1, v2, v3, v4, v5, v6, v7]
        false .opaque cur φc))
      · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
            hlb⟩, rfl, hbx, hbp,
          ⟨hhd, hlc, hu, hh, by decide⟩,
          (slotsL_false hs0),
          hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
      · simp only [CutMemL, FrameL, KCells, StoreCells2]
        rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
        rw [hsplit]
        xsep hm
      all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.rws.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hn2 : fld (y.x.env.rws.getD o 0#64) 8 8 ≠ 2 := fun h => by rw [h] at hh2; exact absurd hh2 (by decide)
      obtain rfl := ha_hint0 hH hn1 hn2
      have hht64 : hht ReducibilityHint.opaque < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 0#64 = sl3
      have hS3 : SlotsOfL sl3 0 false .opaque cur := by rw [← hL3]; exact slotsL_false hs0
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .opaque) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.opaque = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .opaque) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      have hz83 : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl3.getD 1 0#64) := by rw [← hL3]; exact hz8
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.rws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.rws y.x.env.rt p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.rws.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.rws.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.s y g w u (.hbS sl3 false .opaque cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.s y g w u (.hbS sl3 true .opaque cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, slotsL_true hS3.1 hR3 hH3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1 hh2
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1 hh2
      have hn1 : fld (y.x.env.rws.getD o 0#64) 8 8 ≠ 1 := fun h => by rw [h] at hh1; exact absurd hh1 (by decide)
      have hh2' : fld (y.x.env.rws.getD o 0#64) 8 8 = 2 :=
        (ConLecheX86.F2.Prove.F7.Step.ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh2
      obtain rfl := ha_hint2 hH hh2'
      have hht64 : hht (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) < 2 ^ 64 := BitVec.isLt _
      have hidx3 : (BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8 = o + 3 := by
        rw [BitVec.toNat_add, h8o]; simp only [BitVec.toNat_ofNat]; omega
      generalize hL3 : ([v0, v1, v2, v3, v4, v5, v6, v7].set 3 1#64).set 4 (y.x.env.rws.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64) = sl3
      have hS3 : SlotsOfL sl3 0 false (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) cur := by
        rw [← hL3]; exact slotsL_false hs0
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat)) := by
        rw [← hL3]; rfl
      have hH3 : hrank (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) = 1 →
          sl3.getD 4 0#64 = BitVec.ofNat 64 (hht (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat)) := by
        intro _
        rw [← hL3]
        show y.x.env.rws.getD ((BitVec.ofNat 64 (8 * o) + 24#64).toNat / 8) 0#64 = _
        rw [hidx3]
        apply BitVec.eq_of_toNat_eq
        have := BitVec.isLt (y.x.env.rws.getD (o + 3) 0#64)
        simp only [hht, BitVec.toNat_ofNat]; omega
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      have hz83 : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl3.getD 1 0#64) := by rw [← hL3]; exact hz8
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.rws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.rws y.x.env.rt p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.rws.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.rws.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.s y g w u (.hbS sl3 false (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.s y g w u (.hbS sl3 true (.regular (y.x.env.rws.getD (o + 3) 0#64).toNat) cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, slotsL_true hS3.1 hR3 hH3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
    ·
      rename_i hk2 _ _ hh1
      rw [h8, byte8] at hk2
      have hk2' : fld (y.x.env.rws.getD o 0#64) 0 8 = 2 :=
        (ha_ofNat8_inj (ha_fld_lt _ 0 8) (by decide)).mp hk2
      obtain ⟨cv, val, hint, rfl, hH⟩ := ha_kind_defn hok.2.2.2.2 hk2'
      rw [h8, ha_byte] at hh1
      have hh1' : fld (y.x.env.rws.getD o 0#64) 8 8 = 1 :=
        (ConLecheX86.F2.Prove.F7.Step.ofNat32_inj (Nat.lt_of_lt_of_le (ha_fld_lt _ 8 8) (by decide)) (by decide)).mp hh1
      obtain rfl := ha_hint1 hH hh1'
      have hht64 : hht ReducibilityHint.abbrev < 2 ^ 64 := by decide
      generalize hL3 : [v0, v1, v2, v3, v4, v5, v6, v7].set 3 2#64 = sl3
      have hS3 : SlotsOfL sl3 0 false .abbrev cur := by rw [← hL3]; exact slotsL_false hs0
      have hR3 : sl3.getD 3 0#64 = BitVec.ofNat 64 (hrank .abbrev) := by rw [← hL3]; rfl
      have hH3 : hrank ReducibilityHint.abbrev = 1 → sl3.getD 4 0#64 = BitVec.ofNat 64 (hht .abbrev) :=
        fun h => absurd h (by decide)
      have hl3 : sl3.length = 8 := by rw [← hL3]; rfl
      have hz83 : ConLecheX86.F2.Prove.F7.Arm.HeadZ y.σ y.a.b (sl3.getD 1 0#64) := by rw [← hL3]; exact hz8
      clear hL3
      obtain ⟨p, hp⟩ : ∃ p, fld (y.x.env.rws.getD (o + 1) 0) 32 32 = p := ⟨_, rfl⟩
      have hLA : Env.ListAt y.x.env.rws y.x.env.rt p cv.lps := by have := hok.2.2.1; rw [hp] at this; exact this
      have hpl : p + 1 ≤ y.x.env.rws.length := by have := hLA.1; simp only [Env.listWords] at this; omega
      have hcnt : fld (y.x.env.rws.getD p 0#64) 0 32 = cv.lps.length := by
        have := hLA.2.1
        simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at this
        exact this
      have hlps32 : cv.lps.length < 2 ^ 32 := by rw [← hcnt]; exact ha_fld_lt _ 0 32
      have hp32 : p < 2 ^ 32 := by rw [← hp]; exact ha_fld_lt _ 32 32
      have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
      obtain ⟨hlw, hlw2, hlw3⟩ := hlsw
      have hu' := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).1
      have hh := (head_defn (fe := y.fe) (σ := y.σ) (hhd) hvc hfv hLs).2
      refine ha_wpS_rcx (v := BitVec.ofNat 64 p) ?_ ?_
      · exact (ha_hi32_read (j := o + 1) (by rw [h8o]; omega) (by rw [h8o]; omega)).trans (congrArg (BitVec.ofNat 64) hp)
      xstep 1
      refine ha_wpS_rcx (v := BitVec.ofNat 64 cv.lps.length) ?_ ?_
      · exact (ha_lo32_read (j := p) (by first | omega |
          (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega))).trans (by rw [hcnt])
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 cur) ?_ ?_
      · exact hS3.1
      xstep 1
      refine ha_wpS_rsi (v := BitVec.ofNat 64 us) ?_ ?_
      · exact ha_unit_hi hcur64 hfl hnm32 hus32
      have hus64 : (BitVec.ofNat 64 us).toNat = us := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hus32 (by decide))
      xrunH hk
      ·
        rename_i hcmp
        have hne : cv.lps.length ≠ l.length := by
          first
          | exact ha_cmp_ne (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_ne' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (false, y.σ) := by
          rw [hu', show (l.length == cv.lps.length) = false from beq_eq_false_iff_ne.mpr (Ne.symm hne)]
        xcut (.s y g w u (.hbS sl3 false .abbrev cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, hl3, hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, hS3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega
      ·
        rename_i hcmp
        have heq : cv.lps.length = l.length := by
          first
          | exact ha_cmp_eq (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
          | exact ha_cmp_eq' (by first | (simp only [hus64]) | omega | (rw [hus64]) |
              (simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add] <;> omega)) hlw (by omega) (by omega) hcmp
        have hu : unfoldableHeadH y.fe y.a.a y.σ = .ok (true, y.σ) := by
          rw [hu', heq, beq_self_eq_true]
        xcut (.s y g w u (.hbS sl3 true .abbrev cur φc))
        · exact ⟨hctx, h13, ⟨⟨hsp, (by first | rfl | exact hdf), hkept, h14, h15, h12, hS, hB15, hal, hlo1, harea, hlo, hφn, hφt, hla,
              hlb⟩, (by first | exact hl3 | (rw [List.length_set]; exact hl3)), hbx, hbp,
            ⟨hhd, hlc, hu, hh, hht64⟩, slotsL_true hS3.1 hR3 hH3, hφc, hrep, hacc⟩, (by first | exact hz8 | exact hz83 | (rw [← hL3]; exact hz8))⟩
        · simp only [CutMemL, FrameL, KCells, StoreCells2]
          rw [← hsp, ← h15s, show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells y.S s.regs.r15.toBitVec y.x.env = Env.EnvCells y.S y.x.env from rfl]
          rw [hsplit]
          xsep hm
        all_goals omega

end RegionsW

end ConLecheX86.F2.Prove.F7.Lazy

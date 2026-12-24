import ConLecheX86.F2.Prove.F7.Field16.Ask

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField16
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.ProjField
open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

/-- The two tops in one word. -/
theorem tops_pack {r w : BitVec 64} {a b : Nat} (hr : r.toNat = a) (hw : w.toNat = b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (w <<< 32 ||| r).toNat = a + 2 ^ 32 * b := by
  have h1 : b <<< 32 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; lia
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hr, hw, Nat.mod_eq_of_lt h1, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  lia

/-- The low half of a word behind a store of 32 bits. -/
theorem low_put (v : BitVec 64) (w : BitVec 32) : (BitVec.setWidth 32 (putW v 0 .W32 w)).toNat = w.toNat := by
  have h1 := putW_read v (o := 0) (w := .W32) w (by decide)
  have := congrArg BitVec.toNat h1
  simpa using this

/-- An area of 8 bytes is a cell of some contents, before the code. -/
theorem cell_open [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {a : BitVec 64} {P F : SepProp}
    (h : P ⊢ memRegion a 8 ∗ F) (k : ∀ v : BitVec 64, wpS p Q E s (Satisfies ((a ↦₆₄ v) ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  have h2 : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by rw [memRegion_eight]; exact entails_refl _
  obtain ⟨hh, hh1, hh2⟩ := Satisfies.mono (SepProp.entails_trans h (sepConj_mono_left h2)) hm
  simp only [sepExists_sepConj_left] at hh1
  obtain ⟨v, hh1⟩ := hh1
  exact k v m ⟨hh, hh1, hh2⟩

/-- The frame's cells below `r`. -/
theorem frame_at {ra : Int64} {t : MachineData} {fw r : BitVec 64} : Fr ra t fw (r - 40#64) =
    ((r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r - 40#64) ↦₆₄ fw)) := by
  unfold Fr
  rw [show r - 40#64 + 40#64 = r by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 40#64 + 32#64 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 40#64 + 24#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show r - 40#64 + 16#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 40#64 + 8#64 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

section Regions

variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle)
  (R : SepProp) (ra : Int64) (t : MachineData)

set_option maxHeartbeats 4000000 in
include hk in
theorem r_other : (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) .other := by
  xenter hk
  obtain ⟨⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩, hM⟩ := hpre
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; lia)).1
    simpa using this
  simp only [Mem0]
  xrun hk
  xend
  refine rmC.out_ret V none x.σ x.x x.φ (by rw [← hsp]) hdf hsv hkept
    ⟨hM, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, KPadsKept.refl _ _⟩ ?_
  rw [← hsp]
  simp only [emp_sepConj]
  exact Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion s.regs.rsp.toBitVec ra.toBitVec)) hm

set_option maxHeartbeats 4000000 in
include hk in
theorem r_entry : (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hp, hcx, ty, bd, hv⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hsf := viewE_span hok hv
  simp only [Handle] at hsf
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hix : s.regs.rcx.toBitVec.toNat < x.x.img.us.length := by lia
  simp only [Mem0]
  rw [kc_split, ← h15]
  xrun hk
  · rename_i hb
    rw [hcx] at hb
    exact absurd rfl (ReduceNat.tag8_ne hok.arena hv hb)
  · xcut (.peel 0 x.a.v)
    · exact ⟨hp, hcx, by first | rfl | trivial, by simp, (live_facts2 hok hv).2.2.2.2, ⟨ty, bd, hv⟩, _, Nat.lt_succ_self _, rfl⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · exact Nat.lt_succ_self _

set_option maxHeartbeats 4000000 in
include hk in
theorem r_peel (l v : Nat) : (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.peel l v) := by
  xenter hk
  obtain ⟨hp, hcx, h8, hmv, hv32, ⟨ty, bd, hv⟩, fuel, hfu, hpf⟩ := hpre
  simp only [Handle] at hmv hv32
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  obtain ⟨hu, hb32, hlt, hsf, hlb⟩ := lam_units hok hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlb
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hix : s.regs.rcx.toBitVec.toNat + 2 < x.x.img.us.length := by lia
  have hcx' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = bd := by
    rw [hcx, hu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hb32
  have hix' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat < x.x.img.us.length := by lia
  have h8' : (s.regs.r8.toBitVec + 1#64).toNat = l + 1 := by
    rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; lia
  obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by lia⟩
  have hpf' : projFnH x.a.v x.σ = projFnGo fuel' (l + 1) bd x.σ := hpf.trans (peel_lam hv)
  simp only [Mem0]
  rw [kc_split, ← h15]
  xrun hk
  · rename_i hb
    rw [hcx'] at hb
    have h6 := ReduceNat.tag8_eq hok.arena hw hb
    obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag h6
    xcut (.peel (l + 1) bd)
    · exact ⟨hp, hcx', h8', by lia, hv32, ⟨ty', bd', hw⟩, fuel', by lia, hpf'⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · lia
  · rename_i hb
    rw [hcx'] at hb
    have h6 := ReduceNat.tag8_ne hok.arena hw hb
    xcut (.value (l + 1) bd)
    · exact ⟨hp, hcx', h8', by first | lia | trivial, ⟨w, hw, h6⟩, fuel', by lia, hpf'⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · lia

set_option maxHeartbeats 4000000 in
include hk in
theorem r_value (hSp : Spines V x ha hb as bs) (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b) (l v : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.value l v) := by
  xenter hk
  obtain ⟨hp, hcx, h8, hl1, ⟨w, hv, h6⟩, fuel, hfu, hpf⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx⟩, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hsf := viewE_span hok hv
  simp only [Handle] at hsf
  obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by lia⟩
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hix : s.regs.rcx.toBitVec.toNat < x.x.img.us.length := by lia
  obtain ⟨P, hP⟩ : ∃ P, P = Mem0 V x R ra s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hP2 := hP
  simp only [Mem0] at hP2
  rw [kc_split, ← h15] at hP2
  rw [← hP, hP2]
  xrun hk
  ·
    rename_i hb
    rw [hcx] at hb
    have h11 := ReduceNat.tag8_ne hok.arena hv hb
    xcut .other
    · exact ⟨hp, field_none_fn (hpf.trans (peel_other hv h6 h11))⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hb
  rw [hcx] at hb
  have h11 := ReduceNat.tag8_eq hok.arena hv hb
  obtain ⟨sn, i, e, rfl⟩ := ProjPair.proj_of_tag h11
  obtain ⟨-, hu3, -, hu8⟩ := ProjPair.Pair.proj_units hok hv
  obtain ⟨-, hev, hle, -, -, -⟩ := ProjPair.proj_facts hok hv
  obtain ⟨we, hwe⟩ := Option.isSome_iff_exists.mp hle
  have hse := viewE_span hok hwe
  have he32 : e < 2 ^ 32 := hle.lt32 hok.wf
  simp only [Handle] at hse he32
  have hix3 : s.regs.rcx.toBitVec.toNat + 3 < x.x.img.us.length := by lia
  have hex : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat = e := by
    rw [hcx, hu3]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext he32
  have hixe : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat < x.x.img.us.length := by lia
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have hsa := viewE_span hok hva
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hok.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hok.wf
  simp only [Handle] at hsa ha32 hb32
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.a := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; lia
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.b := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsi]; lia
  have hixa : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.x.img.us.length := by lia
  have hSa : Side V x x.a.a as 0 x.a.a := ⟨rfl, hla, as, hSp.aa, rfl⟩
  have hSb : Side V x x.a.b bs 0 x.a.b := ⟨rfl, hlb, bs, hSp.ab, rfl⟩
  by_cases h1 : tagOf (.e we) = 1
  case neg =>
    have hnb : we ≠ .bvar 0 := by rintro rfl; exact h1 rfl
    xstep 3
    · xcut .other
      · exact ⟨hp, field_none_fn (hpf.trans (peel_proj_no hv hwe hnb))⟩
      · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
        rw [← hP, hP2]; exact hm
    · rename_i hb1
      rw [hex] at hb1
      exact absurd (ReduceNat.tag8_eq hok.arena hwe hb1) h1
  obtain ⟨j, rfl⟩ : ∃ j, we = .bvar j := by cases we <;> simp [tagOf] at h1 <;> exact ⟨_, rfl⟩
  obtain ⟨hw2, hj64, hje⟩ := bvar_word hok hwe
  have hixe3 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat + 3 < x.x.img.us.length := by lia
  clear h1
  xstep 3
  · rename_i hb1
    rw [hex] at hb1
    exact absurd rfl (ReduceNat.tag8_ne hok.arena hwe hb1)
  have hex2 : u64At x.x.img.us ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat + 2) = BitVec.ofNat 64 j := by
    rw [hex]; exact hw2
  xstep 2
  ·
    rename_i hj
    rw [hex2] at hj
    have hj0 : j ≠ 0 := by rintro rfl; exact absurd hj (by decide)
    xcut .other
    · refine ⟨hp, field_none_fn (hpf.trans (peel_proj_no hv hwe ?_))⟩
      intro h; cases h; exact hj0 rfl
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hj
  rw [hex2] at hj
  have hj0 : j = 0 := by
    have := congrArg BitVec.toNat hj
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    lia
  subst hj0
  have hFd : Found V x ⟨l, v, sn, i⟩ := ⟨hpf.trans (peel_proj hv hwe), hl1, e, hv⟩
  xrun hk
  ·
    rename_i hb1
    rw [hax] at hb1
    have h5 := ReduceNat.tag8_ne hok.arena hva hb1
    xcut (.heads ⟨l, v, sn, i⟩ 0 x.a.a x.a.b)
    · refine ⟨hp, hcx, h8, hFd, hax, hbx, by first | rfl | trivial, hSa, hSb, ?_⟩
      intro f1 a1 h
      rw [hva] at h; cases h; exact h5 rfl
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  · rename_i hb1
    rw [hax] at hb1
    obtain ⟨f1, a1, rfl⟩ := app_of_tag5 (ReduceNat.tag8_eq hok.arena hva hb1)
    xcut (.count ⟨l, v, sn, i⟩ 0 x.a.a x.a.b)
    · exact ⟨hp, hcx, h8, hFd, hax, hbx, by first | rfl | trivial, by simp, hSa, hSb, f1, a1, hva⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
    · lia

set_option maxHeartbeats 4000000 in
include hk in
theorem r_count (hSp : Spines V x ha hb as bs) (hla : LiveE x.σ.store x.a.a) (q : Pf) (j a b : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.count q j a b) := by
  xenter hk
  obtain ⟨hp, hcx, h8, hFd, hax, h9, h10, hja, hSa, hSb, f1, a1, hva⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hwf := hok.wf
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hwf
  simp only [Handle] at ha32 hja
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hSb.2.1
  have hsb := viewE_span hok hvb
  simp only [Handle] at hsb
  obtain ⟨hu1, -, hfa, -, hla2, hal32, hlf1, -⟩ := app_units hok hva
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf1
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hix9 : s.regs.r9.toBitVec.toNat < x.x.img.us.length := by lia
  have hixa : s.regs.rax.toBitVec.toNat + 1 < x.x.img.us.length := by lia
  have hax' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
    rw [hax, hu1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
  have hixf : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat < x.x.img.us.length := by lia
  have h10' : (s.regs.r10.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, h10, BitVec.toNat_ofNat]; lia
  obtain ⟨P, hP⟩ : ∃ P, P = Mem0 V x R ra s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hP2 := hP
  simp only [Mem0] at hP2
  rw [kc_split, ← h15] at hP2
  rw [← hP, hP2]
  xstep 3
  ·
    rename_i hb1
    rw [h9] at hb1
    have h5 := ReduceNat.tag8_ne hok.arena hvb hb1
    have h1 := (hSb.at_head V hvb (not_app h5)).2
    have h2 := hSa.at_app V hwf hva
    xcut .other
    · exact ⟨hp, field_none_args hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab (fun h => by lia)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
    · lia
  rename_i hb1
  rw [h9] at hb1
  obtain ⟨g1, b1, rfl⟩ := app_of_tag5 (ReduceNat.tag8_eq hok.arena hvb hb1)
  obtain ⟨hv1, -, hgb, -, hlb2, hbl32, hlg1, -⟩ := app_units hok hvb
  have hixb : s.regs.r9.toBitVec.toNat + 1 < x.x.img.us.length := by lia
  have h9' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat = g1 := by
    rw [h9, hv1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by lia)
  have hSa' := hSa.step V hwf hva
  have hSb' := hSb.step V hwf hvb
  xrun hk
  · rename_i hb2
    rw [hax'] at hb2
    obtain ⟨f2, a2, rfl⟩ := app_of_tag5 (ReduceNat.tag8_eq hok.arena hvf hb2)
    xcut (.count q (j + 1) f1 g1)
    · exact ⟨hp, hcx, h8, hFd, hax', h9', h10', by lia, hSa', hSb', f2, a2, hvf⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
    · lia
  · rename_i hb2
    rw [hax'] at hb2
    have h5 := ReduceNat.tag8_ne hok.arena hvf hb2
    xcut (.heads q (j + 1) f1 g1)
    · refine ⟨hp, hcx, h8, hFd, hax', h9', h10', hSa', hSb', ?_⟩
      intro f2 a2 h
      rw [hvf] at h; cases h; exact h5 rfl
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
    · lia

set_option maxHeartbeats 8000000 in
include hk in
theorem r_heads (hSp : Spines V x ha hb as bs) (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b) (q : Pf) (j a b : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.heads q j a b) := by
  xenter hk
  obtain ⟨hp, hcx, h8, hFd, hax, h9, h10, hSa, hSb, hna⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx⟩, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hwf := hok.wf
  have ha32 : a < 2 ^ 32 := hSa.2.1.lt32 hwf
  have hb32 : b < 2 ^ 32 := hSb.2.1.lt32 hwf
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hSa.2.1
  have hna' : ∀ f a, va ≠ .app f a := by rintro f a rfl; exact hna f a hva
  obtain ⟨hfa, hlas⟩ := hSa.at_head V hva hna'
  have haa : ha = a := by have := hSp.fa.symm.trans hfa; exact Option.some.inj this
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hsl : cStackSlack = 331776 := rfl
  obtain ⟨P, hP⟩ : ∃ P, P = Mem0 V x R ra s.regs.rsp.toBitVec := ⟨_, rfl⟩
  have hP2 := hP
  simp only [Mem0, KnotWords, LimitCell, FuelCell, TowerCell] at hP2
  rw [← h14] at hP2
  rw [← hP, hP2]
  xstep 3
  ·
    rename_i hne
    have hab : a ≠ b := by
      intro e
      have : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.setWidth 32 s.regs.r9.toBitVec :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax, h9, e])
      rw [this, beq_self_eq_true] at hne
      exact absurd hne (by decide)
    xcut .other
    · refine ⟨hp, field_none_args hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab ?_⟩
      rintro ⟨e1, e2, -, -⟩
      obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hSb.2.1
      by_cases h5 : tagOf (.e vb) = 5
      · obtain ⟨g1, b1, rfl⟩ := app_of_tag5 h5
        have := hSb.at_app V hwf hvb
        lia
      · have h1 := (hSb.at_head V hvb (not_app h5)).1
        have := Option.some.inj (hSp.fb.symm.trans h1)
        exact hab (by rw [← haa, e1, this])
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i heq
  have hab : a = b := by
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax, h9] at this
    lia
  subst hab
  obtain ⟨hfb, hlbs⟩ := hSb.at_head V hva hna'
  have hbb : hb = a := Option.some.inj (hSp.fb.symm.trans hfb)
  have hr10 := s.regs.r10.toBitVec.isLt
  have hr8 := s.regs.r8.toBitVec.isLt
  xstep 2
  ·
    rename_i hle
    rw [BitVec.ult, decide_eq_false_iff_not, h8, h10] at hle
    xcut .other
    · exact ⟨hp, field_none_args hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab (fun h => by lia)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hlt
  rw [BitVec.ult, decide_eq_true_eq, h8, h10] at hlt
  have hM : (s.regs.r10.toBitVec - s.regs.r8.toBitVec).toNat = j - q.m := by
    rw [BitVec.toNat_sub, h8, h10]; lia
  xstep 2
  ·
    rename_i h16
    rw [BitVec.ult, decide_eq_true_eq, hM, BitVec.toNat_ofNat] at h16
    xcut .other
    · exact ⟨hp, field_none_args hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab (fun h => by lia)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i h16
  rw [BitVec.ult, decide_eq_false_iff_not, hM, BitVec.toNat_ofNat] at h16
  have hC : Cond q ha hb as bs := ⟨by rw [haa, hbb], by lia, by lia, by lia⟩
  obtain ⟨vA, hvA⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vB, hvB⟩ := Option.isSome_iff_exists.mp hlb
  have hrngA := ConLecheX86.F2.Prove.Head.Pj.rng16 hok hvA
  have hrngB := ConLecheX86.F2.Prove.Head.Pj.rng16 hok hvB
  have hspA := viewE_span hok hvA
  have hspB := viewE_span hok hvB
  simp only [Handle] at hspA hspB
  have hBr : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hiA : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by rw [hdi]; lia
  have hiB : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by rw [hsi]; lia
  have hrz : ∀ {h : Nat}, (BitVec.setWidth 16 (x.x.img.us.getD h 0#32 >>> 16)).toNat = x.σ.store.lbr h → ∀ {c : Bool},
      (BitVec.setWidth 16 (x.x.img.us.getD h 0#32 >>> 16) == 0#16) = c → (c = true ↔ x.σ.store.lbr h = 0) := by
    intro h e c hc
    rw [← hc, beq_iff_eq, ← e]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [kc_split, ← h15]
  xstep 2
  ·
    rename_i h0
    rw [hdi] at h0
    xcut .other
    · exact ⟨hp, field_open hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab hC (.inl fun h => by have := (hrz hrngA h0).2 h; cases this)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2, kc_split, ← h15]; exact hm
  rename_i h0a
  rw [hdi, ← beq_iff_eq] at h0a
  have h0A := (hrz hrngA h0a).1 rfl
  xstep 2
  ·
    rename_i h0
    rw [hsi] at h0
    xcut .other
    · exact ⟨hp, field_open hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab hC (.inr fun h => by have := (hrz hrngB h0).2 h; cases this)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2, kc_split, ← h15]; exact hm
  rename_i h0b
  rw [hsi, ← beq_iff_eq] at h0b
  have h0B := (hrz hrngB h0b).1 rfl
  xstep 2
  ·
    xend
    exact rmC.out_end V Exit.GiveUp.exhausted hsv.2.2.2.2.1 hsv.2.2.2.2.2 hdf hkept (by xanyL hm)
  rename_i hg
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have haa32 : x.a.a < 2 ^ 32 := hla.lt32 hwf
  have hbb32 : x.a.b < 2 ^ 32 := hlb.lt32 hwf
  have hvp32 : q.vp < 2 ^ 32 := by
    obtain ⟨e, he⟩ := hFd.2.2
    exact (live_facts2 hok he).2.2.2.2
  have hbx : (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec).toNat = x.a.a + 2 ^ 32 * x.a.b := tops_pack hdi hsi haa32 hbb32
  have h13 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = q.vp := zx hcx hvp32
  have hlow : ∀ v : BitVec 64, (BitVec.setWidth 32 (putW v 0 .W32 (BitVec.setWidth 32 (s.regs.r10.toBitVec - s.regs.r8.toBitVec)))).toNat = as.length - q.m := by
    intro v
    rw [low_put, BitVec.toNat_setWidth, hM]; lia
  have e1 : q.m + (j - q.m) = as.length := by lia
  have e2 : q.m + (j - q.m) = bs.length := by lia
  have hDa : Down V x as (q.m + (j - q.m)) x.a.a := ⟨hla, by rw [e1, List.take_length]; exact hSp.aa⟩
  have hDb : Down V x bs (q.m + (j - q.m)) x.a.b := ⟨hlb, by rw [e2, List.take_length]; exact hSp.ab⟩
  have hdr : (as.drop q.m).drop (j - q.m) = (bs.drop q.m).drop (j - q.m) := by
    rw [List.drop_drop, List.drop_drop, e1, List.drop_length, ← e1, e2, List.drop_length]
  clear hP hP2 hrz
  rw [frame40 h40]
  refine cell_open (a := s.regs.rsp.toBitVec - 40#64) (F := ?F) ?hent ?_
  case hent => xent
  intro v
  xrun hk
  xcut (.args q ⟨x.σ, x.x, x.φ, putW v 0 .W32 (BitVec.setWidth 32 (s.regs.r10.toBitVec - s.regs.r8.toBitVec)), []⟩ (j - q.m) x.a.a x.a.b)
  · refine ⟨⟨?_, by first | rfl | exact hdf, hkept, hsv.2.2.2.2.1, hsv.2.2.2.2.2, h14, h15, hdx, ?_, ?_, harea', hsr, hsw, hlim, hφn, hφt, Nat.le_refl _, hrep, hacc,
      KGeom.refl _, Store.Ext.refl _, KPadsKept.refl _ _⟩, rfl, hFd, ⟨hC, h0A, h0B⟩, by lia, by lia, hbx, h13, hlow v, hdi, hsi, hM, hDa, hDb, by simp, by simp [hdr]⟩
    · show (s.regs.rsp.toBitVec - 40#64).toNat + 40 = _
      rw [← hsp]; lia
    · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      lia
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 40#64).toNat + 40
      lia
  · have hFr := frame_at (ra := ra) (t := t) (fw := putW v 0 .W32 (BitVec.setWidth 32 (s.regs.r10.toBitVec - s.regs.r8.toBitVec))) (r := s.regs.rsp.toBitVec)
    simp only [MemS, KnotWords, LimitCell, FuelCell, TowerCell]
    rw [hFr, kc_split, ← h15, ← h14, ← hsv.1, ← hsv.2.1, ← hsv.2.2.1, ← hsv.2.2.2.1]
    xsep hm
  · show 2 ^ 20 + (j - q.m) < 2 ^ 34
    lia

end Regions

end ConLecheX86.F2.Prove.F7.ProjField16

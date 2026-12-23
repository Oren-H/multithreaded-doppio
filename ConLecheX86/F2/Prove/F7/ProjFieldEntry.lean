import ConLecheX86.F2.Prove.F7.ProjFieldCuts
import ConLecheX86.Prove.F7.Pw164R6
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.DefeqC

namespace ConLecheX86.F2.Prove.F7.ProjField
open_if_ns ConLecheX86.Prove

open ConLecheX86.F2.Prove.F7.DefeqLazy (kc_split)

/-- A lambda's body: the unit that holds it, and what is known of it. -/
theorem lam_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty bd : Nat} (hv : st.viewE? h = some (.lam ty bd)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 bd ∧ bd < 2 ^ 32 ∧ bd < h ∧ h + 2 < img.us.length ∧ LiveE st bd := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  obtain ⟨-, hlt, -, hlb⟩ := ConLecheX86.Prove.F7.Pw164.lam_kids hok.wf hv
  have hu : (Node.e (NodeE.lam ty bd)).units = 3 := rfl
  exact ⟨hF.2, by omega, hlt, by omega, hlb⟩

/-- An application's function: the unit that holds it, and what is known of it. -/
theorem app_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f ∧ img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 a ∧ f < h ∧ a < h ∧ h + 2 < img.us.length ∧
      h < 2 ^ 32 ∧ LiveE st f ∧ LiveE st a := by
  obtain ⟨-, hF, -, hsp, h32⟩ := live_facts2 hok hv
  obtain ⟨hf, ha, hlf, hla⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  have hu : (Node.e (NodeE.app f a)).units = 3 := rfl
  exact ⟨hF.1, hF.2, hf, ha, by omega, h32, hlf, hla⟩

/-- A variable's number: the word that holds it. -/
theorem bvar_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h j : Nat} (hv : st.viewE? h = some (.bvar j)) :
    u64At img.us (h + 2) = BitVec.ofNat 64 j ∧ j < 2 ^ 64 ∧ h + 3 < img.us.length := by
  obtain ⟨-, hF, -, hsp, -⟩ := live_facts2 hok hv
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Prove.F5.Spine.node_of_viewE hv)
  have hfit := hok.wf.fits h ent he
  rw [hn] at hfit
  have hu : (Node.e (NodeE.bvar j)).units = 6 := by simp [Node.units, Node.small, Node.words]
  have hj : j < 65536 := by simpa [Node.fits] using hfit
  exact ⟨hF, by omega, by omega⟩

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
theorem app_of_tag5 {v : NodeE} (h : tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp [tagOf] at h <;> exact ⟨_, _, rfl⟩

omit [XHost] in
theorem not_app {v : NodeE} (h : tagOf (.e v) ≠ 5) : ∀ f a, v ≠ .app f a := by rintro f a rfl; exact h rfl

omit [XHost] in
/-- One step of a side of the walk. -/
theorem Side.step {x : KArgs V PA} {top j c f a : Nat} {as : List Handle} (hwf : x.σ.store.WF) (h : Side V x top as j c)
    (hv : x.σ.store.viewE? c = some (.app f a)) : Side V x top as (j + 1) f := by
  obtain ⟨h1, -, L, hL, hl⟩ := h
  obtain ⟨hf, -, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hwf hv
  obtain ⟨h2, h3, -⟩ := step_app hwf hv hL
  exact ⟨by rw [h1, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf], hlf, _, h2, by omega⟩

omit [XHost] in
/-- A side that has reached its head. -/
theorem Side.at_head {x : KArgs V PA} {top j c : Nat} {as : List Handle} {v : NodeE} (h : Side V x top as j c) (hv : x.σ.store.viewE? c = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS x.σ.store top = some c ∧ as.length = j := by
  obtain ⟨h1, -, L, hL, hl⟩ := h
  obtain ⟨rfl, hf⟩ := args_other hv hna hL
  exact ⟨h1.trans hf, by simpa using hl⟩

omit [XHost] in
/-- A side that stands at an application has more arguments than it has passed. -/
theorem Side.at_app {x : KArgs V PA} {top j c f a : Nat} {as : List Handle} (hwf : x.σ.store.WF) (h : Side V x top as j c)
    (hv : x.σ.store.viewE? c = some (.app f a)) : j < as.length := by
  obtain ⟨-, -, L, hL, hl⟩ := h
  have := (step_app hwf hv hL).2.1
  omega

omit [XHost] in
/-- The pairs' area and the count's cell hold words of some contents. -/
theorem frame_open {a b : BitVec 64} {P F : SepProp} {m : DataMem} {G : Prop} (hm : m ⊨ P) (h : P ⊢ memRegion a 8 ∗ (memRegion b 128 ∗ F))
    (k : ∀ (cw : BitVec 64) (ps : List (BitVec 64)), ps.length = 16 → m ⊨ (a ↦₆₄ cw) ∗ ((b ↦₆₄* ps) ∗ F) → G) : G := by
  have h1 := region_words 16 b (by decide)
  have h2 : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by rw [memRegion_eight]; exact entails_refl _
  have h3 := Satisfies.mono (SepProp.entails_trans h (sepConj_mono h2 (sepConj_mono_left h1))) hm
  obtain ⟨hh, hh1, hh2⟩ := h3
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh1
  obtain ⟨ws, v, hh1⟩ := hh1
  dsimp only at hh1
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
  obtain ⟨hl, hh1⟩ := hh1
  exact k _ _ hl ⟨hh, hh1, hh2⟩

section Regions

variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle)
  (R : SepProp) (ra : Int64) (t : MachineData)

set_option maxHeartbeats 4000000 in
include hk in
theorem r_other : (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) .other := by
  xenter hk
  obtain ⟨⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩, hM⟩ := hpre
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; omega)).1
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
theorem r_entry : (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hp, hcx, ty, bd, hv⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hsf := viewE_span hok hv
  simp only [Handle] at hsf
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hix : s.regs.rcx.toBitVec.toNat < x.x.img.us.length := by omega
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
theorem r_peel (l v : Nat) : (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.peel l v) := by
  xenter hk
  obtain ⟨hp, hcx, h8, hmv, hv32, ⟨ty, bd, hv⟩, fuel, hfu, hpf⟩ := hpre
  simp only [Handle] at hmv hv32
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, -, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  obtain ⟨hu, hb32, hlt, hsf, hlb⟩ := lam_units hok hv
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hlb
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hix : s.regs.rcx.toBitVec.toNat + 2 < x.x.img.us.length := by omega
  have hcx' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = bd := by
    rw [hcx, hu]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hb32
  have hix' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat < x.x.img.us.length := by omega
  have h8' : (s.regs.r8.toBitVec + 1#64).toNat = l + 1 := by
    rw [BitVec.toNat_add, h8, BitVec.toNat_ofNat]; omega
  obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have hpf' : projFnH x.a.v x.σ = projFnGo fuel' (l + 1) bd x.σ := hpf.trans (peel_lam hv)
  simp only [Mem0]
  rw [kc_split, ← h15]
  xrun hk
  · rename_i hb
    rw [hcx'] at hb
    have h6 := ReduceNat.tag8_eq hok.arena hw hb
    obtain ⟨ty', bd', rfl⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_of_tag h6
    xcut (.peel (l + 1) bd)
    · exact ⟨hp, hcx', h8', by omega, hv32, ⟨ty', bd', hw⟩, fuel', by omega, hpf'⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · omega
  · rename_i hb
    rw [hcx'] at hb
    have h6 := ReduceNat.tag8_ne hok.arena hw hb
    xcut (.value (l + 1) bd)
    · exact ⟨hp, hcx', h8', by first | omega | trivial, ⟨w, hw, h6⟩, fuel', by omega, hpf'⟩
    · simp only [Mem0]; rw [kc_split, ← h15]; exact hm
    · omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_value (hSp : Spines V x ha hb as bs) (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b) (l v : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.value l v) := by
  xenter hk
  obtain ⟨hp, hcx, h8, hl1, ⟨w, hv, h6⟩, fuel, hfu, hpf⟩ := hpre
  have hp0 := hp
  obtain ⟨hsp, hsv, hdf, hkept, hal, h14, h15, ⟨hdi, hsi, hdx⟩, hrep, hφn, hφt, hlim, hacc, harea⟩ := hp0
  have hok := hrep.1
  have hsf := viewE_span hok hv
  simp only [Handle] at hsf
  obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hix : s.regs.rcx.toBitVec.toNat < x.x.img.us.length := by omega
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
  have hix3 : s.regs.rcx.toBitVec.toNat + 3 < x.x.img.us.length := by omega
  have hex : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat = e := by
    rw [hcx, hu3]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext he32
  have hixe : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat < x.x.img.us.length := by omega
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  have hsa := viewE_span hok hva
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hok.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hok.wf
  simp only [Handle] at hsa ha32 hb32
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.a := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi]; omega
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.b := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsi]; omega
  have hixa : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat < x.x.img.us.length := by omega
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
  have hixe3 : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat + 3 < x.x.img.us.length := by omega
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
    omega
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
    · omega

set_option maxHeartbeats 4000000 in
include hk in
theorem r_count (hSp : Spines V x ha hb as bs) (hla : LiveE x.σ.store x.a.a) (q : Pf) (j a b : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.count q j a b) := by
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
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact RdOK.of_wr hacc.1.2.1
  have hix9 : s.regs.r9.toBitVec.toNat < x.x.img.us.length := by omega
  have hixa : s.regs.rax.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have hax' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
    rw [hax, hu1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hixf : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0#32)).toNat < x.x.img.us.length := by omega
  have h10' : (s.regs.r10.toBitVec + 1#64).toNat = j + 1 := by
    rw [BitVec.toNat_add, h10, BitVec.toNat_ofNat]; omega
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
    · exact ⟨hp, field_none_args hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab (fun h => by omega)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
    · omega
  rename_i hb1
  rw [h9] at hb1
  obtain ⟨g1, b1, rfl⟩ := app_of_tag5 (ReduceNat.tag8_eq hok.arena hvb hb1)
  obtain ⟨hv1, -, hgb, -, hlb2, hbl32, hlg1, -⟩ := app_units hok hvb
  have hixb : s.regs.r9.toBitVec.toNat + 1 < x.x.img.us.length := by omega
  have h9' : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.r9.toBitVec.toNat + 1) 0#32)).toNat = g1 := by
    rw [h9, hv1]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hSa' := hSa.step V hwf hva
  have hSb' := hSb.step V hwf hvb
  xrun hk
  · rename_i hb2
    rw [hax'] at hb2
    obtain ⟨f2, a2, rfl⟩ := app_of_tag5 (ReduceNat.tag8_eq hok.arena hvf hb2)
    xcut (.count q (j + 1) f1 g1)
    · exact ⟨hp, hcx, h8, hFd, hax', h9', h10', by omega, hSa', hSb', f2, a2, hvf⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
    · omega
  · rename_i hb2
    rw [hax'] at hb2
    have h5 := ReduceNat.tag8_ne hok.arena hvf hb2
    xcut (.heads q (j + 1) f1 g1)
    · refine ⟨hp, hcx, h8, hFd, hax', h9', h10', hSa', hSb', ?_⟩
      intro f2 a2 h
      rw [hvf] at h; cases h; exact h5 rfl
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
    · omega

set_option maxHeartbeats 8000000 in
include hk in
theorem r_heads (hSp : Spines V x ha hb as bs) (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b) (q : Pf) (j a b : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.heads q j a b) := by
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
  have hsl : cStackSlack = 1048576 := rfl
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
        omega
      · have h1 := (hSb.at_head V hvb (not_app h5)).1
        have := Option.some.inj (hSp.fb.symm.trans h1)
        exact hab (by rw [← haa, e1, this])
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i heq
  have hab : a = b := by
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hax, h9] at this
    omega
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
    · exact ⟨hp, field_none_args hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab (fun h => by omega)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i hlt
  rw [BitVec.ult, decide_eq_true_eq, h8, h10] at hlt
  have hM : (s.regs.r10.toBitVec - s.regs.r8.toBitVec).toNat = j - q.m := by
    rw [BitVec.toNat_sub, h8, h10]; omega
  xstep 2
  ·
    rename_i h16
    rw [BitVec.ult, decide_eq_true_eq, hM, BitVec.toNat_ofNat] at h16
    xcut .other
    · exact ⟨hp, field_none_args hFd.1 hSp.fa hSp.fb hSp.aa hSp.ab (fun h => by omega)⟩
    · show m ⊨ Mem0 V x R ra s.regs.rsp.toBitVec
      rw [← hP, hP2]; exact hm
  rename_i h16
  rw [BitVec.ult, decide_eq_false_iff_not, hM, BitVec.toNat_ofNat] at h16
  have hC : Cond q ha hb as bs := ⟨by rw [haa, hbb], by omega, by omega, by omega⟩
  xstep 2
  ·
    xend
    exact rmC.out_end V Exit.GiveUp.exhausted hsv.2.2.2.2.1 hsv.2.2.2.2.2 hdf hkept (by xanyL hm)
  rename_i hg
  have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    rw [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
  have h216 : x.lo.toNat + 216 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 216) (by omega)
  rw [frame216 h216]
  have hr216 : (s.regs.rsp.toBitVec - 216#64).toNat = s.regs.rsp.toBitVec.toNat - 216 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 216#64 - 8#64) := by
    have := harea.below (n := 224) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 224 = s.regs.rsp.toBitVec - 216#64 - 8#64 by bv_omega] at this
  have haa32 : x.a.a < 2 ^ 32 := hla.lt32 hwf
  have hbb32 : x.a.b < 2 ^ 32 := hlb.lt32 hwf
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.a.a := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hdi, Nat.mod_eq_of_lt haa32]; exact Nat.mod_eq_of_lt (Nat.lt_trans haa32 (by decide))
  have hbp : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat = x.a.b := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hsi, Nat.mod_eq_of_lt hbb32]; exact Nat.mod_eq_of_lt (Nat.lt_trans hbb32 (by decide))
  have hMw : s.regs.r10.toBitVec - s.regs.r8.toBitVec = BitVec.ofNat 64 (as.length - q.m) := by
    apply BitVec.eq_of_toNat_eq; rw [hM, BitVec.toNat_ofNat]; omega
  clear hP hP2
  xrun hk
  intro m hm
  refine frame_open (a := s.regs.rsp.toBitVec - 72#64) (b := s.regs.rsp.toBitVec - 216#64) (F := ?F) hm ?hent ?_
  case hent => xent
  intro cw ps hl hm
  refine Runs.done (Or.inr ⟨.args q ⟨x.σ, x.x, x.φ, s.regs.rcx.toBitVec, cw, ps⟩ (j - q.m) x.a.a x.a.b, rfl, ⟨?_, ?_⟩, ?_⟩)
  · have e1 : q.m + (j - q.m) = as.length := by omega
    have e2 : q.m + (j - q.m) = bs.length := by omega
    refine ⟨⟨?_, by first | rfl | exact hdf, hkept, hsv.2.2.2.2.1, hsv.2.2.2.2.2, h14, h15, hdx, ?_, ?_, harea', hsr, hsw, hlim, hφn, hφt, Nat.le_refl _, hrep, hacc,
      KGeom.refl _, Store.Ext.refl _, KPadsKept.refl _ _, hcx⟩, rfl, hFd, hC, by omega, by omega, hbx, hbp, hM, ?_, ?_, ⟨?_, ?_⟩, hl, ?_⟩
    · show (s.regs.rsp.toBitVec - 216#64).toNat + 216 = _
      rw [← hsp]; omega
    · show (s.regs.rsp.toBitVec - 216#64).toNat % 16 = 0
      omega
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 216#64).toNat + 216
      omega
    · rw [e1, List.take_length]; exact hSp.aa
    · rw [e2, List.take_length]; exact hSp.ab
    · show (0#64).toNat + (j - q.m) ≤ as.length - q.m
      simp; omega
    · have h1 : (as.drop q.m).drop (j - q.m) = [] := by rw [List.drop_drop, e1, List.drop_length]
      have h2 : (bs.drop q.m).drop (j - q.m) = [] := by rw [List.drop_drop, e2, List.drop_length]
      rw [h1, h2]; simp
    · intro i h1 h2
      rw [List.length_drop] at h2; omega
  · have a216 : s.regs.rsp.toBitVec - 216#64 + 216#64 = s.regs.rsp.toBitVec := by bv_omega
    have a208 : s.regs.rsp.toBitVec - 216#64 + 208#64 = s.regs.rsp.toBitVec - 8#64 := by bv_omega
    have a200 : s.regs.rsp.toBitVec - 216#64 + 200#64 = s.regs.rsp.toBitVec - 16#64 := by bv_omega
    have a192 : s.regs.rsp.toBitVec - 216#64 + 192#64 = s.regs.rsp.toBitVec - 24#64 := by bv_omega
    have a184 : s.regs.rsp.toBitVec - 216#64 + 184#64 = s.regs.rsp.toBitVec - 32#64 := by bv_omega
    have a152 : s.regs.rsp.toBitVec - 216#64 + 152#64 = s.regs.rsp.toBitVec - 64#64 := by bv_omega
    have a144 : s.regs.rsp.toBitVec - 216#64 + 144#64 = s.regs.rsp.toBitVec - 72#64 := by bv_omega
    have a136 : s.regs.rsp.toBitVec - 216#64 + 136#64 = s.regs.rsp.toBitVec - 80#64 := by bv_omega
    have a128 : s.regs.rsp.toBitVec - 216#64 + 128#64 = s.regs.rsp.toBitVec - 88#64 := by bv_omega
    show m ⊨ MemF V x R ra t ⟨x.σ, x.x, x.φ, s.regs.rcx.toBitVec, cw, ps⟩ (as.length - q.m) (s.regs.rsp.toBitVec - 216#64)
    simp only [MemF, KnotWords, LimitCell, FuelCell, TowerCell, a216, a208, a200, a192, a184, a152, a144, a136, a128]
    rw [← h14, ← hMw, ← hsv.1, ← hsv.2.1, ← hsv.2.2.1, ← hsv.2.2.2.1]
    xsep hm
  · show 2 ^ 20 + 2 * (j - q.m) + 1 < 2 ^ 34
    omega

end Regions

end ConLecheX86.F2.Prove.F7.ProjField

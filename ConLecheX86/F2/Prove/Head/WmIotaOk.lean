import ConLecheX86.F2.Prove.Head.WmIotaRule

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName)

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7.IotaRec (rulesOff)

/-! ## The model's test -/

section Model

variable {fe : EnvV} {ind : Handle} {n : Nat} {σ : RState}

theorem ncn_none (h : fe.base.findH σ.store ind = none) : noCertNear fe false ind n σ = .ok (false, σ) := by
  unfold noCertNear
  simp only [Bool.false_eq_true, ite_false]
  rw [RM.bind_ok IotaRec.get_run, h]
  rfl

/-- What the inductive's record says. -/
def recSays (n : Nat) : CInfoH → Bool
  | .indInfo cvT caps => caps.neverZero && cvT.lps.length == n
  | _ => false

theorem ncn_some {c : CInfoH} (h : (fe.base.findH σ.store ind).isSome) (hf : fe.findV σ.store ind = some c) :
    noCertNear fe false ind n σ = .ok (recSays n c, σ) := by
  unfold noCertNear
  simp only [Bool.false_eq_true, ite_false]
  rw [RM.bind_ok IotaRec.get_run, h]
  simp only [ite_true]
  have h1 := M2c.findC_run fe ind σ
  rw [hf] at h1
  have h2 : ctorFamilyH fe ind σ = .ok ((match c with | .indInfo cvT caps => some (cvT, caps) | _ => none), σ) := by
    unfold ctorFamilyH; rw [RM.bind_ok h1]; cases c <;> rfl
  unfold iotaNoCertH
  simp only [Bool.false_eq_true, ite_false]
  rw [RM.bind_ok h2]
  cases c <;> rfl

/-- A name with a link stands in the environment's table. -/
theorem findH_link {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {v : NodeN} (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (hn : st.node? ind = some (.n v)) (hw : ConLecheX86.F2.Prove.Env.nw img.us ind ≠ 0) : (V.base.findH st ind).isSome := by
  obtain ⟨hiff, hk⟩ := hr.word ind v hn
  have hd : st.declOf ind ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨k, hk1⟩ : ∃ k, st.declOf ind = k + 1 := ⟨st.declOf ind - 1, by omega⟩
  have hoff := hk k hk1
  have hklt : k < V.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hoff).1
    rw [hr.off_len] at this; exact this
  unfold EnvT.findH
  rw [hk1]
  show (V.base.consts[k]?).isSome = true
  rw [Array.getElem?_eq_getElem hklt]; rfl

end Model

/-- The frame's word 1, written, is a word of the frame. -/
theorem frame_region {m : DataMem} {ra : Int64} {t : MachineData} {dv a v b : BitVec 64} {F : SepProp} (h : m ⊨ FrameS ra t dv (a ↦₆₄ v) b ∗ F) :
    m ⊨ FrameS ra t dv (memRegion a 8) b ∗ F := by
  refine SepProp.Satisfies.mono (sepConj_mono_left ?_) h
  unfold FrameS
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 32000000 in
/-- `wm_iota__nocert`: the inductive's record by its name's link: never zero, and as many levels. -/
theorem r_nocert {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : A W) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W) (rl : RecRuleH) :
    (cuts W K n x R ra t).Region ((wmIotaC W K n).Outcome 0 x R ra t) (.nocert g rl) := by
  xenter hk
  obtain ⟨h0, hf, hg, hdi, hfind, ⟨L, hL, hsz⟩, hK, hdx, hdl32⟩ := hpre
  have hrep := hg.st.rep
  have hok := hrep.1
  have hacc := h0.hacc.of_geom hg.st.geo
  have hB15 : s.regs.r15.toBitVec = x.B := by rw [hf.h15]; exact h0.h15
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [hf.h14]; exact h0.h14
  have hB : WrOK s.regs.r15.toBitVec (4 * g.x₁.img.us.length) := hB15 ▸ hacc.1.2.1
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hS14]; exact hacc.1.1
  obtain ⟨wc, lc, oc, hrac, hRc, hcc⟩ := IotaRec.crecAt_area hg.crec
  obtain ⟨hlimc, hwrc, hbNc, hEc⟩ := IotaRecA.area_split hrac hrep.2.2.1.1 hacc.2.2.1
  have hoc := hcc.1
  have hiv : ConLecheX86.Prove.Store.fld (wc.getD (oc + 2) 0#64) 32 32 = g.ind := hcc.2.2.2.2.2.1
  have hi32 : g.ind < 2 ^ 32 := by rw [← hiv]; exact ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _
  obtain ⟨vn, hvn⟩ := hg.hind
  obtain ⟨hl5, hlw⟩ := link_unit hok hvn
  have hER := hrep.2.2.1.1
  have hEA := hacc.2.2.1
  have hask : noCertNear x.fe x.a.isK g.ind (recFireLevelCountH rl g.cvj.lps) g.σ₁ = .ok (false, g.σ₁) → Run W K n x x.σ = .ok (.ask, g.σ₁) := fun h =>
    wi_ask hg.peel hg.run hfind hL hsz h
  rw [hK] at hask
  have hfp : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = s.df → Kept s s' → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
      s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → FP W x t s' := fun s' a b c d e f g h =>
    ⟨(congrArg _ a).trans hf.hsp, b.trans hf.hdf, ⟨c.1.trans hf.hkept.1, c.2.1.trans hf.hkept.2.1, c.2.2.1.trans hf.hkept.2.2.1, c.2.2.2.trans hf.hkept.2.2.2⟩,
      d.trans hf.h14, e.trans hf.h15, (congrArg _ f).trans hf.hbx, (congrArg _ g).trans hf.hbp, (congrArg (fun r => r.toBitVec.toNat) h).trans hf.h12⟩
  obtain ⟨Rest, hES⟩ := env_split s.regs.r14.toBitVec g.x₁.env
  have henvE : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec g.x₁.env = EnvCells s.regs.r14.toBitVec g.x₁.env := rfl
  simp only [FMem, KCells, StoreCells2]
  rw [← hB15, ← hS14, henvE, hES]
  refine wpS_crec W 2 4 20 .W32 (S := s.regs.r14.toBitVec) (B := s.regs.r15.toBitVec) (xc := g.x₁) (by simp only [KCells, StoreCells2]; rw [henvE, hES]; xent) hEc hwrc
    (by omega) hRc rfl (by decide) (by omega) fun hr1 hk1 => ?_
  have hRA : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wc.getD (oc + 2) 0#64) (8 * 4) 32))).toNat = g.ind :=
    (congrArg (fun v => (BitVec.setWidth 64 (BitVec.ofNat 32 v)).toNat) hiv).trans (zx32 hi32)
  have hb4 : (BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wc.getD (oc + 2) 0#64) (8 * 4) 32))).toNat + 4 < g.x₁.img.us.length := by
    rw [hRA]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hl5
  obtain ⟨u, hu⟩ : ∃ u, g.x₁.img.us.getD ((BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wc.getD (oc + 2) 0#64) (8 * 4) 32))).toNat + 4) 0#32 = u :=
    ⟨_, rfl⟩
  have hun : u.toNat = ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind := by rw [← hu, hRA]; exact hlw
  have hexit : ∀ (s' : MachineData), FP W x t s' → noCertNear x.fe false g.ind (recFireLevelCountH rl g.cvj.lps) g.σ₁ = .ok (false, g.σ₁) →
      (cuts W K n x R ra t).pre (.ask g) s' := fun s' a b => ⟨h0, a, hg.st, hask b⟩
  xrun hk
  ·
    rename_i hl0
    have hw0 : ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind = 0 := by rw [← hun, ← hu]; exact congrArg BitVec.toNat hl0
    xcut (.ask g)
    · exact hexit _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (ncn_none (ConLecheX86.F2.Prove.Env.findH_none hER hvn hw0))
    · have hm2 := frame_region hm
      simp only [FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm2
  rename_i hl0
  have hu' : g.x₁.img.us.getD ((BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (wc.getD (oc + 2) 0#64) 32 32))).toNat + 4) 0#32 = u := hu
  rw [hu'] at hl0 ⊢
  have hw0 : ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind ≠ 0 := by
    rw [← hun]; intro h00
    have : u = 0#32 := BitVec.eq_of_toNat_eq h00
    rw [this] at hl0; exact absurd hl0 (by decide)
  obtain ⟨c, hfV, hcrc⟩ := ConLecheX86.F2.Prove.Env.findV_P hER hvn hw0
  have hrun := ncn_some (fe := x.fe) (n := recFireLevelCountH rl g.cvj.lps) (findH_link hER hvn hw0) hfV
  have hoL := hcrc.1
  have hetL := hER.et_le
  have hebN := hER.eb_geom.2
  have hw32 : ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind < 2 ^ 32 := by rw [← hun]; exact u.isLt
  have hRX : g.x₁.env.eb + BitVec.setWidth 64 u * 8#64 = g.x₁.env.eb + BitVec.ofNat 64 (8 * ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) := by
    have h1 := off_addr (base := g.x₁.env.eb) hw32
    rw [← hun] at h1 ⊢
    rw [← h1]
    congr 3
    exact (BitVec.ofNat_toNat 32 u).symm ▸ (by simp)
  have hlpsf := hcrc.2.2.1.1
  have hlpsc := hcrc.2.2.1.2.1
  have hlw : 1 ≤ listWords c.cv.lps.length := by unfold listWords; omega
  have hpl : ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind + 1) 0#64) 32 32 < g.x₁.env.ews.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlw) hlpsf) hetL
  have hp32 : ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind + 1) 0#64) 32 32 < 2 ^ 32 :=
    ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _
  have hel : 8 * g.x₁.env.ews.length ≤ 2 ^ 64 := by omega
  have hol : ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind < g.x₁.env.ews.length := by omega
  have hk2 : RdOK (g.x₁.env.eb + BitVec.setWidth 64 u * 8#64) 1 := ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 hRX (by omega) hel
  have hk3 : RdOK (g.x₁.env.eb + BitVec.setWidth 64 u * 8#64) 4 := ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 hRX (by omega) hel
  have hk4 : RdOK (g.x₁.env.eb + BitVec.setWidth 64 u * 8#64 + 12#64) 4 := IotaRecA.rdok_fld (c := 12) hEA.1 hRX (by omega) hel
  have hk5 : RdOK (g.x₁.env.eb + BitVec.setWidth 64 (BitVec.ofNat 32
      (ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind + 1) 0#64) 32 32)) * 8#64) 4 :=
    ConLecheX86.Prove.F7.M2c.CtorView.rdok_fld0 hEA.1 (off_addr hp32) (by omega) hel
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W8) (a := g.x₁.env.eb) (ws := g.x₁.env.ews) (by xent) hRX
    hol (by decide)) fun hr2 => ?_
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32) (a := g.x₁.env.eb) (ws := g.x₁.env.ews) (by xent) hRX
    hol (by decide)) fun hr3 => ?_
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (IotaRecA.rd_fld (j := 1) (b := 4) (c := 12) (w := .W32) (a := g.x₁.env.eb) (ws := g.x₁.env.ews) (by xent) hRX
    rfl (by decide) (by omega)) fun hr4 => ?_
  refine ConLecheX86.Prove.F7.M2c.CtorView.wpS_rd (ConLecheX86.Prove.F7.M2c.CtorView.rd_fld0 (w := .W32) (a := g.x₁.env.eb) (ws := g.x₁.env.ews) (by xent)
    (off_addr hp32) hpl (by decide)) fun hr5 => ?_
  have hind : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 0 8) = 4#8 →
      ∃ cvT caps, c = .indInfo cvT caps := fun h4 => by
    have hk4 : kindOf g.x₁.env.ews (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) = 4 := by
      unfold kindOf
      exact ConLecheX86.Prove.F7.M2c.CtorView.ofNat_eq_lit (n := 8) h4 (ConLecheX86.Prove.F7.M2c.CtorView.fld_lt _ _ _) (by decide)
    exact ckOf_eq_ind.mp (hcrc.kind.symm.trans hk4)
  xrun hk
  ·
    rename_i h4
    have hnot : recSays (recFireLevelCountH rl g.cvj.lps) c = false := by
      cases c <;> first | rfl | (exfalso; have := hcrc.2.2.2.2.1; rw [show ConLecheX86.Prove.Store.fld
        (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 0 8 = 4 from this] at h4; exact absurd h4 (by decide))
    xcut (.ask g)
    · exact hexit _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (by rw [hrun, hnot])
    · have hm2 := frame_region hm
      simp only [FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm2
  ·
    have h4 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 0 8) = 4#8 := by assumption
    obtain ⟨cvT, caps, rfl⟩ := hind h4
    have hbit : BitIs (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 17 caps.neverZero := hcrc.2.2.2.2.2.2.1
    have h17 : BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 0 32) &&& 131072#32 = 0#32 := by
      assumption
    have hnz := (bit_test (k := 17) (by decide) hbit).1 h17
    xcut (.ask g)
    · exact hexit _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (by rw [hrun]; simp only [recSays, hnz, Bool.false_and])
    · have hm2 := frame_region hm
      simp only [FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm2
  ·
    have h4 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 0 8) = 4#8 := by assumption
    obtain ⟨cvT, caps, rfl⟩ := hind h4
    have hbit : BitIs (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 17 caps.neverZero := hcrc.2.2.2.2.2.2.1
    rename_i hne
    have hcne : (cvT.lps.length == recFireLevelCountH rl g.cvj.lps) = false := by
      rw [beq_eq_false_iff_ne]; intro e
      rw [beq_eq_false_iff_ne] at hne
      refine hne (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdl32, hdx, ← e]
      exact (Nat.mod_eq_of_lt (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _)).symm ▸ hlpsc.symm
    xcut (.ask g)
    · exact hexit _ (hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) (by rw [hrun]; simp only [recSays, hcne, Bool.and_false])
    · have hm2 := frame_region hm
      simp only [FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm2
  ·
    have h4 : BitVec.ofNat 8 (ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 0 8) = 4#8 := by assumption
    obtain ⟨cvT, caps, rfl⟩ := hind h4
    have hbit : BitIs (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 17 caps.neverZero := hcrc.2.2.2.2.2.2.1
    rename_i heq
    have h17 : (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (g.x₁.env.ews.getD (ConLecheX86.F2.Prove.Env.nw g.x₁.img.us g.ind) 0#64) 0 32) &&& 131072#32 == 0#32) = false := by
      assumption
    have hnz : caps.neverZero = true := by
      cases hv : caps.neverZero with
      | true => rfl
      | false => rw [(bit_test (k := 17) (by decide) hbit).2 hv] at h17; exact absurd h17 (by decide)
    have hceq : (cvT.lps.length == recFireLevelCountH rl g.cvj.lps) = true := by
      rw [beq_iff_eq, ← hdx]
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdl32, Nat.mod_eq_of_lt (ConLecheX86.Prove.F7.IotaRec.fld_lt32 _ _)] at h1
      exact hlpsc.symm.trans h1.symm
    xcut (.ok g rl)
    · refine ⟨h0, hfp _ rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, ⟨s, hg⟩, hg.h13, hdi, hfind, ⟨L, hL, hsz⟩, ?_⟩
      rw [hK, hrun]; simp only [recSays, hnz, hceq, Bool.and_self]
    · simp only [FMem, KCells, StoreCells2]
      rw [← hB15, ← hS14, henvE, hES]
      xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.WmIota

import ConLecheX86.F2.Prove.F7.Field16.Ask
import ConLecheX86.F2.Prove.F7.InstSpine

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

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)
variable {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle) (R : SepProp) (ra : Int64) (t : MachineData)

/-- Bytes of the stack area below a point. -/
theorem area_words {lo r c : BitVec 64} {m : Nat} (h : StackArea lo (r - 8#64)) (hr : lo.toNat + 8 ≤ r.toNat) (hlo : lo.toNat ≤ c.toNat) (hc : c.toNat + m ≤ r.toNat)
    (_ : r.toNat ≤ 2 ^ 64) : WrOK c m := by
  obtain ⟨-, -, hw⟩ := h
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    have := r.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e8] at hw
  intro j hj
  have h1 := hw (c.toNat - lo.toNat + j) (by lia)
  have e : lo.toNat + (c.toNat - lo.toNat + j) = c.toNat + j := by lia
  rwa [e] at h1

/-- 128 bytes below the frame, as sixteen words. -/
theorem take128 {x : KArgs V PA} {R : SepProp} {ra : Int64} {t : MachineData} {g : Sf V} {b : BitVec 64} {mm : DataMem} (hlo : x.lo.toNat + 128 ≤ b.toNat)
    (hm : mm ⊨ MemS V x R ra t g b) : ∃ ps : List (BitVec 64), ps.length = 16 ∧ (mm ⊨ MemP V x R ra t { g with ps := ps } (b - 128#64)) := by
  have h0 := below (lo := x.lo) (r := b) (c := b) 0 128 (d := b - 128#64) (by simp) rfl (by lia)
  have h1 : mm ⊨ memRegion (b - 128#64) (8 * 16) ∗ (Fr ra t g.fw b ∗ ((KCells V x.S x.B g.xi ∗ KnotWords x.S x.lim g.φ x.e ∗
      memRegion x.lo ((b - 128#64).toNat - x.lo.toNat)) ∗ R)) := by
    refine Satisfies.mono ?_ hm
    unfold MemS
    rw [h0]
    xent
  have h2 := Satisfies.mono (sepConj_mono_left (region_words 16 (b - 128#64) (by decide))) h1
  simp only [sepExists_sepConj_left] at h2
  obtain ⟨hh, ⟨ps, g2⟩, g1⟩ := h2
  dsimp only at g2
  rw [sepConj_assoc, pure_sepConj] at g2
  refine ⟨ps, g2.1, Satisfies.mono ?_ (⟨hh, g2.2, g1⟩ : mm ⊨ _)⟩
  unfold MemP
  rw [show b - 128#64 + 128#64 = b by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xent

/-- **The jump to `defeq` is this function's end**: `defeq` was entered with the call's stack pointer, saved registers and return address, at the state behind the two reductions, and its answer
is the comparison's. -/
theorem out_defeq {y : KArgs V HHD} {s : MachineData} {st : MachineState} {σ1 : RState} {xi : KImg V} {φ : Nat} {u u' : Handle}
    (hy : y = ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ1 φ (⟨u, u', x.a.d⟩ : HHD)) (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsv : Kraken.X64.SysV.SavedRegs t s)
    (hkp : Kept t s) (hG : KGeom V x.x xi) (hX : x.σ.store.Ext σ1.store) (hφ : φ ≤ x.φ) (hpk : KPadsKept x.σ.store σ1.store x.x.img xi.img)
    (hmdl : ∀ v σ', (K x.fe n x.e).defeq x.a.d u u' σ1 = .ok (v, σ') → Mdl V K n x x.σ = .ok (some v, σ'))
    (h : (defeqC V K n).Outcome 0 y R ra s st) : (fieldC V K n).Outcome 0 x R ra t st := by
  subst hy
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  rcases h with ⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', -⟩ | ⟨hend, hm⟩
  · have hent : ∀ mm : DataMem, Satisfies ((defeqC V K n).post (ConLecheX86.F2.Prove.F7.KArgs.next V x xi σ1 φ (⟨u, u', x.a.d⟩ : HHD)) s.noMem st.data.noMem ∗ R) mm →
        Satisfies ((fieldC V K n).post x t.noMem st.data.noMem ∗ R) mm := by
      intro mm hmm
      obtain ⟨hh, hh1, hh2⟩ := hmm
      simp only [defeqC, rmC, sepExists_sepConj_left] at hh1
      obtain ⟨v, σ', x', φ', hh1⟩ := hh1
      simp only [sepConj_assoc] at hh1
      rw [pure_sepConj] at hh1
      obtain ⟨⟨hrun, hres', hrep, hgeo, hext, hle, hext_pk⟩, hh1⟩ := hh1
      refine ⟨hh, ?_, hh2⟩
      have hassoc : (KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ R) ⊢
          ((KCells V x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by rw [hsp]; xent
      exact (sepConj_mono_left (Entails.sepExists_right (some v) (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right φ'
        (SepProp.pure_intro ⟨hmdl _ _ hrun, (by show _ = obCode (some v); rw [show (_ : Nat) = v.toNat from hres']; cases v <;> rfl), hrep, hG.trans hgeo, hX.trans hext, Nat.le_trans hle hφ,
          KPadsKept.trans hX hext hpk hext_pk⟩)))))) hh (hassoc hh hh1)
    refine Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13, h14'.trans h14, h15'.trans h15⟩, ?_⟩,
      ConLecheX86.Prove.Exit.kept_trans hkp hk', trivial⟩
    · rw [hrsp, hsp]
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ hh => hh) (fun _ hh => Std.ExtHashMap.sep_mono (fun _ hh' => hh') hent hh) hm
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hkp, hm⟩

include hk

set_option maxHeartbeats 4000000 in
/-- The 128 bytes are taken. -/
theorem r_two (hla : LiveE x.σ.store x.a.a) (hlb : LiveE x.σ.store x.a.b)
    (haa : Red.appArgsAccS x.σ.store x.a.a [] = some as) (hab : Red.appArgsAccS x.σ.store x.a.b [] = some bs) (hwf : x.σ.store.WF) (q : Pf) (g : Sf V) (w w' : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.two q g w w') := by
  xenter hk
  obtain ⟨hA, hbp, h13, hl1, hl2, hM⟩ := hpre
  obtain ⟨hP, hc, hfw, hbx⟩ := hA
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hwf
  have hc2 := hc.2.1
  have hc3 := hc.2.2.1
  have hc4 := hc.2.2.2
  have hsl : cStackSlack = 331776 := rfl
  have hlo128 : x.lo.toNat + 128 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hdx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = x.a.a := (ProjField.zx32 _).trans (tops_lo hbx ha32)
  have hbx' : (s.regs.rbx.toBitVec >>> 32).toNat = x.a.b := tops_hi hbx ha32
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 g.fw)).toNat = as.length - q.m := (ProjField.zx32 _).trans hfw.1
  have hTa : Down V x as (q.m + (as.length - q.m)) x.a.a := ⟨hla, by rw [show q.m + (as.length - q.m) = as.length by lia, List.take_length]; exact haa⟩
  have hTb : Down V x bs (q.m + (as.length - q.m)) x.a.b := ⟨hlb, by rw [show q.m + (as.length - q.m) = bs.length by lia, List.take_length]; exact hab⟩
  have hsub : s.regs.rsp.toBitVec - 128#64 + 128#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [MemS, Fr]
  xrun hk
  intro m hm
  obtain ⟨ps, hpl, hm2⟩ := take128 V hlo128 (show m ⊨ MemS V x R ra t g s.regs.rsp.toBitVec by simp only [MemS, Fr]; exact hm)
  have h128 : (s.regs.rsp.toBitVec - 128#64).toNat = s.regs.rsp.toBitVec.toNat - 128 := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hw128 := area_words harea (by lia) (by lia) (show (s.regs.rsp.toBitVec - 128#64).toNat + 128 ≤ s.regs.rsp.toBitVec.toNat by lia) (by lia)
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 128#64 - 8#64) := by
    have h1 := harea.below (n := 128) (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    rwa [show s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 128#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h1
  refine Runs.done (Or.inr ⟨.fill q { g with ps := ps } w w' (as.length - q.m) x.a.a x.a.b, rfl, ⟨?_, ?_⟩, ?_⟩)
  · refine ⟨hP.same (hrsp := ?_), hw128, RdOK.of_wr hw128, harea', hc, hfw, by lia, by lia, hcx, hdx, hbx', hTa, hTb, ⟨hpl, fun i h1 h2 => ?_⟩, hbp, h13, hl1, hl2, hM⟩
    · show (⟨s.regs.rsp.toBitVec - 128#64 + 128#64⟩ : UInt64) = s.regs.rsp
      rw [hsub]
    · rw [List.length_drop] at h2; lia
  · exact hm2
  · show 2 ^ 16 + (as.length - q.m) < 2 ^ 17
    lia

set_option maxHeartbeats 8000000 in
theorem r_fill (hwf : x.σ.store.WF) (q : Pf) (g : Sf V) (w w' r a b : Nat) :
    (cutsF V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.fill q g w w' r a b) := by
  xenter hk
  obtain ⟨hP, hw128, hr128, harea', hc, hfw, hr1, hrl, hcx, hdx, hbx, hDa, hDb, hps, hbp, h13, hl1, hl2, hM⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk⟩ := hP0
  have hdf : s.df = false := hdf
  have hkept : Kept t s := hkept
  have h14 : s.regs.r14.toBitVec = x.S := h14
  have h15 : s.regs.r15.toBitVec = x.B := h15
  have hok := hrep.1
  have hcap : g.xi.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by lia⟩
  have hc2 := hc.2.1
  have hc4 := hc.2.2.2
  obtain ⟨f1, u, hDa', hua, hca, hzf1, hz1, hy1, hlu, hu32⟩ := hDa.units (m := q.m + r) hwf (by lia) hX hok
  obtain ⟨f2, v, hDb', hvb, hcb, hzf2, hz2, hy2, hlv, hv32⟩ := hDb.units (m := q.m + r) hwf (by lia) hX hok
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact hP.kacc.1.2.1
  have hi1 : s.regs.rdx.toBitVec.toNat + 2 < g.xi.img.us.length := by lia
  have hi2 : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by lia
  have hi3 : s.regs.rdx.toBitVec.toNat + 1 < g.xi.img.us.length := by lia
  have hi4 : s.regs.rbx.toBitVec.toNat + 1 < g.xi.img.us.length := by lia
  rw [← hdx] at hz1 hy1 hzf1
  rw [← hbx] at hz2 hy2 hzf2
  have hpsl := hps.1
  have hidx : (s.regs.rcx.toBitVec * 8#64 - 8#64).toNat / 8 = r := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, hcx]; simp only [BitVec.toNat_ofNat]; lia
  have hb8 : (s.regs.rcx.toBitVec * 8#64 - 8#64).toNat / 8 < g.ps.length := by lia
  have hmod : (s.regs.rcx.toBitVec * 8#64 - 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, hcx]; simp only [BitVec.toNat_ofNat]; lia
  have hidx2 : (s.regs.rcx.toBitVec * 8#64 - 4#64).toNat / 8 = r := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, hcx]; simp only [BitVec.toNat_ofNat]; lia
  have hmod2 : (s.regs.rcx.toBitVec * 8#64 - 4#64).toNat % 8 = 4 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, hcx]; simp only [BitVec.toNat_ofNat]; lia
  simp only [MemP]
  rw [kc_split, ← h15]
  have hg1 : ∀ v : BitVec 64, (g.ps.set r v).getD r 0#64 = v := by
    intro v; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by lia)]; rfl
  have hgu : (as.drop q.m).getD r 0 = u := by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, hua]; rfl
  have hgw : (bs.drop q.m).getD r 0 = v := by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, hvb]; rfl
  have hsub : (s.regs.rcx.toBitVec - 1#64).toNat = r := by
    rw [BitVec.toNat_sub, hcx]; simp only [BitVec.toNat_ofNat]; lia
  xstep 3
  rw [hidx, hmod]
  xstep 2
  rw [hidx2, hmod2, hg1, List.set_set]
  obtain ⟨ps2, hps2⟩ : ∃ ps2, g.ps.set r (putW (putW (g.ps.getD r 0#64) 0 .W32 (g.xi.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)) 4 .W32
    (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)) = ps2 := ⟨_, rfl⟩
  rw [hps2]
  have hpr : Pairs ps2 (as.drop q.m) (bs.drop q.m) r := by
    rw [← hps2]
    refine hps.put (by lia) ?_
    have := pairAt_put (g.ps.getD r 0#64) (g.xi.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32) (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)
    rw [hgu, hgw]
    rwa [hy1, hy2] at this
  clear hps2 hg1
  xrun hk
  ·
    rename_i h1
    have hr0 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [show s.regs.rcx.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by rw [hcx, h]; rfl), beq_self_eq_true] at h1
        cases h1
      · exact h
    xcut (.fill q { g with ps := ps2 } w w' r f1 f2)
    · exact ⟨hP.same (hdf := hdf) (hk := hkept), hw128, hr128, harea', hc, hfw, hr0, by lia, hsub, hzf1, hzf2, hDa', hDb', hpr, hbp, h13, hl1, hl2, hM⟩
    · simp only [MemP]; rw [kc_split, ← h15]; xsep hm
    · exact Nat.lt_succ_self _
  ·
    rename_i h1 _
    have hr0 : r = 0 := by
      have := congrArg BitVec.toNat h1
      rw [hcx, show (1#64 : BitVec 64).toNat = 1 from rfl] at this; lia
    subst hr0
    xcut (.make q { g with ps := ps2 } 0 w w')
    · exact ⟨hP.same (hdf := hdf) (hk := hkept), hw128, hr128, harea', hc, hfw, hpr, trivial, by have := hc.2.2.1; lia, hbp, h13, hl1, hl2, hM⟩
    · simp only [MemP]; rw [kc_split, ← h15]; xsep hm
    · show 2 ^ 15 + (as.length - q.m - 0) < 2 ^ 16 + (0 + 1)
      lia

end Regions

end ConLecheX86.F2.Prove.F7.ProjField16

import ConLecheX86.F2.Prove.F7.ProjFieldHead
import ConLecheX86.F2.Prove.F7.ProjFieldRun
import ConLecheX86.F2.Prove.F7.ProjFieldEntry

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
open ConLecheX86.F2.Prove.F7.ProjFieldOf (fieldOfC PF)

/-- The number that `proj_field_of` answers with. -/
def codePF : Option (Option Handle) → Nat
  | none => 1
  | some wf => optN wf

/-- `proj_field_of`'s answer as a number: only no answer is 1, a field is a handle above it. -/
theorem resPF_code [XHost] {V : KView} {fe : EnvV} {xi : KImg V} {σ : RState} (hrep : KRep V fe xi σ) {v : Option (Option Handle)} {s : MachineData}
    (h : ProjFieldOf.resPF v σ s) : s.regs.rax.toBitVec.toNat = codePF v ∧ codePF v < 2 ^ 32 ∧ ∀ w, v = some (some w) → 2 ≤ w ∧ LiveE σ.store w := by
  rcases v with _ | _ | w
  · exact ⟨h, by decide, fun w h => by cases h⟩
  · exact ⟨h, by decide, fun w h => by cases h⟩
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨-, -, h3, -, h4⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hvw
    exact ⟨h1, h4, fun w' h => by cases h; exact ⟨h3, h2⟩⟩

/-- One pair more or no pair more. -/
theorem Counted.step {as bs : List Handle} {m r c c' : Nat} (h : Counted as bs m (r + 1) c) (hl : as.length = bs.length) (hr : m + r < as.length)
    (hc : ((as.drop m).getD r 0 = (bs.drop m).getD r 0 ∧ c' = c) ∨ ((as.drop m).getD r 0 ≠ (bs.drop m).getD r 0 ∧ c' = c + 1)) : Counted as bs m r c' := by
  have e : ∀ {L : List Handle}, m + r < L.length → (L.drop m).drop r = (L.drop m).getD r 0 :: (L.drop m).drop (r + 1) := by
    intro L hL
    have hl : r < (L.drop m).length := by rw [List.length_drop]; omega
    rw [List.drop_eq_getElem_cons hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  refine ⟨by have := h.1; omega, ?_⟩
  rw [e hr, e (by omega : m + r < bs.length)]
  rcases hc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [h1, h.2]; simp
  · constructor
    · intro h0; omega
    · intro h0; exact absurd (List.cons.inj h0).1 h1

section Regions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs V PA) (ha hb : Nat) (as bs : List Handle)
  (R : SepProp) (ra : Int64) (t : MachineData) (hSp : Spines V x ha hb as bs)
include hk

set_option maxHeartbeats 4000000 in
/-- The next pair is read, and counted if its two nodes differ. -/
theorem r_args (q : Pf) (g : St V) (r a b : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.args q g r a b) := by
  xenter hk
  obtain ⟨hP, hσ, hfnd, hc, hr1, hrl, hbx, hbp, h10, hLa, hLb, hcnt, hps⟩ := hpre
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP0
  have hok := hrep.1
  obtain ⟨p1, u, hva, -, hLp, hu⟩ := step_take (m := q.m + r) hLa (by omega)
  obtain ⟨q1, w, hvb, -, hLq, hw⟩ := step_take (m := q.m + r) hLb (by have := hc.2.1; omega)
  rw [← hσ] at hva hvb
  obtain ⟨-, hua, -, hau, hla, ha32, -, -⟩ := app_units hok hva
  obtain ⟨-, hub, -, hbw, hlb, hb32, -, -⟩ := app_units hok hvb
  have hu32 : u < 2 ^ 32 := Nat.lt_trans hau ha32
  have hw32 : w < 2 ^ 32 := Nat.lt_trans hbw hb32
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact RdOK.of_wr hP.kacc.1.2.1
  have hi1 : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hi2 : s.regs.rbp.toBitVec.toNat + 2 < g.xi.img.us.length := by omega
  have hgu : (as.drop q.m).getD r 0 = u := by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, hu]; rfl
  have hgw : (bs.drop q.m).getD r 0 = w := by rw [List.getD_eq_getElem?_getD, List.getElem?_drop, hw]; rfl
  have hzu : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = u := by
    rw [hbx, hua]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hu32
  have hzw : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = w := by
    rw [hbp, hub]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hw32
  simp only [MemF]
  rw [kc_split, ← h15]
  xrun hk
  ·
    rename_i heq
    rw [hbx, hbp, hua, hub] at heq
    have huw : u = w := by
      have := congrArg BitVec.toNat heq
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32, Nat.mod_eq_of_lt hw32] at this
    xcut (.argeq q g r a b p1 q1 u w)
    · exact ⟨hP.same, hσ, hfnd, hc, by omega, hbx, hbp, h10, hzu, hzw, hu32, hw32, hσ ▸ hva, hσ ▸ hvb, hgu, hgw, hLp, hLq,
        hcnt.step hc.2.1 (by omega) (Or.inl ⟨by rw [hgu, hgw, huw], rfl⟩), hps⟩
    · simp only [MemF]; rw [kc_split, ← h15]; xsep hm
    · show 2 ^ 20 + 2 * r + 2 < 2 ^ 20 + 2 * (r + 1) + 1
      omega
  ·
    rename_i hne
    rw [hbx, hbp, hua, hub] at hne
    have huw : u ≠ w := by
      rintro rfl
      rw [beq_self_eq_true] at hne
      exact absurd hne (by decide)
    have h13 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := by
      have h1 := hcnt.1
      have h2 := hc.2.2.2
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.argeq q g r a b p1 q1 u w)
    · exact ⟨hP.same, hσ, hfnd, hc, by omega, hbx, hbp, h10, hzu, hzw, hu32, hw32, hσ ▸ hva, hσ ▸ hvb, hgu, hgw, hLp, hLq,
        hcnt.step hc.2.1 (by omega) (Or.inr ⟨by rw [hgu, hgw]; exact huw, h13⟩), hps⟩
    · simp only [MemF]; rw [kc_split, ← h15]; xsep hm
    · show 2 ^ 20 + 2 * r + 2 < 2 ^ 20 + 2 * (r + 1) + 1
      omega

set_option maxHeartbeats 8000000 in
include hSp in
/-- The pair is stored; behind the last one: one structure and no pair that differs is not answered here. -/
theorem r_argeq (q : Pf) (g : St V) (r a b p1 q1 u w : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.argeq q g r a b p1 q1 u w) := by
  xenter hk
  obtain ⟨hP, hσ, hfnd, hc, hrl, hbx, hbp, h10, hax, hdx, hu32, hw32, hva, hvb, hgu, hgw, hLa, hLb, hcnt, hps⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP0
  have hok := hrep.1
  rw [← hσ] at hva hvb
  obtain ⟨hpa, -, hpa', -, hla, ha32, -, -⟩ := app_units hok hva
  obtain ⟨hqb, -, hqb', -, hlb, hb32, -, -⟩ := app_units hok hvb
  have hsl : cStackSlack = 1048576 := rfl
  have hc4 := hc.2.2.2
  have hpsl := hps.1
  have hB : RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := by rw [h15]; exact RdOK.of_wr hP.kacc.1.2.1
  have hi1 : s.regs.rbx.toBitVec.toNat + 1 < g.xi.img.us.length := by omega
  have hi2 : s.regs.rbp.toBitVec.toNat + 1 < g.xi.img.us.length := by omega
  have hidx : (s.regs.r10.toBitVec * 8#64 - 8#64).toNat / 8 = r := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, h10]; simp only [BitVec.toNat_ofNat]; omega
  have hb8 : (s.regs.r10.toBitVec * 8#64 - 8#64).toNat / 8 < g.ps.length := by omega
  have hmod : (s.regs.r10.toBitVec * 8#64 - 8#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, h10]; simp only [BitVec.toNat_ofNat]; omega
  have hidx2 : (s.regs.r10.toBitVec * 8#64 - 4#64).toNat / 8 = r := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, h10]; simp only [BitVec.toNat_ofNat]; omega
  have hmod2 : (s.regs.r10.toBitVec * 8#64 - 4#64).toNat % 8 = 4 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, h10]; simp only [BitVec.toNat_ofNat]; omega
  have hg1 : ∀ v : BitVec 64, (g.ps.set r v).getD r 0#64 = v := by
    intro v; rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
  have hzp : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32)).toNat = p1 := by
    rw [hbx, hpa]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hzq : (BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32)).toNat = q1 := by
    rw [hbp, hqb]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  simp only [MemF]
  rw [kc_split, ← h15]
  xstep 2
  rw [hidx, hmod]
  xstep 1
  rw [hidx2, hmod2, hg1, List.set_set]
  generalize hps2 : g.ps.set r (putW (putW (g.ps.getD r 0#64) 0 .W32 (BitVec.setWidth 32 s.regs.rax.toBitVec)) 4 .W32
    (BitVec.setWidth 32 s.regs.rdx.toBitVec)) = ps2
  have hpr : Pairs ps2 (as.drop q.m) (bs.drop q.m) r := by
    rw [← hps2]
    refine hps.put (by omega) ?_
    have := pairAt_put (g.ps.getD r 0#64) (BitVec.setWidth 32 s.regs.rax.toBitVec) (BitVec.setWidth 32 s.regs.rdx.toBitVec)
    rw [hgu, hgw]
    rwa [show (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = u by rw [BitVec.toNat_setWidth, hax]; omega,
      show (BitVec.setWidth 32 s.regs.rdx.toBitVec).toNat = w by rw [BitVec.toNat_setWidth, hdx]; omega] at this
  clear hps2 hg1
  have hsub : (s.regs.r10.toBitVec - 1#64).toNat = r := by
    rw [BitVec.toNat_sub, h10]; simp only [BitVec.toNat_ofNat]; omega
  xstep 4
  ·
    rename_i hz
    have hr0 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [show s.regs.r10.toBitVec = 1#64 from BitVec.eq_of_toNat_eq (by rw [h10, h]; rfl)] at hz
        exact absurd hz (by decide)
      · exact h
    xcut (.args q { g with ps := ps2 } r p1 q1)
    · exact ⟨hP.same, hσ, hfnd, hc, hr0, by omega, hzp, hzq, hsub, hLa, hLb, hcnt, hpr⟩
    · simp only [MemF]; rw [kc_split, ← h15]; xsep hm
    · show 2 ^ 20 + 2 * r + 1 < 2 ^ 20 + 2 * r + 2
      omega
  rename_i hz
  have hr0 : r = 0 := by
    have := congrArg BitVec.toNat hz
    rw [h10] at this; simp only [BitVec.toNat_ofNat] at this; omega
  subst hr0
  have hm1 : q.m - 1 + 1 = q.m := by have := hfnd.2.1; omega
  obtain ⟨p0, f, hvp, -, -, hfa⟩ := step_take (m := q.m - 1) (by rw [hm1]; exact hLa) (by omega)
  obtain ⟨q0, g0, hvq, -, -, hgb⟩ := step_take (m := q.m - 1) (by rw [hm1]; exact hLb) (by have := hc.2.1; omega)
  have hda : as.drop (q.m - 1) = f :: as.drop q.m := by
    have hl : q.m - 1 < as.length := by omega
    rw [List.getElem?_eq_getElem hl] at hfa
    rw [List.drop_eq_getElem_cons hl, hm1, Option.some.inj hfa]
  have hdb : bs.drop (q.m - 1) = g0 :: bs.drop q.m := by
    have hl : q.m - 1 < bs.length := by have := hc.2.1; omega
    rw [List.getElem?_eq_getElem hl] at hgb
    rw [List.drop_eq_getElem_cons hl, hm1, Option.some.inj hgb]
  have hlf : LiveE g.σ.store f := by rw [hσ]; exact hSp.la _ (List.mem_of_getElem? hfa)
  have hlg : LiveE g.σ.store g0 := by rw [hσ]; exact hSp.lb _ (List.mem_of_getElem? hgb)
  rw [← hσ] at hvp hvq
  obtain ⟨-, hfu, -, -, hlp1, -, -, -⟩ := app_units hok hvp
  obtain ⟨-, hgu', -, -, hlq1, -, -, -⟩ := app_units hok hvq
  have hf32 : f < 2 ^ 32 := hlf.lt32 hok.wf
  have hg32 : g0 < 2 ^ 32 := hlg.lt32 hok.wf
  generalize BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32) = B1 at hzp ⊢
  generalize BitVec.setWidth 64 (g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32) = B2 at hzq ⊢
  have hi3 : B1.toNat + 2 < g.xi.img.us.length := by rw [hzp]; exact hlp1
  have hi4 : B2.toNat + 2 < g.xi.img.us.length := by rw [hzq]; exact hlq1
  have hP' : PreF V n x t q { g with ps := ps2, cw := s.regs.r13.toBitVec } s := hP.same
  have hcw : s.regs.r13.toBitVec = 0#64 ↔ as.drop q.m = bs.drop q.m :=
    ⟨fun h => hcnt.2.1 (by rw [h]; rfl), fun h => BitVec.eq_of_toNat_eq (hcnt.2.2 h)⟩
  have hzf : (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat = f := ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32
  have hzg : (BitVec.setWidth 64 (BitVec.ofNat 32 g0)).toNat = g0 := ConLecheX86.F2.Prove.F5.Spine.unit_zext hg32
  xrun hk stops ["proj_field__f"]
  all_goals try rw [hzp, hzq, hfu, hgu'] at *
  ·
    rename_i hd
    have hfg : f ≠ g0 := by
      rintro rfl
      exact absurd hd (by simp)
    xcut (.fld q { g with ps := ps2, cw := s.regs.r13.toBitVec } f g0)
    · exact ⟨hP'.same, hσ, hfnd, hc, hpr, hcw, hzf, hzg, hlf, hlg, field_tail hfnd.1 hSp.fa hSp.fb hSp.aa hSp.ab hc hda hdb (fun h => hfg h.1)⟩
    · simp only [MemF]; rw [kc_split, ← h15]; xsep hm
  ·
    rename_i hd _ h0
    have hfg : f = g0 := by
      have := congrArg BitVec.toNat hd
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf32, Nat.mod_eq_of_lt hg32] at this
    subst hfg
    have hxy := hcw.1 h0
    xcut (.old q { g with ps := ps2, cw := s.regs.r13.toBitVec })
    · exact ⟨hP'.same, hpr.1, by
        show _ = Except.ok (none, g.σ)
        rw [hσ]; exact field_same hfnd.1 hSp.fa hSp.fb hSp.aa hSp.ab hc hda (by rw [hdb, hxy])⟩
    · simp only [MemF]; rw [kc_split, ← h15]; xsep hm
  ·
    rename_i hd _ h0
    have hxy : as.drop q.m ≠ bs.drop q.m := fun h => by
      rw [hcw.2 h] at h0; exact absurd h0 (by decide)
    xcut (.fld q { g with ps := ps2, cw := s.regs.r13.toBitVec } f g0)
    · exact ⟨hP'.same, hσ, hfnd, hc, hpr, hcw, hzf, hzg, hlf, hlg, field_tail hfnd.1 hSp.fa hSp.fb hSp.aa hSp.ab hc hda hdb (fun h => hxy h.2)⟩
    · simp only [MemF]; rw [kc_split, ← h15]; xsep hm

set_option maxHeartbeats 8000000 in
/-- The fields are asked. -/
theorem r_fld (hdefn : ∀ m, (ProjFieldHead.defC V m).Meets 0 (Kraken.Labels.label! "proj_field_def")) {nf : Nat} (hnf : nf + 232 ≤ cStackSlack) (hfo : (fieldOfC V K nf n).Meets 0 (Kraken.Labels.label! "proj_field_of"))
    (q : Pf) (g : St V) (f g0 : Nat) :
    (cuts V K n x ha hb as bs R ra t).Region ((fieldC V K n).Outcome 0 x R ra t) (.fld q g f g0) := by
  xenter hk
  obtain ⟨hP, hσ, hfnd, hc, hpr, hcw0, hbx, hbp, hlf, hlg, hMt⟩ := hpre
  have hP0 := hP
  obtain ⟨hrsp, hdf, hkept, hr14, hr15, h14, h15, h12, hal, hlim, harea, hrr, hww, hlo, hφn, hφt, hφx, hrep, hacc, hG, hX, hpk, hvpw⟩ := hP0
  have hok := hrep.1
  have hsl : cStackSlack = 1048576 := rfl
  have hf32 : f < 2 ^ 32 := hlf.lt32 hok.wf
  have hg32 : g0 < 2 ^ 32 := hlg.lt32 hok.wf
  have hP' := hP
  obtain ⟨ve, hve⟩ := hfnd.2.2
  simp only [MemF]
  rw [kc_split, ← h15]
  xrun hk
  xcallK (hdefn fuelTop) with (ConLecheX86.F2.Prove.F7.KArgs.next V x g.xi g.σ g.φ (⟨g0⟩ : ProjFieldHead.HeadA)) (frame := F0)
  case hmem =>
    simp only [KAt]
    rw [kc_split, ← h15]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hbp hg32, hlg⟩
  case hrep => exact hrep
  case hn => exact hP'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case htop => exact hP'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP'.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s0 v0 σ0 x0 φ0 hm0 hres0 hrep0 hgeo0 hext0 hφ0 hpk0
  have hm0' : projFieldDefH x.fe g0 g.σ = .ok (v0, σ0) := hm0
  obtain ⟨hd0, L0, hfn0, hlh0, -, -⟩ := spine_of_live hok.wf g0 hlg
  obtain ⟨vh0, hvh0⟩ := Option.isSome_iff_exists.mp hlh0
  obtain rfl := ProjFieldHead.def_state hfn0 hvh0 hm0'
  have hP0' := hP'.step hrep0 hgeo0 hext0 hφ0 hpk0
  have hrax0 : s0.regs.rax.toBitVec.toNat = v0.toNat := hres0
  simp only [KAt]
  xrun hk
  ·
    rename_i hz
    have hv0 : v0 = false := by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_setWidth, hrax0] at this
      cases v0 with
      | false => rfl
      | true => exact absurd this (by decide)
    subst hv0
    xcut (.old q { g with xi := x0, φ := φ0 })
    · exact ⟨hP0'.same, hpr.1, by rw [hMt]; rw [hσ] at hm0' ⊢; exact headed_no hm0'⟩
    · simp only [MemF]; xsep hm
  rename_i hz
  have hv0 : v0 = true := by
    cases v0 with
    | true => rfl
    | false =>
      rw [show BitVec.setWidth 32 s0.regs.rax.toBitVec = 0#32 from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hrax0]; rfl)] at hz
      exact absurd hz (by decide)
  subst hv0
  replace hMt : Mdl V K n x x.σ = tail (K x.fe n x.e) x.fe x.a.d f g0 q.sn q.i (as.drop q.m) (bs.drop q.m) x.σ := by
    rw [hMt]; rw [hσ] at hm0'; exact headed_yes hm0'
  xcallK hfo with (ConLecheX86.F2.Prove.F7.KArgs.next V x x0 g.σ φ0 (⟨f, q.vp, q.sn, q.i, x.a.d⟩ : PF)) (frame := F1)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hbx hf32, hvpw, h12, hlf, ve, by rw [hσ]; exact hve⟩
  case hrep => exact hrep0
  case hn => exact hP0'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case htop => exact hP0'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP0'.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s1 v σ1 x1 φ1 hm1' hres1 hrep1 hgeo1 hext1 hφ1 hpk1
  have hrun1 : projFieldOfHF2 (K x.fe n x.e) x.fe x.a.d f q.sn q.i x.σ = .ok (v, σ1) := by rw [← hσ]; exact hm1'
  obtain ⟨hcv, hcv32, hcw⟩ := resPF_code hrep1 hres1
  have hcv' : s1.regs.rax.toBitVec.toNat = codePF v := hcv
  have hP1 := hP0'.step hrep1 hgeo1 hext1 hφ1 hpk1
  have e32 : ∀ {r : BitVec 64} {v : Nat}, r.toNat = v → v < 2 ^ 32 → (BitVec.setWidth 32 r).toNat = v := by
    intro r v h hv; rw [BitVec.toNat_setWidth, h]; omega
  have hsome : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 1#32) = false → ∃ wf, v = some wf := by
    intro h
    rcases v with _ | wf
    · rw [show BitVec.setWidth 32 s1.regs.rax.toBitVec = 1#32 from BitVec.eq_of_toNat_eq (by rw [e32 hcv' hcv32]; rfl)] at h
      exact absurd h (by decide)
    · exact ⟨wf, rfl⟩
  have hdiff : (BitVec.setWidth 32 s.regs.rbx.toBitVec == BitVec.setWidth 32 s.regs.rbp.toBitVec) = false → f ≠ g0 := by
    rintro h rfl
    rw [show s.regs.rbx.toBitVec = s.regs.rbp.toBitVec from BitVec.eq_of_toNat_eq (hbx.trans hbp.symm), beq_self_eq_true] at h
    exact absurd h (by decide)
  simp only [KAt]
  xrun hk
  ·
    rename_i h1
    have hvn : v = none := by
      have h1' := congrArg BitVec.toNat h1
      rw [e32 hcv' hcv32] at h1'
      rcases v with _ | _ | w
      · rfl
      · exact absurd h1' (by decide)
      · have := (hcw w rfl).1
        rw [show w = 1 from h1'] at this
        exact absurd this (by decide)
    subst hvn
    xcut (.old q { g with σ := σ1, xi := x1, φ := φ1 })
    · exact ⟨hP1.same, hpr.1, by rw [hMt]; exact tail_none hrun1⟩
    · simp only [MemF]; xsep hm
  ·
    rename_i h1 h2
    obtain ⟨wf, rfl⟩ := hsome h1
    have hfg : f = g0 := by
      have := congrArg BitVec.toNat h2
      rwa [e32 hbx hf32, e32 hbp hg32] at this
    subst hfg
    xcut (.one q { g with σ := σ1, xi := x1, φ := φ1 } f wf)
    · exact ⟨hP1.same, hc, hpr, hcw0, zx hcv' hcv32,
        fun w hw => (hcw w (by rw [hw])).2, hMt, hrun1⟩
    · simp only [MemF]; xsep hm
  ·
    rename_i h1 h2 _ h3
    obtain ⟨wf, rfl⟩ := hsome h1
    have hwn : wf = none := by
      have h3' := congrArg BitVec.toNat h3
      rw [e32 hcv' hcv32] at h3'
      rcases wf with _ | w
      · rfl
      · have := (hcw w rfl).1
        rw [show w = 0 from h3'] at this
        exact absurd this (by decide)
    subst hwn
    xcut (.old q { g with σ := σ1, xi := x1, φ := φ1 })
    · exact ⟨hP1.same, hpr.1, by rw [hMt]; exact tail_diff_none hrun1 (hdiff h2)⟩
    · simp only [MemF]; xsep hm
  rename_i h1 h2 _ h3
  obtain ⟨wf, rfl⟩ := hsome h1
  obtain ⟨w1, rfl⟩ : ∃ w, wf = some w := by
    rcases wf with _ | w
    · rw [show BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 from BitVec.eq_of_toNat_eq (by rw [e32 hcv' hcv32]; rfl)] at h3
      exact absurd h3 (by decide)
    · exact ⟨w, rfl⟩
  have hlw1 := (hcw w1 rfl).2
  xcallK hfo with (ConLecheX86.F2.Prove.F7.KArgs.next V x x1 σ1 φ1 (⟨g0, q.vp, q.sn, q.i, x.a.d⟩ : PF)) (frame := F2)
  case hmem =>
    simp only [KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨zx hbp hg32, hvpw, h12, hlg.ext hext1, ve, hext1.viewE? (by rw [hσ]; exact hve)⟩
  case hrep => exact hrep1
  case hn => exact hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case htop => exact hP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  case hlo => exact hlo
  case hneed => show x.lo.toNat + nf + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hP1.kacc
  case hxacc => trivial
  case harea => exact harea
  case hal => exact hal
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' hr14 hr15 hkept (by xanyL hm')))
  case hret =>
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
  have hrun2 : projFieldOfHF2 (K x.fe n x.e) x.fe x.a.d g0 q.sn q.i σ1 = .ok (v2, σ2) := hm2
  obtain ⟨hcv2, hcv232, hcw2⟩ := resPF_code hrep2 hres2
  have hcv2' : s2.regs.rax.toBitVec.toNat = codePF v2 := hcv2
  have hP2 := hP1.step hrep2 hgeo2 hext2 hφ2 hpk2
  simp only [KAt]
  xrun hk
  ·
    rename_i h4
    have h4' : codePF v2 ≤ 1 := by
      have := h4
      simp only [BitVec.ult_eq_decide, BitVec.toNat_ofNat] at this
      rw [e32 hcv2' hcv232] at this
      simpa using this
    xcut (.old q { g with σ := σ2, xi := x2, φ := φ2 })
    · exact ⟨hP2.same, hpr.1, by
        rw [hMt]
        refine tail_diff_old hrun1 (hdiff h2) hrun2 fun w' h => ?_
        have h5 := (hcw2 w' h).1
        rw [h] at h4'
        exact absurd (Nat.le_trans h5 h4') (by decide)⟩
    · simp only [MemF]; xsep hm
  ·
    rename_i h4
    have h4' : ¬ codePF v2 ≤ 1 := by
      have := h4
      simp only [BitVec.ult_eq_decide, BitVec.toNat_ofNat] at this
      rw [e32 hcv2' hcv232] at this
      simpa using this
    obtain ⟨w2, rfl⟩ : ∃ w, v2 = some (some w) := by
      rcases v2 with _ | _ | w
      · exact absurd (Nat.le_refl 1) h4'
      · exact absurd (Nat.zero_le 1) h4'
      · exact ⟨w, rfl⟩
    xcut (.two q { g with σ := σ2, xi := x2, φ := φ2 } w1 w2)
    · exact ⟨hP2.same, hc, hpr, zx hcv' hcv32, zx hcv2' hcv232, hlw1.ext hext2, (hcw2 w2 rfl).2, by
        rw [hMt]; exact tail_diff_two hrun1 (hdiff h2) hrun2⟩
    · simp only [MemF]; xsep hm

end Regions

end ConLecheX86.F2.Prove.F7.ProjField

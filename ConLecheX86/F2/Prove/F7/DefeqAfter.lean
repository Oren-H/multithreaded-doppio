import ConLecheX86.F2.Prove.F7.DefeqFrame

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Hand.Prove.F7.DefeqPair (PairKView PairPutI)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.F2.Prove.F7.DefeqC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.Defeq
open_if_ns ConLecheX86.Prove

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- A four-byte slot is its memory. -/
theorem slot32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

/-- The middle slots with the result `w` in its own. -/
def MidV (t : MachineData) (w : BitVec 32) : SepProp :=
  memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₃₂ w) ∗
    memRegion (t.regs.rsp.toBitVec - 12#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8

set_option maxHeartbeats 4000000 in
/-- **`pm_put` after the body, and the return** (`defeq__put` behind its two moves). -/
theorem put_go {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k) (P : PairKView V) {np : Nat}
    (hnp : np + 512 ≤ cStackSlack) (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put")) {n N : Nat}
    {x : KArgs V HHD} {R : SepProp} {ra : Int64} {t s : MachineData} {Q : MachineData → Prop} (hst : Stat V n x t)
    (hs : InF t s) {v2 : Bool} {σ2 : RState} {x2 : KImg V} {φ2 : Nat} {w : BitVec 32} (hw : w.toNat = v2.toNat)
    (hdi : s.regs.rdi.toBitVec.toNat = x.a.a) (hsi : s.regs.rsi.toBitVec.toNat = x.a.b)
    (hdx : s.regs.rdx.toBitVec.toNat = v2.toNat) (hrep2 : KRep V x.fe x2 σ2) (hG2 : KGeom V x.x x2)
    (hX2 : x.σ.store.Ext σ2.store) (hφ2 : φ2 ≤ x.φ) (hpk2 : KPadsKept x.σ.store σ2.store x.x.img x2.img)
    (hrun : ∀ σ3, putBM x.fe x.e x.a.a x.a.b v2 σ2 = .ok ((), σ3) →
      (K x.fe n x.e).defeq x.a.d x.a.a x.a.b x.σ = .ok (v2, σ3)) :
    wpS (⸨prog|
        callq pm_put
        movl 24(%rsp), %eax
        jmp defeq__ret⸩) Q
      (fun a s' => Runs a s' ((cuts V K P n x R ra t).Tgt ((defeqC V K n).Outcome 0 x R ra t) N)) s
      (SepProp.Satisfies (CMem V x x2 φ2 t (FTop V x P R ra t (MidV t w)))) := by
  obtain ⟨-, -, -, hla, hlb, -, -, hφt, -, -, -, -, -, -⟩ := id hst
  refine fcall V K (P := P) (φ1 := φ2) (F := FTop V x P R ra t (MidV t w)) (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄
      ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ MidV t w ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) hst (by xtgt) hpp (⟨x.a.a, x.a.b, v2⟩ : HHB) hnp hs hrep2 hG2 hφ2
    (Nat.le_trans hφ2 hφt) ⟨hdi, hsi, hdx, hla.ext hX2, hlb.ext hX2⟩ (by simp only [FTop]; xent) ?_
  intro s3 u σ3 x3 φ3 hm3 _ hs3 hrep3 hG3 hX3 hφ3 hpk3
  have hu3 : putBM x.fe x.e x.a.a x.a.b v2 σ2 = .ok ((), σ3) := by cases u; exact hm3
  obtain ⟨hrd, -⟩ := fr_acc V hst hs3
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s3.regs.rsp.toBitVec
  simp only [CMem, FTop, MidV]
  rw [fr_top hs3, m1, m2, m3, m4, m5, m6]
  xrun hk
  xend
  refine fret V K hst (P := P) (M := MidV t w) v2 σ3 x3 φ3
    (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (slot32_region _ _)))
    (by show s3.regs.rsp.toBitVec + 48#64 = _; rw [hs3.1]; bv_omega) hs3.2.2.1 hs3.2.1 hs3.2.2.2 (hrun σ3 hu3)
    (by show (BitVec.setWidth 64 w).toNat = v2.toNat
        rw [BitVec.toNat_setWidth, hw]; cases v2 <;> rfl) hrep3 hG3 (hX2.trans hX3) (Nat.le_trans hφ3 hφ2)
    (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hX3 hpk2 hpk3) ?_
  simp only [CMem, FTop, MidV]
  rw [fr_top hs3, m1, m2, m3, m4, m5, m6]
  xsep hm

set_option maxHeartbeats 8000000 in
/-- **`defeq__body`**: `defeq_body`; both keys' `F_NRES` bits clear: `pm_put__write`'s stores into the set in place; a
bit set: `pm_put`; the return. -/
theorem r_body {k : Nat} {bodyF : Bool → KnotH → EnvV → Nat → Handle → Handle → RM Bool}
    (hk : XInfixAt ConLecheX86.F2.Prove.F7.V13.Defeq.code k)
    (hKd : ∀ fe f e d a b, (K fe (f + 1) e).defeq d a b =
      memoB fe e (fun d a b => bodyF e (K fe f e) fe d a b) d a b)
    (P : PairKView V) (PW : PairPutI V P) {np : Nat} (hnp : np + 512 ≤ cStackSlack)
    (hpp : (pmPutK V np).Meets 0 (Kraken.Labels.label! "pm_put"))
    (hbody : ∀ f, KnotBelow V K (f + 1) →
      (ConLecheX86.F2.Prove.F7.V13.armNeC V K bodyF f).Meets 0 (Kraken.Labels.label! "defeq_body"))
    (n : Nat) (hbelow : KnotBelow V K n)
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) (x1 : KImg V) (φ1 : Nat) :
    (cuts V K P n x R ra t).Region ((defeqC V K n).Outcome 0 x R ra t) (.body x1 φ1) := by
  xenter hk
  obtain ⟨hs, ⟨hdi, hsi, hdx⟩, hst, hprobe, hrep1, hG1, hpk1, hφ1'⟩ := hpre
  obtain ⟨-, h14, h15, hla, hlb, hrep, hφn, hφt, -, hacc, -, hφ1, -, hab⟩ := id hst
  have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  have hp1 : probeB x.fe x.e x.a.a x.a.b x.σ = .ok (none, x.σ) := by rw [probe_run, hprobe]
  have hok := P.ok hrep
  have hlg := hok.lg_le
  have hlen := hok.len
  have hwrap := hok.wrap
  have hset := ConLecheX86.Prove.Kept.PmGet.set_lt (P.pi x.x.kept) x.a.a x.a.b hlg
  have hj : 4 * (P.pi x.x.kept).set x.a.a x.a.b + 3 < (P.pi x.x.kept).ws.length := by
    rw [hlen]; unfold ConLecheX86.Prove.Kept.PairImg.n; omega
  have hr : (setAddr (P.pi x.x.kept) x.a.a x.a.b).toNat =
      (P.pi x.x.kept).base.toNat + 32 * (P.pi x.x.kept).set x.a.a x.a.b := by
    rw [setAddr, BitVec.toNat_add, ConLecheX86.Prove.Kept.PmGet.off_eq hlg]
    show ((P.pi x.x.kept).base.toNat + 32 * ((ConLecheX86.Prove.Store.HC *
      ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b).toNat / 2 ^ (64 - (P.pi x.x.kept).lg))) % 2 ^ 64 = _
    unfold ConLecheX86.Prove.Kept.PairImg.set
    rw [Nat.mod_eq_of_lt (by unfold ConLecheX86.Prove.Kept.PairImg.set at hj; omega)]
  xrun hk
  refine wpS_ent (SepProp.entails_refl _) (fcall V K (P := P) (φ1 := φ1) (F := FTop V x P R ra t (FMid t)) (X := ((t.regs.rsp.toBitVec - 40#64) ↦₆₄
      ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b) ∗
      ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ setAddr (P.pi x.x.kept) x.a.a x.a.b) ∗ FMid t ∗
      (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)) hst (by xtgt) (hbody f hbelow) (nc := 0)
    (⟨x.a.a, x.a.b, x.a.d⟩ : HHD) (by unfold cStackSlack; omega) hs hrep1 hG1 (by omega) (by omega)
    ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hab⟩ (by simp only [FTop]; xent) ?_)
  intro s2 v2 σ2 x2 φ2 hm2 hres2 hs2 hrep2 hG2 hX2 hφ2 hpk2
  have hb2 : bodyF x.e (K x.fe f x.e) x.fe x.a.d x.a.a x.a.b x.σ = .ok (v2, σ2) := hm2
  have hX2_pk := ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.refl _) hX2 hpk1 hpk2
  have hr2 : s2.regs.rax.toBitVec.toNat = v2.toNat := hres2
  have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hG2
  have hla2 : LiveE σ2.store x.a.a := hla.ext hX2
  have hlb2 : LiveE σ2.store x.a.b := hlb.ext hX2
  obtain ⟨-, -, -, halt2, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep2.1 hla2
  obtain ⟨-, -, -, hblt2, -⟩ := ConLecheX86.F2.Prove.F7.Infer.Entry.live_facts hrep2.1 hlb2
  have h14s : s2.regs.r14.toBitVec = x.S := by rw [hs2.2.1.2.2.2.2.1]; exact h14
  have h15s : s2.regs.r15.toBitVec = x.B := by rw [hs2.2.1.2.2.2.2.2]; exact h15
  have hB2 : RdOK s2.regs.r15.toBitVec (4 * x2.img.us.length) := by rw [h15s]; exact RdOK.of_wr hacc2.1.2.1
  have hSr : RdOK s2.regs.r14.toBitVec 4096 := by rw [h14s]; exact RdOK.of_wr hacc2.1.1
  have hok2 := P.ok hrep2
  obtain ⟨hgb, hgl⟩ := PW.geom hG2.2.2.2.2
  have hlg2 : (P.pi x2.kept).lg = (P.pi x.x.kept).lg := by
    have h1 := hok.len
    have h2 := hok2.len
    unfold ConLecheX86.Prove.Kept.PairImg.n at h1 h2
    have e : 2 ^ (P.pi x2.kept).lg = 2 ^ (P.pi x.x.kept).lg := by omega
    rcases Nat.lt_trichotomy (P.pi x2.kept).lg (P.pi x.x.kept).lg with hl | hl | hl
    · have hp : 2 ^ (P.pi x2.kept).lg < 2 ^ (P.pi x.x.kept).lg := by
        first | exact Nat.pow_lt_pow_of_lt (by decide) hl | exact Nat.pow_lt_pow_right (by decide) hl
      omega
    · exact hl
    · have hp : 2 ^ (P.pi x.x.kept).lg < 2 ^ (P.pi x2.kept).lg := by
        first | exact Nat.pow_lt_pow_of_lt (by decide) hl | exact Nat.pow_lt_pow_right (by decide) hl
      omega
  have hset2 : (P.pi x2.kept).set x.a.a x.a.b = (P.pi x.x.kept).set x.a.a x.a.b := by
    unfold ConLecheX86.Prove.Kept.PairImg.set; rw [hlg2]
  have hrr : (setAddr (P.pi x.x.kept) x.a.a x.a.b).toNat = (P.pi x2.kept).base.toNat + 32 * (P.pi x2.kept).set x.a.a x.a.b := by
    rw [hr, hgb, hset2]
  have hj2 : 4 * (P.pi x2.kept).set x.a.a x.a.b + 3 < (P.pi x2.kept).ws.length := by
    rw [hset2, hgl]; exact hj
  have hwrap2 := hok2.wrap
  have hP2 : WrOK (P.pi x2.kept).base (8 * (P.pi x2.kept).ws.length) := PW.wacc hacc2
  have hw32 : (P.pi x2.kept).base.toNat + 32 * (P.pi x2.kept).set x.a.a x.a.b + 32 < 2 ^ 64 := by omega
  have i0 : ((setAddr (P.pi x.x.kept) x.a.a x.a.b) - (P.pi x2.kept).base).toNat / 8 = 4 * (P.pi x2.kept).set x.a.a x.a.b := by
    rw [ConLecheX86.Prove.Kept.PmGet.idx0 hrr hw32]; omega
  have i8 : ((setAddr (P.pi x.x.kept) x.a.a x.a.b) + 8#64 - (P.pi x2.kept).base).toNat / 8 = 4 * (P.pi x2.kept).set x.a.a x.a.b + 1 := by
    rw [ConLecheX86.Prove.Kept.PmGet.idxc 8 (by decide) hrr hw32]; omega
  have i16 : ((setAddr (P.pi x.x.kept) x.a.a x.a.b) + 16#64 - (P.pi x2.kept).base).toNat / 8 = 4 * (P.pi x2.kept).set x.a.a x.a.b + 2 := by
    rw [ConLecheX86.Prove.Kept.PmGet.idxc 16 (by decide) hrr hw32]; omega
  have i24 : ((setAddr (P.pi x.x.kept) x.a.a x.a.b) + 24#64 - (P.pi x2.kept).base).toNat / 8 = 4 * (P.pi x2.kept).set x.a.a x.a.b + 3 := by
    rw [ConLecheX86.Prove.Kept.PmGet.idxc 24 (by decide) hrr hw32]; omega
  have hka := key_lo (b := x.a.b) ha32
  have hkb := key_hi ha32 hb32
  obtain ⟨hrd2, hwr2⟩ := fr_acc V hst hs2
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := fr_lits s2.regs.rsp.toBitVec
  simp only [CMem, FTop, FMid]
  rw [fr_top hs2, m1, m2, m3, m4, m5, m6, kcells_pair V P, ← h14s, ← h15s]
  simp only [KRestP, StoreCells2, ConLecheX86.Prove.Kept.PairCells]
  xrun hk
  · refine wpS_ent ?_ (put_go V K hk P hnp hpp hst (φ2 := φ2) (w := BitVec.setWidth 32 s2.regs.rax.toBitVec) (by exact hs2)
      (by rw [BitVec.toNat_setWidth, hr2]; cases v2 <;> rfl) hka hkb (zxB hr2) hrep2 hG2 hX2 (by omega) hX2_pk
      (fun σ3 hu3 => by rw [hKd]; exact memo_miss hab hp1 hb2 hu3))
    simp only [CMem, FTop, MidV]
    rw [fr_top hs2, m1, m2, m3, m4, m5, m6, kcells_pair V P, ← h14s, ← h15s]
    simp only [KRestP, StoreCells2, ConLecheX86.Prove.Kept.PairCells]
    xent
  · refine wpS_ent ?_ (put_go V K hk P hnp hpp hst (φ2 := φ2) (w := BitVec.setWidth 32 s2.regs.rax.toBitVec) (by exact hs2)
      (by rw [BitVec.toNat_setWidth, hr2]; cases v2 <;> rfl) hka hkb (zxB hr2) hrep2 hG2 hX2 (by omega) hX2_pk
      (fun σ3 hu3 => by rw [hKd]; exact memo_miss hab hp1 hb2 hu3))
    simp only [CMem, FTop, MidV]
    rw [fr_top hs2, m1, m2, m3, m4, m5, m6, kcells_pair V P, ← h14s, ← h15s]
    simp only [KRestP, StoreCells2, ConLecheX86.Prove.Kept.PairCells]
    xent
  · have hga : x2.img.us.getD x.a.a 0#32 &&& 1024#32 = 0#32 := by
      have h : x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32
          (ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b))).toNat 0#32 &&& 1024#32 = 0#32 := by
        assumption
      rwa [hka] at h
    have hgb : x2.img.us.getD x.a.b 0#32 &&& 1024#32 = 0#32 := by
      have h : x2.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32
          (ConLecheX86.Prove.Kept.PairImg.key x.a.a x.a.b >>> 32))).toNat 0#32 &&& 1024#32 = 0#32 := by
        assumption
      rwa [hkb] at h
    have hna : ConLecheX86.F2.Prove.Kept.nres x2.img.us x.a.a = false := by
      have h := ConLecheX86.F2.Prove.Kept.guard_eq x2.img.us x.a.a; rw [hga] at h; simpa using h
    have hnb : ConLecheX86.F2.Prove.Kept.nres x2.img.us x.a.b = false := by
      have h := ConLecheX86.F2.Prove.Kept.guard_eq x2.img.us x.a.b; rw [hgb] at h; simpa using h
    obtain ⟨k', σ3, hu3, hst3, hrep3, hkg, hpk, hrest⟩ := PW.put x.e x.a.a x.a.b v2 hrep2 hla2 hlb2 hna hnb
    have hval := val_lea x.e hr2
    xend
    refine fret V K hst (P := P) (M := FMid t) v2 σ3 { x2 with kept := k' } φ2 (SepProp.entails_refl _)
      (by show s2.regs.rsp.toBitVec + 48#64 = _; rw [hs2.1]; bv_omega) hs2.2.2.1 hs2.2.1 hs2.2.2.2
      (by rw [hKd]; exact memo_miss hab hp1 hb2 hu3) hr2 hrep3
      (hG2.trans ⟨(ConLecheX86.F2.Prove.F7.KGeom.refl x2).1, (ConLecheX86.F2.Prove.F7.KGeom.refl x2).2.1, rfl, rfl,
        hkg⟩)
      (by rw [hst3]; exact hX2) (by omega) (by rw [hst3]; exact hX2_pk) ?_
    rw [i0, i8, i16, i24, hval] at hm
    simp only [CMem, FTop, FMid]
    rw [fr_top hs2, m1, m2, m3, m4, m5, m6, kcells_pair V P, ← h14s, ← h15s]
    simp only [KRestP, StoreCells2, ConLecheX86.Prove.Kept.PairCells, hpk, hrest, ConLecheX86.Prove.Kept.PairImg.put,
      ConLecheX86.Prove.Kept.PairImg.word]
    xsep hm

end ConLecheX86.F2.Prove.F7.Defeq

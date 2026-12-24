import ConLecheX86.F2.Prove.F7.IotaRecBFacts

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRecB
open_if_ns ConLecheX86.Prove.F7.IotaRecB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.F2.Prove.F7

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

theorem c3_memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.F7.IotaRecB.c3_bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

theorem c3_region_words32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ cs : List (BitVec 32), ⌜cs.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a cs := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (SepProp.pure_intro rfl)
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega), c3_memRegion_four]
    intro hh hp
    obtain ⟨h1, h2, hd, hu, ⟨v, hv⟩, hr⟩ := hp
    obtain ⟨cs, hcs⟩ := ih (a + BitVec.ofNat 64 4) (by omega) h2 hr
    dsimp only at hcs hv
    rw [pure_sepConj] at hcs
    refine ⟨v :: cs, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hcs.1], ?_⟩
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact ⟨h1, h2, hd, hu, hv, hcs.2⟩

/-- `4 k` bytes are `k` u32 cells, the contents a list of length `k`. -/
theorem c3_region_cells (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ c : {cs : List (BitVec 32) // cs.length = k},
      ConLecheX86.Prove.Store.pointsToWords32 a c.1 :=
  SepProp.entails_trans (c3_region_words32 a k h) (Entails.sepExists_elim fun cs =>
    SepProp.pure_elim fun hcs => Entails.sepExists_right ⟨cs, hcs⟩ (SepProp.entails_refl _))

theorem c3_rnd16_ge (k : Nat) : 4 * k ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 k := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega

theorem c3_room {lo sp : BitVec 64} {k : Nat} (h1 : lo.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 k ≤ sp.toNat) :
    memRegion lo (sp.toNat - lo.toNat) ⊢ ∃∗ c : {cs : List (BitVec 32) // cs.length = k},
      memRegion lo ((sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k)).toNat - lo.toNat) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k)) c.1 ∗
          memRegion (sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k) + BitVec.ofNat 64 (4 * k)) (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k)) := by
  have hsp := sp.isLt
  have hr := c3_rnd16_ge k
  have e1 : (sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k)).toNat = sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below h1, sepConj_comm, e1,
    show ConLecheX86.Prove.F7.IotaRec.rnd16 k = 4 * k + (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) by omega,
    memRegion_split (sp - BitVec.ofNat 64 (4 * k + (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k))) (4 * k) (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) (by omega),
    show 4 * k + (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) = ConLecheX86.Prove.F7.IotaRec.rnd16 k by omega]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (c3_region_cells _ k (by omega)))) ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right]
  exact SepProp.entails_refl _

theorem c3_fire_len {ws : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH} (h : FireAt ws lim f fi) :
    (ConLecheX86.Prove.F7.IotaRecB.fireLvls fi).length < 2 ^ 32 := by
  cases fi with
  | plain => simp [ConLecheX86.Prove.F7.IotaRecB.fireLvls]
  | levels lvls => show lvls.length < 2 ^ 32; rw [← h.2.2.2.1]; exact fld_lt _ _ _
  | nested lvls pins => show lvls.length < 2 ^ 32; rw [← h.2.2.2.1]; exact fld_lt _ _ _

theorem c3_cmp_fire (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hp : g.rl.fire ≠ .plain) :
    (cmpM x.a.cv.lps g.usL g.cvj.lps g.rl.fire >>= AL W K n x g) = SR W K n x g (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire) 0 [] := by
  unfold AL SR
  cases h : g.rl.fire with
  | plain => exact absurd h hp
  | nested lvls pins => exact sub_start
  | levels lvls => exact sub_start

theorem c3_cmp_plain (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hp : g.rl.fire = .plain) :
    (cmpM x.a.cv.lps g.usL g.cvj.lps g.rl.fire >>= AL W K n x g) = LR W K n x g 0 [] := by
  rw [hp]; unfold AL LR; rw [cmp_plain]; exact lp_start

/-- The arena's words inside the knot's cells. -/
theorem kcells_arena (V : KView) {S B : BitVec 64} {x : KImg V} {P F : SepProp}
    (hP : P ⊢ KCells V S B x ∗ F) : P ⊢ X86WP.Heap.pointsToWords32 B x.img.us ∗ anyHeap := by
  have h0 : KCells V S B x ⊢ X86WP.Heap.pointsToWords32 B x.img.us ∗ anyHeap := by
    show (X86WP.Heap.pointsToWords32 B x.img.us ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc]
    exact ConLecheX86.Prove.F7.IotaRecB.any_here
  exact ConLecheX86.Prove.F7.IotaRecB.any_chain (SepProp.entails_trans hP ConLecheX86.Prove.F7.IotaRecB.any_here) h0

omit [XHost] in
theorem rd_unit8 {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)} {o : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hi : idx.toNat = o) (hb : o + 2 < us.length) :
    MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 8) .W32 (us.getD (o + 2) 0#32) :=
  MemRd.of_words32_ix (c := 8) rfl rfl (by omega) (by decide) h hb

/-- The memory of a run may be weakened. -/
theorem c3_wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (k : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => k m (Satisfies.mono h hm)

set_option maxHeartbeats 4000000 in
theorem r_case3 {k : Nat} (hk : XInfixAt code k) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.case3 g) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl, hr10⟩, hspm, hrun⟩ := hpre
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact haccx.1.1
  have henv : g.xc.env = x.x.env := hgeo.2.2.1
  have hEA : EnvAcc g.xc.env := henv ▸ haccx.2.2.1
  have hRA := hra.1
  have hRA0 := hra.1
  rw [← henv] at hRA
  obtain ⟨hlimA, hwA, hgA, hEw⟩ := area_split hRA hrep.2.2.1.1 hEA
  obtain ⟨-, -, -, -, hfa⟩ := hMB.2.1
  have hC1 := hMB.1
  rw [← henv] at hC1
  have hnl : NL g < 2 ^ 32 := by
    by_cases hp : g.rl.fire = .plain
    · obtain ⟨ws, lim, o, -, hok, -, -, -, -⟩ := crec_split hC1 hrep.2.2.1.1 hEA
      have h5 : u32At ws (fld (ws.getD (o + 1) 0) 32 32) 0 = g.cvj.lps.length := hok.2.2.1.2.1
      have h4 : NL g = g.cvj.lps.length := ConLecheX86.Prove.F7.IotaRecB.nl_plain hp
      rw [h4, ← h5]; unfold u32At; exact fld_lt _ _ _
    · rw [show NL g = (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire).length from ConLecheX86.Prove.F7.IotaRecB.nl_fire hp]; exact c3_fire_len hfa
  have hfz : fireOf x.a g = 0#64 ↔ g.rl.fire = .plain := by
    unfold fireOf
    constructor
    · intro h0
      refine Classical.byContradiction fun hp => ?_
      obtain ⟨hf0, hfl, -⟩ := ConLecheX86.Prove.F7.IotaRecB.fire_at hfa hp
      unfold ConLecheX86.Prove.F7.IotaRec.fireAddr at h0
      rw [if_neg (by omega)] at h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    · intro hp
      have hf : fld (g.aws.getD (g.rw + 1) 0) 32 32 = 0 := by rw [hp] at hfa; exact hfa
      unfold ConLecheX86.Prove.F7.IotaRec.fireAddr; rw [if_pos hf]
  have hrcx : (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64).toNat = ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by
    rw [ConLecheX86.Prove.F7.IotaRecB.mask16, BitVec.toNat_add, BitVec.toNat_mul, h12]
    simp only [BitVec.toNat_ofNat]
    unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have hr64 : ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) < 2 ^ 64 := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have hlbe : s.regs.rsp.toBitVec - (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) =
      g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)) := by
    rw [hsp]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]
  obtain ⟨-, hRo, hok, hks⟩ := hra
  have ho6 := hok.1
  obtain ⟨hln1, hln2, hln3, hln4, hln5, -, -⟩ := lsnode hrep.1 hus
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hwB : RdOK s.regs.r15.toBitVec (4 * g.xc.img.us.length) := by rw [hB']; exact (haccx.of_geom hgeo).1.2.1
  have hs0 : g.fr.getD 0 0#64 = x.a.R := hfe.1
  have hs1 : g.fr.getD 1 0#64 = x.a.base := hfe.2.1
  have hs2 : (g.fr.getD 2 0#64).toNat = x.a.us := hfe.2.2.1
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xstep 3
  have hf1n : ∀ i, i ≠ 17 → slot (g.fr.set 17 s.regs.r10.toBitVec) i = slot g.fr i := fun i h => slot_set_ne h
  have hg0 : (g.fr.set 17 s.regs.r10.toBitVec).getD 0 0#64 = x.a.base + BitVec.ofNat 64 (8 * g.ro) :=
    (hf1n 0 (by omega)).trans (hfe.1.trans hRo)
  have hg1 : (g.fr.set 17 s.regs.r10.toBitVec).getD 1 0#64 = x.a.base := (hf1n 1 (by omega)).trans hfe.2.1
  have hrdR : RdOK ((g.fr.set 17 s.regs.r10.toBitVec).getD 0 0#64 + BitVec.ofNat 64 12) 4 :=
    rdok_fld (c := 12) hwA hg0 (by omega) (by omega)
  refine wpS_rd (rd_fld (o := g.ro) (j := 1) (b := 4) (c := 12) (w := .W32)
    (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hg0 rfl (by decide) (by omega)) (fun hr1 => ?_)
  xstep 5
  generalize hF2 : List.set _ 25 _ = F2
  have hF2n : ∀ i, i ≠ 17 → i ≠ 25 → slot F2 i = slot g.fr i := fun i h1 h2 => by
    rw [← hF2, slot_set_ne h2, slot_set_ne h1]
  have hF2l : F2.length = 27 := by rw [← hF2, List.length_set, List.length_set]; exact hfr
  have hq17 : slot F2 17 = fireOf x.a g := by
    rw [← hF2, slot_set_ne (by omega), slot_set_eq (by omega)]; exact hr10
  have hq25 : slot F2 25 = x.a.base +
      BitVec.ofNat 64 (4 * (2 * fld (g.aws.getD (g.ro + 1) 0#64) 32 32 + 1)) := by
    rw [← hF2, slot_set_eq (by rw [List.length_set]; omega), hg1]
    have h32 := fld_lt (g.aws.getD (g.ro + 1) 0#64) 32 32
    show x.a.base + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (g.aws.getD (g.ro + 1) 0#64) 32 32)) * 8#64 + 4#64 = _
    rw [ConLecheX86.Prove.F7.IotaRecB.nc_zx _ h32]; bv_omega
  have hix : (F2.getD 2 0#64).toNat = x.a.us := (congrArg BitVec.toNat (hF2n 2 (by omega) (by omega))).trans hfe.2.2.1
  have hrdA : RdOK (s.regs.r15.toBitVec + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8) 4 := by
    refine RdOK.within hwB ?_
    have e : s.regs.r15.toBitVec + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8 - s.regs.r15.toBitVec =
        BitVec.ofNat 64 (4 * x.a.us + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hix]
      simp only [BitVec.toNat_ofNat]; omega
    rw [e, BitVec.toNat_ofNat]
    have := Nat.mod_le (4 * x.a.us + 8) (2 ^ 64)
    omega
  have harP := rd_unit8 (kcells_arena (ConLecheX86.F2.Prove.F7.KView.withEnv W) (S := x.S) (B := x.B) (x := g.xc)
    (P := s.regs.rbp.toBitVec ↦₆₄* F2 ∗ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗
      KnotWords x.S x.lim g.φc x.e ∗ ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
      memRegion x.lo (g.sp.toNat - x.lo.toNat) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
        (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ Saved t ra ∗ R)
    (by xent)) hix (by omega)
  have hnus : (BitVec.setWidth 64 (g.xc.img.us.getD (x.a.us + 2) 0#32)).toNat = x.a.cv.lps.length := by
    have e1 : (g.xc.img.us.getD (x.a.us + 2) 0#32).toNat = fld (u64At g.xc.img.us (x.a.us + 2)) 0 32 :=
      (fld_u64At_loU g.xc.img.us (x.a.us + 2)).symm
    rw [BitVec.toNat_setWidth, e1, hln5, ← husl]
    unfold ConLecheX86.Prove.Store.fld
    simp only [BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
    omega
  generalize g.xc.img.us.getD (x.a.us + 2) 0#32 = u26 at harP hnus
  have ea : x.B + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8 =
      s.regs.r15.toBitVec + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8 := by rw [hB']
  rw [ea] at harP
  refine wpS_rd harP (fun hr2 => ?_)
  xstep 6
  generalize hF3 : List.set F2 26 _ = F3
  have hF3n : ∀ i, i ≠ 26 → slot F3 i = slot F2 i := fun i h => by rw [← hF3, slot_set_ne h]
  have hF3l : F3.length = 27 := by rw [← hF3, List.length_set]; exact hF2l
  have hq17' : slot F3 17 = fireOf x.a g := (hF3n 17 (by omega)).trans hq17
  have hq25' := (hF3n 25 (by omega)).trans hq25
  have hq26' : (slot F3 26).toNat = x.a.cv.lps.length := by
    rw [← hF3, slot_set_eq (by omega)]; exact hnus
  have hfe3 : FrE x.a F3 := by
    unfold FrE at hfe ⊢
    rw [hF3n 0 (by omega), hF3n 1 (by omega), hF3n 2 (by omega), hF3n 3 (by omega), hF3n 5 (by omega),
      hF3n 6 (by omega), hF3n 7 (by omega), hF3n 24 (by omega), hF2n 0 (by omega) (by omega),
      hF2n 1 (by omega) (by omega), hF2n 2 (by omega) (by omega), hF2n 3 (by omega) (by omega),
      hF2n 5 (by omega) (by omega), hF2n 6 (by omega) (by omega), hF2n 7 (by omega) (by omega),
      hF2n 24 (by omega) (by omega)]
    exact hfe
  have hra' : RecA x.a x.x.env g := ⟨hRA0, hRo, hok, hks⟩
  clear hr1 hr2 harP
  refine c3_wpS_ent (P' := InMem W x R ra t { g with fr := F3.set 19 s.regs.r12.toBitVec } (ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    (by simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]; rw [← hbp]; xent) ?_
  unfold InMem
  by_cases hroom : x.lim.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) ≤ g.sp.toNat
  · have hlbn : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat = g.sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by
      have := g.sp.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfr' : ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))).length = 27 := by
      simp [hF3l]
    have hFrE' : FrE x.a
        ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) :=
      FrE_set (by omega) (by omega) (FrE_set (by omega) (by omega) hfe3)
    have hFrB' : FrF x.a x.x.img x.x.env
        { g with fr := (F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))) } :=
      ⟨FrB_set (fun i h1 h2 => by
          rw [slot_set_ne (by omega), slot_set_ne (by omega), hF3n i (by omega), hF2n i (by omega) (by omega)]) hFrB,
        by show slot ((F3.set 19 _).set 18 _) 17 = fireOf x.a g
           rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq17',
        ⟨_, by show slot ((F3.set 19 _).set 18 _) 25 = _
               rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq25', hks _⟩,
        by show (slot ((F3.set 19 _).set 18 _) 26).toNat = _
           rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq26'⟩
    have h18' : slot ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) 18 =
        g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)) := slot_set_eq (by simp [hF3l])
    have h19' : (slot ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) 19).toNat =
        NL g := by
      rw [slot_set_ne (by omega), slot_set_eq (by omega)]; exact h12
    have hs17 : slot ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) 17 =
        fireOf x.a g := by
      rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq17'
    have hal' : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat % 16 = 0 := by rw [hlbn]; unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have hlo' : x.lo.toNat ≤ (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat := by
      rw [hlbn]; unfold cStackSlack at hslack; omega
    have hsf' : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat ≤ (fb t).toNat := by rw [hlbn]; omega
    have hlim' : x.lim.toNat ≤ (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat := by rw [hlbn]; omega
    have hlbm' : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) = g.mb.toNat := by
      rw [hlbn, ← hspm]; omega
    refine ConLecheX86.Prove.F7.IotaRecB.c3_wpS_split (c3_room (sp := g.sp) (k := NL g) (by unfold cStackSlack at hslack; omega)) (fun ⟨cs, hcs⟩ => ?_)
    simp only [Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
    have E0 := fun (_ : Unit) => (⟨hroom, hlbn, hal', hlo', hsf', hlim', hlbm', hslack, hlimt, hrcx, hr64, hnl, hnus,
        hix, hfbn, hspm, hlim, h12, hq26', h19', hs2, hlo, hsf, hal, ho6, hln1, hln2, hln3, hln4, hln5, hgA, hcs⟩ :
        _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
        ∧ _ ∧ _ ∧ _ ∧ _)
    clear hroom hlbn hal' hlo' hsf' hlim' hlbm' hslack hlimt hrcx hr64 hnl hnus hix hfbn hspm hlim h12 hq26' h19' hs2
      hlo hsf hal ho6 hln1 hln2 hln3 hln4 hln5 hgA hcs
    xrun hk
    all_goals obtain ⟨hroom, hlbn, hal', hlo', hsf', hlim', hlbm', hslack, hlimt, hrcx, hr64, hnl, hnus,
                hix, hfbn, hspm, hlim, h12, hq26', h19', hs2, hlo, hsf, hal, ho6, hln1, hln2, hln3, hln4, hln5, hgA,
                hcs⟩ := E0 ()
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    ·
      rename_i hne
      rw [hlbe] at hne ⊢
      have hpl : g.rl.fire ≠ .plain := by
        intro hp
        apply absurd hne
        have e : ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))).getD 17 0#64
            = 0#64 := (hs17.trans (hfz.mpr hp))
        rw [e]; decide
      xcut (.cp { g with fr := (F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))), sp := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lb := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lvs := cs } 0)
      · refine ⟨⟨⟨hT, hbp, rfl, h14, h15, hdf, hkept, hal', hlo', hsf', hrep, hgeo, hext, hφ, hext_pk, hfr', hFrE', hra'⟩,
          hFrB', hMB, hMB2, hlim', h12, hmn, hK, hus, husl⟩, ⟨rfl, h18', h19', hcs, hlbm'⟩, hpl, rfl, Nat.zero_le _,
          trivial, by first | rfl | simp [hs], ?_⟩
        rw [hrun, c3_cmp_fire W K n x g hpl] <;> rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hcs]
        rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
        xsep hm
    ·
      rename_i hz
      rw [hlbe] at hz ⊢
      have hp : g.rl.fire = .plain := hfz.mp (hs17.symm.trans hz)
      xcut (.lp { g with fr := (F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))), sp := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lb := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lvs := cs } 0)
      · refine ⟨⟨⟨hT, hbp, rfl, h14, h15, hdf, hkept, hal', hlo', hsf', hrep, hgeo, hext, hφ, hext_pk, hfr', hFrE', hra'⟩,
          hFrB', hMB, hMB2, hlim', h12, hmn, hK, hus, husl⟩, ⟨rfl, h18', h19', hcs, hlbm'⟩, hp, Nat.zero_le _,
          trivial, fun v hv => by simp [hs] at hv, ?_⟩
        rw [hrun, c3_cmp_plain W K n x g hp] <;> rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hcs]
        rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
        xsep hm
  · simp only [Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
    xrun hk
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    all_goals
      exfalso
      rename_i _ _ hu2 _ _ _
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hu2
      rw [hrcx, BitVec.toNat_sub, hsp] at hu2
      have := g.sp.isLt
      omega

/-- The call arguments of a callee in the knot form at the cut's image, state and fuel. -/
abbrev nc_re {V : KView} {α β : Type} (y : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := y.S, B := y.B, fe := y.fe, x := xi, σ := σ, φ := φ, e := y.e, lo := y.lo, lim := y.lim, a := a }

omit [XHost] in
theorem nc_isK_true {fr : List (BitVec 64)} {b : Bool} (h : (slot fr 24).toNat = b.toNat)
    (hne : (fr.getD 24 0#64 == 0#64) = false) : b = true := by
  cases b with
  | true => rfl
  | false =>
    exfalso
    have h0 : fr.getD 24 0#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa [slot] using h)
    rw [h0] at hne; simp at hne

omit [XHost] in
theorem nc_isK_false {fr : List (BitVec 64)} {b : Bool} (h : (slot fr 24).toNat = b.toNat)
    (hz : fr.getD 24 0#64 = 0#64) : b = false := by
  cases b with
  | false => rfl
  | true =>
    exfalso
    have : (fr.getD 24 0#64).toNat = 1 := by simpa [slot] using h
    rw [hz] at this; simp at this

/-- **Where a found CREC lies** (`crec_split` with the base above 0). -/
theorem nc_crec {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ 0 < base.toNat ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, hr.rb_geom.1, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)

omit [XHost] in
theorem nc_noCert {fe : EnvV} {induct : Handle} {m : Nat} {σ : RState} {c : CInfoH}
    (hfc : fe.findV σ.store induct = some c) : iotaNoCertH fe false induct m σ = .ok (ConLecheX86.Prove.F7.IotaRecB.nc_val c m, σ) := by
  rw [noCert_notK, hfc]; cases c <;> rfl

omit [XHost] in
/-- `testl $131072` on the low half of a CREC's first word tests bit 17 (the never-zero bit). -/
theorem nc_bit17 (w : BitVec 64) : (BitVec.ofNat 32 (fld w 0 32) &&& 131072#32 = 0#32) ↔ fld w 17 1 = 0 := by
  unfold ConLecheX86.Prove.Store.fld
  have hb : (w.toNat / 2 ^ 0 % 2 ^ 32).testBit 17 = decide (w.toNat / 2 ^ 17 % 2 = 1) := by
    rw [Nat.pow_zero, Nat.div_one, Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq]; simp
  have key : (BitVec.ofNat 32 (w.toNat / 2 ^ 0 % 2 ^ 32) &&& 131072#32).toNat =
      w.toNat / 2 ^ 0 % 2 ^ 32 &&& 2 ^ 17 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_mod] <;> rfl
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    rw [key] at h2
    have h3 := congrArg (fun z => z.testBit 17) h2
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, BitVec.toNat_ofNat] at h3
    rw [hb] at h3
    simp at h3
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [key]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
    by_cases hi : 17 = i
    · subst hi; rw [hb]; simp; omega
    · simp [hi]

omit [XHost] in
/-- The never-zero bit clear: the certificate does not hold by the stored facts. -/
theorem nc_bit_zero {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hok : CRecOK ws lim o c)
    (h : BitVec.ofNat 32 (fld (ws.getD o 0#64) 0 32) &&& 131072#32 = 0#32) (m : Nat) : ConLecheX86.Prove.F7.IotaRecB.nc_val c m = false := by
  have h17 := (nc_bit17 _).1 h
  cases c with
  | indInfo cvT caps =>
    have hb : fld (ws.getD o 0#64) 17 1 = caps.neverZero.toNat := hok.2.2.2.2.2.2.1
    rw [h17] at hb
    have : caps.neverZero = false := by
      cases hz : caps.neverZero with
      | false => rfl
      | true => rw [hz] at hb; exact absurd hb (by decide)
    simp only [ConLecheX86.Prove.F7.IotaRecB.nc_val, this, Bool.false_and]
  | _ => rfl

omit [XHost] in
theorem nc_bit_one {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {caps : IndCapsH}
    (hok : CRecOK ws lim o (.indInfo cv caps))
    (h : (BitVec.ofNat 32 (fld (ws.getD o 0#64) 0 32) &&& 131072#32 == 0#32) = false) : caps.neverZero = true := by
  have hne : ¬ (BitVec.ofNat 32 (fld (ws.getD o 0#64) 0 32) &&& 131072#32 = 0#32) := by simpa using h
  rw [nc_bit17] at hne
  have hb : fld (ws.getD o 0#64) 17 1 = caps.neverZero.toNat := hok.2.2.2.2.2.2.1
  cases hz : caps.neverZero
  · rw [hz] at hb; exact absurd hb hne
  · rfl

set_option maxHeartbeats 4000000 in
theorem r_nocert {k : Nat} (hk : XInfixAt code k)
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hD : ∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.nocert g) := by
  xenter hk
  obtain ⟨hIn, hFrB, hMB, hMB2, hMN, hspm, hlim, h12, hr10, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have h24 : (slot g.fr 24).toNat = x.a.isK.toNat := hfe.2.2.2.2.2.2.2
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk stops ["iota_rec__ok"]
  case ht =>
    rename_i hne
    have hK := nc_isK_true h24 hne
    refine exit_runs (fun m hm => runs_trans (hD g _ ⟨hIn0, hFrB, hMB, hMB2, hMN, by rw [hspm]; exact Nat.le_refl _, by exact hlim,
      ?_, ?_⟩) (fun st h => Runs.done (Or.inl h)))
    · rw [hrun]; unfold RB RD; rw [hK]; exact restB_K
    · show m ⊨ _
      simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [show g.mb.toNat - g.sp.toNat = 0 by rw [hspm]; simp, memRegion_zero, emp_sepConj, ← hbp]
      xsep hm
  case h.hf.h =>
    rename_i hz
    have hK := nc_isK_false h24 hz
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    have hER : EnvRep g.σc.store x.fe g.xc.img g.xc.env := hrep.2.2.1.1
    have hEA : EnvAcc g.xc.env := henv ▸ haccx.2.2.1
    have hCR : CRecAt g.xc.env (.ctorInfo g.cvj g.cnP g.nF g.induct) g.Cj g.baseJ := henv ▸ hMB.1
    obtain ⟨wsj, limj, oj, hCj, hokj, hlimj, hwj, hgj, hEj⟩ := crec_split hCR hER hEA
    have h9 : g.fr.getD 9 0#64 = g.Cj := hFrB.2.1
    have hea : g.fr.getD 9 0#64 + 20#64 = g.baseJ + BitVec.ofNat 64 (8 * oj) + BitVec.ofNat 64 (4 * 5) := by
      rw [h9, hCj] <;> bv_omega
    have ho6 := hokj.1
    have hrd : RdOK (g.fr.getD 9 0#64 + 20#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwj hea (by omega) (by omega)
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEj _)) (by omega) hea)
      (fun hr => ?_)
    xrun hk
    obtain ⟨_, _, ⟨⟨-, -, -, -, -, hφt, -, -⟩, -⟩, -, -⟩ := id hT
    have hlsl : x.σ.store.lsLen? x.a.us = some x.a.cv.lps.length := hregs.2.2.2.2.2.2.2.1
    unfold Store.lsLen? at hlsl
    obtain ⟨L, hL, hLl⟩ := Option.map_eq_some_iff.mp hlsl
    have hLc : g.σc.store.viewLs? x.a.us = some L := hext.viewLs? hL
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; exact hal
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) (by unfold cStackSlack at hslack; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
        s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack; omega] at h1
    have hφ' : g.φc < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hσ1 : g.σ₁.store.Ext g.σc.store := hMB.2.2.2.2.2.2.2.2.2.2.1
    have hnm : IsName g.σc.store g.induct := ConLecheX86.Prove.F7.IotaRec.isName_ext hσ1 hMN.2.1
    have hind : fld (wsj.getD (oj + 2) 0) 32 32 = g.induct := hokj.2.2.2.2.2.1
    refine wpS_callEnvFind W (by xtgt) hf (nc_re x g.xc g.σc g.φc ()) g.xc g.σc g.φc (BufCells x.a.buf x.a.vs) g.induct
      (F := (BufCells g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
          (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
      ?hmem ?h14 ?h15 ?hrdi hnm hrep hφ' (haccx.of_geom hgeo) harea' ?hlo8 hal0 hdf ?hret ?hend
    case hmem =>
      simp only [KAt, BufCells]
      rw [hsp]
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact h14t
    case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact h15t
    case hrdi =>
      show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At wsj oj 5))).toNat = g.induct
      rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 (show u32At wsj oj 5 < 2 ^ 32 from fld_lt _ _ _)]
      exact hind
    case hlo8 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; unfold cStackSlack at hslack; omega
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s2 φ2 hφ2 hans _ _ hk10 _
      have hC3 : ∀ (s' : MachineData), s'.regs.rbp = s.regs.rbp → s'.regs.rsp = s.regs.rsp →
          s'.regs.r12 = s.regs.r12 → s'.regs.r10 = s.regs.r10 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
          s'.df = false → Kept t s' → iotaNoCertH x.fe false g.induct (NL g) g.σc = .ok (false, g.σc) →
          ExitS (fun a s'' => Runs a s'' ((cutsB W K n x R ra t).Tgt (Post W K n x R ra t) (2 ^ 70)))
            (Kraken.Labels.label! "iota_rec__case3") s'
            (SepProp.Satisfies (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim φ2 x.e ∗
              BufCells x.a.buf x.a.vs ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
              ((BufCells g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
                (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R))) := by
        intro s' e1 e2 e3 e10 e4 e5 e6 e7 hno
        refine exit_cut (C := cutsB W K n x R ra t) (post := Post W K n x R ra t)
          (BCut.case3 { g with φc := φ2, usL := L }) rfl (fun m hm => ⟨⟨⟨⟨hT, ?_, ?_, ?_, ?_, e6, e7, hal,
          hlo, hsf, hrep, hgeo, hext, by show φ2 ≤ x.φ; omega, hext_pk, hfr, hfe, hra⟩, hFrB, hMB, hMB2, hlim, ?_, hMN, hK,
          hLc, hLl, by rw [e10]; exact hr10⟩, hspm, ?_⟩, ?_, ?_⟩)
        · show s'.regs.rbp.toBitVec = fb t; rw [e1]; exact hbp
        · show s'.regs.rsp.toBitVec = g.sp; rw [e2]; exact hsp
        · show s'.regs.r14 = t.regs.r14; rw [e4]; exact h14
        · show s'.regs.r15 = t.regs.r15; rw [e5]; exact h15
        · show s'.regs.r12.toBitVec.toNat = NL g; rw [e3]; exact h12
        · rw [hrun]; unfold RB AL; rw [hK]; exact restB_case3 hno hLc
        · show m ⊨ _
          simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
          simp only [BufCells] at hm
          rw [hsp, hbp] at hm
          xsep hm
        · show 2 ^ 69 < 2 ^ 70; omega
      have hOK : ∀ (s' : MachineData), s'.regs.rbp = s.regs.rbp → s'.regs.rsp = s.regs.rsp →
          s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
          Kept t s' → theRun W K n x x.σ = RD W x g g.σc →
          ExitS (fun a s'' => Runs a s'' ((cutsB W K n x R ra t).Tgt (Post W K n x R ra t) (2 ^ 70)))
            (Kraken.Labels.label! "iota_rec__ok") s'
            (SepProp.Satisfies (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim φ2 x.e ∗
              BufCells x.a.buf x.a.vs ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
              ((BufCells g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
                (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R))) := by
        intro s' e1 e2 e4 e5 e6 e7 hrd
        refine exit_runs (fun m hm => runs_trans (hD { g with φc := φ2 } _ ⟨⟨hT, ?_, ?_, ?_, ?_, e6, e7, hal,
          hlo, hsf, hrep, hgeo, hext, by show φ2 ≤ x.φ; omega, hext_pk, hfr, hfe, hra⟩, hFrB, hMB, hMB2, hMN,
          by rw [hspm]; exact Nat.le_refl _, hlim, hrd, ?_⟩) (fun st h => Runs.done (Or.inl h)))
        · show s'.regs.rbp.toBitVec = fb t; rw [e1]; exact hbp
        · show s'.regs.rsp.toBitVec = g.sp; rw [e2]; exact hsp
        · show s'.regs.r14 = t.regs.r14; rw [e4]; exact h14
        · show s'.regs.r15 = t.regs.r15; rw [e5]; exact h15
        · show m ⊨ _
          simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
          rw [show g.mb.toNat - g.sp.toNat = 0 by rw [hspm]; simp, memRegion_zero, emp_sepConj]
          simp only [BufCells] at hm
          rw [hsp, hbp] at hm
          xsep hm
      simp only [KAt, BufCells]
      cases hfc : x.fe.findV g.σc.store g.induct with
      | none =>
        simp only [FindAns, hfc] at hans
        have hax0 : s2.regs.rax.toBitVec = 0#64 := hans.1
        xrun hk
        exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [noCert_notK, hfc])
      | some c =>
        simp only [FindAns, hfc] at hans
        have hans' : CRecAt g.xc.env c s2.regs.rax.toBitVec s2.regs.rdx.toBitVec := hans
        obtain ⟨ws, lim, o, hRo, hok, hlimw, hww, hb0, hbg, hEw⟩ := nc_crec hans' hER hEA
        have ho6' := hok.1
        have hax0 : s2.regs.rax.toBitVec ≠ 0#64 := by
          rw [hRo]; intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        xrun hk
        have hrd1 : RdOK s2.regs.rax.toBitVec 1 := rdok_fld0 hww hRo (by omega) (by omega)
        have hrd4 : RdOK s2.regs.rax.toBitVec 4 := rdok_fld0 hww hRo (by omega) (by omega)
        have hrd12 : RdOK (s2.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 := rdok_fld (c := 12) hww hRo (by omega) (by omega)
        refine wpS_rd (rd_fld0 (w := .W8) (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hRo
          (by omega) (by decide)) (fun hr8 => ?_)
        refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hRo
          (by omega) (by decide)) (fun hr32 => ?_)
        refine wpS_rd (rd_fld (o := o) (j := 1) (b := 4) (c := 12) (w := .W32)
          (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hRo rfl (by decide) (by omega))
          (fun hr12 => ?_)
        xrun hk
        · rename_i hkn
          exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [nc_noCert hfc, ConLecheX86.Prove.F7.IotaRecB.nc_kind_ne hok hkn])
        · rename_i hk4 _ hb0'
          exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [nc_noCert hfc, nc_bit_zero hok hb0'])
        · rename_i hk4 _ hb1
          obtain ⟨cvT, caps, rfl⟩ := ConLecheX86.Prove.F7.IotaRecB.nc_kind_eq hok hk4
          have hnz := nc_bit_one hok hb1
          have hlst : ListAt ws lim (fld (ws.getD (o + 1) 0) 32 32) cvT.lps := hok.2.2.1
          have hp32 := fld_lt (ws.getD (o + 1) 0#64) 32 32
          have hlw : fld (ws.getD (o + 1) 0#64) 32 32 + listWords cvT.lps.length ≤ lim := hlst.1
          unfold listWords at hlw
          have hcnt : u32At ws (fld (ws.getD (o + 1) 0#64) 32 32) 0 = cvT.lps.length := hlst.2.1
          have hu32 : u32At ws (fld (ws.getD (o + 1) 0#64) 32 32) 0 < 2 ^ 32 := fld_lt _ _ _
          have he : s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws.getD (o + 1) 0#64) 32 32)) *
              8#64 = s2.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0#64) 32 32) +
                BitVec.ofNat 64 (4 * 0) := by
            rw [ConLecheX86.Prove.F7.IotaRecB.nc_zx _ hp32]; bv_omega
          have hrdc : RdOK (s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws.getD (o + 1) 0#64) 32 32)) *
              8#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hww he (by omega) (by omega)
          refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) (by omega) he)
            (fun hrc => ?_)
          xrun hk stops ["iota_rec__ok"]
          · rename_i heq
            have hn : cvT.lps.length = NL g := by
              have := congrArg BitVec.toNat heq
              rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hu32, hcnt] at this
              rw [this]; exact h12
            exact hOK _ rfl rfl rfl rfl rfl hkept (by rw [hrun]; unfold RB RD; rw [hK]; exact restB_found hfc hnz hn)
          · rename_i hne
            have hn : cvT.lps.length ≠ NL g := by
              intro hn
              have : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At ws (fld (ws.getD (o + 1) 0#64) 32 32) 0)) =
                  s.regs.r12.toBitVec := by
                apply BitVec.eq_of_toNat_eq; rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hu32, hcnt, hn, h12]
              rw [this] at hne; simp at hne
            exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [nc_noCert hfc]; simp [ConLecheX86.Prove.F7.IotaRecB.nc_val, hn])

end Cuts

end ConLecheX86.F2.Prove.F7.IotaRecB

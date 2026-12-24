import ConLecheX86.Hand.Prove.F7.LazyArms441
import ConLecheX86.Hand.Prove.F7.LazyLoopOff
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.Hand.Prove.F7.OffPlain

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

section LoopRegions

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH) (UW : ConLecheX86.F2.Prove.F7.Loop.UnfoldM)

set_option maxHeartbeats 4000000 in
/-- **The entry**: the guard, the three pushes and the 80 bytes of slots, the arguments kept in `rbx`, `rbp`,
`r12`; the loop starts at the entry's pair, state, image and fuel. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) {n : Nat} (x : KArgs V HHD) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hla, hlb⟩, hz0, hz8⟩, hrep, hφn, hφt, hlim, -⟩, hφl⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := X86WP.RdOK.of_wr (hSw.sub 56 8 (by lia))
  simp only [knotWords_unf] at hmem ⊢
  rw [← h14] at hmem ⊢
  xrun hk
  case ht =>
    xend
    exact lazyLC.out_end V K UW Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h104 : x.lo.toNat + 104 ≤ s.regs.rsp.toBitVec.toNat := by rw [slack_val] at hlim; lia
    rw [memRegion_split_below (n := 104) h104] at hmem ⊢
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    have hr104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xcut (.iter ⟨x.a.a, x.a.b, x.σ, x.x, x.φ, defeqLoopFuel, s.regs.rcx.toBitVec, s.regs.r8.toBitVec⟩)
    · refine ⟨⟨?_, ?_, hdi, hsi, hdx, h13, h14', h15', hdf, hkept, h14' ▸ h14, h15' ▸ h15, hφn, hφt, hlim,
        hsp ▸ hge, hsp ▸ harea, hacc, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hla, hlb,
        ?_⟩, rfl, hz0, hz8⟩
      · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 104#64 + 104#64
        rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0
        rw [hr104]; lia
      · show x.φ + 1 ≤ defeqLoopFuel
        rw [defeqLoopFuel_eq]; exact hφl
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, knotWords_unf]
      have e1 : s.regs.rsp.toBitVec - 104#64 + 104#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e2 : s.regs.rsp.toBitVec - 104#64 + 96#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e3 : s.regs.rsp.toBitVec - 104#64 + 88#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e4 : s.regs.rsp.toBitVec - 104#64 + 80#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e5 : s.regs.rsp.toBitVec - 104#64 + 8#64 = s.regs.rsp.toBitVec - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      have e6 : s.regs.rsp.toBitVec - 104#64 + 16#64 = s.regs.rsp.toBitVec - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      show m ⊨ ((s.regs.rsp.toBitVec - 104#64 + 104#64) ↦₆₄ _) ∗ ((s.regs.rsp.toBitVec - 104#64 + 96#64) ↦₆₄ _) ∗
        ((s.regs.rsp.toBitVec - 104#64 + 88#64) ↦₆₄ _) ∗ ((s.regs.rsp.toBitVec - 104#64 + 80#64) ↦₆₄ _) ∗
        ((s.regs.rsp.toBitVec - 104#64) ↦₆₄ _) ∗ ((s.regs.rsp.toBitVec - 104#64 + 8#64) ↦₆₄ _) ∗
        memRegion (s.regs.rsp.toBitVec - 104#64 + 16#64) 64 ∗
        ((_ ∗ _ ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat)) ∗ R)
      rw [e1, e2, e3, e4, e5, e6, hr104, ← h14, ← hbx, ← hbp, ← h12]
      xsep hm
    · show 2 ^ 36 * (3 * x.φ) < 2 ^ 128
      rw [fuelTop_val] at hφt; lia

set_option maxHeartbeats 64000000 in
theorem r_iter {k : Nat} (hk : XInfixAt code k) {nu n : Nat} (hc : Callees V K UW nu n)
    (hSl : ConLecheX86.F2.Prove.F7.Arm.HSlots V) (x : KArgs V HHD) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : G V) :
    (cuts V K UW n x R ra t).Region ((lazyLC V K UW n).Outcome 0 x R ra t) (.iter g) := by
  xenter hk
  obtain ⟨⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge, harea, hacc, hrep, hgeo,
    hext, hφx, hext_pk, hla, hlb, hφm⟩, hfull, hslw⟩ := hpre
  have hLR : LoopRegs V n x t g s := ⟨hsp, hal, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, hφn, hφt, hlim, hge,
    harea, hacc, hrep, hgeo, hext, hφx, hext_pk, hla, hlb, hφm⟩
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact hacc.1.1
  have hr64 : X86WP.RdOK (s.regs.r14.toBitVec + 64#64) 8 := X86WP.RdOK.of_wr (hSw.sub 64 8 (by lia))
  have hw64 : X86WP.WrOK (s.regs.r14.toBitVec + 64#64) 8 := hSw.sub 64 8 (by lia)
  have hsl : cStackSlack = 331776 := rfl
  have hA2 := harea.2.1
  have hst : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    lia
  have hr1240 : X86WP.RdOK (s.regs.r14.toBitVec + 1240#64) 8 := X86WP.RdOK.of_wr (hSw.sub 1240 8 (by lia))
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hacc0 : KAcc V x.S x.B g.xi := hacc.of_geom hgeo
  have hsr : X86WP.RdOK s.regs.rsp.toBitVec 112 := by
    have := (harea.guard (slack := 104) (by lia)).1
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have ha32 : g.a < 2 ^ 32 := hla.lt32 hrep.1.wf
  have hb32 : g.b < 2 ^ 32 := hlb.lt32 hrep.1.wf
  obtain ⟨⟨-, hwB0, -, -, -⟩, -, -, hrH0, -⟩ := id hacc0
  have hBr0 : X86WP.RdOK s.regs.r15.toBitVec (4 * g.xi.img.us.length) := hB' ▸ hwB0
  obtain ⟨hhl, hz70, hs71⟩ := hSl x.fe g.σ.store g.xi.img g.xi.hs hrep.1 hrep.2.2.2.1
  have hr70 : X86WP.RdOK (s.regs.r14.toBitVec + 8472#64) 4 := by
    have e : x.S + 8472#64 = x.S + 8192#64 + BitVec.ofNat 64 280 := by rw [BitVec.add_assoc]; rfl
    rw [hS', e]; exact hrH0.sub 280 4 (by lia)
  have hr71 : X86WP.RdOK (s.regs.r14.toBitVec + 8476#64) 4 := by
    have e : x.S + 8476#64 = x.S + 8192#64 + BitVec.ofNat 64 284 := by rw [BitVec.add_assoc]; rfl
    rw [hS', e]; exact hrH0.sub 284 4 (by lia)
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hva
  have hspb := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hvb
  have hbwa : s.regs.rbx.toBitVec.toNat < g.xi.img.us.length := by rw [hbx]; lia
  have hbwb : s.regs.rbp.toBitVec.toNat < g.xi.img.us.length := by rw [hbp]; lia
  have hja : s.regs.rbx.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hbx]; lia
  have hjb : s.regs.rbp.toBitVec.toNat + 2 < g.xi.img.us.length := by rw [hbp]; lia
  have htA' : BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbx.toBitVec.toNat 0#32) =
      BitVec.ofNat 8 (tagOf (.e va)) := hbx ▸ ConLecheX86.F2.Prove.F7.Step.tag8 hrep.1.arena hva
  have htB' : BitVec.setWidth 8 (g.xi.img.us.getD s.regs.rbp.toBitVec.toNat 0#32) =
      BitVec.ofNat 8 (tagOf (.e vb)) := hbp ▸ ConLecheX86.F2.Prove.F7.Step.tag8 hrep.1.arena hvb
  have hca := ConLecheX86.F2.Prove.F7.Offset.hcmp hbx ha32
  have hcb := ConLecheX86.F2.Prove.F7.Offset.hcmp hbp hb32
  have hwf := hrep.1.wf
  have hwf2 := hrep.1.wf2
  have har := hrep.1.arena
  have hp : PayloadOK2 g.σ.store g.xi.img.us := V.payload hrep.2.1
  have hfvA := hasFV_bit hrep.1.arena hva
  have hfvB := hasFV_bit hrep.1.arena hvb
  simp only [LoopMem, knotWords_unf, kCells_unf, storeCells_unf] at hmem ⊢
  rw [← hS', ← hB'] at hmem
  rw [← hS'] at ⊢
  try rw [← hB'] at ⊢
  xrun hk stops ["lazy_delta__off"]
  case ht =>
    xend
    have h0 := any_frame hm
    refine lazyLC.out_end V K UW Exit.GiveUp.exhausted h14 h15 hdf hkept ?_
    repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0)
  all_goals (
    have hφ1 : 1 ≤ g.φ := by
      have hlt : g.φ < 2 ^ 64 := by rw [fuelTop_val] at hφt; lia
      have hfl : (BitVec.ofNat 64 g.φ).ult 1#64 = false := by assumption
      simp only [BitVec.ult_eq_decide, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlt] at hfl
      lia
    obtain ⟨m', hm'⟩ : ∃ m', g.m = m' + 1 := ⟨g.m - 1, by lia⟩
    have hfu : BitVec.ofNat 64 g.φ - 1#64 = BitVec.ofNat 64 (g.φ - 1) := by
      have hlt : g.φ < 2 ^ 64 := by rw [fuelTop_val] at hφt; lia
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
  all_goals try (
    intro m1 hm1
    refine off_runs V K UW hk hc x R ra t ⟨g.a, g.b, g.σ, g.xi, g.φ - 1, m', g.w0, g.w8⟩ ?_ (hm' ▸ hfull) hslw
      (by show 2 ^ 36 * (3 * (g.φ - 1) + 2) + 3 < 2 ^ 36 * (3 * g.φ); lia) m1 ?_
    · exact loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl hdf hkept hrep (KGeom.refl _)
        (Store.Ext.refl _) (by lia) (fun _ _ _ => rfl) hla hlb (by lia)
    · simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
      rw [← hS', ← hB', ← hfu]
      xsep hm1)
  all_goals try (
    have hnf : foldB x.e g.σ g.a g.b = false := by
      rw [foldB, tower_eq (e := x.e) (by assumption), Bool.false_or, hfvA, hfvB, ← fv_test32, ← hbx, ← hbp]
      assumption
    try (simp only [htA', htB', hca, hcb, beq_eq_false_iff_ne, ne_eq,
      ConLecheX86.F2.Prove.F7.Step.tag8_eq_iff _ _ (by decide : 9 < 32),
      ConLecheX86.F2.Prove.F7.Step.tag8_eq_iff _ _ (by decide : 5 < 32)] at *)
    have hq := ConLecheX86.Hand.Prove.F7.OffPlain.off_plain (k := K x.fe n x.e) (d := x.a.d)
      (z := (g.xi.hs.getD 70 0#32).toNat) (g := (g.xi.hs.getD 71 0#32).toNat) hwf har hp hz70 hs71 hva hvb
      (by
        first
        | exact Or.inr ⟨by lia, by lia, by lia⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := va) (by lia)
           subst hfy
           have hfw : g.xi.img.us.getD (g.a + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.a + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hva
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hva
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbx, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
      (by
        first
        | exact Or.inr ⟨by lia, by lia, by lia⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := vb) (by lia)
           subst hfy
           have hfw : g.xi.img.us.getD (g.b + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.b + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hvb
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hvb
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbp, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
    xcut (.step ⟨g.a, g.b, g.σ, g.xi, g.φ - 1, m', g.w0, g.w8⟩)
    · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep (KGeom.refl _)
        (Store.Ext.refl _) (by lia) (fun _ _ _ => rfl) hla hlb (by lia), ?_, hslw⟩
      rw [hfull, hm']; exact ld_nofold hq hnf
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
      rw [← hS', ← hB', ← hfu]
      xsep hm
    · show 2 ^ 36 * (3 * (g.φ - 1) + 1) < 2 ^ 36 * (3 * g.φ); lia)
  all_goals (
    have hfo : foldB x.e g.σ g.a g.b = true := by
      first
      | (rw [foldB, tower_ne (e := x.e) (by assumption), Bool.true_or])
      | (rw [foldB, tower_eq (e := x.e) (by assumption), Bool.false_or, hfvA, hfvB, ← fv_test32, ← hbx, ← hbp]
         exact fv_eq_zero (by assumption))
    try (simp only [htA', htB', hca, hcb, beq_eq_false_iff_ne, ne_eq,
      ConLecheX86.F2.Prove.F7.Step.tag8_eq_iff _ _ (by decide : 9 < 32),
      ConLecheX86.F2.Prove.F7.Step.tag8_eq_iff _ _ (by decide : 5 < 32)] at *)
    have hq := ConLecheX86.Hand.Prove.F7.OffPlain.off_plain (k := K x.fe n x.e) (d := x.a.d)
      (z := (g.xi.hs.getD 70 0#32).toNat) (g := (g.xi.hs.getD 71 0#32).toNat) hwf har hp hz70 hs71 hva hvb
      (by
        first
        | exact Or.inr ⟨by lia, by lia, by lia⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := va) (by lia)
           subst hfy
           have hfw : g.xi.img.us.getD (g.a + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.a + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hva
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hva
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbx.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbx, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
      (by
        first
        | exact Or.inr ⟨by lia, by lia, by lia⟩
        | (obtain ⟨f, y, hfy⟩ := ConLecheX86.F2.Prove.F7.Offset.tag_app (v := vb) (by lia)
           subst hfy
           have hfw : g.xi.img.us.getD (g.b + 1) 0#32 = BitVec.ofNat 32 f ∧
               g.xi.img.us.getD (g.b + 2) 0#32 = BitVec.ofNat 32 y :=
             ConLecheX86.F2.Prove.F7.Arm.fields_of_viewE har hvb
           obtain ⟨⟨vf, hvf⟩, -⟩ := ConLecheX86.F2.Prove.F7.Offset.app_live hwf hvb
           have hf32 : f < 2 ^ 32 :=
             ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 (ConLecheX86.F2.Prove.F7.Offset.live_of hvf)
           have hne : ¬ g.xi.img.us.getD (s.regs.rbp.toBitVec.toNat + 1) 0#32 = g.xi.hs.getD 71 0#32 := by
             assumption
           rw [hbp, hfw.1, ConLecheX86.F2.Prove.F7.Offset.ofNat32_eq hf32] at hne
           exact Or.inl ⟨f, y, rfl, hne⟩))
    xcut (.folda ⟨g.a, g.b, g.σ, g.xi, g.φ - 1, m', g.w0, g.w8⟩)
    · refine ⟨loopRegs_next V (w0' := g.w0) (w8' := g.w8) hLR rfl hbx hbp rfl rfl rfl rfl (by first | exact hdf | rfl) hkept hrep (KGeom.refl _)
        (Store.Ext.refl _) (by lia) (fun _ _ _ => rfl) hla hlb (by lia), ?_, hslw⟩
      rw [hfull, hm']; exact ld_fold hq hfo
    · show m ⊨ LoopMem V x R ra t _ _
      simp only [LoopMem, kCells_unf, storeCells_unf, knotWords_unf]
      rw [← hS', ← hB', ← hfu]
      xsep hm
    · show 2 ^ 36 * (3 * (g.φ - 1) + 2) + 3 < 2 ^ 36 * (3 * g.φ); lia)

end LoopRegions

end ConLecheX86.F2.Prove.F7.Lazy

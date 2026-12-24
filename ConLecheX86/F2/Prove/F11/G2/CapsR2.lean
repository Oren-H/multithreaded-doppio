import ConLecheX86.F2.Prove.F11.G2.CapsCuts
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.Prove.F11.G2.CapsR2
import ConLecheX86.F2.Store.GivenWords

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove.F11.G2.Caps
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.Caps

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

/-! ## Tools -/

section Reads
variable {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {j : Nat}

/-- Word `j` of a read-only list. -/
theorem ro_wd (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : (ea - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ws.getD j 0#64) := by
  have h2 := X86WP.Heap.MemRd.of_words64RO_in h he (by omega) (by omega)
  rwa [Nat.mul_div_cancel_left j (by decide)] at h2

/-- The low half of word `j` of a read-only list. -/
theorem ro_lo (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : (ea - a).toNat = 8 * j) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD j 0#64 >>> 0)) := by
  have e1 : 8 * j / 8 = j := by omega
  have e2 : 8 * (8 * j % 8) = 0 := by omega
  have h2 := X86WP.Heap.MemRd.of_words64RO_in_at (w := .W32) h he (by show 8 * j % 8 + 4 ≤ 8; omega) (by omega)
  rw [e1, e2] at h2
  exact h2

/-- The high half of word `j` of a read-only list. -/
theorem ro_hi (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (he : (ea - a).toNat = 8 * j + 4) (hj : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.setWidth 32 (ws.getD j 0#64 >>> 32)) := by
  have e1 : (8 * j + 4) / 8 = j := by omega
  have e2 : 8 * ((8 * j + 4) % 8) = 32 := by omega
  have h2 := X86WP.Heap.MemRd.of_words64RO_in_at (w := .W32) h he (by show (8 * j + 4) % 8 + 4 ≤ 8; omega) (by omega)
  rw [e1, e2] at h2
  exact h2
end Reads

section Regions

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_alld_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) (.alld g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
    ⟨hin, hH, hcaps, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hrax, hlps, hgrt⟩ := hpre
  obtain ⟨⟨-, -, ⟨⟨-, -, hlive⟩, -, -, -, -⟩, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hwD0, hwD3⟩, harea⟩ := id hacc
  have hrh := ro_acc hRacc hin
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hin
  rw [← hrbx] at hrh
  have hw32 : WrOK (s.regs.r13.toBitVec + 32#64) 8 := by
    rw [hr13]; have := hwD3.sub 8 8 (by decide); rwa [BitVec.add_assoc] at this
  refine wpS_conseq (fun m hm => r_alld_take hin' hm) ?_
  have hk32 : a.a.p.members.length < 2 ^ 32 := by
    have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; omega
  have hkk : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.members.length := by
    rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    unfold ShK BlockShape.k at hK; exact hK
  xstep 3
  refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rbx.toBitVec) (ro_lo (a := s.regs.rbx.toBitVec) (ws := g.hdr) (j := 0) (by xent)
    (by rw [BitVec.sub_self]; rfl) (by omega)) (fun rd0 => ?_)
  have ra0 : RdOK (s.regs.rbx.toBitVec) 4 := ConLecheX86.F2.Store.Given.wd_acc (c := 0) hrh (by rw [BitVec.sub_self]; rfl) (by omega)
  xstep 5
  ·
    have hge : s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))) = false :=
      by assumption
    have hge' : ¬ a.a.i < a.a.p.members.length := by
      intro hlt; simp only [BitVec.ult, decide_eq_false_iff_not] at hge
      omega
    xcut (.csz { g with n := 0 })
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        ⟨hin, hH, hcaps, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hlps, hgrt, trivial, ?_, trivial⟩
      show 0 = (capsV a.a.p a.a.i a.a.isRec g.nz).ctors.length
      unfold capsV; rw [dite_eq_right hge']; rfl
    · rw [hrax] at hm
      refine r_alld_give hin' ?_
      xsep hm
    · show 4 * MB < 5 * MB
      decide
  ·
    have hlt : s.regs.rbp.toBitVec.ult (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 0 0#64 >>> 0))) = true :=
      by assumption
    have hlt' : a.a.i < a.a.p.members.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      omega
    obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlpsE, hcs⟩ := hMs a.a.i hlt'
    have hma : ConLecheX86.Prove.F11.G2.shMembers g.hdr + BitVec.ofNat 64 (40 * a.a.i) = g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64 := by
      unfold ConLecheX86.Prove.F11.G2.shMembers; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrbp]; omega
    rw [hma] at heIn
    have hrdE := ro_acc hRacc heIn
    have hel2 : 2 < e.length := by rw [hel]; decide
    refine r_alld_wtake heIn (by xent) ?_
    xnorm
    refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rbx.toBitVec + 48#64) (ro_wd (a := s.regs.rbx.toBitVec) (ws := g.hdr) (j := 6) (by xent)
      (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)) (fun rd1 => ?_)
    have ra1 : RdOK (s.regs.rbx.toBitVec + 48#64) 8 := ConLecheX86.F2.Store.Given.wd_acc (c := 48) hrh (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)
    refine ConLecheX86.F2.Store.Given.wpS_rd (ea := (g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64) + 20#64) (ro_hi (a := (g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64)) (ws := e) (j := 2) (by xent)
      (by rw [X86WP.bv_add_sub_cancel_left]; rfl) hel2) (fun rd2 => ?_)
    have ra2 : RdOK ((g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64) + 20#64) 4 := ConLecheX86.F2.Store.Given.wd_acc (c := 20) hrdE (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)
    xrun hk
    have hn32 := (hi32 e 2).isLt
    xcut (.csz { g with n := (hi32 e 2).toNat })
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        ⟨hin, hH, hcaps, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hlps, hgrt, ?_, ?_, hn32⟩
      · apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      · show _ = (capsV a.a.p a.a.i a.a.isRec g.nz).ctors.length
        unfold capsV; rw [dite_eq_left hlt', List.length_map]; exact hnct
    · rw [hrax] at hm
      refine r_alld_give2 heIn hin' (by xent) (by xent) ?_
      xsep hm
    · show 4 * MB < 5 * MB
      decide

set_option maxHeartbeats 4000000 in
theorem r_csz_pf {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hal : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T CapsA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T FA nd a R ra t).Region ((capsC T FA nd).Outcome 0 a R ra t) (.csz g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩,
    ⟨hin, hH, hcaps, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hlps, hgrt, hrdi, hn, hn32⟩ := hpre
  obtain ⟨⟨-, -, ⟨⟨-, -, hlive⟩, -, -, -, -⟩, -, hφt, hlim, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hRacc, hwD0, hwD3⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hts] at hsr hsw
  have hrh := ro_acc hRacc hin
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  have hin' : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hin
  rw [← hrbx] at hrh
  have hrnd := r_csz_rnd g.n hn32
  have hroomA : IbRoomAcc a.S g.rt a.rl := hra.mono hrt hroom.le2
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  xrun hk
  rw [hrdi, hrnd]
  refine ConLecheX86.F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hal (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨8 * ((g.n + 2) / 2)⟩⟩ :
      IArgs T AlA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    show (BitVec.ofNat 64 (8 * ((g.n + 2) / 2))).toNat = 8 * ((g.n + 2) / 2)
    rw [BitVec.toNat_ofNat]; omega
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hroomA
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [capsC, ibWC_outcome]
    refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · iterate 14 apply any_absorb
      exact hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hkeep
    cases hM1
    delta IAt
    dsimp only
    refine r_csz_wpure (by xent) ?_
    rintro ⟨hrax1, hrt1'⟩
    have hrax1' : s1.regs.rax.toBitVec = g.rt := hrax1
    have hr8 : round8 (8 * ((g.n + 2) / 2)) = 8 * ((g.n + 2) / 2) := by unfold round8; omega
    rw [hr8] at hrt1'
    rw [hr8]
    refine r_csz_open (a := g.rt) (n := (g.n + 2) / 2) (by omega) (by xent) ?_
    intro ws hwsl
    have hrl1 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
    have hwr : WrOK s1.regs.rax.toBitVec (8 * ws.length) := by
      rw [hrax1']; intro j hj; exact hroomA.2.2.2 j (by omega)
    have hr : s1.regs.rax.toBitVec.toNat + 8 * ws.length < 2 ^ 64 := by
      rw [hrax1']; have := a.rl.isLt; omega
    rw [← hrax1']
    xstep 4
    rw [hrnd]
    xstep 5
    ·
      have hz : BitVec.ofNat 64 g.n = 0#64 := by assumption
      have hn0 : g.n = 0 := by
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hl2 := r_csz_len ws ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (BitVec.ofNat 64 g.n))
      have hu2 := r_csz_u0 ws ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (BitVec.ofNat 64 g.n)) (by omega)
      generalize (ws.set ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8) 0#64).set 0
          (putW ((ws.set ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8) 0#64).getD 0 0#64) 0 Width.W32
            (BitVec.setWidth 32 (BitVec.ofNat 64 g.n))) = ws2 at hl2 hu2 ⊢
      have hgrtB : g.rt = a.rt + BitVec.ofNat 64 (8 * g.aw.length) := by
        apply BitVec.eq_of_toNat_eq
        have := g.rt.isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      xcut (.ctd { g with x := x1, φ := φ1, rt := rt1, ws := ws2 })
      · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩,
          ⟨hin, hH, hcaps, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, hext, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, Nat.le_trans hrt hrt1,
            hroom1⟩, hlps, ?_, hn, hn32, ?_, ?_⟩
        · rfl
        · refine ⟨?_, ?_, ?_⟩
          · rw [hl2, hwsl, ← hn]
          · rw [hu2, ← hn, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
          · intro j hj; exfalso; rw [← hn] at hj; omega
        · rw [hrax1', hgrtB]
        · rw [hl2, hwsl]; omega
      · rw [hrax1', hgrtB] at hm
        xsep hm
      · show 2 * MB < 4 * MB
        decide
    ·
      have hnz : (BitVec.ofNat 64 g.n == 0#64) = false := by assumption
      have hn0 : g.n ≠ 0 := by
        intro h0; rw [h0] at hnz; exact absurd hnz (by decide)
      have hlt' : a.a.i < a.a.p.members.length := by
        refine Classical.byContradiction fun hge => hn0 ?_
        rw [hn]; show (capsV a.a.p a.a.i a.a.isRec g.nz).ctors.length = 0
        unfold capsV; rw [dite_eq_right hge]; rfl
      obtain ⟨e, heIn, hel, hname, htype, hdty, hnidx, hnct, hlpsE, hcs⟩ := hMs a.a.i hlt'
      have hma : ConLecheX86.Prove.F11.G2.shMembers g.hdr + BitVec.ofNat 64 (40 * a.a.i) =
          g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64 := by
        unfold ConLecheX86.Prove.F11.G2.shMembers; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrbp]; omega
      rw [hma] at heIn
      have hrdE := ro_acc hRacc heIn
      have hel2 : 2 < e.length := by rw [hel]; decide
      have hl2 := r_csz_len ws ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (BitVec.ofNat 64 g.n))
      have hu2 := r_csz_u0 ws ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8)
        (BitVec.setWidth 32 (BitVec.ofNat 64 g.n)) (by omega)
      generalize (ws.set ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8) 0#64).set 0
          (putW ((ws.set ((BitVec.ofNat 64 (8 * ((g.n + 2) / 2)) - 8#64).toNat / 8) 0#64).getD 0 0#64) 0 Width.W32
            (BitVec.setWidth 32 (BitVec.ofNat 64 g.n))) = ws2 at hl2 hu2 ⊢
      refine r_alld_wtake hin' (by xent) ?_
      refine r_alld_wtake heIn (by xent) ?_
      xnorm
      refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rbx.toBitVec + 48#64) (ro_wd (a := s.regs.rbx.toBitVec) (ws := g.hdr) (j := 6) (by xent)
        (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)) (fun rd1 => ?_)
      have ra1 : RdOK (s.regs.rbx.toBitVec + 48#64) 8 := ConLecheX86.F2.Store.Given.wd_acc (c := 48) hrh (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)
      refine ConLecheX86.F2.Store.Given.wpS_rd (ea := (g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64) + 16#64) (ro_lo (a := (g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64)) (ws := e) (j := 2) (by xent)
        (by rw [X86WP.bv_add_sub_cancel_left]; rfl) hel2) (fun rd2 => ?_)
      have ra2 : RdOK ((g.hdr.getD 6 0#64 + s.regs.rbp.toBitVec * 40#64) + 16#64) 4 := ConLecheX86.F2.Store.Given.wd_acc (c := 16) hrdE (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)
      refine ConLecheX86.F2.Store.Given.wpS_rd (ea := s.regs.rbx.toBitVec + 56#64) (ro_wd (a := s.regs.rbx.toBitVec) (ws := g.hdr) (j := 7) (by xent)
        (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)) (fun rd3 => ?_)
      have ra3 : RdOK (s.regs.rbx.toBitVec + 56#64) 8 := ConLecheX86.F2.Store.Given.wd_acc (c := 56) hrh (by rw [X86WP.bv_add_sub_cancel_left]; rfl) (by omega)
      xrun hk
      have hgrtB : g.rt = a.rt + BitVec.ofNat 64 (8 * g.aw.length) := by
        apply BitVec.eq_of_toNat_eq
        have := g.rt.isLt
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hct : (capsA T a g.nz).ctors = (a.a.p.members[a.a.i]).ctors.map (·.1.name) := by
        show (capsV a.a.p a.a.i a.a.isRec g.nz).ctors = _
        unfold capsV; rw [dite_eq_left hlt']
      obtain ⟨cb, hcb⟩ : ∃ cb, cb = ConLecheX86.Prove.F11.G2.shCtors g.hdr + BitVec.ofNat 64 (24 * (lo32 e 2).toNat) := ⟨_, rfl⟩
      xcut (.ctp { g with x := x1, φ := φ1, rt := rt1, ws := ws2, j := 0, cb := cb })
      · refine ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩,
          ⟨hin, hH, hcaps, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, hext, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, Nat.le_trans hrt hrt1,
            hroom1⟩, hlps, hn, hn32, ?_, ?_, ?_, ?_, ?_, ?_, hlt', ?_, ?_, trivial, ?_⟩
        · rfl
        · rw [hrax1', hgrtB]
        · rw [hl2, hwsl]; omega
        · rw [hl2, hwsl]
        · rw [hu2, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        · intro l hl; exact absurd hl (Nat.not_lt_zero _)
        · omega
        · rw [hcb, BitVec.ushiftRight_zero]
          apply BitVec.eq_of_toNat_eq
          have := (BitVec.setWidth 32 (e.getD 2 0#64)).isLt
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, r_csz_u32, lo32, ConLecheX86.Prove.F11.G2.shCtors, Width.bits]
          omega
        · intro j' hj'
          have hj'' : j' < (a.a.p.members[a.a.i]).ctors.length := by
            rw [hn, hct, List.length_map] at hj'; exact hj'
          obtain ⟨cw, hcwIn, hcwl, hcwn, -⟩ := hcs j' hj''
          refine ⟨cw, ?_, hcwl, ?_⟩
          · rw [hcb]; exact hcwIn
          · have hgd : ((a.a.p.members[a.a.i]).ctors.map (·.1.name)).getD j' 0 =
                ((a.a.p.members[a.a.i]).ctors[j']).1.name := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj'']; rfl
            rw [hct, hgd]
            exact hcwn
        · rw [BitVec.toNat_ofNat]; omega
      · refine r_alld_give2 heIn hin' (by xent) (by xent) ?_
        xsep hm
      · show 3 * MB + (g.n - 0) < 4 * MB
        unfold MB
        omega

end Regions

end ConLecheX86.F2.Prove.F11.G2.Caps

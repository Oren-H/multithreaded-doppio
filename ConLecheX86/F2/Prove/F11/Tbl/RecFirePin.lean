import ConLecheX86.F2.Prove.F11.Tbl.RecFirePinDrop
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

/-! ## Arithmetic and heap steps of the loop -/

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

/-! ## The ghost after a step -/

theorem pin_np_upd (a : IArgs T RfA) (g : NG T) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64)
    (ps : List Handle) :
    ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a { g with σ := σ1, x := x1, φ := φ1, rt := rt1, ps := ps } = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g := rfl

theorem pin_fb_upd (a : IArgs T RfA) (g : NG T) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64)
    (ps : List Handle) :
    ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a { g with σ := σ1, x := x1, φ := φ1, rt := rt1, ps := ps } = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g := rfl

theorem pin_D2_same (a : IArgs T RfA) (g : NG T) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64) :
    ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a { g with σ := σ1, x := x1, φ := φ1, rt := rt1 } = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a g := rfl

/-! ## The regions -/

set_option maxHeartbeats 8000000 in
/-- **The region `pin` when the pins are all made** (`|ps| = npins`): `[rsp+32] = 0`, the copy's room given back
(`S_IB_TOP := rec + fireBytes`), to `pinpad`. -/
theorem pin_br1 {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T RfA) (R : SepProp) (ra : Int64) (t : MachineData) (g : NG T) (hgj : g.ps.length = g.np T a) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.pin g) := by
  xenter hk
  obtain ⟨hB0, hN, hrun, hpl, hr12, hrbx, hbuf, hnp0⟩ := hpre
  obtain ⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩ := id hB0
  obtain ⟨-, -, -, -, hφt, hlim, hneed, hroom0⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hts] at hsr hsw
  have e14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [e14]; exact hra.2.1
  have hpack := And.intro hN (And.intro hrun (And.intro hB0 hargs))
  clear hN hrun hB0 hargs
  delta Saved Rest Loc3
  simp only [IbRoom, IbList]
  rw [← e14]
  xrunH hk
  all_goals first
    | (have := ‹BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g - g.ps.length) = 0#64›; refine ?eqb)
    | (exfalso
       rename_i hnz
       have h0 : BitVec.ofNat 64 (g.np T a - g.ps.length) = 0#64 := by rw [hgj, Nat.sub_self]
       rw [h0] at hnz
       exact absurd hnz (by decide))
  case eqb =>
    obtain ⟨hN, hrun, hB0, hargs⟩ := hpack
    obtain ⟨⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hx1, hx2, hgaa, hldom, hvls, hlargs, hlps, ha32, hl32, hfr1,
      hfr8, hfrl, hfrt⟩ := id hN
    have hnp32 : g.np T a < 2 ^ 32 := by show g.args.length - nIOf T a < 2 ^ 32; omega
    have hz' : g.ps.length = g.np T a := by
      have h0 := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at h0
      omega
    have hrl := a.rl.isLt
    have hfb8 : g.fb T a % 8 = 0 := by simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb, fbOf]; omega
    have hrtv : (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat = g.fr.toNat + g.fb T a := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xcut (.pinpad { g with rt := g.fr + BitVec.ofNat 64 (g.fb T a) })
    case pre =>
      refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
        ⟨⟨hrep, hgeo, hka, hext, hφ, hext_pk, ?_, ⟨?_, ?_, ?_, hroom.al_lim⟩⟩, hx1, hx2, hgaa, hldom, hvls, hlargs,
        hlps, ha32, hl32, hfr1, hfr8, hfrl, ?_⟩, hz', DoneP.last hrun (by simp only [List.length_take]; omega), hrtv,
        hr12⟩
      · show a.rt.toNat ≤ (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat; rw [hrtv]; omega
      · show a.rb.toNat ≤ (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat; rw [hrtv]; have := hroom0.le1; omega
      · show (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat ≤ a.rl.toNat; rw [hrtv]; exact hfrl
      · show (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat % 8 = 0; rw [hrtv]; omega
      · show g.fr.toNat + g.fb T a ≤ (g.fr + BitVec.ofNat 64 (g.fb T a)).toNat; omega
    case mem =>
      rw [e14] at hm
      delta Saved Rest Loc3
      simp only [IbRoom, IbList, pin_np_upd, pin_fb_upd, pin_D2_same]
      try dsimp only
      rw [pin_split4 (buf := g.fr + BitVec.ofNat 64 (g.fb T a)) (rt := g.rt) (rl := a.rl) (n := 4 * g.args.length)
          hbuf hroom.le2,
        pin_region_eq _ g.args.length (by omega)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine pin_sat_ex.2 ⟨⟨u32s g.args, by simp only [u32s, List.length_map]⟩, ?_⟩
      try dsimp only
      rw [locals2, memRegion_eight (s.regs.rsp.toBitVec + 24#64)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine pin_sat_ex.2 ⟨g.fr + BitVec.ofNat 64 (g.fb T a), ?_⟩
      rw [memRegion_eight (s.regs.rsp.toBitVec + 32#64)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine pin_sat_ex.2 ⟨BitVec.ofNat 64 (g.np T a - g.ps.length), ?_⟩
      xsep hm
    case meas =>
      show 1 < g.np T a - g.ps.length + 2
      omega

/-- **The region `pin`** (`ib_rec_fire__pin`, the `ib_drop_vars` loop over the pins): its two branches. -/
theorem r_pin {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hdv : (dropVarsIC T nd).Meets 0 (Kraken.Labels.label! "ib_drop_vars"))
    (a : IArgs T RfA) (R : SepProp) (ra : Int64) (t : MachineData) (g : NG T) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.pin g) := by
  by_cases hgj : g.ps.length = g.np T a
  · exact pin_br1 T hk nd a R ra t g hgj
  · exact pin_br2 T hk nd hdv a R ra t g hgj

set_option maxHeartbeats 8000000 in
/-- **The region `pinpad`** (`ib_rec_fire__pinpad`): the last word's high half padded when `1 + npins` is odd, to
`done`. -/
theorem r_pinpad {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (a : IArgs T RfA) (R : SepProp) (ra : Int64) (t : MachineData) (g : NG T) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.pinpad g) := by
  xenter hk
  obtain ⟨hB0, hN, hpl, hM, hrtfb, hr12⟩ := hpre
  obtain ⟨-, -, -, -, -, -, -, ⟨s0, -, -, hacc0⟩, -⟩ := id hB0
  obtain ⟨-, hra, -, -⟩ := hacc0
  have hpack := And.intro hB0 (And.intro hN hM)
  clear hM hB0 hN
  delta Saved Rest Loc3
  simp only [IbList]
  xstep 3
  all_goals first
    | (have := ‹(s.regs.r12.toBitVec &&& 4#64 == 0#64) = false›; refine ?padb)
    | refine ?nopadb
  case nopadb =>
    obtain ⟨hB0, hN, hM⟩ := hpack
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfr8, hfrl, -⟩ := id hN
    have hD2 : (g.D2 T a).length = g.lvls.length + g.lvls.length % 2 + 1 + g.ps.length := by
      simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, u32s, List.length_append, List.length_map, List.length_replicate,
        List.length_cons]; omega
    have hfb : g.fb T a = 8 * ((g.lvls.length + g.lvls.length % 2 + 1 + g.np T a + 3) / 2) := pin_fb _ _
    have hrl := a.rl.isLt
    have hr12n : s.regs.r12.toBitVec.toNat = g.fr.toNat + 8 + 4 * (g.D2 T a).length := by
      rw [hr12, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hand : (s.regs.r12.toBitVec &&& 4#64).toNat = (g.np T a + 1) % 2 * 4 := by
      rw [pin_and4, hr12n]; omega
    rename_i hz
    have hz0 : s.regs.r12.toBitVec &&& 4#64 = 0#64 := by
      first | exact hz | exact beq_iff_eq.1 hz | simpa using hz
    have hz' : (s.regs.r12.toBitVec &&& 4#64).toNat = 0 := by rw [hz0]; rfl
    have hsz : g.fb T a - 8 - 4 * (g.D2 T a).length = 0 := by omega
    have hpad : pad2 (g.np T a) = [] := by
      unfold pad2; rw [show (g.np T a + 1) % 2 = 0 by omega]; rfl
    xcut (.done g)
    case pre => exact ⟨hB0, hN, hpl, hM, hrtfb⟩
    case mem =>
      rw [hsz, memRegion_zero] at hm
      delta Saved Rest Loc3
      simp only [IbList, hpad, List.append_nil]
      xsep hm
  case padb =>
    obtain ⟨-, hN, -⟩ := id hpack
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hfr1, hfr8, hfrl, -⟩ := id hN
    have hD2 : (g.D2 T a).length = g.lvls.length + g.lvls.length % 2 + 1 + g.ps.length := by
      simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, u32s, List.length_append, List.length_map, List.length_replicate,
        List.length_cons]; omega
    have hfb : g.fb T a = 8 * ((g.lvls.length + g.lvls.length % 2 + 1 + g.np T a + 3) / 2) := pin_fb _ _
    have hrl := a.rl.isLt
    have hr12n : s.regs.r12.toBitVec.toNat = g.fr.toNat + 8 + 4 * (g.D2 T a).length := by
      rw [hr12, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hand : (s.regs.r12.toBitVec &&& 4#64).toNat = (g.np T a + 1) % 2 * 4 := by
      rw [pin_and4, hr12n]; omega
    have hnz' : (s.regs.r12.toBitVec &&& 4#64).toNat ≠ 0 := by
      intro h0
      have h1 : s.regs.r12.toBitVec &&& 4#64 = 0#64 := BitVec.eq_of_toNat_eq h0
      rw [h1] at this
      exact absurd this (by decide)
    have hsz : g.fb T a - 8 - 4 * (g.D2 T a).length = 4 := by omega
    have hpad : pad2 (g.np T a) = [0#32] := by
      unfold pad2; rw [show (g.np T a + 1) % 2 = 1 by omega]; rfl
    have hwr : WrOK s.regs.r12.toBitVec 4 := by
      refine hra.2.2.2.within ?_
      have := a.rt.isLt
      simp only [BitVec.toNat_sub]
      omega
    rw [hsz]
    clear hD2 hfb hr12n hand hnz' hsz hN
    xrun hk
    xcut (.done g)
    case pre =>
      obtain ⟨hB0, hN, hM⟩ := hpack
      exact ⟨hB0, hN, hpl, hM, hrtfb⟩
    case mem =>
      delta Saved Rest Loc3
      simp only [IbList, hpad]
      rw [WordList.words32_append, X86WP.Heap.pointsToWords32_cons, X86WP.Heap.pointsToWords32_nil, ← hr12,
        sepConj_emp]
      xsep hm

end ConLecheX86.F2.Prove.F11.Tbl.RecFire

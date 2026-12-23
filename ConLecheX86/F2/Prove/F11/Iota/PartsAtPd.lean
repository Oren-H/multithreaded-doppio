import ConLecheX86.F2.Prove.F11.Iota.PartsAtLemmas
import ConLecheX86.F2.Prove.F9.LpShape
import ConLecheX86.Prove.F9.LpModel
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P4Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCode
import ConLecheX86.F2.Prove.F11.Iota.PartsAtCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.PartsAtModel
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevels
import ConLecheX86.F2.Prove.F11.Leaf.ParamLevelsCode
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpCuts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK ListAt)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.F11.Iota.PA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.PA

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Leaf (LiveLs u32s)
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.F2.Prove.F11.Iota.IotaPartsAtB (code)

/-- A fact about the memory of a `wpS` goal, named. -/
theorem wpS_have_rd' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {addr : BitVec 64} {w : Width} {v : BitVec w.bits}
    (hrd : MemRd (SepProp.Satisfies P) addr w v)
    (h : MemRd (SepProp.Satisfies P) addr w v → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := h hrd

/-- The high half of word `o + 1` as a 32-bit load at byte `8 o + 12`. -/
theorem rd_hi32 (ws : List (BitVec 64)) (o : Nat) :
    ((ws.getD ((8 * o + 12) / 8) 0#64 >>> (8 * ((8 * o + 12) % 8))).setWidth 32) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) := by
  rw [show (8 * o + 12) / 8 = o + 1 by omega, show 8 * ((8 * o + 12) % 8) = 32 by omega]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  simp only [ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow, Nat.mod_mod]

/-- `omega` after unfolding `Handle` (an `abbrev` for `Nat`) in every hypothesis and the goal: a relation elaborated
at type `Handle` is not read by `omega`. -/
macro "homega" : tactic => `(tactic| ((try simp only [Handle] at *) <;> omega))

theorem pd_rd_u64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hea : ea = a + BitVec.ofNat 64 (4 * j)) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (ConLecheX86.Prove.Store.u64At vs j) := by
  subst hea; exact ConLecheX86.Prove.Store.MemRd.of_words32_pairU h hb

theorem add_sub_self (b x : BitVec 64) : b + x - b = x := by
  rw [BitVec.add_comm]; exact BitVec.add_sub_cancel _ _

theorem crecSplitL [XHost] {st : Store} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {e : EnvImg}
    {c : CInfoH} {rax rdx : BitVec 64}
    (S : BitVec 64) (hr : EnvRep st fe img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) ∧ EnvCells S e = (base ↦₆₄* ws) ∗ Rest ∧
      ∀ p ks, ListAt ws lim p ks → Leaf.EnvListAt e (base + BitVec.ofNat 64 (8 * p)) ks := by
  have hob : ∀ o : Nat, o < 2 ^ 61 → (BitVec.ofNat 64 o).toNat = o ∧
      BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
    intro o ho
    refine ⟨by simp only [BitVec.toNat_ofNat]; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    omega
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by omega)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      EnvWp S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1, ?_,
      fun p ks hl => ⟨p, Or.inl ⟨rfl, hl⟩⟩⟩
    simp only [EnvCells, EnvWp, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by omega)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      EnvWp S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, Nat.le_of_lt hr.rb_geom.2, RdOK.of_wr ha.2.2.2, ?_,
      fun p ks hl => ⟨p, Or.inr ⟨rfl, hl⟩⟩⟩
    simp only [EnvCells, EnvWp, sepConj_assoc]
    ac_rfl

variable [XHost] (T : TierI) (L : EnvLink T.V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_pd {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd)
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (lvls : Handle) (params : List Handle) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.pd g lvls params) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hw4, hw6, hw5, hrun, hlv, hlive⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, ⟨hcrec, hctor, hslot⟩, hpal⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by omega)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; omega
  have hr32 := rec_rd hra hrbx hrl 32 (by omega)
  have hER : EnvRep g.σ.store a.fe g.x.img (L.img a.x.env) := by
    rw [← henv]; exact L.ok _ _ _ _ hrep.2.2.1
  have hEA : EnvAcc (L.img a.x.env) := by rw [← henv]; exact L.acc _ _ _ hka.2.2.1
  obtain ⟨base, ws, lim, o, ob, Rest, hcj, hob, hcb, hcok, hlimw, hbw, hrdb, hEC, hLst⟩ :=
    crecSplitL a.S hER hEA hcrec
  obtain ⟨Q, hK⟩ := kcellsSplit T L a.S a.B g.x (by rw [henv]; exact hEC)
  have hrdB : RdOK a.B (4 * g.x.img.us.length) := RdOK.of_wr hka.1.2.1
  have ho6 := hcok.1
  have hk12 : (s.regs.r12.toBitVec + 12#64 - base).toNat = 8 * o + 12 := by
    rw [hr12, hcj, show base + ob * 8#64 + 12#64 - base = ob * 8#64 + 12#64 by bv_omega, BitVec.toNat_add,
      BitVec.toNat_mul, hob]
    simp only [BitVec.toNat_ofNat]
    omega
  have hrd12 : RdOK (s.regs.r12.toBitVec + 12#64) 4 := RdOK.within hrdb (by rw [hk12]; omega)
  delta FrameA FrameB RoomU ParL LChunk
  rw [words9 hrbx.symm hwl, RecC, hw4, hw5, hw6, hK, ← hS, ← hB]
  refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) (by xent) hk12 (by omega)
    (by show (8 * o + 12) % 8 + 4 ≤ 8; omega) (by omega)) fun hm12 => ?_
  rw [rd_hi32] at hm12
  have hP32 : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  obtain ⟨hlw, hl0, -⟩ := hcok.2.2.1
  have hPe : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 =
      ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0) 32 32 := rfl
  have hkP : (s.regs.r13.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
      (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32)) * 8#64 - base).toNat =
      8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 := by
    rw [hr13, hcb, add_sub_self, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]
    omega
  have hP1 : ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 + 1 ≤ ws.length := by
    have : 1 ≤ ConLecheX86.Prove.Env.listWords a.a.cij.cv.lps.length := by
      unfold ConLecheX86.Prove.Env.listWords; omega
    omega
  have hrdP : RdOK (s.regs.r13.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
      (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32)) * 8#64) 4 :=
    RdOK.within hrdb (by rw [hkP]; omega)
  refine wpS_have_rd' (ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) (by xent) hkP (by omega)
    (by omega)) fun hmP => ?_
  rw [show 8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 / 8 =
    ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32 by omega] at hmP
  obtain ⟨us, hvu, -⟩ := ConLecheX86.Prove.F9.Lp.viewLs_of_decodeLs hlv
  have hnu := ConLecheX86.Link.node?_of_viewLs hvu
  obtain ⟨hlen, hlen32⟩ := F2.Prove.F9.Lp.ls_len hrep.1.wf hrep.1.arena hnu
  obtain ⟨hl1, hlw2, hws32⟩ := F2.Prove.F10.B3.rd_liveU hrep.1.wf2 hrep.1.arena hnu
  have hwds : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := rfl
  have hLw : (lvls : Nat) + 2 * (2 + (us.length + 1) / 2) ≤ g.x.img.us.length := by rw [← hwds]; exact hlw2
  have hlv32 : lvls < 2 ^ 32 := by homega
  have hsw : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 lvls)) = BitVec.ofNat 64 lvls := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    homega
  have hkL : s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 lvls)) * 4#64 + 8#64 =
      t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (lvls + 2)) := by
    rw [h15, hsw, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    homega
  have hkL' : (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 lvls)) * 4#64 + 8#64 -
      t.regs.r15.toBitVec).toNat = 4 * (lvls + 2) := by
    rw [hkL, add_sub_self, BitVec.toNat_ofNat]
    homega
  have hrdB' : RdOK t.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [hB]; exact hrdB
  have hrdL : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 lvls)) * 4#64 +
      8#64) 8 := RdOK.within hrdB' (by rw [hkL']; homega)
  refine wpS_have_rd' (pd_rd_u64 (by xent) hkL (by homega)) fun hmL => ?_
  rw [hlen] at hmL
  have hcnt : ConLecheX86.Prove.Store.fld (ws.getD (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64)
      0 32 = a.a.cij.cv.lps.length := by
    have h0 := hl0
    unfold ConLecheX86.Prove.Env.u32At at h0
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero] at h0
    exact h0
  have hrdxv : (BitVec.setWidth 64 (BitVec.setWidth 32
      (ws.getD (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64))).toNat =
      a.a.cij.cv.lps.length := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← hcnt]
    simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one]
    omega
  have hA8 : BitVec.setWidth 64 (BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32)) * 8#64 =
      BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hA : s.regs.r13.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32
      (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32)) * 8#64 + 4#64 =
      base + BitVec.ofNat 64 (8 * ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) + 4#64 := by
    rw [hr13, hcb, hA8]
  have hLL : (aLps T a).length = a.a.cij.cv.lps.length := rfl
  have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 lvls))).toNat = lvls := by
    rw [hsw, BitVec.toNat_ofNat]; homega
  xrun hk
  ·
    rename_i hc
    simp only [BitVec.ult, hrdxv, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hc
    xcut (.nlp g lvls params us)
    · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
        hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hw4, hw6, hw5, hrun, hvu, hlive, hrax, ?_,
        _, hLst _ _ hcok.2.2.1, hA⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32
        (ws.getD (ConLecheX86.Prove.Store.fld (ws.getD (o + 1) 0#64) 32 32) 0#64))).toNat =
        min (aLps T a).length us.length
      rw [hrdxv, hLL]
      omega
    · delta FrameA FrameB RoomU ParL LChunk
      rw [words9 hrbx.symm hwl, RecC, hw4, hw5, hw6, hK, ← hS, ← hB]
      xsep hm
  ·
    rename_i hc
    simp only [BitVec.ult, hrdxv, BitVec.toNat_ofNat, decide_eq_true_eq] at hc
    xcut (.nlp g lvls params us)
    · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
        hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hw4, hw6, hw5, hrun, hvu, hlive, hrax, ?_,
        _, hLst _ _ hcok.2.2.1, hA⟩
      show (BitVec.ofNat 64 us.length).toNat = min (aLps T a).length us.length
      rw [BitVec.toNat_ofNat, hLL]
      omega
    · delta FrameA FrameB RoomU ParL LChunk
      rw [words9 hrbx.symm hwl, RecC, hw4, hw5, hw6, hK, ← hS, ← hB]
      xsep hm

end ConLecheX86.F2.Prove.F11.Iota.PA

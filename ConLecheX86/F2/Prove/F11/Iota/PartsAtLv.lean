import ConLecheX86.F2.Prove.F11.Iota.PartsAtPd
import ConLecheX86.Prove.Store.GenProbe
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
import ConLecheX86.F2.Prove.F9.LpShape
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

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

/-- A CREC area of the image (ENV or the overlay's record area) is one list of the environment's cells. -/
theorem areaSplit [XHost] {st : Store} {fe : EnvV} {img : ConLecheX86.Prove.Store.StoreImg2} {e : EnvImg}
    {b : BitVec 64} {ws : List (BitVec 64)} {lim : Nat}
    (S : BitVec 64) (hr : EnvRep st fe img e) (ha : EnvAcc e) (h : Area e b ws lim) :
    ∃ Rest : SepProp, lim ≤ ws.length ∧ b.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK b (8 * ws.length) ∧
      EnvCells S e = (b ↦₆₄* ws) ∗ Rest := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine ⟨EnvWp S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), hr.et_le, hr.eb_geom.2,
      RdOK.of_wr ha.1, ?_⟩
    simp only [EnvCells, EnvWp, sepConj_assoc]
    ac_rfl
  · refine ⟨EnvWp S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), hr.rt_le,
      Nat.le_of_lt hr.rb_geom.2,
      RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [EnvCells, EnvWp, sepConj_assoc]
    ac_rfl

theorem fire_lt {ws : List (BitVec 64)} {lim f : Nat} {fire : RecRuleFireH}
    (h : ConLecheX86.Prove.Env.FireAt ws lim f fire) (hpos : 0 < lim) (hl : lim ≤ ws.length) : f < ws.length := by
  cases fire with
  | plain => have h' : f = 0 := h; lia
  | nested lv pins => have := h.2.1; lia
  | levels lv => have := h.2.1; lia

/-- Offset 0: not a nested rule. -/
theorem fire_f0 {ws : List (BitVec 64)} {lim f : Nat} {fire : RecRuleFireH}
    (h : ConLecheX86.Prove.Env.FireAt ws lim f fire) (h0 : f = 0) : isNested fire = false := by
  cases fire with
  | plain => rfl
  | nested lv pins => have := h.1; lia
  | levels lv => rfl

/-- A kind byte other than 1: not a nested rule. -/
theorem fire_k1 {ws : List (BitVec 64)} {lim f : Nat} {fire : RecRuleFireH}
    (h : ConLecheX86.Prove.Env.FireAt ws lim f fire)
    (hk : ConLecheX86.Prove.Store.fld (ws.getD f 0) 0 8 ≠ 1) : isNested fire = false := by
  cases fire with
  | plain => rfl
  | nested lv pins => exact absurd h.2.2.1 hk
  | levels lv => rfl

/-- Offset not 0 and kind byte 1: a nested rule. -/
theorem fire_nest {ws : List (BitVec 64)} {lim f : Nat} {fire : RecRuleFireH}
    (h : ConLecheX86.Prove.Env.FireAt ws lim f fire) (h0 : f ≠ 0)
    (hk : ConLecheX86.Prove.Store.fld (ws.getD f 0) 0 8 = 1) : ∃ lv pins, fire = .nested lv pins := by
  cases fire with
  | plain => exact absurd (show f = 0 from h) h0
  | nested lv pins => exact ⟨lv, pins, rfl⟩
  | levels lv => have := h.2.2.1; lia

theorem fld8_eq (w : BitVec 64) : ConLecheX86.Prove.Store.fld w 0 8 = (w.setWidth 8).toNat := by
  simp only [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]

theorem k8_eq {w : BitVec 64} (h : w.setWidth 8 = 1#8) : ConLecheX86.Prove.Store.fld w 0 8 = 1 := by
  rw [fld8_eq, h]; rfl

theorem k8_ne {w : BitVec 64} (h : (w.setWidth 8 == 1#8) = false) : ConLecheX86.Prove.Store.fld w 0 8 ≠ 1 := by
  rw [fld8_eq]
  intro h1
  have h2 : w.setWidth 8 = 1#8 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
  rw [h2] at h
  exact absurd h (by decide)

/-- The high half of word `f` as a 32-bit load at byte `8 f + 4`. -/
theorem rd_hi32f (ws : List (BitVec 64)) (f : Nat) :
    ((ws.getD ((8 * f + 4) / 8) 0#64 >>> (8 * ((8 * f + 4) % 8))).setWidth 32) =
      BitVec.ofNat 32 (ConLecheX86.Prove.Store.fld (ws.getD f 0#64) 32 32) := by
  rw [show (8 * f + 4) / 8 = f by lia, show 8 * ((8 * f + 4) % 8) = 32 by lia]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  simp only [ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow, Nat.mod_mod]

/-- The low half of word `p` (a counted list's count) as a 32-bit load at byte `8 p`. -/
theorem lo32_u32 (ws : List (BitVec 64)) (p : Nat) :
    (ws.getD (8 * p / 8) 0#64).setWidth 32 = BitVec.ofNat 32 (ConLecheX86.Prove.Env.u32At ws p 0) := by
  rw [show 8 * p / 8 = p by lia]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show (ws.getD p 0#64).toNat % 2 ^ 32 = (ws.getD (p + 0 / 2) 0#64).toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32 % 2 ^ 32
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_mod]

/-- A counted u32 list of a CREC area: its elements as u32 cells of the image, from the cell after the count. -/
theorem envU32_of {e : EnvImg} {b : BitVec 64} {ws : List (BitVec 64)} {lim p : Nat} {pins : List Handle}
    (hA : Area e b ws lim) (hL : ListAt ws lim p pins) :
    EnvU32At e (b + BitVec.ofNat 64 (8 * p + 4)) pins := by
  refine ⟨2 * p + 1, ?_⟩
  have hq : b + BitVec.ofNat 64 (8 * p + 4) = b + BitVec.ofNat 64 (4 * (2 * p + 1)) := by
    rw [show 8 * p + 4 = 4 * (2 * p + 1) by lia]
  have hlen : 2 * p + 1 + pins.length ≤ 2 * lim := by
    have := hL.1; unfold ConLecheX86.Prove.Env.listWords at this; lia
  have hu : ∀ i (hi : i < pins.length), ConLecheX86.Prove.Env.u32At ws 0 (2 * p + 1 + i) = pins[i] := by
    intro i hi
    rw [← hL.2.2 i hi]
    unfold ConLecheX86.Prove.Env.u32At
    rw [show 0 + (2 * p + 1 + i) / 2 = p + (i + 1) / 2 by lia, show (2 * p + 1 + i) % 2 = (i + 1) % 2 by lia]
  rcases hA with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨hq, hlen, hu⟩
  · exact Or.inr ⟨hq, hlen, hu⟩

theorem f_eq0_of {f : Nat} (hf : f < 2 ^ 32) (h : BitVec.ofNat 32 f = 0#32) : f = 0 := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h'
  lia

theorem f_ne0_of {f : Nat} (hf : f < 2 ^ 32) (h : (BitVec.ofNat 32 f == 0#32) = false) : f ≠ 0 := by
  intro h0
  subst h0
  exact absurd h (by decide)

variable [XHost] (T : TierI) (L : EnvLink T.V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem r_lv {k : Nat} (hk : XInfixAt code k) (nd n0 : Nat) (h0 : 112 + n0 ≤ nd)
    (hal0 : (allocKW T n0).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (a : IArgs T PA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (lvls : Handle) :
    (cuts T L nd a R ra t).Region ((iotaPartsAtLL T L nd).Outcome 0 a R ra t) (.lv g lvls) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hrep, hgeo, henv,
    hka, hext, hφ, hext_pk, hq1, hq2, hroom, hwl, hcnP, hmI, hrP, hnF⟩, hrax, hqrt, hlvs, hlv⟩ := hpre
  obtain ⟨⟨-, -, -, -, hφt, hlim, hneed, -⟩, ⟨-, -, hslot⟩, hpal, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs104 : s.regs.rsp.toBitVec.toNat + 104 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 104) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hts : t.regs.rsp.toBitVec - 104#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  rw [hts] at hsr hsw
  have hrl : a.rt.toNat + 72 ≤ a.rl.toNat := by have := hroom.le2; lia
  have hw32 := rec_wr hra hrbx hrl 32 (by lia)
  have hw48 := rec_wr hra hrbx hrl 48 (by lia)
  have hw40 := rec_wr hra hrbx hrl 40 (by lia)
  obtain ⟨us, hvu, -⟩ := ConLecheX86.Prove.F9.Lp.viewLs_of_decodeLs hlv
  have hnu := ConLecheX86.Link.node?_of_viewLs hvu
  obtain ⟨hl1, hlw2, hws32⟩ := F2.Prove.F10.B3.rd_live hrep.1.wf hrep.1.arena hnu
  have hwds : (Node.ls us).words = 2 + (us.length + 1) / 2 := rfl
  have hLw : (lvls : Nat) + (2 + (us.length + 1) / 2) ≤ g.x.img.us.length := by rw [← hwds]; exact hlw2
  have hlv32 : lvls < 2 ^ 32 := by homega
  have hER : EnvRep g.σ.store a.fe g.x.img (L.img a.x.env) := by
    rw [← henv]; exact L.ok _ _ _ _ hrep.2.2.1
  have hEA : EnvAcc (L.img a.x.env) := by rw [← henv]; exact L.acc _ _ _ hka.2.2.1
  obtain ⟨ws, lim, o, hArea, -, hcok, ⟨cvF2, mI, rP, isK, rulesF2, hci⟩, hrl', hrla⟩ := hslot
  obtain ⟨Rest, hlimw, hbw, hrdb, hEC⟩ := areaSplit a.S hER hEA hArea
  obtain ⟨Q, hK⟩ := kcellsSplit T L a.S a.B g.x (by rw [henv]; exact hEC)
  rw [hci] at hcok hrl'
  have hrl2 : rulesF2[a.a.i]? = some a.a.rl := hrl'
  obtain ⟨hi, hrli⟩ := List.getElem?_eq_some_iff.mp hrl2
  obtain ⟨r, hr⟩ : ∃ r, r = ConLecheX86.Prove.Store.fld (ws.getD (o + 4) 0) 32 32 + 2 * a.a.i := ⟨_, rfl⟩
  have hRA : ConLecheX86.Prove.Env.RuleAt ws lim r a.a.rl := by
    obtain ⟨-, -, -, -, -, h6⟩ := hcok.2.2.2.2
    have := h6 a.a.i hi
    rw [hrli] at this
    rw [hr]; exact this
  rw [← hr] at hrla
  obtain ⟨hr2, -, -, -, hFA⟩ := hRA
  obtain ⟨f, hf⟩ : ∃ f, f = ConLecheX86.Prove.Store.fld (ws.getD (r + 1) 0#64) 32 32 := ⟨_, rfl⟩
  have hFA' : ConLecheX86.Prove.Env.FireAt ws lim f a.a.rl.fire := by rw [hf]; exact hFA
  have hf32 : f < 2 ^ 32 := by rw [hf]; exact Nat.mod_lt _ (by decide)
  have hkA : (a.a.rla + 12#64 - a.a.rb).toNat = 8 * r + 12 := by
    rw [hrla, show a.a.rb + BitVec.ofNat 64 (8 * r) + 12#64 - a.a.rb = BitVec.ofNat 64 (8 * r) + 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    lia
  have hrdA : RdOK (a.a.rla + 12#64) 4 := RdOK.within hrdb (by rw [hkA]; lia)
  have hX : (ws.getD ((a.a.rla + 12#64 - a.a.rb).toNat / 8) 0#64 >>>
      (8 * ((a.a.rla + 12#64 - a.a.rb).toNat % 8))).setWidth 32 = BitVec.ofNat 32 f := by
    rw [hkA, rd_hi32, ← hf]
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) = BitVec.ofNat 64 lvls := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    homega
  have hfw : f < ws.length := fire_lt hFA' (by lia) hlimw
  delta FrameA FrameB RoomU
  rw [words9 hrbx.symm hwl, RecC, hK]
  xstep 9
  rotate_right 1
  ·
    rename_i hc0
    rw [hX] at hc0 ⊢
    have hf0 : f ≠ 0 := f_ne0_of hf32 hc0
    have h8f : BitVec.setWidth 64 (BitVec.ofNat 32 f) * 8#64 = BitVec.ofNat 64 (8 * f) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      lia
    rw [h8f]
    have hkB : (a.a.rb + BitVec.ofNat 64 (8 * f) - a.a.rb).toNat = 8 * f := by
      rw [add_sub_self, BitVec.toNat_ofNat]; lia
    have hrdB : RdOK (a.a.rb + BitVec.ofNat 64 (8 * f)) 1 := RdOK.within hrdb (by rw [hkB]; lia)
    have hkC : (a.a.rb + BitVec.ofNat 64 (8 * f) + 4#64 - a.a.rb).toNat = 8 * f + 4 := by
      rw [show a.a.rb + BitVec.ofNat 64 (8 * f) + 4#64 - a.a.rb = BitVec.ofNat 64 (8 * f) + 4#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      lia
    have hrdC : RdOK (a.a.rb + BitVec.ofNat 64 (8 * f) + 4#64) 4 := RdOK.within hrdb (by rw [hkC]; lia)
    have hk8 : (BitVec.ofNat 64 (8 * f)).toNat = 8 * f := by rw [BitVec.toNat_ofNat]; lia
    xstep 6
    rotate_right 1
    ·
      rename_i hk1 af2
      rw [hk8, show 8 * f / 8 = f by lia] at hk1
      obtain ⟨lv, pins, hfire⟩ := fire_nest hFA' hf0 (k8_eq hk1)
      have hFN := hFA'
      rw [hfire] at hFN
      obtain ⟨-, hpl, -, hnl, -, hLA⟩ := hFN
      have hnl32 : lv.length < 2 ^ 32 := by rw [← hnl]; exact Nat.mod_lt _ (by decide)
      have hC : BitVec.setWidth 32 (ws.getD (((BitVec.ofNat 64 (8 * f)).toNat + 4) / 8) 0#64 >>>
          (8 * (((BitVec.ofNat 64 (8 * f)).toNat + 4) % 8))) = BitVec.ofNat 32 lv.length := by
        rw [hk8, rd_hi32f]
        exact congrArg (BitVec.ofNat 32) hnl
      have hR8 : (BitVec.setWidth 64 (BitVec.ofNat 32 lv.length) * 4#64 + 7#64 &&& 18446744073709551608#64) =
          BitVec.ofNat 64 (8 * ((lv.length + 1) / 2)) := by
        apply BitVec.eq_of_toNat_eq
        rw [ConLecheX86.Prove.Store.and_m8_toNat]
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      rw [hC, hR8]
      obtain ⟨p, hp⟩ : ∃ p, p = f + 1 + (lv.length + 1) / 2 := ⟨_, rfl⟩
      have hLA' : ListAt ws lim p pins := by rw [hp]; exact hLA
      have hpw : p + 1 ≤ ws.length := by
        have := hLA'.1; unfold ConLecheX86.Prove.Env.listWords at this; lia
      have hkD' : (BitVec.ofNat 64 (8 * f) + BitVec.ofNat 64 (8 * ((lv.length + 1) / 2)) + 8#64).toNat = 8 * p := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hkD : (a.a.rb + BitVec.ofNat 64 (8 * f) + BitVec.ofNat 64 (8 * ((lv.length + 1) / 2)) + 8#64 -
          a.a.rb).toNat = 8 * p := by
        rw [show a.a.rb + BitVec.ofNat 64 (8 * f) + BitVec.ofNat 64 (8 * ((lv.length + 1) / 2)) + 8#64 - a.a.rb =
          BitVec.ofNat 64 (8 * f) + BitVec.ofNat 64 (8 * ((lv.length + 1) / 2)) + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hkD']
      have hrdD : RdOK (a.a.rb + BitVec.ofNat 64 (8 * f) + BitVec.ofNat 64 (8 * ((lv.length + 1) / 2)) + 8#64) 4 :=
        RdOK.within hrdb (by rw [hkD]; lia)
      have hpn32 : pins.length < 2 ^ 32 := by rw [← hLA'.2.1]; exact Nat.mod_lt _ (by decide)
      have hzw : BitVec.setWidth 64 (BitVec.ofNat 32 pins.length) = BitVec.ofNat 64 pins.length := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        lia
      have hA : a.a.rb + BitVec.ofNat 64 (8 * f) + BitVec.ofNat 64 (8 * ((lv.length + 1) / 2)) + 12#64 =
          a.a.rb + BitVec.ofNat 64 (8 * p + 4) := by
        simp only [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      have hFL : ConLecheX86.Prove.F7.FireLive a.σ.store (.nested lv pins) := by rw [← hfire]; exact hpal.2.2
      have hlivep : ∀ h ∈ pins, LiveE g.σ.store h := fun h hh =>
        ConLecheX86.Prove.F7.LiveE.ext hext (ConLecheX86.Prove.F7.liveE_of_decodeE (hFL.2 h hh))
      xrun hk
      rw [hkD, lo32_u32, hLA'.2.1, hzw, hA]
      xcallKWa hal0 with
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨4 * pins.length⟩⟩ : IArgs T AlA)
        (frame := F1)
      case hmem =>
        simp only [IAt, hK]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        show (BitVec.ofNat 64 pins.length * 4#64).toNat = 4 * pins.length
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        lia
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + n0 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom
      case hw => trivial
      case hacc => exact hka
      case hracc => exact roomAcc_mono hra (show a.rt.toNat ≤ g.rt.toNat by lia) hroom.le2
      case hxacc => trivial
      case harea => exact harea'
      case hal => exact hal'
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
      case hret =>
        intro s1 v1 σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
        have hσ1 : σ1 = g.σ := by
          have h : (pure () : RM Unit) g.σ = .ok (v1, σ1) := hm1
          cases h; rfl
        subst hσ1
        have hgeo1' : IGeom T g.x x1 := hgeo1
        have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
        have hφ1' : φ1 ≤ g.φ := hφ1
        have henv1' : x1.env = g.x.env := henv1
        simp only [IAt]
        simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
        refine wpS_pure_front' ?_
        rintro ⟨hrax1, hrtn⟩
        have hrax1' : s1.regs.rax.toBitVec = g.rt := hrax1
        xrun hk
        xcut (.pcp ⟨g.σ, x1, φ1, rt1, [g.w.getD 0 0#64, g.w.getD 1 0#64, g.w.getD 2 0#64, g.w.getD 3 0#64,
          BitVec.ofNat 64 lvls, g.rt, BitVec.ofNat 64 pins.length, g.w.getD 7 0#64, g.w.getD 8 0#64], g.rt⟩
          lvls pins 0 (a.a.rb + BitVec.ofNat 64 (8 * p + 4)))
        · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
            hal, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1', henv1'.trans henv, hka1, hext.trans hext1, Nat.le_trans hφ1' hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
            by rw [← hqrt]; exact hq1, hrt1', hroom1, rfl, hcnP, hmI, hrP, hnF⟩, ⟨lv, hfire⟩, envU32_of hArea hLA', ?_,
            Nat.zero_le _, hpn32, hrtn, rfl, rfl, rfl, hlvs, hlv, hlivep⟩
          first | trivial | rfl
        · delta FrameB RoomU LPart
          dsimp only
          rw [words9 hrbx.symm rfl, RecC]
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.take_zero, List.length_nil, Nat.mul_zero,
            Nat.sub_zero, BitVec.add_zero, show IbList g.rt (u32s []) = emp from rfl, emp_sepConj]
          rw [hrax1', hz] at hm
          rw [← hqrt] at hm ⊢
          xsep hm
        all_goals lia
    xrun hk
    ·
      rename_i hc1 hcj
      rw [hk8, show 8 * f / 8 = f by lia] at hc1
      xcut (.nbv ⟨g.σ, g.x, g.φ, g.rt, [g.w.getD 0 0#64, g.w.getD 1 0#64, g.w.getD 2 0#64, g.w.getD 3 0#64,
        BitVec.ofNat 64 lvls, g.w.getD 5 0#64, g.w.getD 6 0#64, g.w.getD 7 0#64, g.w.getD 8 0#64], g.q⟩ lvls)
      · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
          hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, rfl, hcnP, hmI, hrP, hnF⟩,
          fire_k1 hFA' (k8_ne hc1), ?_, hqrt, rfl, hlvs, hlv⟩
        show (BitVec.ofNat 64 (aCnP T a)).toNat = min (aCnP T a) (aRP T a)
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hcj
        rw [BitVec.toNat_ofNat]
        lia
      · delta FrameA FrameB RoomU
        dsimp only
        rw [words9 hrbx.symm rfl, RecC, hK]
        simp only [List.getD_cons_zero, List.getD_cons_succ, sepConj_emp]
        rw [hz] at hm
        xsep hm
    ·
      rename_i hc1 hcj
      rw [hk8, show 8 * f / 8 = f by lia] at hc1
      xcut (.nbv ⟨g.σ, g.x, g.φ, g.rt, [g.w.getD 0 0#64, g.w.getD 1 0#64, g.w.getD 2 0#64, g.w.getD 3 0#64,
        BitVec.ofNat 64 lvls, g.w.getD 5 0#64, g.w.getD 6 0#64, g.w.getD 7 0#64, g.w.getD 8 0#64], g.q⟩ lvls)
      · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
          hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, rfl, hcnP, hmI, hrP, hnF⟩,
          fire_k1 hFA' (k8_ne hc1), ?_, hqrt, rfl, hlvs, hlv⟩
        show (BitVec.ofNat 64 (aRP T a)).toNat = min (aCnP T a) (aRP T a)
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcj
        rw [BitVec.toNat_ofNat]
        lia
      · delta FrameA FrameB RoomU
        dsimp only
        rw [words9 hrbx.symm rfl, RecC, hK]
        simp only [List.getD_cons_zero, List.getD_cons_succ, sepConj_emp]
        rw [hz] at hm
        xsep hm
  xrun hk
  ·
    rename_i hc0 hcj
    rw [hX] at hc0
    xcut (.nbv ⟨g.σ, g.x, g.φ, g.rt, [g.w.getD 0 0#64, g.w.getD 1 0#64, g.w.getD 2 0#64, g.w.getD 3 0#64,
      BitVec.ofNat 64 lvls, g.w.getD 5 0#64, g.w.getD 6 0#64, g.w.getD 7 0#64, g.w.getD 8 0#64], g.q⟩ lvls)
    · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, rfl, hcnP, hmI, hrP, hnF⟩,
        fire_f0 hFA' (f_eq0_of hf32 hc0), ?_, hqrt, rfl, hlvs, hlv⟩
      show (BitVec.ofNat 64 (aCnP T a)).toNat = min (aCnP T a) (aRP T a)
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at hcj
      rw [BitVec.toNat_ofNat]
      lia
    · delta FrameA FrameB RoomU
      dsimp only
      rw [words9 hrbx.symm rfl, RecC, hK]
      simp only [List.getD_cons_zero, List.getD_cons_succ, sepConj_emp]
      rw [hz] at hm
      xsep hm
  ·
    rename_i hc0 hcj
    rw [hX] at hc0
    xcut (.nbv ⟨g.σ, g.x, g.φ, g.rt, [g.w.getD 0 0#64, g.w.getD 1 0#64, g.w.getD 2 0#64, g.w.getD 3 0#64,
      BitVec.ofNat 64 lvls, g.w.getD 5 0#64, g.w.getD 6 0#64, g.w.getD 7 0#64, g.w.getD 8 0#64], g.q⟩ lvls)
    · refine ⟨⟨htsp, hrbx, hr12, hr13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩,
        hal, hrep, hgeo, henv, hka, hext, hφ, hext_pk, hq1, hq2, hroom, rfl, hcnP, hmI, hrP, hnF⟩,
        fire_f0 hFA' (f_eq0_of hf32 hc0), ?_, hqrt, rfl, hlvs, hlv⟩
      show (BitVec.ofNat 64 (aRP T a)).toNat = min (aCnP T a) (aRP T a)
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcj
      rw [BitVec.toNat_ofNat]
      lia
    · delta FrameA FrameB RoomU
      dsimp only
      rw [words9 hrbx.symm rfl, RecC, hK]
      simp only [List.getD_cons_zero, List.getD_cons_succ, sepConj_emp]
      rw [hz] at hm
      xsep hm

end ConLecheX86.F2.Prove.F11.Iota.PA

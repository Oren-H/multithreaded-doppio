import ConLecheX86.F2.Prove.F9.PinsC.ReducePinCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.ArmsRead
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.ReducePinIface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt)

namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin

/-! ## Helpers of both cases -/

theorem pm_true {hs : List (BitVec 32)} {p : Nat} {cv : CValH} {w1 w2 : BitVec 64} {bw : List (BitVec 64)}
    {top : Nat} (hcv : CVAt bw top w1 (w2.toNat % 2 ^ 32) cv) (htop : top ≤ bw.length)
    (h0 : hslot hs (p + 3) = 0)
    (h : w1.extractLsb' 0 32 = hs.getD (p + 1) 0#32 ∧ w2.extractLsb' 0 32 = hs.getD (p + 2) 0#32 ∧
      ((h32 bw).drop (2 * (w1.toNat / 2 ^ 32) + 1)).take cv.lps.length = []) :
    pinMatchesM hs p cv.name cv.type cv.lps = true := by
  obtain ⟨hn, hl, ht⟩ := hcv
  obtain ⟨e1, e2, e3⟩ := h
  have hlen := lps_cells_len hl htop
  rw [e3, List.length_nil] at hlen
  simp only [pinMatchesM]
  rw [h0]
  simp only [hslots, List.range_zero, List.map_nil, decide_eq_true_eq, hslot]
  refine ⟨?_, ?_, List.length_eq_zero_iff.mp hlen.symm⟩
  · rw [← hn, ← e1, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · rw [← ht, ← e2, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

/-- A check step from a ghost to itself. -/
theorem checkStep_refl {T : Tables2} (x : QX T) : CheckStep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, rfl⟩

/-! ## The record `env_find` found (both cases) -/

/-- The environment's cells with ENV's word list in front. -/
def EnvRestE (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

def EnvRestR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

theorem envE_eq (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ EnvRestE S e := by
  unfold EnvCells EnvRestE; ac_rfl

theorem envR_eq (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ EnvRestR S e := by
  unfold EnvCells EnvRestR; ac_rfl

theorem crec_of [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hr : EnvRep st V img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (Ab : BitVec 64) (ws : List (BitVec 64)) (Rest : SepProp) (o lim : Nat),
      EnvCells S e = (Ab ↦₆₄* ws) ∗ Rest ∧ rax = Ab + BitVec.ofNat 64 (8 * o) ∧ rdx = Ab ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ Ab.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK Ab (8 * ws.length) := by
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · exact ⟨e.eb, e.ews, EnvRestE S e, o, e.et, envE_eq S e, h1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1⟩
  · exact ⟨e.rb, e.rws, EnvRestR S e, o, e.rt, envR_eq S e, h1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2),
      RdOK.of_wr ha.2.2.2⟩

/-- A counted list of the environment is a level-parameter list in DECL's form (the same words). -/
theorem lpsAt_of_list {ws : List (BitVec 64)} {lim p : Nat} {l : List Nat} (h : ListAt ws lim p l) :
    LpsAt ws lim p l := ⟨h.1, h.2.1, h.2.2⟩

/-- The check-step ghost with the fuel word lowered. -/
theorem qrep_fuel {T : Tables2} {x : QX T} {f' : Nat} (h : QRep x) (hf : f' ≤ x.f) : QRep { x with f := f' } :=
  ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩

theorem checkStep_fuel {T : Tables2} {x0 x : QX T} {f' : Nat} (h : CheckStep x0 x) (hf : f' ≤ x.f) :
    CheckStep x0 { x with f := f' } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, Nat.le_trans hf h10, h11, h12, h13⟩

theorem qacc_step [XHost] {T : Tables2} {x0 x : QX T} (h : CheckStep x0 x) (ha : QAcc x0) : QAcc x := by
  obtain ⟨h1, h2, -, h4, h5, -, -, h8, h9, -, -, h12, -⟩ := h
  unfold QAcc; rw [h1, h2, h4, h5, h8, h9, h12]; exact ha

/-- The lps list's address as the code forms it from a record of the environment (`movl 12(%rax), %esi; shlq $3,
%rsi; addq %rdx, %rsi`, the read at byte 4 of word `o + 1`). -/
theorem lps_addr_env (bb w : BitVec 64) :
    bb + BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> (8 * 4))) <<< 3 = bb + BitVec.ofNat 64 (8 * fld w 32 32) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hlt := w.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, fld,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  lia

theorem pm_true_env {hs : List (BitVec 32)} {p : Nat} {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH}
    (hc : CRecOK ws lim o c) (hlim : lim ≤ ws.length) (h0 : hslot hs (p + 3) = 0)
    (h : BitVec.setWidth 32 (ws.getD (o + 1) 0#64) = hs.getD (p + 1) 0#32 ∧
      BitVec.setWidth 32 (ws.getD (o + 2) 0#64) = hs.getD (p + 2) 0#32 ∧
      ((h32 ws).drop (2 * fld (ws.getD (o + 1) 0) 32 32 + 1)).take c.cv.lps.length = []) :
    pinMatchesM hs p c.cv.name c.cv.type c.cv.lps = true := by
  obtain ⟨-, hn, hl, ht, -⟩ := hc
  obtain ⟨e1, e2, e3⟩ := h
  have hlen := lps_cells_len (lpsAt_of_list hl) hlim
  rw [e3, List.length_nil] at hlen
  simp only [pinMatchesM]
  rw [h0]
  simp only [hslots, List.range_zero, List.map_nil, decide_eq_true_eq, hslot]
  refine ⟨?_, ?_, List.length_eq_zero_iff.mp hlen.symm⟩
  · rw [← hn, ← e1, BitVec.toNat_setWidth]; simp only [fld, Nat.pow_zero, Nat.div_one]; rfl
  · rw [← ht, ← e2, BitVec.toNat_setWidth]; simp only [fld, Nat.pow_zero, Nat.div_one]; rfl

/-- A term handle that decodes is an expression node (what `pin_term_guard`'s `sigE` asks). -/
theorem nodeE_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.node? h = some (.e v) := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewE hv⟩

theorem checkStep_trans {T : Tables2} {x y z : QX T} (h1 : CheckStep x y) (h2 : CheckStep y z) : CheckStep x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
    b9.trans a9, Nat.le_trans b10 a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14⟩

/-- `pin_term_guard`'s model reads only the store and the view. -/
theorem termGuardM_congr {T : Tables2} {x y : QX T} (h1 : x.st = y.st) (h2 : x.V = y.V) (e : Handle) :
    termGuardM x e = termGuardM y e := by
  simp only [termGuardM, crM, litN, litS, h1, h2]

/-- `movl %r13d, %edi` of a u32 value. -/
theorem zext_u32 {v : Nat} (hv : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-! ## The regions -/

variable [XHost] {A : ArmsI}

section Regions

variable {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin

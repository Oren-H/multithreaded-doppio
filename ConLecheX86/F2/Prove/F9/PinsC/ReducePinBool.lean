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

/-- The 24 bytes below `r` as three 8-byte regions (the three pushes). -/
theorem region24 (r : BitVec 64) :
    memRegion (r - BitVec.ofNat 64 24) 24 =
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, memRegion_split _ 8 _ (by decide),
    memRegion_split _ 8 _ (by decide)]
  congr 2 <;> try congr 1
  all_goals first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (congr 1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) | (congr 2; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))

theorem pm_true_of {hs : List (BitVec 32)} {p : Nat} {cv : CValH} {n t : BitVec 32} {as : List (BitVec 32)}
    (hn : n.toNat = cv.name) (ht : t.toNat = cv.type) (hlen : as.length = cv.lps.length)
    (hcnt : hslot hs (p + 3) = 0)
    (h : n = hs.getD (p + 1) 0#32 ∧ t = hs.getD (p + 2) 0#32 ∧ as = []) :
    pinMatchesM hs p cv.name cv.type cv.lps = true := by
  obtain ⟨e1, e2, e3⟩ := h
  subst e3
  have hl : cv.lps = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; lia)
  simp only [pinMatchesM, hslots, hcnt, List.range_zero, List.map_nil, hl, and_true, decide_eq_true_eq]
  exact ⟨by rw [← hn, e1]; rfl, by rw [← ht, e2]; rfl⟩

/-! ## Small facts of the helpers' cells -/

theorem rp_step_trans {T : Tables2} {a b c : QX T} (h1 : CheckStep a b) (h2 : CheckStep b c) : CheckStep a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
    b9.trans a9, Nat.le_trans b10 a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14⟩

theorem rp_tg_step {T : Tables2} {a b : QX T} (h : CheckStep a b) (e : Handle) : termGuardM b e = termGuardM a e := by
  obtain ⟨-, -, hst, -, -, hV, -⟩ := h
  simp only [termGuardM, crM, litN, litS, hst, hV]

theorem rp_qacc_step [XHost] {T : Tables2} {a b : QX T} (h : CheckStep a b) (hq : QAcc a) : QAcc b := by
  obtain ⟨e1, e2, -, e4, e5, -, -, e8, e9, -, -, e12, -⟩ := h
  unfold QAcc; rw [e1, e2, e4, e5, e8, e9, e12]; exact hq

theorem rp_b_true {b : Bool} {r : BitVec 64} (h : r = if b then 1#64 else 0#64)
    (hz : (BitVec.setWidth 32 r == 0#32) = false) : b = true := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; rw [h] at hz; exact absurd hz (by decide)
  · rfl

theorem rp_zext_v {v : Nat} (hv : v < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem rp_node_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ v, st.node? h = some (.e v) := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewE hv⟩

/-- A step of the core lifted to the arms' state changes only the core: the boundary view is the same. -/
theorem rp_liftC_view {C : CoreI} {α : Type} {m : WM C.CS α} {σ σ' : DS C} {a : α}
    (h : liftC C m σ = .ok (a, σ')) : view σ' = view σ := by
  unfold liftC at h
  split at h
  · cases h; rfl
  · cases h

/-- The environment's cells with ENV's word list taken out. -/
def rpEnvRestE (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

def rpEnvRestR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

theorem rp_env_E (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ rpEnvRestE S e := by
  unfold EnvCells rpEnvRestE; ac_rfl

theorem rp_env_R (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ rpEnvRestR S e := by
  unfold EnvCells rpEnvRestR; ac_rfl

theorem rp_crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hr : EnvRep st V img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (A : BitVec 64) (ws : List (BitVec 64)) (Rest : SepProp) (o lim : Nat),
      EnvCells S e = (A ↦₆₄* ws) ∗ Rest ∧ rax = A + BitVec.ofNat 64 (8 * o) ∧ rdx = A ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ A.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ WrOK A (8 * ws.length) := by
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · exact ⟨e.eb, e.ews, rpEnvRestE S e, o, e.et, rp_env_E S e, h1, h2, hc, hr.et_le, hr.eb_geom.2, ha.1⟩
  · exact ⟨e.rb, e.rws, rpEnvRestR S e, o, e.rt, rp_env_R S e, h1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), ha.2.2.2⟩

/-- A counted u32 list of the environment is one of DECL's form (the same words, the same reading). -/
theorem rp_listAt_lps {ws : List (BitVec 64)} {lim p : Nat} {l : List Nat} (h : ListAt ws lim p l) :
    ConLecheX86.Prove.F1.Decl.LpsAt ws lim p l := h

theorem rp_node_of_decodeN {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  cases hv : st.viewN? h with
  | none => rw [Store.decodeN.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewN hv⟩

theorem rp_qrep_f {T : Tables2} {x : QX T} {f' : Nat} (h : QRep x) (hf : f' ≤ x.f) : QRep { x with f := f' } :=
  ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩

theorem rp_step_f {T : Tables2} {x : QX T} {f' : Nat} (hf : f' ≤ x.f) : CheckStep x { x with f := f' } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf, rfl, rfl, rfl, rfl⟩

variable [XHost]

omit [XHost] in
theorem rp_lps_addr (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) <<< 3 = BitVec.ofNat 64 (8 * fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := w.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, fld,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  lia

section Regions

variable {A : ArmsI} {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPH A T)
  (x : AArgs A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H

local infix:70 " ↦w32 " => X86WP.Heap.pointsToWords32

end Regions

end ConLecheX86.F2.Prove.F9.PinsC.ReducePin

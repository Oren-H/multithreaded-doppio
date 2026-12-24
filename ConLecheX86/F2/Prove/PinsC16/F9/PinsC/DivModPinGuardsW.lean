import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinGuards
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinModel
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Model.NatPins
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt)
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-! ## The record words -/

omit [XHost] in
theorem gw_halves (a v : BitVec 64) :
    (a ↦₆₄ v) = ((a ↦₃₂ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ v.extractLsb' 32 32)) := by
  rw [pointsTo64_eq, pointsTo32_eq, pointsTo32_eq]
  have e := pointsToBytes_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    lia

abbrev gw_blkW (k f : Nat) : Nat := 256 * k + 16 + 16 * f

omit [XHost] in
theorem gw_blkAddr_eq (W : BitVec 64) (k f : Nat) : ConLecheX86.Prove.F9.PinsC.C16.blkAddr W k f = W + BitVec.ofNat 64 (8 * gw_blkW k f) := by
  unfold ConLecheX86.Prove.F9.PinsC.C16.blkAddr gw_blkW; congr 2; lia

omit [XHost] in
/-- PNSET's records around word `b` (the cell at `E`, the op block's word 0). -/
theorem gw_recs_cell (W : BitVec 64) (recs : List (BitVec 64)) (b : Nat) (hb : b < recs.length)
    (E : BitVec 64) (hE : E = W + BitVec.ofNat 64 (8 * b)) :
    (W ↦₆₄* recs) = (W ↦₆₄* recs.take b) ∗ (E ↦₆₄ recs.getD b 0#64) ∗ ((E + 8#64) ↦₆₄* recs.drop (b + 1)) := by
  rw [ConLecheX86.WordArrays.words_split W recs b hb]
  have e1 : W + BitVec.ofNat 64 b * 8#64 = E := by rw [hE]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1]

/-! ## The model's facts of the op block -/

omit [XHost] in
/-- A handle that decodes to a term is an expression node. -/
theorem gw_exprNode {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) : ExprNode st h := by
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some v => exact ⟨v, ConLecheX86.Link.node?_of_viewE hv⟩

omit [XHost] in
/-- An expression node of a well-formed store is below `2^32`. -/
theorem gw_lt32 {st : Store} (hwf : st.WF) {h : Handle} (hn : ExprNode st h) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := hn; (handle_bounds hwf hv).2

omit [XHost] in
/-- A name node of a well-formed store is below `2^32`. -/
theorem gw_lt32N {st : Store} (hwf : st.WF) {h : Handle} (hn : NameNode st h) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := hn; (handle_bounds hwf hv).2

omit [XHost] in
/-- The type pins of a decoding variant: name nodes and expression nodes. -/
theorem gw_tp_nodes {st : Store} {tps : List (Handle × Handle)} {l : List (Name × Expr)}
    (h : tps.mapM (DivModPinModel.tpDec st) = some l) : ∀ p ∈ tps, NameNode st p.1 ∧ ExprNode st p.2 := by
  intro p hp
  obtain ⟨b, hb⟩ := ConLecheX86.Link.mapM_some_mem h hp
  simp only [DivModPinModel.tpDec] at hb
  rcases h1 : st.decodeN p.1 with _ | n
  · rw [h1] at hb; simp [opt2] at hb
  rcases h2 : st.decodeE p.2 with _ | e
  · rw [h1, h2] at hb; simp [opt2] at hb
  exact ⟨DivModPin.node_of_decodeN h1, gw_exprNode h2⟩

omit [XHost] in
/-- The op block `f` of the parsed record `k`. -/
theorem gw_opblk {ps : Pins.PinSt} {recs : List (BitVec 64)} {k f : Nat} {q : Pins.PinSetH}
    (hR : ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK ps recs) (hq : ps.parsed[k]? = some q) (hf : f < 11) :
    ConLecheX86.Prove.Pins.OpBlockOK recs (gw_blkW k f) (q.pins.getD f 0) (q.proofs.getD f [])
      (q.typePins.getD f []) := by
  obtain ⟨_, _, hrec⟩ := hR
  have hk : k < ps.parsed.size := by
    rcases Nat.lt_or_ge k ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : ps.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have := (hrec k hk).2.2.2.2 f hf
  rw [he] at this
  exact this

omit [XHost] in
/-- The low half of a word holding a 32-bit number, zero-extended. -/
theorem gw_lo32 {n : Nat} (h : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n))).toNat = n := by
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  lia

omit [XHost] in
theorem gw_pinN {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : pinN (pack a b) = a := by
  unfold pinN
  rw [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.pack_toNat ha hb, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha]

omit [XHost] in
theorem gw_pinT {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : pinT (pack a b) = b := by
  unfold pinT
  rw [BitVec.toNat_ushiftRight, ConLecheX86.Prove.Store.pack_toNat ha hb, Nat.shiftRight_eq_div_pow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos 32), Nat.div_eq_of_lt ha, Nat.zero_add]

omit [XHost] in
/-- **The type-pin words of the op block read back as its type pins.** -/
theorem gw_dtPins {recs : List (BitVec 64)} {b pin : Nat} {prf : List Handle} {tps : List (Handle × Handle)}
    (hob : ConLecheX86.Prove.Pins.OpBlockOK recs b pin prf tps)
    (h32 : ∀ p ∈ tps, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32) (hlen : b + 12 + tps.length ≤ recs.length) (Aa : BitVec 64) :
    dtPins ⟨Aa, tps.length, (recs.drop (b + 12)).take tps.length⟩ = tps := by
  unfold dtPins
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop]; lia
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    have hw := hob.2.2.2.2.2.2 i h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some] at hw
    rw [hw]
    have hb := h32 tps[i] (List.getElem_mem h2)
    rw [gw_pinN hb.1 hb.2, gw_pinT hb.1 hb.2]

/-! ## `dm_tp_guard`'s cells lent from PNSET's records -/

/-- The owned form of `dm_tp_guard`'s cells. -/
def gw_dtOwn (a : DTArgs) : SepProp := ((a.A + 16#64) ↦₆₄ BitVec.ofNat 64 a.m) ∗ ((a.A + 96#64) ↦₆₄* a.ps)

open Classical in
/-- **What the caller lends to `dm_tp_guard`**: PNSET's records `W ↦₆₄* recs` when they lend the ghost's cells
(the call at hand), else the cells' owned form (any other ghost: `qC_lend` asks a lend for every ghost). -/
noncomputable def gw_own {T : Tables2} (W : BitVec 64) (recs : List (BitVec 64)) (c : QArgs T DTArgs) : SepProp :=
  if Lends (W ↦₆₄* recs) (DTCells c.a) then (W ↦₆₄* recs) else gw_dtOwn c.a

theorem gw_own_lends {T : Tables2} (W : BitVec 64) (recs : List (BitVec 64)) (c : QArgs T DTArgs) :
    Lends (gw_own W recs c) ((sigDT T).xcells c.a) := by
  show Lends _ (DTCells c.a)
  unfold gw_own
  split
  · next h => exact h
  · exact Lends.sepConj (Lends.pointsTo64 _ _) (Lends.pointsToWords64 _ _)

omit [XHost] in
theorem gw_own_pos {T : Tables2} {W : BitVec 64} {recs : List (BitVec 64)} {c : QArgs T DTArgs}
    (h : Lends (W ↦₆₄* recs) (DTCells c.a)) : gw_own W recs c = (W ↦₆₄* recs) := by
  unfold gw_own; simp only [h, ite_true]

/-- The post of a lent check opened (the lent cells first, then the check's cells). -/
theorem gw_open_lend {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A' B O F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A' ∗ B ∗ (C a ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A' ∗ B ∗ ((O ∗ ∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) := by
  have e : (O ∗ ∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F = (∃∗ a, ⌜φ a⌝ ∗ C a) ∗ (O ∗ F) := by
    rw [sepConj_comm O, sepConj_assoc]
  rw [e]
  exact ConLecheX86.Prove.F9.Decl.wpS_open1 h

omit [XHost] in
theorem gw_close {m : DataMem} {P X Y Rest Tgt : SepProp} (hm : m ⊨ P) (h1 : P ⊢ X ∗ Rest) (hXY : X ⊢ Y)
    (h2 : Y ∗ Rest ⊢ Tgt) : m ⊨ Tgt :=
  Satisfies.mono (entails_trans h1 (entails_trans (sepConj_mono_left hXY) h2)) hm

/-- A check's step keeps the access facts. -/
theorem gw_qacc {T : Tables2} {x x' : QX T} (h : CheckStep x x') (ha : QAcc x) : QAcc x' := by
  obtain ⟨hS, hB, -, himg, htv, -, -, he, hhs, -, -, hwb, -⟩ := h
  unfold QAcc at ha ⊢
  rw [hS, hB, himg, htv, he, hhs, hwb]
  exact ha

/-- The cut's facts kept, in a grown layout. -/
theorem gw_keep {x : AArgsR A RecK} {cv : CValH} {v : Handle} {hh : ReducibilityHint} {N : Name} {f : Nat}
    {σ : DS A.C} {g g' : A.G} (hK : Keep A x cv v hh N f σ g) (hg : A.Grows σ g σ g') (hl : A.LoOK g' x.lo)
    (hf : A.fv σ g' = A.fv σ g) : Keep A x cv v hh N f σ g' :=
  ⟨hK.hrec, hK.f8, hK.fN, hK.dN, hK.vD, hK.wf0, hK.env0, hK.same, A.grows_trans hK.grows hg, hl, hf.trans hK.fv⟩

/-- The pin and the type pins of the round's variant decode at the round's store (M6's `PinInv`, `decSet`). -/
theorem gw_dec {σ : DS A.C} {kr f : Nat} {q : Pins.PinSetH} {N : Name} (hds : PinsDSOKR A σ)
    (hq : σ.pst.parsed[kr]? = some q) (hfN : natDivModNames[f]? = some N) :
    ∃ ps : NatOpPinSet, (stOR A σ).decodeE (q.pins.getD f 0) = some (divModDeclPin ps N) ∧
      (q.typePins.getD f []).mapM (DivModPinModel.tpDec (stOR A σ)) = some (divModTypePins ps N) := by
  obtain ⟨-, ⟨-, hsz, hdec⟩, -, -⟩ := hds
  have hk : kr < σ.pst.parsed.size := by
    rcases Nat.lt_or_ge kr σ.pst.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : σ.pst.parsed[kr] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have h1 := hdec kr hk
  rw [he] at h1
  obtain ⟨ps, hps⟩ : ∃ ps, (Pins.pinsOfBuf σ.pst.buf)[kr]? = some ps :=
    ⟨_, List.getElem?_eq_getElem (by lia)⟩
  rw [hps] at h1
  obtain ⟨d1, -, d3⟩ := DivModPinModel.decSet_op h1 hfN
  exact ⟨ps, d1, d3⟩

omit [XHost] in
/-- `r13` after `movl 88(%rsp), %r13d; movl 92(%rsp), %eax; cmpl %eax, %r13d; cmovaq %rax, %r13`: `min ns np`. -/
theorem gw_min {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (if (BitVec.ofNat 32 b).ult (BitVec.ofNat 32 a) = true then BitVec.setWidth 64 (BitVec.ofNat 32 b)
      else BitVec.setWidth 64 (BitVec.ofNat 32 a)) = BitVec.ofNat 64 (min a b) := by
  split
  · next h =>
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  · next h =>
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia

section Regions

variable {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
  (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
  (hK : ∀ pins pst inl wk V ciF2, A.K.divModPinH pins pst inl wk V ciF2 =
      NatPins.checkDivModPinHF2 A.C pins pst inl V ciF2 ciF2.cv.name)
  (hP : PinsCIR A T) (hV : PinsVIR A T W) (hTno : ∀ S vi, SepProp.NoRO (T.cells S vi)) (hGE : GrowsExt A)

include hk hargs hacc hal hP hV hTno hGE in
theorem r_guards (hTG : (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hDTG : (dmTpGuardC T).Meets 0 (Kraken.Labels.label! "dm_tp_guard"))
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (kr : Nat)
    (q : Pins.PinSetH) (sps : List Handle) (stw spw : List (BitVec 32)) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.guards N f σ g stS kr q sps stw spw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hkp, ⟨hk8, hq, hbp, hst, hspo, hnp⟩, hlen, hW, hEx⟩ := hpre
  obtain ⟨hsr, hsw, hsa8, hstk8, h1904⟩ := stk_of hargs hacc hsp
  have ht : fpOf t = s.regs.rsp.toBitVec := hsp.symm
  have hA : A.Acc x.S x.B := hacc.1.1
  obtain ⟨h14t, h15t, -, hloA, -⟩ := hargs
  obtain ⟨enve, h₀⟩ := hkp.env0
  simp only [MemC, ACellsR]
  rw [ht]
  refine wpS_held (V := A.V x.S x.B σ g) (Rest := ?restH) ?entHF2 (fun hH => ?_)
  case entHF2 => xent
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hds, -, -⟩ := hV.pv x.S x.B σ g x.lo 0 hkp.lo hH
  obtain ⟨x0, recs, F, hsplit, hRok, hWfit, hWacc, hxS, hxB, hxst, hxV, hxlo, hrep, hqacc, hclC, -⟩ :=
    hV.splitR x.S x.B σ g x.lo hkp.lo hH
  refine DivModPin.wpS_weaken (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hsplit))) ?_
  have hf8 := hkp.f8
  have hbw : gw_blkW kr f ≤ 1920 := by unfold gw_blkW; lia
  have hb : gw_blkW kr f < recs.length := by rw [hRok.1]; lia
  have hE : s.regs.rbp.toBitVec = W + BitVec.ofNat 64 (8 * gw_blkW kr f) := by
    rw [hbp]; exact gw_blkAddr_eq W kr f
  have hob := gw_opblk hRok hq (Nat.lt_of_lt_of_le hf8 (by decide))
  obtain ⟨ps0, hdpin, hdtps⟩ := gw_dec hds hq hkp.fN
  have hwf0 : x0.st.WF2 := hrep.img.wf2
  have hwfσ : (stOR A σ).WF := by rw [← hxst]; exact hwf0.toWF
  have hpinE : ExprNode x0.st (q.pins.getD f 0) := by rw [hxst]; exact gw_exprNode hdpin
  have hpin32 : q.pins.getD f 0 < 2 ^ 32 := gw_lt32 hwf0.toWF hpinE
  have htpN := gw_tp_nodes hdtps
  have hfl : flOfR A x = (natLitStored x0.env, strLitKept x0.env, byteLitStored x0.env) := by
    have h₁ : EnvOKV (stOR A σ) (fvxR A x) x0.env := by
      have := hrep.okv; rw [hxst, hxV, hkp.fv] at this; exact this
    exact DivModPinModel.flags_eq hkp.wf0 h₀ h₁ (Keep.ext A hGE hkp)
  have hR0 : x0.V.ovl = [] → ConLecheX86.Link.ResOK x0.env x0.st := by
    intro hov
    rw [hxst]
    rw [hxV] at hov
    exact hP.res x.S x.B σ g hH x0.env (by have := hrep.okv; rw [hxst, hxV] at this; exact this) hov
  rw [gw_recs_cell W recs _ hb s.regs.rbp.toBitVec hE]
  simp only [StackCells, FrameCells]
  rw [gw_halves s.regs.rbp.toBitVec (recs.getD (gw_blkW kr f) 0#64)]
  have hWa : WrOK W (8 * 2048) := hWacc hA
  have hrdp : RdOK s.regs.rbp.toBitVec 8 := by
    refine RdOK.within_wr hWa ?_
    rw [hE, BitVec.add_comm W, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    lia
  xrun hk
  xcallHe hTG with (⟨x0, q.pins.getD f 0⟩ : QArgs T Handle) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
      hxlo]
    xnormt
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hal; rw [fp_eq hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14, hxS]; exact h14t, by rw [h15, hxB]; exact h15t, ⟨?_, hpinE⟩, hrep, ?_⟩
    · rw [show recs.getD (gw_blkW kr f) 0#64 = BitVec.ofNat 64 (q.pins.getD f 0) from hob.1]
      exact gw_lo32 hpin32
    · rw [hxlo]; show x.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia
  case hacc =>
    simp only [termGuardC, qC, sigE, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hqacc hA, trivial, by rw [hxlo]; exact hsa8⟩
  case hstk => simp only [Reg64s.get64]; exact hstk8
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 hres2
  simp only [termGuardC, qC, sigE, emp_sepConj] at hres2 ⊢
  refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun x1 hx1 => ?_)
  obtain ⟨hck1, hrep1⟩ := hx1
  obtain ⟨b1, hb1, hrb1⟩ := hres2
  have hb1v : s2.regs.rax.toBitVec = if b1 then 1#64 else 0#64 := hrb1
  have hT1 : termGuardH A.C (fvxR A x) (flOfR A x) (q.pins.getD f 0) σ.core = .ok (b1, σ.core) := by
    have h1 := DivModPinModel.termGuardH_of x0 (s := σ.core) (fl := flOfR A x) hxst.symm hwf0 hrep.okv hR0 hfl hb1
    rw [hxV, hkp.fv] at h1; exact h1
  have hst1 : x1.st = x0.st := hck1.2.2.1
  have hV1 : x1.V = x0.V := hck1.2.2.2.2.2.1
  have henv1 : x1.env = x0.env := hck1.2.2.2.2.2.2.1
  have hlo1x : x1.lo = x.lo := by rw [hck1.2.2.2.2.2.2.2.2.2.2.2.2.1, hxlo]
  xrun hk
  ·
    have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
    have hb1f : b1 = false := by
      cases b1
      · rfl
      · rw [hb1v] at hz; simp at hz
    subst hb1f
    obtain ⟨g1, hent1, hgr1, hfv1, hlo1⟩ := hclC x1 hck1 hrep1
    rw [gw_recs_cell W recs _ hb s.regs.rbp.toBitVec hE,
      gw_halves s.regs.rbp.toBitVec (recs.getD (gw_blkW kr f) 0#64)] at hent1
    xcut (.next N f σ g1 stS kr stw spw (npW sps))
    · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, gw_keep hkp hgr1 hlo1 hfv1, hk8, hst, hspo.1, hlen, ?_, hEx.stmts⟩
      rw [hW]
      exact DivModPinModel.guards_term_false _ _ sps hT1
    · simp only [MemC, StackCells, FrameCells, ACellsR]
      rw [hxlo] at hm; rw [ht]
      refine gw_close (Rest := ?Rest) hm ?h1 hent1 ?h2
      case h1 => xent
      case h2 => xent
    · simp only [rb]; lia
  ·
    have hnz : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
    have hb1t : b1 = true := by
      cases b1
      · rw [hb1v] at hnz; simp at hnz
      · rfl
    subst hb1t
    rw [← gw_halves s.regs.rbp.toBitVec (recs.getD (gw_blkW kr f) 0#64),
      ← gw_recs_cell W recs _ hb s.regs.rbp.toBitVec hE]
    have htl : (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length ≤ 4 := hob.2.2.2.2.1
    have hlenR : gw_blkW kr f + 12 + (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length ≤ recs.length := by rw [hRok.1]; lia
    obtain ⟨a0, ha0⟩ : ∃ a0 : DTArgs, a0 = ⟨W + BitVec.ofNat 64 (8 * gw_blkW kr f), (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length,
        (recs.drop (gw_blkW kr f + 12)).take (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length⟩ := ⟨_, rfl⟩
    have hpsl : a0.ps.length = (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length := by
      rw [ha0]; simp only [List.length_take, List.length_drop]; lia
    have hlend0 : Lends (W ↦₆₄* recs) (DTCells a0) := by
      have e : a0.ps = (recs.drop (gw_blkW kr f + 12)).take a0.ps.length := by rw [hpsl, ha0]
      have h := lends_dt W recs (gw_blkW kr f) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length a0.ps (by rw [hpsl]; exact hlenR)
        hob.2.2.1 e
      rw [ha0] at h ⊢; exact h
    have h32 : ∀ p ∈ ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f, p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 32 :=
      fun p hp => ⟨gw_lt32N hwfσ (htpN p hp).1, gw_lt32 hwfσ (htpN p hp).2⟩
    have hdt : dtPins a0 = ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f := by rw [ha0]; exact gw_dtPins hob h32 hlenR _
    have hDT := qC_lend hDTG hTno (gw_own W recs) (gw_own_lends W recs)
    xcallHe hDT with (⟨x1, a0⟩ : QArgs T DTArgs) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [qLC, lendC, qPass, gw_own_pos (c := ⟨x1, a0⟩) hlend0, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64, memRegion_zero, hlo1x, hxlo]
      xnormt
      xent
    case hal =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      have := hal; rw [fp_eq hsp] at this; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => rfl
    case hargs =>
      simp only [qLC, lendC, qC, sigDT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [h14, hck1.1, hxS]; exact h14t, by rw [h15, hck1.2.1, hxB]; exact h15t, ⟨?_, ?_, ?_, ?_, ?_⟩,
        hrep1, by rw [hlo1x]; show x.lo.toNat + 64 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; lia⟩
      · rw [hE, ha0]
      · rw [ha0]; dsimp only; lia
      · intro _; rw [hpsl, ha0]
      · rw [hpsl]; exact htl
      · intro w hw
        have hm : (pinN w, pinT w) ∈ dtPins a0 := by
          unfold dtPins; exact List.mem_map_of_mem hw
        rw [hdt] at hm
        rw [hst1, hxst]
        exact htpN _ hm
    case hacc =>
      simp only [qLC, lendC, qC, sigDT, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨gw_qacc hck1 (hqacc hA), ⟨?_, ?_⟩, by rw [hlo1x]; exact hsa8⟩
      · refine RdOK.within_wr hWa ?_
        rw [ha0]; dsimp only
        rw [BitVec.add_assoc, BitVec.add_comm W, BitVec.add_sub_cancel]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · refine RdOK.within_wr hWa ?_
        rw [hpsl, ha0]; dsimp only
        rw [BitVec.add_assoc, BitVec.add_comm W, BitVec.add_sub_cancel]
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hstk => simp only [Reg64s.get64]; exact hstk8
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14 h15 hkept, by xdrop hm'⟩))
    case hret =>
    intro s3 hres3
    simp only [qLC, lendC, qKeep] at hres3 ⊢
    rw [gw_own_pos (c := ⟨x1, a0⟩) hlend0]
    refine gw_open_lend (fun x2 hx2 => ?_)
    obtain ⟨hck2, hrep2⟩ := hx2
    obtain ⟨b2, hb2, hrb2⟩ := hres3
    have hb2v : s3.regs.rax.toBitVec = if b2 then 1#64 else 0#64 := hrb2
    have hTP : typePinsGuardHF2 A.C (fvxR A x) (flOfR A x) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f) σ.core = .ok (b2, σ.core) := by
      have h1 := DivModPinModel.typePinsGuardH_of x1 (s := σ.core) (fl := flOfR A x) (env := x0.env)
        (by rw [hst1, hxst]) (by rw [hst1]; exact hwf0) (by have := hrep1.okv; rw [henv1] at this; exact this)
        (by rw [hV1, hst1]; exact hR0) hfl (dtPins a0) (DivModPinModel.dmTpGuardM_go hb2)
      rw [hdt, hV1, hxV, hkp.fv] at h1; exact h1
    obtain ⟨g2, hent2, hgr2, hfv2, hlo2⟩ := hclC x2 (DivModPin.checkStep_trans hck1 hck2) hrep2
    xrun hk
    ·
      have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
      have hb2f : b2 = false := by
        cases b2
        · rfl
        · rw [hb2v] at hz; simp at hz
      subst hb2f
      xcut (.next N f σ g2 stS kr stw spw (npW sps))
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, gw_keep hkp hgr2 hlo2 hfv2, hk8, hst, hspo.1, hlen, ?_, hEx.stmts⟩
        rw [hW]
        exact DivModPinModel.guards_tp_false _ _ sps hT1 hTP
      · simp only [MemC, StackCells, FrameCells, ACellsR]
        rw [hlo1x] at hm; rw [ht]
        refine gw_close (Rest := ?Rest) hm ?h1 hent2 ?h2
        case h1 => xent
        case h2 => xent
      · simp only [rb]; lia
    ·
      have hnz : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
      have hb2t : b2 = true := by
        cases b2
        · rw [hb2v] at hnz; simp at hnz
        · rfl
      subst hb2t
      xcut (.cg N f σ g2 stS kr q sps stw spw 0)
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, gw_keep hkp hgr2 hlo2 hfv2, ⟨hk8, hq, hbp, hst, hspo, hnp⟩, hlen,
          trivial, ?_, Nat.zero_le _, ?_, hEx⟩
        · exact gw_min (by have := hst.2.1; lia) (by have := hspo.2.1; lia)
        · rw [hW]
          exact DivModPinModel.guards_tp_true _ _ sps hT1 hTP
      · simp only [MemC, StackCells, FrameCells, ACellsR]
        rw [hlo1x] at hm; rw [ht]
        refine gw_close (Rest := ?Rest) hm ?h1 hent2 ?h2
        case h1 => xent
        case h2 => xent
      · simp only [rb]; lia

end Regions

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinG

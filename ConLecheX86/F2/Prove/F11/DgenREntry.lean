import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Records
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The model of the entry -/

theorem csr_cons (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) (rc : RecShape)
    (rcs : List RecShape) :
    @classStreamRecs RState I mode fe (rc :: rcs) = (do
      I.checkConstantVal fe rc.cvR false false false
      let cvs ← @classStreamRecs RState I mode fe rcs
      pure (rc.cvR :: cvs)) := rfl

/-- **The value of `classStreamRecs`** is the recursors' common data. -/
theorem csr_val (I : IndCtx RState) (mode : ConLeche.CheckMode) (fe : EnvV) :
    ∀ (rs : List RecShape) (σ σ' : RState) (v : List CValH),
      @classStreamRecs RState I mode fe rs σ = .ok (v, σ') → v = rs.map (·.cvR)
  | [], σ, σ', v, h => by
    have h' : (Except.ok ([], σ) : Except Stop (List CValH × RState)) = .ok (v, σ') := h
    cases h'; rfl
  | rc :: rcs, σ, σ', v, h => by
    rw [csr_cons] at h
    cases hc : I.checkConstantVal fe rc.cvR false false false σ with
    | error e => rw [RM.bind_err hc] at h; cases h
    | ok p =>
      obtain ⟨u, σ1⟩ := p
      rw [RM.bind_ok hc] at h
      cases hr : @classStreamRecs RState I mode fe rcs σ1 with
      | error e => rw [RM.bind_err hr] at h; cases h
      | ok q =>
        obtain ⟨cvs, σ2⟩ := q
        rw [RM.bind_ok hr] at h
        have h' : (Except.ok (rc.cvR :: cvs, σ2) : Except Stop (List CValH × RState)) = .ok (v, σ') := h
        cases h'
        rw [csr_val I mode fe rcs σ1 _ cvs hr]
        rfl

variable (T : TierI)

/-- **The model at the end of the entry region.** -/
theorem entry_prog (a : IArgs T GA) {σ1 σ2 : RState} {cv : List CValH}
    (h1 : @targetRecPinsMkF2 RState T.I a.a.p a.a.block a.σ = .ok ((), σ1))
    (h2 : @classStreamRecs RState T.I a.a.mode a.fe a.a.p.recs σ1 = .ok (cv, σ2))
    (hk : a.a.p.k ≠ 0) :
    (a.a.p.large = false → FormersDone T a σ2) ∧ (a.a.p.large = true → GuardDone T a σ2) := by
  have hcv := csr_val T.I a.a.mode a.fe a.a.p.recs σ1 σ2 cv h2
  subst hcv
  have hk' : (a.a.p.k == 0) = false := by simpa using hk
  constructor
  · intro hl ms2 σa ctors σb hN hC hcnt rest σc elim σd hF hE
    refine ⟨ctorsLink_of hN hC, ?_⟩
    intro pre σ4 hP v σ' hR
    rw [List.drop_zero] at hF
    rw [List.nil_append] at hP hR
    unfold model genRecCheckF2
    unfold formersTysOf at hN hC
    rw [hl] at hE
    unfold g0Of at hP
    rw [RM.bind_ok h1, RM.bind_ok h2]
    simp only [hk', hl, Bool.false_eq_true, ↓reduceIte]
    rw [RM.bind_ok hN, RM.bind_ok hC]
    simp only [hcnt, beq_self_eq_true, ↓reduceIte]
    rw [RM.bind_ok hF, RM.bind_ok hE, RM.bind_ok hP]
    exact hR
  · intro hl σ3 hG ms2 σa ctors σb hN hC hcnt rest σc elim σd hF hE
    refine ⟨ctorsLink_of hN hC, ?_⟩
    intro pre σ4 hP v σ' hR
    rw [List.drop_zero] at hF
    rw [List.nil_append] at hP hR
    unfold formersTysOf at hN hC
    rw [hl] at hE
    unfold g0Of at hP
    unfold model genRecCheckF2
    rw [RM.bind_ok h1, RM.bind_ok h2]
    simp only [hk', hl, Bool.false_eq_true, ↓reduceIte]
    rw [RM.bind_ok hG]
    simp only [↓reduceIte]
    rw [RM.bind_ok hN, RM.bind_ok hC]
    simp only [hcnt, beq_self_eq_true, ↓reduceIte]
    rw [RM.bind_ok hF, RM.bind_ok hE, RM.bind_ok hP]
    exact hR

section Machine

variable [XHost]

structure LawsE (P : Ph T) (a : IArgs T GA) {PA SA : Type} (ps : ISig PA Unit) (pA : PA)
    (ss : ISig SA (List CValH)) (sA : SA) : Prop where
  /-- [6-12]: the argument registers. -/
  regs : ∀ σ t, P.sig.regs σ a.a t → t.regs.rdi.toBitVec = a.a.pa ∧ t.regs.rdx.toBitVec = a.a.pL ∧
    t.regs.rcx.toBitVec = a.a.tblA ∧ t.regs.r8.toBitVec = a.a.ntbl ∧ t.regs.r9.toBitVec = a.a.rdA ∧
    (t.regs.rsi.toBitVec.setWidth 32).toNat = (if a.a.nestedBit then 1 else 0)
  /-- [14], [16]: the callees' registers (`rdi = p`) at a later model state. -/
  ps_regs : ∀ (σ : RState) (t : MachineData), a.σ.store.Ext σ.store → t.regs.rdi.toBitVec = a.a.pa →
    ps.regs σ pA t
  ss_regs : ∀ (σ : RState) (t : MachineData), a.σ.store.Ext σ.store → t.regs.rdi.toBitVec = a.a.pa →
    ss.regs σ sA t
  /-- [14], [16]: the argument records, as the callees take them: `ib_target_pins`' as a read-only copy beside
  them, with `Z` what the copy leaves over (its views have witnesses of their own; copy and `Z` are dropped after
  the call, `sat_drop_left`), `ib_class_stream_recs`' split off. -/
  xc_pins : ∃ Z, P.sig.xcells a.a ⊢ ps.xcells pA ∗ Z ∗ P.sig.xcells a.a
  xc_srs : ∃ X, P.sig.xcells a.a = ss.xcells sA ∗ X
  xacc_pins : P.sig.xacc a.a → ps.xacc pA
  xacc_srs : P.sig.xacc a.a → ss.xacc sA
  /-- [17], [20]: the SHAPE header (SH_K, SH_BITS bit 0); [23-24]: RD's words (RD_NCLS at byte 4, RD_MS word 3);
  read-only, with their access facts. -/
  hdr : ∃ (hdr rdw : List (BitVec 64)) (X : SepProp),
    P.sig.xcells a.a = (a.a.pa ↦₆₄ᵣ* hdr) ∗ (a.a.rdA ↦₆₄ᵣ* rdw) ∗ X ∧
    hdr.length = shWords ∧ ShK a.a.p hdr ∧ ShLarge a.a.p hdr ∧ rdw.length = 4 ∧
    (hi32 rdw 0).toNat = a.a.ms.length ∧ rdw.getD 3 0#64 = a.a.msA ∧
    (P.sig.xacc a.a → RdOK a.a.pa (8 * hdr.length) ∧ RdOK a.a.rdA (8 * rdw.length))
  /-- the callees give nothing back in the room but bytes (contents any) and keep the view. -/
  out_pins : ∀ s rt rt', ps.out pA () s rt rt' = memRegion rt (rt'.toNat - rt.toNat)
  out_srs : ∀ v s rt rt', ss.out sA v s rt rt' = memRegion rt (rt'.toNat - rt.toNat)
  view_pins : ∀ fe, ps.view pA fe () = fe
  view_srs : ∀ fe v, ss.view sA fe v = fe
  /-- [1-5], [14], [16]: the frame (120), the return cell (8), the callees' own. -/
  need_pins : ps.need + 128 ≤ P.sig.need
  need_srs : ss.need + 128 ≤ P.sig.need
  /-- [21], [24]: the room's new bytes at the two cuts the region reaches (nothing made yet). -/
  made_any : ∀ g : G T, P.made .any a g = memRegion a.rt (g.rt.toNat - a.rt.toNat)
  made_formers : ∀ g : G T, P.made .formers a g = memRegion a.rt (g.rt.toNat - a.rt.toNat)

syntax "xdropD " term : tactic
macro_rules
  | `(tactic| xdropD $h) => `(tactic| (have h0 := ConLecheX86.Prove.F7.any_frame $h; repeat (first | with_reducible exact h0 | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

syntax "xcallIED " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIED $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

omit [XHost] in
theorem sat_sepExists {α : Sort _} {P : α → SepProp} {m : DataMem} (h : (∃∗ x, P x).Satisfies m) :
    ∃ x, (P x).Satisfies m := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨x, hx⟩ := (SepProp.holds_sepExists_iff).1 hp
  exact ⟨x, hh, hx, hm⟩

theorem wpS_sepExists {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  wpS_conseq (fun _ hm => sat_sepExists hm) (wpS_exists h)

omit [XHost] in
theorem bit0_of_and_zero {x : BitVec 32} (h : x &&& 1#32 = 0#32) : x.getLsbD 0 = false := by
  have := congrArg (fun y => y.getLsbD 0) h
  simpa using this

omit [XHost] in
theorem bit0_of_and_ne {x : BitVec 32} (h : (x &&& 1#32 == 0#32) = false) : x.getLsbD 0 = true := by
  cases hb : x.getLsbD 0
  · exfalso
    have : x &&& 1#32 = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h0 : i = 0
      · subst h0; simp only [BitVec.getLsbD_and, hb, Bool.false_and, BitVec.getLsbD_zero]
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, h0]
    simp [this] at h
  · rfl

omit [XHost] in
theorem ne_zero_of_lo32 {x : BitVec 64} {k : Nat} (hK : (BitVec.setWidth 32 x).toNat = k)
    (h : (BitVec.setWidth 32 (x >>> 0) == 0#32) = false) : k ≠ 0 := by
  intro h0
  subst h0
  simp only [BitVec.ushiftRight_zero, beq_eq_false_iff_ne, ne_eq] at h
  exact h (BitVec.eq_of_toNat_eq (by simpa using hK))

omit [XHost] in
/-- The 11 slots of the frame as single cells. -/
theorem slots11 (r : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : BitVec 64) :
    ((r - 120#64) ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]) =
      (((r - 120#64) ↦₆₄ w0) ∗ ((r - 112#64) ↦₆₄ w1) ∗ ((r - 104#64) ↦₆₄ w2) ∗ ((r - 96#64) ↦₆₄ w3) ∗
        ((r - 88#64) ↦₆₄ w4) ∗ ((r - 80#64) ↦₆₄ w5) ∗ ((r - 72#64) ↦₆₄ w6) ∗ ((r - 64#64) ↦₆₄ w7) ∗
        ((r - 56#64) ↦₆₄ w8) ∗ ((r - 48#64) ↦₆₄ w9) ∗ ((r - 40#64) ↦₆₄ w10)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  have e1 : r - 120#64 + 8#64 = r - 112#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : r - 112#64 + 8#64 = r - 104#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 104#64 + 8#64 = r - 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 96#64 + 8#64 = r - 88#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 88#64 + 8#64 = r - 80#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 80#64 + 8#64 = r - 72#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r - 72#64 + 8#64 = r - 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r - 64#64 + 8#64 = r - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e9 : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e10 : r - 48#64 + 8#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

def MemE (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (r0 : BitVec 64) (ws : List (BitVec 64))
    (x : KImg T.V) (φ : Nat) (rt : BitVec 64) (XC : SepProp) : SepProp :=
  (r0 ↦₆₄ ra.toBitVec) ∗ ((r0 - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r0 - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((r0 - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r0 - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r0 - 120#64) ↦₆₄* ws) ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗ XC ∗
    memRegion a.rt (rt.toNat - a.rt.toNat) ∗ memRegion a.lo ((r0 - 120#64).toNat - a.lo.toNat) ∗ R

omit [XHost] in
/-- **Satisfaction drops a left part** (satisfaction is not exact: `KMatches` of a union gives it of each side). -/
theorem sat_drop_left {P Q : SepProp} {m : DataMem} (h : m ⊨ P ∗ Q) : m ⊨ Q := by
  obtain ⟨h0, ⟨h1, h2, hd, rfl, -, hQ⟩, hk⟩ := h
  exact ⟨h2, hQ, hk.union_right hd⟩

omit [XHost] in
/-- `MemE` is monotone in its argument records. -/
theorem memE_x_mono {X Y : SepProp} (hXY : X ⊢ Y) {a : IArgs T GA} {R : SepProp} {ra : Int64} {t : MachineData}
    {r0 : BitVec 64} {ws : List (BitVec 64)} {x : KImg T.V} {φ : Nat} {rt : BitVec 64} :
    MemE T a R ra t r0 ws x φ rt X ⊢ MemE T a R ra t r0 ws x φ rt Y :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left hXY)))))))))

open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- **The region `entry`** [1-24]. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) {PA SA : Type} (ps : ISig PA Unit) (pA : PA) (ss : ISig SA (List CValH)) (sA : SA)
    (L : LawsE T P a ps pA ss sA)
    (hP : (ibEC T ps (fun _ _ => @targetRecPinsMkF2 RState T.I a.a.p a.a.block) (fun _ => True)
      (fun y _ _ x' => x'.env = y.x.env)).Meets 0 (Kraken.Labels.label! "ib_target_pins"))
    (hS : (ibEC T ss (fun _ fe => @classStreamRecs RState T.I a.a.mode fe a.a.p.recs) (fun _ => True)
      (fun y _ _ x' => x'.env = y.x.env)).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs")) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  obtain ⟨hdi, hdx, hcx, h8, h9, hsi⟩ := L.regs _ _ hregs
  have hneedP := L.need_pins
  have hneedS := L.need_srs
  have hneed' : a.lo.toNat + P.sig.need ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h120 : a.lo.toNat + 120 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) h120
  have hpre_eq : (C T P).pre a t.noMem = (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
      IbRoom a.S a.rb a.rt a.rl ∗ P.sig.xcells a.a ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) := rfl
  rw [hpre_eq, ← hsp, frame15 h120]
  simp only [downCells, Nat.reduceAdd, Nat.reduceMul]
  rw [memRegion_eight (s.regs.rsp.toBitVec - BitVec.ofNat 64 88), memRegion_eight (s.regs.rsp.toBitVec - BitVec.ofNat 64 80),
    memRegion_eight (s.regs.rsp.toBitVec - BitVec.ofNat 64 72), memRegion_eight (s.regs.rsp.toBitVec - BitVec.ofNat 64 64),
    memRegion_eight (s.regs.rsp.toBitVec - BitVec.ofNat 64 56), memRegion_eight (s.regs.rsp.toBitVec - BitVec.ofNat 64 48),
    memRegion_eight (s.regs.rsp.toBitVec - BitVec.ofNat 64 40)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply wpS_sepExists; intro v10
  apply wpS_sepExists; intro v9
  apply wpS_sepExists; intro v8
  apply wpS_sepExists; intro v7
  apply wpS_sepExists; intro v6
  apply wpS_sepExists; intro v5
  apply wpS_sepExists; intro v4
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  obtain ⟨Zp, hZp⟩ := L.xc_pins
  obtain ⟨Xs, hXs⟩ := L.xc_srs
  have hExt0 : a.σ.store.Ext a.σ.store := ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hsub120 : (s.regs.rsp.toBitVec - 120#64).toNat = s.regs.rsp.toBitVec.toNat - 120 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 120#64 - 8#64) := by
    have := harea.below (n := 128) (by lia)
    rwa [show s.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 120#64 - 8#64 by
      show s.regs.rsp.toBitVec - BitVec.ofNat 64 128 = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hal' : (s.regs.rsp.toBitVec - 120#64).toNat % 16 = 0 := by lia
  xrun hk
  refine wpS_conseq (M' := (MemE T a R ra t s.regs.rsp.toBitVec
    [BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec), s.regs.rdx.toBitVec, s.regs.rcx.toBitVec,
      s.regs.r8.toBitVec, v4, v5, v6, v7, v8, v9, v10] a.x a.φ a.rt (ps.xcells pA ∗ Zp ∗ P.sig.xcells a.a)).Satisfies)
    (fun m hm => ?_) ?_
  · refine SepProp.Satisfies.mono (memE_x_mono T hZp) ?_
    unfold MemE
    rw [slots11, Nat.sub_self, memRegion_zero, emp_sepConj]
    rw [hbx, hbp, h12, h13] at hm
    xsep hm
  unfold MemE
  xcallIED hP with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl, pA⟩ : IArgs T PA) (frame := F1)
  case hmem => simp only [IAt]; xent
  case hxargs => exact trivial
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact L.ps_regs _ _ hExt0 hdi
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + ps.need + 8 ≤ (s.regs.rsp.toBitVec - 120#64).toNat; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact L.xacc_pins hxa
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · xdropD hm'
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    cases v
    rw [L.view_pins] at hrep1
    refine wpS_conseq (M' := (MemE T a R ra t s.regs.rsp.toBitVec
      [BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec), s.regs.rdx.toBitVec, s.regs.rcx.toBitVec,
        s.regs.r8.toBitVec, v4, v5, v6, v7, v8, v9, v10] x1 φ1 rt1 (ss.xcells sA ∗ Xs)).Satisfies)
      (fun m hm => ?_) ?_
    · simp only [IAt, L.out_pins] at hm
      unfold MemE
      rw [← hXs, ← junk_join (Nat.le_refl _) hrt1]
      refine sat_drop_left (P := ps.xcells pA ∗ Zp) ?_
      xsep hm
    unfold MemE
    xrun hk
    xcallIED hS with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl, sA⟩ : IArgs T SA) (frame := F2)
    case hmem => simp only [IAt]; xent
    case hxargs => exact trivial
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact L.ss_regs _ _ hext1 hdi
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + ss.need + 8 ≤ (s.regs.rsp.toBitVec - 120#64).toNat; lia
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono hrt1 hroom1.le2
    case hxacc => exact L.xacc_srs hxa
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · xdropD hm'
    case hret =>
      intro s2 cv σ2 x2 φ2 rt2 hM2 _ hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
      have henv : x2.env = a.x.env := henv2.trans henv1
      rw [L.view_srs] at hrep2
      obtain ⟨hdr, rdw, X, hXC, hlen, hK, hL, hrl, hn, hms, hracc'⟩ := L.hdr
      refine wpS_conseq (M' := (MemE T a R ra t s.regs.rsp.toBitVec
        [BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec), s.regs.rdx.toBitVec, s.regs.rcx.toBitVec,
          s.regs.r8.toBitVec, v4, v5, v6, v7, v8, v9, v10] x2 φ2 rt2
          ((a.a.pa ↦₆₄ᵣ* hdr) ∗ (a.a.rdA ↦₆₄ᵣ* rdw) ∗ X)).Satisfies)
        (fun m hm => ?_) ?_
      · simp only [IAt, L.out_srs] at hm
        unfold MemE
        rw [← hXC, hXs, ← junk_join hrt1 hrt2]
        xsep hm
      have hdi' : s.regs.rdi.toBitVec = a.a.pa := hdi
      have h9' : s.regs.r9.toBitVec = a.a.rdA := h9
      have hrh : RdOK s.regs.rdi.toBitVec (8 * hdr.length) := by rw [hdi']; exact (hracc' hxa).1
      have hrr : RdOK s.regs.r9.toBitVec (8 * rdw.length) := by rw [h9']; exact (hracc' hxa).2
      have hhl : 3 < hdr.length := by rw [hlen]; decide
      have hrl' : 3 < rdw.length := by rw [hrl]; decide
      have hK' : (BitVec.setWidth 32 (hdr.getD 0 0#64)).toNat = a.a.p.k := hK
      have hL' : (BitVec.setWidth 32 (hdr.getD 3 0#64)).getLsbD 0 = a.a.p.large := hL
      have hn' : (BitVec.setWidth 32 (rdw.getD 0 0#64 >>> 32)).toNat = a.a.ms.length := hn
      have hn32 := (BitVec.setWidth 32 (rdw.getD 0 0#64 >>> 32)).isLt
      have hext2' : a.σ.store.Ext σ2.store :=
        ⟨fun h e he => hext2.nodes h e (hext1.nodes h e he), Nat.le_trans hext1.top hext2.top,
          hext2.cap.trans hext1.cap, hext2.ctx.trans hext1.ctx⟩
      have hext2'_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ2.store a.x.img x2.img :=
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk
      have hgeo2' : IGeom T a.x x2 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2
      have hφ2' : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1
      have hrt2' : a.rt.toNat ≤ rt2.toNat := Nat.le_trans hrt1 hrt2
      have hsi64 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat =
          (if a.a.nestedBit = true then 1 else 0) := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hsi
      unfold MemE
      rw [← hdi', ← h9', slots11]
      xrun hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (by xdropD hm)
      case ht =>
        rename_i hb1 _ hb2
        have hk0 := ne_zero_of_lo32 hK' hb1
        have hlg : a.a.p.large = false := by
          rw [← hL']; exact bit0_of_and_zero (by simpa only [BitVec.ushiftRight_zero] using hb2)
        xcut (.formers (⟨σ2, x2, φ2, rt2, 0,
          [BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec), s.regs.rdx.toBitVec,
            s.regs.rcx.toBitVec, s.regs.r8.toBitVec, v4, v5, v6, v7, v8, v9, v10], [], [], [], 0⟩ : G T))
        · refine ⟨⟨?_, hdi', h9', h14', h15', by first | rfl | exact hdf, hkept, by rw [← h14']; exact h14,
            by rw [← h15']; exact h15, ⟨s.noMem, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, rfl, hsi64, hdx, hcx,
            h8, hrep2, hgeo2', hka2, hext2', hφ2', hext2'_pk, hrt2', hroom2⟩, trivial, (entry_prog T a hM1 hM2 hk0).1 hlg,
            henv⟩
          rw [← hsp]; try exact (BitVec.sub_add_cancel _ _).symm
        · unfold Mem
          dsimp only
          first
            | (rw [slots11]; rw [L.made_formers, hXC, ← hdi', ← h9']; dsimp only; first | xsep hm | (xnormt; xsep hm))
            | (xnormt; rw [slots11]; rw [L.made_formers, hXC, ← hdi', ← h9']; dsimp only; first | xsep hm | (xnormt; xsep hm))
        · show 6 * B + 0 < 9 * B
          unfold B; lia
      rename_i hb1 _ hb2
      have hk0 := ne_zero_of_lo32 hK' hb1
      have hlg : a.a.p.large = true := by
        rw [← hL']; exact bit0_of_and_ne (by simpa only [BitVec.ushiftRight_zero] using hb2)
      xcut (.any (⟨σ2, x2, φ2, rt2, 0,
        [BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec), s.regs.rdx.toBitVec,
          s.regs.rcx.toBitVec, s.regs.r8.toBitVec, v4, v5, v6, v7, v8, v9, v10], [], [], [], 0⟩ : G T))
      · refine ⟨⟨?_, hdi', h9', h14', h15', by first | rfl | exact hdf, hkept, by rw [← h14']; exact h14,
          by rw [← h15']; exact h15, ⟨s.noMem, hsp, hargs, hacc⟩, by rw [← hsp]; exact hal, rfl, hsi64, hdx, hcx,
          h8, hrep2, hgeo2', hka2, hext2', hφ2', hext2'_pk, hrt2', hroom2⟩, ⟨Nat.zero_le _, ?_, ?_, rfl, rfl⟩,
          hlg, (entry_prog T a hM1 hM2 hk0).2 hlg, henv⟩
        · rw [← hsp]; try exact (BitVec.sub_add_cancel _ _).symm
        · rw [hms]; simp
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (rdw.getD 0 0#64 >>> 32))).toNat = a.a.ms.length - 0
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hn32 (by decide)), hn', Nat.sub_zero]
      · unfold Mem
        dsimp only
        first
          | (rw [slots11]; rw [L.made_any, hXC, ← hdi', ← h9']; dsimp only; first | xsep hm | (xnormt; xsep hm))
          | (xnormt; rw [slots11]; rw [L.made_any, hXC, ← hdi', ← h9']; dsimp only; first | xsep hm | (xnormt; xsep hm))
      · show 8 * B + (a.a.ms.length - 0) < 9 * B
        unfold B; lia

end Machine

end ConLecheX86.F2.Prove.F11.Dgen

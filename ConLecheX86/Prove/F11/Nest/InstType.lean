import ConLecheX86.Prove.F11.Nest.Contracts2
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.Env.Contracts
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.Prove.F11.InstPisWithC
import ConLecheX86.Prove.F11.KCallees
import ConLecheX86.Prove.F9.LpsHas
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F11.NestOccForms
import ConLecheX86.Prove.F11.StreamForm
import ConLecheX86.Prove.F7.OffCycle
import ConLecheX86.Prove.F11.Nest.InstTypeBinders
import ConLecheX86.Prove.F7.KEnv
import ConLecheX86.Prove.F11.LeafCall
import ConLecheX86.Prove.F11.G4Callees
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Heap.Store

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F11.Nest.InstType

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

/-! ## The NCTX opened -/

/-- The NCTX's lists (`NctxFix` without its words). -/
def NRest [XHost] (cw : List (BitVec 64)) (ctx : NestCtx) (holes : List Handle) : SepProp :=
  HsRO (cw.getD 1 0#64) ctx.names ∗ LpsRO (cw.getD 2 0#64) ctx.lps ∗
    HsRO (cw.getD 4 0#64) ctx.params ∗ NsRO (cw.getD 5 0#64) ctx.nIdxs ∗
    HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ HsRO (cw.getD 9 0#64) holes

/-- The NCTX words' facts (`NctxFix`'s pure part). -/
def NcwOK [XHost] (C : BitVec 64) (cw : List (BitVec 64)) (ctx : NestCtx) (holes : List Handle) : Prop :=
  cw.length = 11 ∧ (lo32 cw 0).toNat = ctx.names.length ∧ (hi32 cw 0).toNat = ctx.nP ∧
      ctx.params.length = ctx.nP ∧ ctx.nIdxs.length = ctx.names.length ∧
      ctx.formers.length = ctx.names.length ∧ holes.length = ctx.names.length ∧
      (cw.getD 3 0#64).toNat = ctx.lps.length ∧ (lo32 cw 7).toNat = ctx.sort ∧ (hi32 cw 7).toNat = ctx.lvls ∧
      cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64) ∧ cw.getD 10 0#64 = 0#64 ∧ RdOK C 88

variable [XHost]

theorem nctxFix_eq (C : BitVec 64) (ctx : NestCtx) (holes : List Handle) :
    NctxFix C ctx holes = ∃∗ cw, ⌜NcwOK C cw ctx holes⌝ ∗ ((C ↦₆₄ᵣ* cw) ∗ NRest cw ctx holes) := rfl

omit [XHost] in
/-- The stack area at the frame of `ib_nest_inst_type` (four pushed words and 40 bytes), from the frame's `rsp` `r`
(the entry's `r + 72`): nine cells of 8 bytes and the area below. -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ (r + 72#64).toNat) :
    memRegion lo ((r + 72#64).toNat - lo.toNat) =
      memRegion (r + 64#64) 8 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 48#64) 8 ∗ memRegion (r + 40#64) 8 ∗
        memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 16#64) 8 ∗ memRegion (r + 8#64) 8 ∗
          memRegion r 8 ∗ memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  have h72 : (r + 72#64).toNat = r.toNat + 72 := by
    have : (r + 72#64).toNat = (r.toNat + 72) % 2 ^ 64 := by rw [BitVec.toNat_add]; rfl
    have : lo.toNat + 72 ≤ (r.toNat + 72) % 2 ^ 64 := by lia
    have : r.toNat + 72 < 2 ^ 64 := by
      rcases Nat.lt_or_ge (r.toNat + 72) (2 ^ 64) with h' | h'
      · exact h'
      · rw [Nat.mod_eq_sub_mod h'] at this
        have : (r.toNat + 72 - 2 ^ 64) % 2 ^ 64 = r.toNat + 72 - 2 ^ 64 := Nat.mod_eq_of_lt (by lia)
        lia
    lia
  have hk : ∀ k : Nat, k ≤ 72 → (r + BitVec.ofNat 64 k).toNat = r.toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by lia)]
    exact Nat.mod_eq_of_lt (by lia)
  have j : ∀ (a b : BitVec 64) (k : Nat), a.toNat ≤ b.toNat → b.toNat + k = (b + BitVec.ofNat 64 k).toNat →
      memRegion a ((b + BitVec.ofNat 64 k).toNat - a.toNat) =
        memRegion b k ∗ memRegion a (b.toNat - a.toNat) := by
    intro a b k hab hbk
    have e := junk_join (a := a) (b := b) (c := b + BitVec.ofNat 64 k) hab (by lia)
    rw [← e, sepConj_comm]
    congr 2
    lia
  have e64 : r + 72#64 = (r + 64#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e56 : r + 64#64 = (r + 56#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e48 : r + 56#64 = (r + 48#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e40 : r + 48#64 = (r + 40#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : r + 40#64 = (r + 32#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : r + 32#64 = (r + 24#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : r + 24#64 = (r + 16#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : r + 16#64 = (r + 8#64) + BitVec.ofNat 64 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : r + 8#64 = r + BitVec.ofNat 64 8 := rfl
  have t64 : (r + 64#64).toNat = r.toNat + 64 := hk 64 (by lia)
  have t56 : (r + 56#64).toNat = r.toNat + 56 := hk 56 (by lia)
  have t48 : (r + 48#64).toNat = r.toNat + 48 := hk 48 (by lia)
  have t40 : (r + 40#64).toNat = r.toNat + 40 := hk 40 (by lia)
  have t32 : (r + 32#64).toNat = r.toNat + 32 := hk 32 (by lia)
  have t24 : (r + 24#64).toNat = r.toNat + 24 := hk 24 (by lia)
  have t16 : (r + 16#64).toNat = r.toNat + 16 := hk 16 (by lia)
  have t8 : (r + 8#64).toNat = r.toNat + 8 := hk 8 (by lia)
  rw [e64, j _ _ 8 (by rw [t64]; lia) (by rw [← e64, h72, t64]),
    e56, j _ _ 8 (by rw [t56]; lia) (by rw [← e56, t64, t56]),
    e48, j _ _ 8 (by rw [t48]; lia) (by rw [← e48, t56, t48]),
    e40, j _ _ 8 (by rw [t40]; lia) (by rw [← e40, t48, t40]),
    e32, j _ _ 8 (by rw [t32]; lia) (by rw [← e32, t40, t32]),
    e24, j _ _ 8 (by rw [t24]; lia) (by rw [← e24, t32, t24]),
    e16, j _ _ 8 (by rw [t16]; lia) (by rw [← e16, t24, t16]),
    e8, j _ _ 8 (by rw [t8]; lia) (by rw [← e8, t16, t8]),
    e0, j _ _ 8 (by lia) (by rw [← e0, t8])]

/-- One word of a read-only word list taken out, at its byte offset. -/
theorem wordsRO_at (C : BitVec 64) (cw : List (BitVec 64)) (i : Nat) (hi : i < cw.length) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ* cw.take i) ∗ ((C + BitVec.ofNat 64 (8 * i)) ↦₆₄ᵣ cw.getD i 0#64) ∗
      ((C + BitVec.ofNat 64 (8 * i) + 8#64) ↦₆₄ᵣ* cw.drop (i + 1)) := by
  rw [wordsRO_split C cw i, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), List.drop_eq_getElem_cons hi,
    pointsToWords64RO_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The NCTX's word 7 (`NC_SORT` at byte 56, `NC_LVLS` at 60) taken out. -/
theorem cw_at7 (C : BitVec 64) (cw : List (BitVec 64)) (h : cw.length = 11) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ* cw.take 7) ∗ ((C + 56#64) ↦₆₄ᵣ cw.getD 7 0#64) ∗
      ((C + 56#64 + 8#64) ↦₆₄ᵣ* cw.drop 8) :=
  wordsRO_at C cw 7 (by lia)

theorem cw_at7' (C : BitVec 64) (cw : List (BitVec 64)) (h : cw.length = 11) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ* cw.take 7) ∗ ((C + 56#64) ↦₆₄ᵣ cw.getD 7 0#64) ∗
      ((C + 64#64) ↦₆₄ᵣ* cw.drop 8) := by
  rw [cw_at7 C cw h, show C + 56#64 + 8#64 = C + 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The ten frame cells given back as regions (at the return). -/
theorem cells_to_mr {r ra b0 b1 b2 b3 w0 w1 w2 w3 w4 : BitVec 64} {Q : SepProp} :
    (((r + 72#64) ↦₆₄ ra) ∗ ((r + 64#64) ↦₆₄ b0) ∗ ((r + 56#64) ↦₆₄ b1) ∗ ((r + 48#64) ↦₆₄ b2) ∗
      ((r + 40#64) ↦₆₄ b3) ∗ ((r + 32#64) ↦₆₄ w0) ∗ ((r + 24#64) ↦₆₄ w1) ∗ ((r + 16#64) ↦₆₄ w2) ∗
      ((r + 8#64) ↦₆₄ w3) ∗ (r ↦₆₄ w4) ∗ Q) ⊢
    (memRegion (r + 72#64) 8 ∗ memRegion (r + 64#64) 8 ∗ memRegion (r + 56#64) 8 ∗ memRegion (r + 48#64) 8 ∗
      memRegion (r + 40#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 16#64) 8 ∗
      memRegion (r + 8#64) 8 ∗ memRegion r 8 ∗ Q) :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _))))))))))

theorem end_any' {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A 32-bit cell is 4 owned bytes. -/
theorem pts32_region' (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
  rw [e]
  have := pointsToBytes_memRegion a (bytesW .W32 v)
  rwa [bytesW_length] at this

/-- `k` 32-bit cells are `4 k` owned bytes. -/
theorem words32_region' (a : BitVec 64) (ws : List (BitVec 32)) (hk : 4 * ws.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 a ws ⊢ memRegion a (4 * ws.length) := by
  induction ws generalizing a with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v ws ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (ws.length + 1) = 4 + 4 * ws.length by lia,
      memRegion_split a 4 (4 * ws.length) (by simp at hk; lia)]
    exact sepConj_mono (pts32_region' a v) (ih (a + 4#64) (by simp at hk; lia))

/-- The room the function made, given back whole: the region below the list, the list, the region above. -/
theorem room_join {rt0 lw rt : BitVec 64} {vs : List (BitVec 32)} (h1 : rt0.toNat ≤ lw.toNat)
    (h2 : lw.toNat + 4 * vs.length ≤ rt.toNat) :
    (IbList lw vs ∗ memRegion rt0 (lw.toNat - rt0.toNat) ∗
      memRegion (lw + BitVec.ofNat 64 (4 * vs.length)) (rt.toNat - (lw.toNat + 4 * vs.length))) ⊢
    memRegion rt0 (rt.toNat - rt0.toNat) := by
  have hr := rt.isLt
  have e1 : (lw + BitVec.ofNat 64 (4 * vs.length)).toNat = lw.toNat + 4 * vs.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * vs.length) (by lia)]
    exact Nat.mod_eq_of_lt (by lia)
  have j2 : (memRegion lw (4 * vs.length) ∗
      memRegion (lw + BitVec.ofNat 64 (4 * vs.length)) (rt.toNat - (lw.toNat + 4 * vs.length))) =
      memRegion lw (rt.toNat - lw.toNat) := by
    have := junk_join (a := lw) (b := lw + BitVec.ofNat 64 (4 * vs.length)) (c := rt) (by lia) (by lia)
    rw [e1, Nat.add_sub_cancel_left] at this
    exact this
  have j1 := junk_join (a := rt0) (b := lw) (c := rt) h1 (by lia)
  refine entails_trans (sepConj_mono_left (words32_region' lw vs (by lia))) ?_
  rw [sepConj_left_comm, j2, j1]
  exact entails_refl _

theorem cw_at01 (C : BitVec 64) (cw : List (BitVec 64)) (h : cw.length = 11) :
    (C ↦₆₄ᵣ* cw) = (C ↦₆₄ᵣ cw.getD 0 0#64) ∗ ((C + 8#64) ↦₆₄ᵣ cw.getD 1 0#64) ∗
      ((C + 16#64) ↦₆₄ᵣ* cw.drop 2) := by
  match cw, h with
  | c0 :: c1 :: rest, _ =>
    rw [pointsToWords64RO_cons, pointsToWords64RO_cons, show C + 8#64 + 8#64 = C + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    rfl

/-- One u32 of an owned W_IB list taken out, at index `j` given as a 64-bit register value. -/
theorem ibList_cellB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length)
    (hb : 4 * vs.length < 2 ^ 64) :
    IbList a vs = ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
      (X86WP.Heap.pointsToWords32 a (vs.take j.toNat) ∗
        X86WP.Heap.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  rw [IbList, X86WP.Heap.WordList.words32_cell a vs j.toNat hj, e]

omit [XHost] in
/-- `frame9` at the entry's `rsp` `r` (the frame's `rsp` is `r - 72`). -/
theorem frame9e {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 72#64 + 64#64) 8 ∗ memRegion (r - 72#64 + 56#64) 8 ∗ memRegion (r - 72#64 + 48#64) 8 ∗
        memRegion (r - 72#64 + 40#64) 8 ∗ memRegion (r - 72#64 + 32#64) 8 ∗ memRegion (r - 72#64 + 24#64) 8 ∗
          memRegion (r - 72#64 + 16#64) 8 ∗ memRegion (r - 72#64 + 8#64) 8 ∗ memRegion (r - 72#64) 8 ∗
            memRegion lo ((r - 72#64).toNat - lo.toNat) := by
  have e : r - 72#64 + 72#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have := frame9 (lo := lo) (r := r - 72#64) (by rw [e]; exact h)
  rw [e] at this
  exact this

theorem keyIn_eq (ro : Bool) (A : BitVec 64) (k : NestKey) (nPc : Nat) :
    KeyIn ro A k nPc = ∃∗ kw : List (BitVec 64), ⌜(kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧
      (hi32 kw 0).toNat = k.lvls ∧ (lo32 kw 2).toNat = k.ds.length ∧ RdOK A 24) ∧ (hi32 kw 2).toNat = nPc⌝ ∗
      ((if ro then A ↦₆₄ᵣ* kw else A ↦₆₄* kw) ∗ HsRO (kw.getD 1 0#64) k.ds) := rfl

theorem wpS_sepExists' {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

theorem wpS_conseq {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s P'.Satisfies) : wpS p Q E s P.Satisfies :=
  fun m hm => h m (Satisfies.mono he hm)

theorem wpS_pureL' {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc CRecAt CRecOK KindAt)

def aB (e : EnvImg) : Bool → BitVec 64 | true => e.eb | false => e.rb
def aW (e : EnvImg) : Bool → List (BitVec 64) | true => e.ews | false => e.rws
def aL (e : EnvImg) : Bool → Nat | true => e.et | false => e.rt
def CRecIn (e : EnvImg) (c : CInfoH) (rax rdx : BitVec 64) (pre : Bool) (o : Nat) : Prop :=
  rax = aB e pre + BitVec.ofNat 64 (8 * o) ∧ rdx = aB e pre ∧ CRecOK (aW e pre) (aL e pre) o c

omit [XHost] in
theorem kind4 {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 4) : ∃ cv caps, c = .indInfo cv caps := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | indInfo cv caps => exact ⟨cv, caps, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; lia
  | defnInfo _ _ _ => simp only [KindAt] at hK; lia
  | thmInfo _ => simp only [KindAt] at hK; lia
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; lia
  | recInfo _ _ _ _ _ => simp only [KindAt] at hK; lia

omit [XHost] in
theorem tag_byte (w : BitVec 64) : (BitVec.setWidth 8 w).toNat = fld w 0 8 := by
  simp [ConLecheX86.Prove.Store.fld, BitVec.toNat_setWidth]

variable (T : TierI)

/-! ## Reads of the model at `T.I` -/

omit [XHost] in
/-- A zero-extended low half of a word whose value is below `2^32`. -/
theorem zx_toNat {w : BitVec 64} {n : Nat} (h : w.toNat = n) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = n := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide))]

omit [XHost] in
/-- A zero-extended low half is the low half. -/
theorem zx_toNat' (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.setWidth 32 w).isLt (by decide))]

/-- The room at its entry top is the floor form `IbFrom` that `ib_family_telescope` takes. -/
theorem ibFrom_intro {S rb rt rl : BitVec 64} (h : IbRoomOK rb rt rl) :
    IbRoom S rb rt rl ⊢ Leaf.IbFrom S rb rl rt := by
  refine Entails.sepExists_right rt (Entails.pure_right ⟨h, Nat.le_refl _⟩ ?_)
  rw [Nat.sub_self, memRegion_zero, sepConj_emp]
  exact Entails.refl _

/-- A `wpS` whose assertion carries a ghost with a fact. -/
theorem wpS_exP {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {C : α → Prop} {G : α → SepProp}
    (hP : P ⊢ ∃∗ b : α, ⌜C b⌝ ∗ G b)
    (h : ∀ b, C b → wpS p Q E s (Satisfies (G b))) :
    wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨hp, hh, hk⟩ := hm
  obtain ⟨b, hb⟩ := hP hp hh
  have hb' : (⌜C b⌝ ∗ G b).holds hp := hb
  rw [pure_sepConj] at hb'
  exact h b hb'.1 m ⟨hp, hb'.2, hk⟩

omit [XHost] in
/-- The W_IB room handed back by a callee: `IbFrom`'s top as a ghost with its two facts. -/
theorem ibFrom_open (S rb rl fl : BitVec 64) (F : SepProp) :
    Leaf.IbFrom S rb rl fl ∗ F ⊢ ∃∗ top : BitVec 64, ⌜IbRoomOK rb top rl ∧ fl.toNat ≤ top.toNat⌝ ∗
      ((IbRoom S rb top rl ∗ memRegion fl (top.toNat - fl.toNat)) ∗ F) := by
  simp only [Leaf.IbFrom]
  rw [sepExists_sepConj_left]
  refine Entails.sepExists_elim fun top => ?_
  refine Entails.sepExists_right top ?_
  rw [sepConj_assoc]
  exact Entails.refl _

omit [XHost] in
/-- Two adjacent free regions are one. -/
theorem region_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) = memRegion a (c.toNat - a.toNat) := by
  have hbl := b.isLt
  have hcl := c.isLt
  have hb : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by lia,
    memRegion_split a _ _ (by lia), hb]

/-- The KEY's three words and its ds list, folded back into `KeyIn` (the writable KEY). -/
theorem key_close {K : BitVec 64} {key : NestKey} {nPc : Nat} {k0 k1 k2 : BitVec 64}
    (hc : (lo32 [k0, k1, k2] 0).toNat = key.cname) (hv : (hi32 [k0, k1, k2] 0).toNat = key.lvls)
    (hd : (lo32 [k0, k1, k2] 2).toNat = key.ds.length) (hr : RdOK K 24) (hp : (hi32 [k0, k1, k2] 2).toNat = nPc) :
    ((K ↦₆₄ k0 ∗ (K + 8#64) ↦₆₄ k1 ∗ (K + 16#64) ↦₆₄ k2) ∗ HsRO k1 key.ds) ⊢ KeyIn false K key nPc := by
  unfold KeyIn
  refine Entails.sepExists_right [k0, k1, k2] (Entails.pure_right ⟨⟨rfl, hc, hv, hd, hr⟩, hp⟩ ?_)
  simp only [Bool.false_eq_true, ↓reduceIte, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    List.getD_cons_succ, List.getD_cons_zero]
  rw [show K + 8#64 + 8#64 = K + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  exact Entails.refl _

theorem hsro_eq (L : BitVec 64) (hs : List Handle) :
    HsRO L hs = ∃∗ vs : List (BitVec 32), ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗ (L ↦₃₂ᵣ* vs) :=
  rfl

/-- An opened `HsRO` folded back, under a frame. -/
theorem hsro_close_frame {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)} {P Q : SepProp}
    (h1 : vs.map BitVec.toNat = hs) (h2 : RdOK L (4 * vs.length)) (h : P ⊢ (L ↦₃₂ᵣ* vs) ∗ Q) :
    P ⊢ HsRO L hs ∗ Q :=
  Entails.trans h (sepConj_mono_left (Entails.sepExists_right vs (Entails.pure_right ⟨h1, h2⟩ (Entails.refl _))))

/-- The read-only KEY's three words and its ds list, folded back into `KeyIn true`. -/
theorem key_close_ro {K : BitVec 64} {key : NestKey} {nPc : Nat} {k0 k1 k2 : BitVec 64}
    (hc : (lo32 [k0, k1, k2] 0).toNat = key.cname) (hv : (hi32 [k0, k1, k2] 0).toNat = key.lvls)
    (hd : (lo32 [k0, k1, k2] 2).toNat = key.ds.length) (hr : RdOK K 24) (hp : (hi32 [k0, k1, k2] 2).toNat = nPc) :
    ((K ↦₆₄ᵣ k0 ∗ (K + 8#64) ↦₆₄ᵣ k1 ∗ (K + 16#64) ↦₆₄ᵣ k2) ∗ HsRO k1 key.ds) ⊢ KeyIn true K key nPc := by
  unfold KeyIn
  refine Entails.sepExists_right [k0, k1, k2] (Entails.pure_right ⟨⟨rfl, hc, hv, hd, hr⟩, hp⟩ ?_)
  simp only [↓reduceIte, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
    List.getD_cons_succ, List.getD_cons_zero]
  rw [show K + 8#64 + 8#64 = K + 16#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  exact Entails.refl _

/-- `key_close_ro` under a frame. -/
theorem key_close_frame_ro {K : BitVec 64} {key : NestKey} {nPc : Nat} {k0 k1 k2 : BitVec 64} {P Q : SepProp}
    (hc : (lo32 [k0, k1, k2] 0).toNat = key.cname) (hv : (hi32 [k0, k1, k2] 0).toNat = key.lvls)
    (hd : (lo32 [k0, k1, k2] 2).toNat = key.ds.length) (hr : RdOK K 24) (hp : (hi32 [k0, k1, k2] 2).toNat = nPc)
    (h : P ⊢ ((K ↦₆₄ᵣ k0 ∗ (K + 8#64) ↦₆₄ᵣ k1 ∗ (K + 16#64) ↦₆₄ᵣ k2) ∗ HsRO k1 key.ds) ∗ Q) :
    P ⊢ KeyIn true K key nPc ∗ Q :=
  Entails.trans h (sepConj_mono_left (key_close_ro hc hv hd hr hp))

/-- `key_close` under a frame (the frame found by `xent`). -/
theorem key_close_frame {K : BitVec 64} {key : NestKey} {nPc : Nat} {k0 k1 k2 : BitVec 64} {P Q : SepProp}
    (hc : (lo32 [k0, k1, k2] 0).toNat = key.cname) (hv : (hi32 [k0, k1, k2] 0).toNat = key.lvls)
    (hd : (lo32 [k0, k1, k2] 2).toNat = key.ds.length) (hr : RdOK K 24) (hp : (hi32 [k0, k1, k2] 2).toNat = nPc)
    (h : P ⊢ ((K ↦₆₄ k0 ∗ (K + 8#64) ↦₆₄ k1 ∗ (K + 16#64) ↦₆₄ k2) ∗ HsRO k1 key.ds) ∗ Q) :
    P ⊢ KeyIn false K key nPc ∗ Q :=
  Entails.trans h (sepConj_mono_left (key_close hc hv hd hr hp))

/-- `wpS_callHe` for a callee of reservation 0 at a known `rsp` `r`. -/
theorem callHe0 {α : Type} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {σ : MachineData} {P : SepProp} {e : Int64} {c : Contract α} {x : α}
    {F : SepProp} {r : BitVec 64} (hS : σ.regs.rsp.toBitVec = r)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { σ with dmem := m } pr e.toBitVec)
    (hc : c.Meets 0 e)
    (hmem : P ⊢ memRegion (r - 8#64) 8 ∗ (c.pre x (callEntry σ 0).noMem ∗ F))
    (hal : r.toNat % 16 = 0) (hdf : σ.df = false)
    (hargs : c.args x (callEntry σ 0).noMem)
    (hret : ∀ s' : MachineData, c.res x (callEntry σ 0).noMem (afterCall σ s').noMem →
      wpS rest Q E (afterCall σ s') (SepProp.Satisfies (memRegion (r - 8#64) 8 ∗
        (c.post x (callEntry σ 0).noMem (afterCall σ s').noMem ∗ F))))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), c.ends x (callEntry σ ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s')
    (hacc : c.acc x (callEntry σ 0).noMem) (hstk : StackAt 0 (r - 8#64)) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E σ (SepProp.Satisfies P) := by
  have hg : σ.regs.get64 .rsp = r := hS
  have h8 : r - 8 = r - 8#64 := rfl
  refine X86WP.wpS_callHe htgt hc (x := x) (F := F) (by decide) ?_ (by rw [hS]; exact hal) hdf hargs ?_ hend
    hacc ?_
  · rw [hg, h8, memRegion_zero, SepProp.emp_sepConj]; exact hmem
  · intro s' hr
    rw [hg, h8, memRegion_zero, SepProp.emp_sepConj]; exact hret s' hr
  · rw [hg, h8]; exact hstk

/-! ## The cuts -/

/-- One step of `anyM` whose head answers `false`. -/
theorem anyM_cons_false {f : Handle → AM RState Bool} {b : Handle} {rest : List Handle} {σ σ' : RState}
    (hf : f b σ = .ok (false, σ')) : (List.anyM f (b :: rest)) σ = (List.anyM f rest) σ' := by
  simp only [List.anyM, bind, StateT.bind, hf]
  rfl

/-- The handles of a u32 list made from handles below `2^32`. -/
theorem hs_cells {hs : List Handle} (h : ∀ x ∈ hs, x < 2 ^ 32) : IbList.hs (hs.map (BitVec.ofNat 32)) = hs := by
  induction hs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, IbList.hs] at ih ⊢
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (h x (List.mem_cons_self))]

/-! ## The regions -/

end ConLecheX86.Prove.F11.Nest.InstType

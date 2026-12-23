import ConLecheX86.F2.Prove.F11.DgenREdSeams
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F11.G4.P7RulesOkModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

variable (T : TierI) [XHost]

/-! ## Two helpers the rule library does not have -/

omit [XHost] in
/-- A list of u32 cells lent read-only (`Lends.pointsToWords64`'s counterpart; the room's handle lists are u32
and the rule library has the 64-bit case only). -/
theorem lends_words32 (A : BitVec 64) (vs : List (BitVec 32)) :
    Lends (X86WP.Heap.pointsToWords32 A vs) (pointsToWords32RO A vs) := by
  induction vs generalizing A with
  | nil => rw [Heap.pointsToWords32_nil, ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact Lends.emp
  | cons v vs ih =>
    rw [Heap.pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact (Lends.pointsTo32 A v).sepConj (ih _)

omit [XHost] in
/-- The u32 words recovered from the handles they stand for (`map_toNat_ofNat32`'s converse). -/
theorem map_ofNat_toNat (vs : List (BitVec 32)) : (vs.map BitVec.toNat).map (BitVec.ofNat 32) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

/-- A handle list made in the room, lent as the read-only view a callee takes. -/
theorem lends_HsRO (A : BitVec 64) (vs : List (BitVec 32)) (hs : List Handle)
    (hv : vs.map BitVec.toNat = hs) (h32 : ∀ h ∈ hs, h < 2 ^ 32) (hr : RdOK A (4 * hs.length)) :
    Lends (X86WP.Heap.pointsToWords32 A vs) (HsRO A hs) := by
  refine Lends.mono (lends_words32 A vs) ?_
  rw [show vs = hs.map (BitVec.ofNat 32) from by rw [← hv, map_ofNat_toNat]]
  exact hsRO_of_words A hs h32 hr

omit [XHost] in
/-- A bitvector address advanced by `n` bytes without wrapping. -/
theorem addNat (A : BitVec 64) (n : Nat) (h : A.toNat + n < 2 ^ 64) :
    (A + BitVec.ofNat 64 n).toNat = A.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Two factors of a `∗`-chain replaced at once, the rest of the chain (`C`) left to the cancellation: the
frame is an implicit hole that `xent` fills with whatever the two sides have in common. -/
theorem ent_frame2 {A A' B B' C D E : SepProp} (h1 : A ⊢ A') (h2 : B ⊢ B')
    (hl : D ⊢ A ∗ B ∗ C) (hr : A' ∗ B' ∗ C ⊢ E) : D ⊢ E :=
  entails_trans hl (entails_trans (sepConj_mono h1 (sepConj_mono_left h2)) hr)

/-- **The room's records from the cut's top to the OUT record, as plain bytes**: G0 at `g.rt`, the prefix
handles, the gap, the G at `rt1`, the CVG words, the gap, the names, their padding and the descriptors are
adjacent and fill `[g.rt, rtF)`. This is `edOM`'s third conjunct, and the last thing segment E owes seam F. -/
theorem edRoom_join {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (e32 : BitVec 32)
    (pre : List Handle) (cw : List (BitVec 64)) (vs : List (BitVec 32)) (n : Nat) (rt1 rtR rtF : BitVec 64)
    (hvn : vs.length = n) (hg64 : (g.rt + 64#64).toNat = g.rt.toNat + 64)
    (hpre4 : (g.rt + 64#64).toNat + 4 * pre.length ≤ rt1.toNat)
    (hr64 : (rt1 + 64#64).toNat = rt1.toNat + 64)
    (hcw8 : (rt1 + 64#64).toNat + 8 * cw.length ≤ rtR.toNat)
    (hrtF : rtF.toNat = rtR.toNat + round8 (4 * n) + 64 * n) (hlim : rtF.toNat < 2 ^ 64) :
    edGc T L g g.rt e32 0#32 0#64 ∗ X86WP.Heap.pointsToWords32 (g.rt + 64#64) (pre.map (BitVec.ofNat 32)) ∗
      memRegion (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length))
        (rt1.toNat - ((g.rt + 64#64).toNat + 4 * pre.length)) ∗
      edGc T L g rt1 e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64) ∗ ((rt1 + 64#64) ↦₆₄* cw) ∗
      memRegion (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length))
        (rtR.toNat - ((rt1 + 64#64).toNat + 8 * cw.length)) ∗
      IbList rtR vs ∗ memRegion (rtR + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ∗
      memRegion (rtR + BitVec.ofNat 64 (round8 (4 * n))) (64 * n) ⊢
    memRegion g.rt (rtF.toNat - g.rt.toNat) := by
  have b0 := g.rt.isLt; have b1 := (g.rt + 64#64).isLt; have b2 := rt1.isLt
  have b3 := (rt1 + 64#64).isLt; have b4 := rtR.isLt
  have h8 : 4 * n ≤ round8 (4 * n) := by simp only [round8]; omega
  have h1 : (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length)).toNat = (g.rt + 64#64).toNat + 4 * pre.length :=
    addNat _ _ (by omega)
  have h2 : (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)).toNat = (rt1 + 64#64).toNat + 8 * cw.length :=
    addNat _ _ (by omega)
  have h3 : (rtR + BitVec.ofNat 64 (4 * n)).toNat = rtR.toNat + 4 * n := addNat _ _ (by omega)
  have h4 : (rtR + BitVec.ofNat 64 (round8 (4 * n))).toNat = rtR.toNat + round8 (4 * n) := addNat _ _ (by omega)
  have c1 : edGc T L g g.rt e32 0#32 0#64 ⊢ memRegion g.rt ((g.rt + 64#64).toNat - g.rt.toNat) := by
    rw [show (g.rt + 64#64).toNat - g.rt.toNat = 64 from by omega]
    exact Gcells_region _ _ _ _ _ _ _ _ _ _ _
  have c2 : X86WP.Heap.pointsToWords32 (g.rt + 64#64) (pre.map (BitVec.ofNat 32)) ⊢
      memRegion (g.rt + 64#64) ((g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length)).toNat
        - (g.rt + 64#64).toNat) := by
    have hw := words32_region (g.rt + 64#64) (pre.map (BitVec.ofNat 32)) (by rw [List.length_map]; omega)
    rw [List.length_map] at hw
    rw [show (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length)).toNat - (g.rt + 64#64).toNat
      = 4 * pre.length from by omega]
    exact hw
  have c3 : memRegion (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length))
      (rt1.toNat - ((g.rt + 64#64).toNat + 4 * pre.length)) ⊢
      memRegion (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length))
        (rt1.toNat - (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length)).toNat) := by
    rw [h1]; exact entails_refl _
  have c4 : edGc T L g rt1 e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64) ⊢
      memRegion rt1 ((rt1 + 64#64).toNat - rt1.toNat) := by
    rw [show (rt1 + 64#64).toNat - rt1.toNat = 64 from by omega]
    exact Gcells_region _ _ _ _ _ _ _ _ _ _ _
  have c5 : ((rt1 + 64#64) ↦₆₄* cw) ⊢ memRegion (rt1 + 64#64)
      ((rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)).toNat - (rt1 + 64#64).toNat) := by
    rw [show (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)).toNat - (rt1 + 64#64).toNat
      = 8 * cw.length from by omega]
    exact words64_region _ _ (by omega)
  have c6 : memRegion (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length))
      (rtR.toNat - ((rt1 + 64#64).toNat + 8 * cw.length)) ⊢
      memRegion (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length))
        (rtR.toNat - (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)).toNat) := by
    rw [h2]; exact entails_refl _
  have c7 : IbList rtR vs ⊢ memRegion rtR ((rtR + BitVec.ofNat 64 (4 * n)).toNat - rtR.toNat) := by
    rw [show (rtR + BitVec.ofNat 64 (4 * n)).toNat - rtR.toNat = 4 * n from by omega]
    have hw := words32_region rtR vs (by rw [hvn]; omega)
    rw [hvn] at hw
    exact hw
  have c8 : memRegion (rtR + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ⊢
      memRegion (rtR + BitVec.ofNat 64 (4 * n)) ((rtR + BitVec.ofNat 64 (round8 (4 * n))).toNat
        - (rtR + BitVec.ofNat 64 (4 * n)).toNat) := by
    rw [show (rtR + BitVec.ofNat 64 (round8 (4 * n))).toNat - (rtR + BitVec.ofNat 64 (4 * n)).toNat
      = round8 (4 * n) - 4 * n from by omega]
    exact entails_refl _
  have c9 : memRegion (rtR + BitVec.ofNat 64 (round8 (4 * n))) (64 * n) ⊢
      memRegion (rtR + BitVec.ofNat 64 (round8 (4 * n)))
        (rtF.toNat - (rtR + BitVec.ofNat 64 (round8 (4 * n))).toNat) := by
    rw [show rtF.toNat - (rtR + BitVec.ofNat 64 (round8 (4 * n))).toNat = 64 * n from by omega]
    exact entails_refl _
  have f9 := entails_trans (sepConj_mono c8 c9)
    (region_join (rtR + BitVec.ofNat 64 (4 * n)) (rtR + BitVec.ofNat 64 (round8 (4 * n))) rtF
      (by omega) (by omega))
  have f8 := entails_trans (sepConj_mono c7 f9)
    (region_join rtR (rtR + BitVec.ofNat 64 (4 * n)) rtF (by omega) (by omega))
  have f7 := entails_trans (sepConj_mono c6 f8)
    (region_join (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)) rtR rtF (by omega) (by omega))
  have f6 := entails_trans (sepConj_mono c5 f7)
    (region_join (rt1 + 64#64) (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)) rtF (by omega) (by omega))
  have f5 := entails_trans (sepConj_mono c4 f6)
    (region_join rt1 (rt1 + 64#64) rtF (by omega) (by omega))
  have f4 := entails_trans (sepConj_mono c3 f5)
    (region_join (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length)) rt1 rtF (by omega) (by omega))
  have f3 := entails_trans (sepConj_mono c2 f4)
    (region_join (g.rt + 64#64) (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length)) rtF (by omega) (by omega))
  exact entails_trans (sepConj_mono c1 f3)
    (region_join g.rt (g.rt + 64#64) rtF (by omega) (by omega))

/-! ## The ghost of the call of `ib_class_rules_ok` -/

/-- The ghost of `ib_class_rules_ok(rdi G, rsi SHAPE, rdx cA, rcx nA)` [178]: the G the region made at `rt1`
(frame slot 9) with the words it wrote, the SHAPE at `a.a.pa`, the CVG array of the recursors' types at
`rt1 + 64`, the names at `rtR`. Its read-only chunks are `L.R` with BLOCK and the RS array in front, so that
the LPS list of a recursor's type — placed in `(b.bb, b.bw) :: L.R` by `LawsEd.lps_in` — is found by the
SECOND disjunct of `G2.ListIn`, and so that the two chunks of `edXO` the callee has no conjunct of are
accounted for. -/
def rkY {P : Ph T} (a : IArgs T GA) {nd : Nds} (L : LawsEd T P a nd) (g : G T) (e32 : BitVec 32)
    (pre : List Handle) (cvGs : List CValH) (cw : List (BitVec 64)) (rt1 rtR : BitVec 64) : G4.P7.RkA :=
  ⟨rt1, gOf a.a g.ms2 g.ctors g.ftc g.elim pre,
    ⟨edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64), a.a.rd, L.SA, L.RC, L.Ps⟩,
    a.a.pa, L.hdr, rt1 + 64#64, cw, cvGs,
    (L.b.bb, L.b.bw) :: (shRecs L.hdr, L.rs) :: L.R, rtR⟩

/-- The owned records the call lends: the G at `rt1`, the prefix handles, the CVG words, the names, and the
records made at the cut. -/
def edOwn {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64)))
    (e32 : BitVec 32) (pre : List Handle) (cw : List (BitVec 64)) (vs : List (BitVec 32))
    (rt1 rtR : BitVec 64) : SepProp :=
  edGc T L g rt1 e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64) ∗
    X86WP.Heap.pointsToWords32 (g.rt + 64#64) (pre.map (BitVec.ofNat 32)) ∗ ((rt1 + 64#64) ↦₆₄* cw) ∗
    IbList rtR vs ∗ L.MO g z

/-- Their read-only images, as `ib_class_rules_ok`'s `xcells` wants them. -/
def edLent {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64)))
    (e32 : BitVec 32) (pre : List Handle) (cvGs : List CValH) (cw : List (BitVec 64))
    (rt1 rtR : BitVec 64) : SepProp :=
  (rt1 ↦₆₄ᵣ* edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) ∗ HsRO (g.rt + 64#64) pre ∗
    ((rt1 + 64#64) ↦₆₄ᵣ* cw) ∗ HsRO rtR (cvGs.map (·.name)) ∗ L.MV g z

def edOM {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64)))
    (out : List (CValH × TargetMajor × List Handle)) (cvw : List (BitVec 64)) (gw : List (BitVec 64))
    (rc : List Nat) (rO rt3 : BitVec 64) : SepProp :=
  L.MO g z ∗ memRegion g.rt (rO.toNat - g.rt.toNat) ∗
    (∃∗ ws : List (BitVec 64),
      ⌜G4.P7.OutOK gw cvw rc out ws ∧
        (∀ j (hj : j < out.length), (out[j]).2.2.length = (out[j]).2.1.ctors.length) ∧
        rO.toNat + (8 + 32 * out.length) ≤ rt3.toNat ∧ RdOK rO (8 + 32 * out.length)⌝ ∗
        (rO ↦₆₄* ws) ∗ G4.P7.rhsSegs ws out 0 (rO + BitVec.ofNat 64 (8 + 32 * out.length)) rt3)

theorem edOM_out {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64)))
    (e32 : BitVec 32) (pre : List Handle) (σ4 : RState) (cvGs : List CValH) (σ5 σ6 : RState)
    (out : List (CValH × TargetMajor × List Handle)) (cw : List (BitVec 64)) (rt1 rO rt3 : BitVec 64)
    (hedg : EdG T a g)
    (hpb : @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (some pre, σ4))
    (hrto : @classRecTysOkF2 RState T.I a.a.mode a.fe (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.p.k
      a.a.p.recs (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 = .ok (cvGs, σ5))
    (hrk : @classRecsRulesOkF2 RState T.I a.a.mode (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1
      (cvGs.map (·.name)) (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.rd.recCls cvGs cvGs a.a.rd.recCls
      (pushBumped T a cvGs σ5) = .ok (out, σ6))
    (hcvg : G4.P5.CvgRep cvGs L.rs cw) (hle : g.rt.toNat ≤ rO.toNat)
    (s : MachineData) (hs : s.regs.rax.toBitVec = rO) :
    edOM T L g z out cw (edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) a.a.rd.recCls rO rt3 ⊢
      P.sig.out a.a (a.fe, out) s a.rt rt3 := by
  refine entails_trans ?_ (L.out_ret g z pre σ4 cvGs σ5 out σ6 (rkY T a L g e32 pre cvGs cw rt1 rO) s rO rt3
    hedg hpb hrto hrk rfl rfl rfl rfl hcvg hle)
  simp only [edOM, G4.P7.rulesOkSig, rkY]
  rw [pure_sepConj_of_true hs]
  xent

/-! ## P7's C4 and the classes' `TmLiveG`, from the cut's `CtorsLink` -/

omit [XHost] in
theorem tmLiveG_nfs {st : Store} {M M' : TargetMajor} (h : TmLiveG st M) (e : M' = { M with nfs := M'.nfs })
    (hn : ∀ x ∈ M'.nfs, NfLive st x) : TmLiveG st M' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  rw [e]
  exact ⟨h1, h2, h3, h4, h5, h6, hn⟩

/-- **P7's C4**: every recursor class's generated constructors are as many as its class's
constructors in MS' (`CtorsLink.len`), which are its input class's (`CtorsLink.cls`), fewer than `2 ^ 32`
(`LawsEd.ms_live`). -/
theorem rk_c4 {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) {g : G T} (hedg : EdG T a g) :
    ∀ c ∈ a.a.rd.recCls, (g.ctors.getD c []).length < 2 ^ 32 ∧
      ∀ m ∈ g.ms2[c]?, (g.ctors.getD c []).length = m.ctors.length := by
  intro c hc
  have hcl : c < g.ms2.length := by have := L.c1 c hc; have := hedg.2.1; omega
  have hM : g.ms2[c]? = some g.ms2[c] := List.getElem?_eq_getElem hcl
  obtain ⟨M, hM1, -, hct⟩ := (EdG.link T hedg).cls hM
  refine ⟨?_, fun m hm => (EdG.link T hedg).len hm⟩
  rw [(EdG.link T hedg).len hM, hct]
  exact (L.ms_live M (List.mem_of_getElem? hM1)).2

theorem rk_tmLive {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) {g : G T} (hedg : EdG T a g)
    {st : Store} (hx : a.σ.store.Ext st) :
    ∀ c ∈ a.a.rd.recCls, ∀ m ∈ g.ms2[c]?, TmLiveG st m := by
  intro c _ m hm
  obtain ⟨M, hM1, he, -⟩ := (EdG.link T hedg).cls hm
  have hnfs := ((EdG.link T hedg).2.2 c m hm).2.1
  exact G4.P7.RulesOk.TmLiveG.ext hx
    (tmLiveG_nfs (L.ms_live M (List.mem_of_getElem? hM1)).1 he fun x hx' => L.tbl_live x (hnfs x hx'))

/-! ## Segment E [173-178] -/

set_option maxRecDepth 40000 in
theorem stage_E {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (z : List (List (BitVec 64))) {nd : Nds} (L : LawsEd T P a nd) (sp : BitVec 64)
    (Q : MachineData → Prop) (I : EdInv T P a t g nd L sp)
    (hru : (ConLecheX86.F2.Prove.F11.G4.P7.rulesOkC T a.a.mode nd.ru).Meets 0 (Kraken.Labels.label! "ib_class_rules_ok"))
    (hF : StageF T P a R ra t g sp Q) : StageE T P a R ra t g z nd L sp Q := by
  intro st fw e32 pre σ4 cvGs σ5 cw vs x2 φ2 rt1 rtR rtF hE
  obtain ⟨hfwl, hfw9, hfw10, he32, hsp, hbx, hr12, hax, h14, h15, hdf, hkept, hpb, hplen, hp32, hrto, hlive,
    hglive, hcvg, hnames, hrep, hgeo, hacc, hext, hφ, hext_pk, hg64, hpre4, hr64, hcw8, hrtFeq, hroom⟩ := hE
  simp only [memE, Code.IbGenRecCheck.b15, List.drop_succ_cons, List.drop_zero]
  subst hsp
  have hedg : EdG T a g := I.edg
  have hXro : ROPlain (edXR T L g z) := edXR_ro T L g z hedg
  have hfr := I.fr
  have hfwr := I.fw
  have hneed := I.need
  have htn := I.tn
  have htsp := I.tsp
  have hN := L.need_ru
  have hrlt := st.regs.rsp.toBitVec.isLt
  have harea : StackArea a.lo (st.regs.rsp.toBitVec - 8#64) := I.below
  have hl11 : fw = [fw.getD 0 0#64, fw.getD 1 0#64, fw.getD 2 0#64, fw.getD 3 0#64, fw.getD 4 0#64,
      fw.getD 5 0#64, fw.getD 6 0#64, fw.getD 7 0#64, fw.getD 8 0#64, fw.getD 9 0#64, fw.getD 10 0#64] := by
    rcases fw with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ |
      ⟨w10, _ | ⟨w11, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hfwl ⊢
  rw [show (st.regs.rsp.toBitVec ↦₆₄* fw) = (st.regs.rsp.toBitVec ↦₆₄* [fw.getD 0 0#64, fw.getD 1 0#64,
      fw.getD 2 0#64, fw.getD 3 0#64, fw.getD 4 0#64, fw.getD 5 0#64, fw.getD 6 0#64, fw.getD 7 0#64,
      fw.getD 8 0#64, fw.getD 9 0#64, fw.getD 10 0#64]) from congrArg _ hl11]
  simp only [edSaved, Heap.pointsToWords64_cons, Heap.pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd,
    sepConj_emp]
  xrun hk
  xcallIL (ruOut_noRO nd.ru) hru with
    (⟨a.S, a.B, (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1, x2,
      bumpedBy (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ5, φ2, a.lo, a.lim, a.rb, rtF, a.rl,
      rkY T a L g e32 pre cvGs cw rt1 rtR⟩ : IArgs T G4.P7.RkA)
    (edOwn T L g z e32 pre cw vs rt1 rtR) (edLent T L g z e32 pre cvGs cw rt1 rtR) (edXR T L g z)
    (frame := F1)
  case hdup => exact Lend.dup hXro
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ I.φtop
  case hlo => exact I.lolim
  case hroom => exact hroom
  case hacc => exact hacc
  case harea => exact harea
  case h14 => show st.regs.r14.toBitVec = a.S; rw [h14]; exact I.hS
  case h15 => show st.regs.r15.toBitVec = a.B; rw [h15]; exact I.hB
  case hdf => first | rfl | exact hdf
  case hal => show st.regs.rsp.toBitVec.toNat % 16 = 0; have := I.al; omega
  case hneed =>
    have h1 : a.lo.toNat + P.sig.need ≤ st.regs.rsp.toBitVec.toNat + 120 := htn ▸ hneed
    show a.lo.toNat + (nd.ru + 400) + 8 ≤ st.regs.rsp.toBitVec.toNat
    omega
  case hracc =>
    show IbRoomAcc a.S rtF a.rl
    exact I.racc.mono (by have := I.rtle; omega) hroom.le2
  case hmem => simp only [IAt, edOwn]; xent
  case hl =>
    have hrw : WrOK a.rt (a.rl.toNat - a.rt.toNat) := I.racc.2.2.2
    have hn32 : ∀ h ∈ cvGs.map (·.name), h < 2 ^ 32 := by
      intro h hh
      rw [← hnames, List.mem_map] at hh
      obtain ⟨v, -, rfl⟩ := hh
      exact v.isLt
    have hpr : RdOK (g.rt + 64#64) (4 * pre.length) := by
      refine RdOK.within_wr hrw ?_
      rw [BitVec.toNat_sub]
      have := I.rtle; have := hroom.le2; have := a.rt.isLt; have := (g.rt + 64#64).isLt
      omega
    have hnr : RdOK rtR (4 * (cvGs.map (·.name)).length) := by
      refine RdOK.within_wr hrw ?_
      rw [BitVec.toNat_sub, List.length_map]
      have := I.rtle; have := hroom.le2; have := a.rt.isLt; have := rtR.isLt
      have h8 : 4 * cvGs.length ≤ round8 (4 * cvGs.length) := by simp only [round8]; omega
      omega
    simp only [edOwn, edLent, edGc, edGw, IbList]
    refine Lends.sepConj (lends_Gcells _ _ _ _ _ _ _ _ _ _ _) (Lends.sepConj ?_
      (Lends.sepConj (Lends.pointsToWords64 _ _) (Lends.sepConj ?_ (L.mo_lends g z hedg))))
    · exact lends_HsRO _ _ _ (map_toNat_ofNat32 pre hp32) hp32 hpr
    · exact lends_HsRO _ _ _ hnames hn32 hnr
  case hx =>
    have hms : g.ms2.length = nCls T a := hedg.2.1
    have hftc : g.ftc.length = nCls T a := hedg.2.2.1
    have hct : g.ctors.length = nCls T a := hedg.2.2.2
    have hrw : WrOK a.rt (a.rl.toNat - a.rt.toNat) := I.racc.2.2.2
    have hg64r : RdOK rt1 64 := by
      refine RdOK.within_wr hrw ?_
      rw [BitVec.toNat_sub]
      have h1 := I.rtle; have h2 := hroom.le2
      have := rt1.isLt; have := a.rt.isLt; have := a.rl.isLt
      omega
    have hgok : GOK (gOf a.a g.ms2 g.ctors g.ftc g.elim pre)
        (edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) := by
      refine ⟨rfl, ?_, ?_, ?_, ?_, L.nparams, ?_, ?_⟩
      · rw [edGw, gWords_lo0]; exact L.shnp
      · rw [edGw, gWords_hi0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt L.ncls32]
        exact hms.symm
      · rw [edGw, gWords_lo6]; exact he32
      · rw [edGw, gWords_hi6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := L.npre32; omega)]
        rfl
      · show g.ftc.length = g.ms2.length; omega
      · show g.ctors.length = g.ms2.length; omega
    simp only [edLent, edXR]
    refine entails_trans (sepConj_mono_left (by xent :
      ((rt1 ↦₆₄ᵣ* edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) ∗ HsRO (g.rt + 64#64) pre ∗
        ((rt1 + 64#64) ↦₆₄ᵣ* cw) ∗ HsRO rtR (cvGs.map (·.name)) ∗ L.MV g z) ⊢ (((rt1 ↦₆₄ᵣ* edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) ∗ HsRO (g.rt + 64#64) pre ∗
        ((rt1 + 64#64) ↦₆₄ᵣ* cw) ∗ HsRO rtR (cvGs.map (·.name))) ∗ L.MV g z))) ?_
    refine views_ent (L.m_views g z hedg) ?_
    simp only [G4.P7.rulesOkSig, rkY, GRO, GROw, edXO, ROCells, gOf, g0Of, edGw, gWords,
      gParams, gMS, gFormers, gRD, gCtors, gPre, List.getD_cons_zero, List.getD_cons_succ, hms]
    rw [pure_sepConj_of_true (by first
      | exact ⟨hgok, hg64r, rfl, L.fits, I.rdok, I.saok⟩
      | exact ⟨hgok, hg64r, L.fits, I.rdok, I.saok⟩
      | exact ⟨hgok, hg64r, trivial, L.fits, I.rdok, I.saok⟩)]
    xent
  case hxacc =>
    have hrw : WrOK a.rt (a.rl.toNat - a.rt.toNat) := I.racc.2.2.2
    have hrt1 : a.rt.toNat ≤ (rt1 + 64#64).toNat := by have h1 := I.rtle; omega
    have hcwl : (rt1 + 64#64).toNat + 8 * cw.length ≤ a.rl.toNat := by
      have h2 := hroom.le2
      have h8 : 4 * cvGs.length ≤ round8 (4 * cvGs.length) := by simp only [round8]; omega
      omega
    refine ⟨I.paok, ?_, I.bok, I.rsok, I.Rok⟩
    show RdOK (rt1 + 64#64) (8 * cw.length)
    refine RdOK.within_wr hrw ?_
    rw [BitVec.toNat_sub]
    have := (rt1 + 64#64).isLt; have := a.rt.isLt; have := a.rl.isLt
    omega
  case hregs =>
    obtain ⟨hvl, hrcl⟩ := rto_len T.I a.a.mode a.fe (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.p.k
      a.a.p.recs (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 σ5 cvGs hrto
    have hms : g.ms2.length = nCls T a := hedg.2.1
    have hlen : cvGs.length = a.a.rd.recCls.length := by rw [hvl, L.c3]
    have hnr : (lo32 L.hdr 1).toNat = cvGs.length := by rw [hvl]; exact L.shnr
    have hhdr2 : 2 ≤ L.hdr.length := by rw [L.hdr_len]; simp [shWords]
    have hc1 : ∀ c ∈ a.a.rd.recCls, c < (gOf a.a g.ms2 g.ctors g.ftc g.elim pre).cls.length := by
      intro c hc
      have h := L.c1 c hc
      show c < g.ms2.length
      omega
    have hnm : ∀ cvF2 ∈ cvGs, (σ5.store.decodeN cvF2.name).isSome := fun cvF2 h => (hlive cvF2 h).2.1
    have hnl : ∀ cvF2 ∈ cvGs, ∀ n ∈ cvF2.lps, (σ5.store.decodeN n).isSome := fun cvF2 h => (hlive cvF2 h).2.2
    have hcvgok : G4.P7.CvgOK cw cvGs ((L.b.bb, L.b.bw) :: (shRecs L.hdr, L.rs) :: L.R) := by
      refine ⟨hcvg.1, fun j hj => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hcvg.2 j hj
      refine ⟨h1, h2, ?_⟩
      have hj' : j < a.a.p.recs.length := by omega
      rw [h3, L.rto_lps (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) σ4 σ5 cvGs hext hglive hrto j hj hj']
      obtain ⟨lw, ⟨c, hc, o, ho⟩, hat⟩ := L.lps_in j hj'
      refine ⟨lw, ⟨c, ?_, o, ho⟩, hat⟩
      rcases List.mem_cons.1 hc with h | h
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr h)))
    refine ⟨?_, ?_, ?_, ?_, hhdr2, hnr, hlen, hc1, rk_c4 T L hedg, hcvgok, hglive, hglive.ctors, hnm, hnl, hlive,
      rk_tmLive T L hedg hext⟩
    all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
    all_goals first | rfl | exact hfw9 | exact hbx | exact hr12 | exact hax
  case hret =>
    intro s' out σ6 x3 φ3 rt3 hm hres hrep3 hgeo3 hacc3 hext3 hφ3 hext3_pk hrt3 hroom3
    have hrk : @classRecsRulesOkF2 RState T.I a.a.mode (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1
        (cvGs.map (·.name)) (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.rd.recCls cvGs cvGs
        a.a.rd.recCls (pushBumped T a cvGs σ5) = .ok (out, σ6) := by
      rw [show pushBumped T a cvGs σ5 = bumpedBy (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ5 from
        repeat_bumpGen_eq T _ σ5]
      exact hm
    have hle : g.rt.toNat ≤ rtF.toNat := by have h1 := I.rtle; omega
    have hom := edOM_out T L g z e32 pre σ4 cvGs σ5 σ6 out cw rt1 rtF rt3 hedg hpb hrto hrk hcvg hle
    have hfeV := feR_popOvlTo a.a.p cvGs a.a.rd.recCls a.fe
    have hart : a.rt.toNat ≤ rtF.toNat := by have h1 := I.rtle; omega
    have hmodel := ed_model T a hedg.1 hpb hrto hrk
    simp only [IAt, G4.P7.rulesOkSig, emp_sepConj, sepConj_assoc, sepConj_pure_left_comm]
    apply wpS_pure_front'
    intro hax3
    refine wpS_conseq (fun m hmm => SepProp.Satisfies.mono ?_ hmm)
      (hF _ fw (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1 out σ6 x3 φ3 rt3 rtF
        (edOM T L g z out cw (edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) a.a.rd.recCls rtF rt3)
        ⟨hfwl, hfw10, hfeV, ?_, hax3, ?_, ?_, ?_, ?_, ?_, hres, hrep3, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo3, hacc3,
          ConLecheX86.Model.Store.Ext.trans hext hext3, Nat.le_trans hφ3 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3 hext_pk hext3_pk), Nat.le_trans hart hrt3, hroom3, hom⟩)
    ·
      have hvn : vs.length = cvGs.length := by
        have h := congrArg List.length hnames
        simpa using h
      have hjoin := edRoom_join T L g e32 pre cw vs cvGs.length rt1 rtR rtF hvn hg64 hpre4 hr64 hcw8
        hrtFeq rtF.isLt
      have ha1 : g.rt + (BitVec.ofNat 64 (4 * pre.length) + 64#64)
          = g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length) := by
        rw [BitVec.add_assoc, BitVec.add_comm 64#64]
      have ha2 : rt1 + (BitVec.ofNat 64 (8 * cw.length) + 64#64)
          = rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length) := by
        rw [BitVec.add_assoc, BitVec.add_comm 64#64]
      simp only [memF, edOM, edOwn, rkY]
      rw [show (st.regs.rsp.toBitVec ↦₆₄* fw) = (st.regs.rsp.toBitVec ↦₆₄* [fw.getD 0 0#64,
          fw.getD 1 0#64, fw.getD 2 0#64, fw.getD 3 0#64, fw.getD 4 0#64, fw.getD 5 0#64, fw.getD 6 0#64,
          fw.getD 7 0#64, fw.getD 8 0#64, fw.getD 9 0#64, fw.getD 10 0#64]) from congrArg _ hl11]
      simp only [edSaved, Heap.pointsToWords64_cons, Heap.pointsToWords64_nil, BitVec.add_assoc,
        BitVec.reduceAdd, sepConj_emp]
      rw [ha1, ha2]
      refine ent_frame2 (C := KCells T.V a.S a.B x3 ∗ KnotWords a.S a.lim φ3 false ∗
          IbRoom a.S a.rb rt3 a.rl ∗ L.MO g z ∗
          (∃∗ ws : List (BitVec 64), ⌜G4.P7.OutOK
              (edGw T L g e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64)) cw a.a.rd.recCls out ws ∧
              (∀ j (hj : j < out.length), (out[j]).2.2.length = (out[j]).2.1.ctors.length) ∧
              rtF.toNat + (8 + 32 * out.length) ≤ rt3.toNat ∧ RdOK rtF (8 + 32 * out.length)⌝ ∗
            (rtF ↦₆₄* ws) ∗ G4.P7.rhsSegs ws out 0 (rtF + BitVec.ofNat 64 (8 + 32 * out.length)) rt3) ∗
          memRegion a.lo (st.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗
          (st.regs.rsp.toBitVec ↦₆₄ fw.getD 0 0#64) ∗
          ((st.regs.rsp.toBitVec + 8#64) ↦₆₄ fw.getD 1 0#64) ∗
          ((st.regs.rsp.toBitVec + 16#64) ↦₆₄ fw.getD 2 0#64) ∗
          ((st.regs.rsp.toBitVec + 24#64) ↦₆₄ fw.getD 3 0#64) ∗
          ((st.regs.rsp.toBitVec + 32#64) ↦₆₄ fw.getD 4 0#64) ∗
          ((st.regs.rsp.toBitVec + 40#64) ↦₆₄ fw.getD 5 0#64) ∗
          ((st.regs.rsp.toBitVec + 48#64) ↦₆₄ fw.getD 6 0#64) ∗
          ((st.regs.rsp.toBitVec + 56#64) ↦₆₄ fw.getD 7 0#64) ∗
          ((st.regs.rsp.toBitVec + 64#64) ↦₆₄ fw.getD 8 0#64) ∗
          ((st.regs.rsp.toBitVec + 72#64) ↦₆₄ fw.getD 9 0#64) ∗
          ((st.regs.rsp.toBitVec + 80#64) ↦₆₄ fw.getD 10 0#64) ∗
          ((st.regs.rsp.toBitVec + 120#64) ↦₆₄ ra.toBitVec) ∗
          ((st.regs.rsp.toBitVec + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((st.regs.rsp.toBitVec + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((st.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((st.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗ R)
        (edXR_close T L g z hedg) hjoin ?hl ?hr
      case hl => xent
      case hr => xent
    · first | rfl | exact hrsp
    · first | rfl | exact h14
    · first | rfl | exact h15
    · first | rfl | exact hdf
    · first | exact hkept | assumption
    · rw [← popBumped_eq T a cvGs σ6]
      exact hmodel
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · exact h14
    · exact h15
    · exact end_any' hm' (by xent)

end ConLecheX86.F2.Prove.F11.Dgen.REd

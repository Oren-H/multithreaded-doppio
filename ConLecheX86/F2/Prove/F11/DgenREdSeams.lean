import ConLecheX86.F2.Prove.F11.DgenREdHelp
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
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
import ConLecheX86.F2.Prove.F11.TierLend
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
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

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

/-! ## Bytes -/

omit [XHost] in
/-- Two adjacent byte ranges are one. -/
theorem region_join (a b c : BitVec 64) (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  have hb : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by lia : b.toNat - a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by lia)]
    lia
  rw [memRegion_split' a (b.toNat - a.toNat) (c.toNat - b.toNat) (c.toNat - a.toNat) (by lia) (by lia), hb]
  exact entails_refl _

omit [XHost] in
/-- A u32 cell is 4 owned bytes. -/
theorem cell32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
/-- u32 cells as owned bytes. -/
theorem words32_region (A : BitVec 64) (vs : List (BitVec 32)) (hb : 4 * vs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 A vs ⊢ memRegion A (4 * vs.length) := by
  induction vs generalizing A with
  | nil => rw [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia,
      memRegion_split _ _ _ (by simp only [List.length_cons] at hb; lia)]
    exact sepConj_mono (cell32_region _ _) (ih _ (by simp only [List.length_cons] at hb; lia))

omit [XHost] in
/-- The frame's 11 words and the four saved registers: the 120 bytes from `sp`. -/
theorem frame_join (sp : BitVec 64) (fw : List (BitVec 64)) (hfw : fw.length = 11) (v1 v2 v3 v4 : BitVec 64) :
    (sp ↦₆₄* fw) ∗ ((sp + 88#64) ↦₆₄ v1) ∗ ((sp + 96#64) ↦₆₄ v2) ∗ ((sp + 104#64) ↦₆₄ v3) ∗
      ((sp + 112#64) ↦₆₄ v4) ⊢ memRegion sp 120 := by
  have h88 := words64_region sp fw (by rw [hfw]; decide)
  rw [hfw] at h88
  rw [memRegion_split' sp 88 32 120 rfl (by decide), memRegion_split' _ 8 24 32 rfl (by decide),
    memRegion_split' _ 8 16 24 rfl (by decide), memRegion_split' _ 8 8 16 rfl (by decide)]
  have e1 : sp + BitVec.ofNat 64 88 = sp + 88#64 := rfl
  have e2 : sp + 88#64 + BitVec.ofNat 64 8 = sp + 96#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : sp + 96#64 + BitVec.ofNat 64 8 = sp + 104#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : sp + 104#64 + BitVec.ofNat 64 8 = sp + 112#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4]
  exact sepConj_mono h88 (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

omit [XHost] in
theorem map_toNat_ofNat32 : ∀ (l : List Nat), (∀ h ∈ l, h < 2 ^ 32) →
    (l.map (BitVec.ofNat 32)).map BitVec.toNat = l
  | [], _ => rfl
  | x :: xs, hl => by
    rw [List.map_cons, List.map_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl x (by simp)),
      map_toNat_ofNat32 xs (fun h hh => hl h (by simp [hh]))]

/-- A u32 list read-only stands for its handles. -/
theorem hsRO_of_words (L : BitVec 64) (hs : List Handle) (h32 : ∀ h ∈ hs, h < 2 ^ 32)
    (hr : RdOK L (4 * hs.length)) : pointsToWords32RO L (hs.map (BitVec.ofNat 32)) ⊢ HsRO L hs := by
  unfold HsRO
  refine entails_trans ?_ (sepExists_intro (hs.map (BitVec.ofNat 32)))
  rw [pure_sepConj_of_true ⟨map_toNat_ofNat32 hs h32, by rw [List.length_map]; exact hr⟩]
  exact entails_refl _

/-! ## The frame, the records -/

/-- The return address and the four pushed registers. -/
def edSaved (sp : BitVec 64) (ra : Int64) (t : MachineData) : SepProp :=
  ((sp + 120#64) ↦₆₄ ra.toBitVec) ∗ ((sp + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((sp + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((sp + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((sp + 88#64) ↦₆₄ t.regs.r13.toBitVec)

/-- A G's cells as the region writes them (G0 at `g.rt` with `x13 = 0`, `q7 = 0`; G at `rt1` with the prefix's count
and address): `G_NP` the SHAPE's word 1 high, `G_NCLS`, params, MS', formerTysC, RD, CTORS, `G_ELIM`, `G_NPRE`, pre. -/
def edGc {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (A : BitVec 64)
    (e32 x13 : BitVec 32) (q7 : BitVec 64) : SepProp :=
  Gcells A (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)) (BitVec.ofNat 32 (nCls T a)) a.a.pL (g.w.getD 5 0#64)
    (g.w.getD 7 0#64) a.a.rdA (g.w.getD 6 0#64) e32 x13 q7

/-- Its words. -/
def edGw {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (e32 x13 : BitVec 32)
    (q7 : BitVec 64) : List (BitVec 64) :=
  gWords (BitVec.setWidth 32 (L.hdr.getD 1 0#64 >>> 32)) (BitVec.ofNat 32 (nCls T a)) a.a.pL (g.w.getD 5 0#64)
    (g.w.getD 7 0#64) a.a.rdA (g.w.getD 6 0#64) e32 x13 q7

/-- The argument records opened (`xcells_open` without the rest `L.X`), read-only. -/
def edXO {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) : SepProp :=
  (a.a.pa ↦₆₄ᵣ* L.hdr) ∗ (shRecs L.hdr ↦₆₄ᵣ* L.rs) ∗ L.b.cells ∗ ROCells L.R ∗
    RdRO a.a.rdA a.a.rd (nCls T a) L.SA L.RC L.Ps ∗ HsRO L.RC a.a.rd.recCls ∗ HsRO a.a.pL a.a.params

/-- **The read-only frame every call of the region lends** (`X` of `xcallIL`): `edXO` and the read-only part of the
records made. -/
def edXR {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64))) : SepProp :=
  edXO T L ∗ L.MR g z

theorem edXO_ro {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) : ROPlain (edXO T L) :=
  (ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj ((roPlain_ROCells _).sepConj ((roPlain_RdRO _ _ _ _ _ _).sepConj
      ((roPlain_HsRO _ _).sepConj (roPlain_HsRO _ _))))))

theorem edXR_ro {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64))) (hg : EdG T a g) :
    ROPlain (edXR T L g z) :=
  (edXO_ro T L).sepConj (L.mr_ro g z hg)

/-- The argument records back: `edXR` (`edXO` and the read-only part `L.MR g z` of the records made) beside `L.X`
are `xcells` (`L.xcells_close`). -/
theorem edXR_close {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (g : G T) (z : List (List (BitVec 64))) (hg : EdG T a g) :
    edXR T L g z ∗ L.X ⊢ P.sig.xcells a.a := by
  refine entails_trans ?_ (L.xcells_close g z hg)
  simp only [edXR, edXO]
  xent

/-- A call's lent views: the made views (`L.m_views`) beside the rest. -/
theorem views_ent {W1 W2 MV MR V B : SepProp} (h : MV ∗ MR ⊢ V) (h2 : (W1 ∗ W2) ∗ V ⊢ B) :
    (W1 ∗ MV) ∗ (W2 ∗ MR) ⊢ B := by
  refine entails_trans ?_ (entails_trans (sepConj_mono_right h) h2)
  xent

/-- The region's target (the cuts' `Tgt` at `ed`'s rank). -/
def edTgt (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    Int64 → MachineData → Prop :=
  fun a' s' => Runs a' s' ((cuts T P a R ra t).Tgt ((C T P).Outcome 0 a R ra t) (rank K.ed * B + rem T a K.ed g))

/-! ## The facts of the region from the entry to the return -/

/-- The facts of region `ed` that hold from the entry to the return (`sp` the frame's base). -/
structure EdInv (P : Ph T) (a : IArgs T GA) (t : MachineData) (g : G T) (nd : Nds) (L : LawsEd T P a nd)
    (sp : BitVec 64) : Prop where
  tsp : t.regs.rsp.toBitVec = sp + 120#64
  tn : t.regs.rsp.toBitVec.toNat = sp.toNat + 120
  al : sp.toNat % 16 = 0
  hS : t.regs.r14.toBitVec = a.S
  hB : t.regs.r15.toBitVec = a.B
  need : a.lo.toNat + P.sig.need ≤ t.regs.rsp.toBitVec.toNat
  sr : RdOK (sp - 8#64) (128 + 8)
  sw : WrOK (sp - 8#64) (128 + 8)
  fr : RdOK sp 128
  fw : WrOK sp 128
  area : StackArea a.lo t.regs.rsp.toBitVec
  racc : IbRoomAcc a.S a.rt a.rl
  paok : RdOK a.a.pa (8 * L.hdr.length)
  rsok : RdOK (shRecs L.hdr) (8 * L.rs.length)
  bok : L.b.acc
  Rok : ROAcc L.R
  rdok : RdOK a.a.rdA 24
  saok : RdOK L.SA (24 * a.a.rd.slots.length)
  φtop : a.φ ≤ fuelTop
  lolim : a.lo.toNat + cStackSlack ≤ a.lim.toNat
  geo : IGeom T a.x g.x
  ext : a.σ.store.Ext g.σ.store
  φle : g.φ ≤ a.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img
  rtle : a.rt.toNat ≤ g.rt.toNat
  room : IbRoomOK a.rb g.rt a.rl
  edg : EdG T a g
  glive : G4.P2.GLive g.σ.store (g0Of a.a g.ms2 g.ctors g.ftc g.elim)
  rep0 : KRep T.V a.fe a.x a.σ

theorem EdInv.below {P : Ph T} {a : IArgs T GA} {t : MachineData} {g : G T} {nd : Nds} {L : LawsEd T P a nd}
    {sp : BitVec 64} (I : EdInv T P a t g nd L sp) : StackArea a.lo (sp - 8#64) := by
  have h := I.area.below (n := 128) (by have := I.need; have := L.need_pop; lia)
  have e8 : t.regs.rsp.toBitVec - 128#64 = sp - 8#64 := by rw [I.tsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rwa [e8] at h

/-! ## Seam C: after `ib_alloc` [143] (`b15.drop 34`) -/

/-- The registers and facts after the second `ib_alloc`: G0 at `g.rt` (r12), the prefix `pre` at `g.rt + 64` (r13),
the new G's 64 bytes at `rt1` (rax); frame slot 9 the prefix's count `nP + nSlots` (its low half). -/
structure SeamC (P : Ph T) (a : IArgs T GA) (t : MachineData) (g : G T) (sp : BitVec 64) (st : MachineData)
    (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle) (σ4 : RState) (x1 : KImg T.V) (φ1 : Nat)
    (rt1 : BitVec 64) : Prop where
  fwl : fw.length = 11
  fw9 : (BitVec.setWidth 32 (fw.getD 9 0#64)).toNat = pre.length
  e32 : e32.toNat = g.elim
  rsp : st.regs.rsp.toBitVec = sp
  rbx : st.regs.rbx.toBitVec = a.a.pa
  rbp : st.regs.rbp.toBitVec = a.a.rdA
  r12 : st.regs.r12.toBitVec = g.rt
  r13 : st.regs.r13.toBitVec = g.rt + 64#64
  rax : st.regs.rax.toBitVec = rt1
  r14 : st.regs.r14 = t.regs.r14
  r15 : st.regs.r15 = t.regs.r15
  df : st.df = false
  kept : Kept t st
  pb : @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (some pre, σ4)
  plen : pre.length = a.a.p.nP + a.a.rd.slots.length
  p32 : ∀ h ∈ pre, h < 2 ^ 32
  plive : ∀ h ∈ pre, LiveE σ4.store h
  rep : KRep T.V a.fe x1 σ4
  geo : IGeom T a.x x1
  acc : KAcc T.V a.S a.B x1
  ext : g.σ.store.Ext σ4.store
  φ : φ1 ≤ g.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ4.store g.x.img x1.img
  g64 : (g.rt + 64#64).toNat = g.rt.toNat + 64
  pre4 : (g.rt + 64#64).toNat + 4 * pre.length ≤ rt1.toNat
  r64 : (rt1 + 64#64).toNat = rt1.toNat + 64
  room : IbRoomOK a.rb (rt1 + 64#64) a.rl

/-- The memory at seam C. -/
def memC {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (z : List (List (BitVec 64))) (sp : BitVec 64) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle) (x1 : KImg T.V)
    (φ1 : Nat) (rt1 : BitVec 64) : SepProp :=
  KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb (rt1 + 64#64) a.rl ∗
    edGc T L g g.rt e32 0#32 0#64 ∗ X86WP.Heap.pointsToWords32 (g.rt + 64#64) (pre.map (BitVec.ofNat 32)) ∗
    memRegion (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length))
      (rt1.toNat - ((g.rt + 64#64).toNat + 4 * pre.length)) ∗
    memRegion rt1 64 ∗ L.MO g z ∗ edXR T L g z ∗ L.X ∗ memRegion a.lo (sp.toNat - a.lo.toNat) ∗ (sp ↦₆₄* fw) ∗
    edSaved sp ra t ∗ R

/-! ## Seam D: after `ib_class_rec_tys_ok` [166] (`b15.drop 57`) -/

/-- The recursors' types `cvGs` (the CVG words `cw` at `rt1 + 64` = rax), the G at `rt1` (slot 9). -/
structure SeamD (P : Ph T) (a : IArgs T GA) (t : MachineData) (g : G T) {nd : Nds} (L : LawsEd T P a nd) (sp : BitVec 64)
    (st : MachineData) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle) (σ4 : RState)
    (cvGs : List CValH) (σ5 : RState) (cw : List (BitVec 64)) (x2 : KImg T.V) (φ2 : Nat) (rt1 rtR : BitVec 64) :
    Prop where
  fwl : fw.length = 11
  fw9 : fw.getD 9 0#64 = rt1
  e32 : e32.toNat = g.elim
  rsp : st.regs.rsp.toBitVec = sp
  rbx : st.regs.rbx.toBitVec = a.a.pa
  rax : st.regs.rax.toBitVec = rt1 + 64#64
  r14 : st.regs.r14 = t.regs.r14
  r15 : st.regs.r15 = t.regs.r15
  df : st.df = false
  kept : Kept t st
  pb : @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (some pre, σ4)
  plen : pre.length = a.a.p.nP + a.a.rd.slots.length
  p32 : ∀ h ∈ pre, h < 2 ^ 32
  rto : @classRecTysOkF2 RState T.I a.a.mode a.fe (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.p.k a.a.p.recs
    (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 = .ok (cvGs, σ5)
  live : ∀ cvF2 ∈ cvGs, G2.CVLiveN σ5.store cvF2
  glive : G4.P2.GLive σ5.store (gOf a.a g.ms2 g.ctors g.ftc g.elim pre)
  cvg : G4.P5.CvgRep cvGs L.rs cw
  rep : KRep T.V a.fe x2 σ5
  geo : IGeom T a.x x2
  acc : KAcc T.V a.S a.B x2
  ext : a.σ.store.Ext σ5.store
  φ : φ2 ≤ a.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ5.store a.x.img x2.img
  g64 : (g.rt + 64#64).toNat = g.rt.toNat + 64
  pre4 : (g.rt + 64#64).toNat + 4 * pre.length ≤ rt1.toNat
  r64 : (rt1 + 64#64).toNat = rt1.toNat + 64
  cw8 : (rt1 + 64#64).toNat + 8 * cw.length ≤ rtR.toNat
  room : IbRoomOK a.rb rtR a.rl

/-- The memory at seam D: G0, the prefix, the G (its prefix's count and address filled), the CVG words, the
room's top `rtR`. -/
def memD {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (z : List (List (BitVec 64))) (sp : BitVec 64) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle)
    (cw : List (BitVec 64)) (x2 : KImg T.V) (φ2 : Nat) (rt1 rtR : BitVec 64) : SepProp :=
  KCells T.V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗ IbRoom a.S a.rb rtR a.rl ∗
    edGc T L g g.rt e32 0#32 0#64 ∗ X86WP.Heap.pointsToWords32 (g.rt + 64#64) (pre.map (BitVec.ofNat 32)) ∗
    memRegion (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length))
      (rt1.toNat - ((g.rt + 64#64).toNat + 4 * pre.length)) ∗
    edGc T L g rt1 e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64) ∗ ((rt1 + 64#64) ↦₆₄* cw) ∗
    memRegion (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)) (rtR.toNat - ((rt1 + 64#64).toNat + 8 * cw.length)) ∗
    L.MO g z ∗ edXR T L g z ∗ L.X ∗ memRegion a.lo (sp.toNat - a.lo.toNat) ∗ (sp ↦₆₄* fw) ∗ edSaved sp ra t ∗ R

/-! ## Seam E: after `ib_class_fe_r` [172] (`b15.drop 63`) -/

abbrev bumpedBy (n : Nat) (σ : RState) : RState := { σ with lgen := σ.lgen + n }

theorem repeat_bumpGen_eq (n : Nat) (σ : RState) :
    Nat.repeat (@IndCtx.bumpGen RState T.I) n σ = bumpedBy n σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show T.I.bumpGen (Nat.repeat (@IndCtx.bumpGen RState T.I) n σ) = bumpedBy (n + 1) σ
    rw [ih, T.bumpGen_eq]
    try rfl

/-- The rule-less recursors' environment `feV` (the view), the names list `vs` at `rtR` (rax), the CVG array in
r12, the overlay's count in slot 10. -/
structure SeamE (P : Ph T) (a : IArgs T GA) (t : MachineData) (g : G T) {nd : Nds} (L : LawsEd T P a nd) (sp : BitVec 64)
    (st : MachineData) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle) (σ4 : RState)
    (cvGs : List CValH) (σ5 : RState) (cw : List (BitVec 64)) (vs : List (BitVec 32)) (x2 : KImg T.V) (φ2 : Nat)
    (rt1 rtR rtF : BitVec 64) : Prop where
  fwl : fw.length = 11
  fw9 : fw.getD 9 0#64 = rt1
  fw10 : fw.getD 10 0#64 = BitVec.ofNat 64 a.fe.ovl.length
  e32 : e32.toNat = g.elim
  rsp : st.regs.rsp.toBitVec = sp
  rbx : st.regs.rbx.toBitVec = a.a.pa
  r12 : st.regs.r12.toBitVec = rt1 + 64#64
  rax : st.regs.rax.toBitVec = rtR
  r14 : st.regs.r14 = t.regs.r14
  r15 : st.regs.r15 = t.regs.r15
  df : st.df = false
  kept : Kept t st
  pb : @ClassGen.prefixBindersF2 RState T.I (g0Of a.a g.ms2 g.ctors g.ftc g.elim) g.σ = .ok (some pre, σ4)
  plen : pre.length = a.a.p.nP + a.a.rd.slots.length
  p32 : ∀ h ∈ pre, h < 2 ^ 32
  rto : @classRecTysOkF2 RState T.I a.a.mode a.fe (gOf a.a g.ms2 g.ctors g.ftc g.elim pre) a.a.p.k a.a.p.recs
    (a.a.p.recs.map (·.cvR)) a.a.rd.recCls σ4 = .ok (cvGs, σ5)
  live : ∀ cvF2 ∈ cvGs, G2.CVLiveN σ5.store cvF2
  glive : G4.P2.GLive σ5.store (gOf a.a g.ms2 g.ctors g.ftc g.elim pre)
  cvg : G4.P5.CvgRep cvGs L.rs cw
  names : vs.map BitVec.toNat = cvGs.map (·.name)
  rep : KRep T.V (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1 x2
    (bumpedBy (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ5)
  geo : IGeom T a.x x2
  acc : KAcc T.V a.S a.B x2
  ext : a.σ.store.Ext σ5.store
  φ : φ2 ≤ a.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ5.store a.x.img x2.img
  g64 : (g.rt + 64#64).toNat = g.rt.toNat + 64
  pre4 : (g.rt + 64#64).toNat + 4 * pre.length ≤ rt1.toNat
  r64 : (rt1 + 64#64).toNat = rt1.toNat + 64
  cw8 : (rt1 + 64#64).toNat + 8 * cw.length ≤ rtR.toNat
  rtFeq : rtF.toNat = rtR.toNat + round8 (4 * cvGs.length) + 64 * cvGs.length
  room : IbRoomOK a.rb rtF a.rl

/-- The memory at seam E: as at D, with `ib_class_fe_r`'s room `[rtR, rtF)` (the names, its padding, the
descriptors). -/
def memE {P : Ph T} {a : IArgs T GA} {nd : Nds} (L : LawsEd T P a nd) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G T) (z : List (List (BitVec 64))) (sp : BitVec 64) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle)
    (cw : List (BitVec 64)) (vs : List (BitVec 32)) (n : Nat) (x2 : KImg T.V) (φ2 : Nat)
    (rt1 rtR rtF : BitVec 64) : SepProp :=
  KCells T.V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗ IbRoom a.S a.rb rtF a.rl ∗
    edGc T L g g.rt e32 0#32 0#64 ∗ X86WP.Heap.pointsToWords32 (g.rt + 64#64) (pre.map (BitVec.ofNat 32)) ∗
    memRegion (g.rt + 64#64 + BitVec.ofNat 64 (4 * pre.length))
      (rt1.toNat - ((g.rt + 64#64).toNat + 4 * pre.length)) ∗
    edGc T L g rt1 e32 (BitVec.ofNat 32 pre.length) (g.rt + 64#64) ∗ ((rt1 + 64#64) ↦₆₄* cw) ∗
    memRegion (rt1 + 64#64 + BitVec.ofNat 64 (8 * cw.length)) (rtR.toNat - ((rt1 + 64#64).toNat + 8 * cw.length)) ∗
    IbList rtR vs ∗ memRegion (rtR + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ∗
    memRegion (rtR + BitVec.ofNat 64 (round8 (4 * n))) (64 * n) ∗
    L.MO g z ∗ edXR T L g z ∗ L.X ∗ memRegion a.lo (sp.toNat - a.lo.toNat) ∗ (sp ↦₆₄* fw) ∗ edSaved sp ra t ∗ R

/-! ## Seam F: after `ib_class_rules_ok` [178] (`b15.drop 69`) -/

abbrev popState (k0 : Nat) (feV : EnvV) (σ : RState) : RState :=
  Nat.repeat (@IndCtx.bumpGen RState T.I) (if k0 < feV.ovl.length then 1 else 0) σ

/-- The generation bumps leave the store alone (`TierI.bumpGen_eq`). -/
theorem repeat_bumpGen_store (k : Nat) (σ : RState) :
    (Nat.repeat (@IndCtx.bumpGen RState T.I) k σ).store = σ.store := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (T.I.bumpGen (Nat.repeat (@IndCtx.bumpGen RState T.I) k σ)).store = σ.store
    rw [T.bumpGen_eq]
    exact ih

theorem popBumped_eq (a : IArgs T GA) (cvGs : List CValH) (σ : RState) :
    popBumped T a cvGs σ = popState T a.fe.ovl.length (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1 σ := by
  obtain ⟨_, _, _, hp⟩ := feR_shape a.a.p cvGs a.a.rd.recCls a.fe
  have hl := feR_ovl_length a.a.p cvGs a.a.rd.recCls a.fe
  show Nat.repeat (@IndCtx.bumpGen RState T.I)
      (if (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.isEmpty then 0 else 1) σ =
    Nat.repeat (@IndCtx.bumpGen RState T.I)
      (if a.fe.ovl.length < (classFeR a.a.p cvGs a.a.rd.recCls a.fe).1.ovl.length then 1 else 0) σ
  rw [hl, ← hp]
  generalize (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2 = ps
  cases ps with
  | nil => simp
  | cons x xs =>
    have h1 : a.fe.ovl.length < a.fe.ovl.length + (x :: xs).length := by
      rw [List.length_cons]; lia
    simp [h1]

/-- The rules' answer `out` (the model's whole answer `(fe, out)`), the OUT record at `rO` (rax), the records of the
return `OM` with the law that makes them `sig.out` at any state whose rax is `rO` (`out_ret`, instantiated by
segment E), the overlay's count in slot 10, the view `feV` whose `popOvlTo` is the entry's. -/
structure SeamF (P : Ph T) (a : IArgs T GA) (t : MachineData) (sp : BitVec 64) (st : MachineData)
    (fw : List (BitVec 64)) (feV : EnvV) (out : List (CValH × TargetMajor × List Handle)) (σ6 : RState)
    (x3 : KImg T.V) (φ3 : Nat) (rt3 rO : BitVec 64) (OM : SepProp) : Prop where
  fwl : fw.length = 11
  fw10 : fw.getD 10 0#64 = BitVec.ofNat 64 a.fe.ovl.length
  feVeq : feV.popOvlTo a.fe.ovl.length = a.fe
  rsp : st.regs.rsp.toBitVec = sp
  rax : st.regs.rax.toBitVec = rO
  r14 : st.regs.r14 = t.regs.r14
  r15 : st.regs.r15 = t.regs.r15
  df : st.df = false
  kept : Kept t st
  model : model T a.a a.fe a.σ = .ok ((a.fe, out), popState T a.fe.ovl.length feV σ6)
  gr : GenRes σ6.store out
  rep : KRep T.V feV x3 σ6
  geo : IGeom T a.x x3
  acc : KAcc T.V a.S a.B x3
  ext : a.σ.store.Ext σ6.store
  φ : φ3 ≤ a.φ
  ext_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ6.store a.x.img x3.img
  rt : a.rt.toNat ≤ rt3.toNat
  room : IbRoomOK a.rb rt3 a.rl
  om : ∀ s : MachineData, s.regs.rax.toBitVec = rO → OM ⊢ P.sig.out a.a (a.fe, out) s a.rt rt3

/-- The memory at seam F: the argument records back (`xcells`), the records of the return `OM`. -/
def memF (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (sp : BitVec 64)
    (fw : List (BitVec 64)) (x3 : KImg T.V) (φ3 : Nat) (rt3 : BitVec 64) (OM : SepProp) : SepProp :=
  KCells T.V a.S a.B x3 ∗ KnotWords a.S a.lim φ3 false ∗ IbRoom a.S a.rb rt3 a.rl ∗ P.sig.xcells a.a ∗ OM ∗
    memRegion a.lo (sp.toNat - a.lo.toNat) ∗ (sp ↦₆₄* fw) ∗ edSaved sp ra t ∗ R

/-! ## The segments' statements -/

section Stages

variable (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T)
  (z : List (List (BitVec 64))) (nd : Nds)
  (L : LawsEd T P a nd) (sp : BitVec 64) (Q : MachineData → Prop)

/-- **Segment F** [179-188]: `ovl_pop_to`, the pops, the return (`ibC.out_ret`). -/
def StageF : Prop :=
  ∀ (st : MachineData) (fw : List (BitVec 64)) (feV : EnvV) (out : List (CValH × TargetMajor × List Handle))
    (σ6 : RState) (x3 : KImg T.V) (φ3 : Nat) (rt3 rO : BitVec 64) (OM : SepProp),
    SeamF T P a t sp st fw feV out σ6 x3 φ3 rt3 rO OM →
    wpS (Code.IbGenRecCheck.b15.drop 69) Q (edTgt T P a R ra t g) st
      (SepProp.Satisfies (memF T P a R ra t sp fw x3 φ3 rt3 OM))

def StageE : Prop :=
  ∀ (st : MachineData) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle) (σ4 : RState)
    (cvGs : List CValH) (σ5 : RState) (cw : List (BitVec 64)) (vs : List (BitVec 32)) (x2 : KImg T.V) (φ2 : Nat)
    (rt1 rtR rtF : BitVec 64),
    SeamE T P a t g L sp st fw e32 pre σ4 cvGs σ5 cw vs x2 φ2 rt1 rtR rtF →
    wpS (Code.IbGenRecCheck.b15.drop 63) Q (edTgt T P a R ra t g) st
      (SepProp.Satisfies (memE T L R ra t g z sp fw e32 pre cw vs cvGs.length x2 φ2 rt1 rtR rtF))

/-- **Segment D** [167-172]: the overlay's count (`S_OVL_N`, `L.ovl_cell`), `ib_class_fe_r`. -/
def StageD : Prop :=
  ∀ (st : MachineData) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle) (σ4 : RState)
    (cvGs : List CValH) (σ5 : RState) (cw : List (BitVec 64)) (x2 : KImg T.V) (φ2 : Nat) (rt1 rtR : BitVec 64),
    SeamD T P a t g L sp st fw e32 pre σ4 cvGs σ5 cw x2 φ2 rt1 rtR →
    wpS (Code.IbGenRecCheck.b15.drop 57) Q (edTgt T P a R ra t g) st
      (SepProp.Satisfies (memD T L R ra t g z sp fw e32 pre cw x2 φ2 rt1 rtR))

def StageC : Prop :=
  ∀ (st : MachineData) (fw : List (BitVec 64)) (e32 : BitVec 32) (pre : List Handle) (σ4 : RState)
    (x1 : KImg T.V) (φ1 : Nat) (rt1 : BitVec 64),
    SeamC T P a t g sp st fw e32 pre σ4 x1 φ1 rt1 →
    wpS (Code.IbGenRecCheck.b15.drop 34) Q (edTgt T P a R ra t g) st
      (SepProp.Satisfies (memC T L R ra t g z sp fw e32 pre x1 φ1 rt1))

end Stages

end ConLecheX86.F2.Prove.F11.Dgen.REd

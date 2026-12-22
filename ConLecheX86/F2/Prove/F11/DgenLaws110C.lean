import ConLecheX86.F2.Prove.F11.DgenLaws110P0
import ConLecheX86.F2.Prove.F11.DgenLaws110Recs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.TierLendE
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

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

omit [XHost] in
theorem gl_getD_set_self {α : Type} (l : List α) (i : Nat) (x d : α) (h : i < l.length) :
    (l.set i x).getD i d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

omit [XHost] in
theorem gl_getD_set_ne {α : Type} (l : List α) {i j : Nat} (x d : α) (h : i ≠ j) :
    (l.set i x).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne h, ← List.getD_eq_getElem?_getD]

omit [XHost] in
/-- `⌜φ⌝ ∗ X` lends what `X` lends under `φ`. -/
theorem gl_lends_pure_left {φ : Prop} {X Y : SepProp} (h : φ → Lends X Y) : Lends (⌜φ⌝ ∗ X) Y := by
  intro hh ho
  rw [pure_sepConj] at ho
  exact h ho.1 hh ho.2

omit [XHost] in
theorem gl_pp_front (X R M : SepProp) (φ ψ : Prop) :
    X ∗ ((⌜φ⌝ ∗ R) ∗ (⌜ψ⌝ ∗ M)) = ⌜φ ∧ ψ⌝ ∗ (X ∗ R ∗ M) := by
  rw [← pure_sepConj_pure_assoc, sepConj_pure_left_comm, sepConj_assoc, sepConj_pure_left_comm,
    sepConj_pure_left_comm, sepConj_pure_left_comm]

section C

variable (T : TierI)

/-- MS' at `A`: slot 5 = `A`, `ms2` = the classes `v`. -/
def gl_gN (g : G T) (A : BitVec 64) (v : List TargetMajor) : G T := { g with w := g.w.set 5 A, ms2 := v }

omit [XHost] in
theorem gl_gN_slot5 (g : G T) (A : BitVec 64) (v : List TargetMajor) (h : g.w.length = 11) :
    slotW T (gl_gN T g A v) 5 = A :=
  gl_getD_set_self _ _ _ _ (by omega)

def gl_msPartW {a : IArgs T GA} (W : GlW T a) (g : G T) : SepProp :=
  ⌜msEnd T a g < 2 ^ 64 ∧ WrOK (slotW T g 5) (msEnd T a g - (slotW T g 5).toNat) ∧
    ∀ M ∈ g.ms2, M.nfs.length ≤ a.a.tbl.length⌝ ∗
    msMadeR a.a.as a.a.tbl (slotW T g 5) (slotW T g 5 + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length g.ms2 W.msw

/-- **`MN`**: after [57], formerTys complete up to MS' at `g.rt`, MS' (`gl_msPartW` at `gl_gN`), the new top's
facts. -/
def gl_MN {a : IArgs T GA} (W : GlW T a) (g : G T) (v : List TargetMajor) (s1 : MachineData) (rt1 : BitVec 64) :
    SepProp :=
  ⌜g.rt.toNat ≤ rt1.toNat ∧ IbRoomOK a.rb rt1 a.rl ∧ g.w.length = 11⌝ ∗
    ⌜s1.regs.rax.toBitVec = g.rt ∧ rt1.toNat = msEnd T a (gl_gN T g s1.regs.rax.toBitVec v)⌝ ∗
    ftPart T a g (kM T a) g.rt ∗ gl_msPartW T W (gl_gN T g s1.regs.rax.toBitVec v)

/-- The input TMAJ words `W.msw` (`GlW`'s, from `GMs` at `RD_MS` = `msA`) are linked to the input records. -/
theorem gl_W_msLink {a : IArgs T GA} (W : GlW T a) {v : List TargetMajor} {σ σ1 : RState}
    (hN : @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms σ = .ok (v, σ1)) :
    MsLink T a v W.msw := by
  refine ⟨W.mswF.1, fun c hc => ?_⟩
  have hc' : c < W.msw.length := by rw [W.mswF.1]; exact hc
  have hcm : c < a.a.ms.length := hc
  obtain ⟨cw, _, hro, hok, hds, hpf, hcin, hcs, -⟩ := W.mswF.2 c hc hc'
  have hg : W.msw.getD c [] = W.msw[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
  rw [W.msA, hg]
  refine ⟨hro, hok.len, fun hcv => ?_⟩
  have hvc : v[c] = { a.a.ms[c] with nfs := (v[c]).nfs } := gm_nfs_get hN c hcm hcv
  rw [hvc]
  exact ⟨hds, hpf, cw, hcin, hcs⟩

/-- **MS'`s classes' CS words are the input's, placed by `LocOf a.a.E`**: an outside
class's in the environment's image, from GenIn v6 (`GTm`'s `LpsEnv` conjunct, in `W.mswF`); a member class's place
says nothing. `classesNfs` keeps every class's constructors and membership (`gm_nfs_get`). -/
theorem gl_W_csAtc {a : IArgs T GA} (W : GlW T a) {v : List TargetMajor} {σ σ1 : RState}
    (hN : @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms σ = .ok (v, σ1)) :
    gl_CsAt a.a.R (G4T.LocOf a.a.E) v W.msw := by
  intro c hc hc'
  have hl : v.length = a.a.ms.length := gm_nfs_length hN
  have hcm : c < a.a.ms.length := by omega
  have hvc : v[c] = { a.a.ms[c] with nfs := (v[c]).nfs } := gm_nfs_get hN c hcm hc
  obtain ⟨cw, nw, hin, hok, -, -, hcin, hcs, -, hout, -⟩ := W.mswF.2 c hcm hc'
  refine ⟨cw, hcin, ?_, ?_⟩
  · rw [hvc]; exact hcs
  · rw [hvc]
    show CsLps (G4T.LocOf a.a.E a.a.ms[c]) a.a.ms[c].ctors cw
    cases hmem : a.a.ms[c].member with
    | none =>
      rw [G4T.LocOf_none hmem]
      intro j hj
      exact hout j hj (by rw [hmem]; rfl)
    | some i =>
      rw [G4T.LocOf_some hmem]
      intro _ _
      trivial

/-- `OC`: formerTys owned and MS' at `A`, lent read-only to [64]. -/
def gl_OC {a : IArgs T GA} (W : GlW T a) (g : G T) (v : List TargetMajor) (A _rt1 : BitVec 64)
    (vs : List (BitVec 32)) : SepProp :=
  ⌜vs.map BitVec.toNat = RFt.fts T a ∧ RdOK (g.w.getD 4 0#64) (4 * vs.length) ∧ v.length = nCls T a ∧
      WrOK A (64 * nCls T a + 8 * a.a.tbl.length * nCls T a) ∧ ∀ M ∈ v, M.nfs.length ≤ a.a.tbl.length⌝ ∗
    (X86WP.Heap.pointsToWords32 (g.w.getD 4 0#64) vs ∗
      gl_msMadeL a.a.as a.a.tbl (G4T.LocOf a.a.E) A (A + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length v
        W.msw)

/-- `LC`: formerTys and MS' read-only (ASpec's view `msROc`: the CS arrays placed by `LocOf a.a.E`). -/
def gl_LC (a : IArgs T GA) (g : G T) (v : List TargetMajor) (A _rt1 : BitVec 64) (_vs : List (BitVec 32)) :
    SepProp :=
  HsRO (g.w.getD 4 0#64) (RFt.fts T a) ∗ G4T.msROc a.a.E A v

def gl_RC {a : IArgs T GA} (W : GlW T a) (_g : G T) (_v : List TargetMajor) (_A _rt1 : BitVec 64)
    (_vs : List (BitVec 32)) : SepProp :=
  gl_ccChunk a.a.toGenA W.hdr W.mw (W.rw.getD 1 0#64) (W.rw.getD 2 0#64) (gl_Ps W.sw a.a.rd.slots.length)

/-- `ZC`: `xcells` and the rest of `ftPart` (the entry's bytes, formerTys' block's tail up to MS'), the facts. -/
def gl_ZC (nd : Nat) (a : IArgs T GA) (g : G T) (v : List TargetMajor) (A rt1 : BitVec 64)
    (vs : List (BitVec 32)) : SepProp :=
  ⌜g.w.length = 11 ∧ g.rt.toNat ≤ rt1.toNat ∧ IbRoomOK a.rb rt1 a.rl ∧ A = g.rt ∧
      rt1.toNat = msEnd T a (gl_gN T g A v) ∧ vs.length = kM T a ∧ a.rt.toNat ≤ (g.w.getD 4 0#64).toNat ∧
      (g.w.getD 4 0#64).toNat + 4 * kM T a ≤ g.rt.toNat ∧ WrOK (g.w.getD 4 0#64) (4 * kM T a)⌝ ∗
    ((P0C T nd).sig.xcells a.a ∗ memRegion a.rt ((g.w.getD 4 0#64).toNat - a.rt.toNat) ∗
      memRegion (g.w.getD 4 0#64 + BitVec.ofNat 64 (4 * kM T a))
        (g.rt.toNat - ((g.w.getD 4 0#64).toNat + 4 * kM T a)))

/-- **`inC` at `P0C`**. -/
theorem gl_inC_P0C (nd : Nat) {a : IArgs T GA} (W : GlW T a) :
    ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (s1 : MachineData) (rt1 : BitVec 64), g.j = kM T a →
      EntOK T (P0C T nd) a →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      RFt.SatImp ((P0C T nd).sig.xcells a.a ∗ gl_MN T W g v s1 rt1)
        (∃∗ z, (gl_OC T W g v s1.regs.rax.toBitVec rt1 z ∗ gl_RC T W g v s1.regs.rax.toBitVec rt1 z) ∗
          gl_ZC T nd a g v s1.regs.rax.toBitVec rt1 z) := by
  intro g v σ1 s1 rt1 _ hent hN
  obtain ⟨hin, -, -, hacc⟩ := gl_ent T hent
  have hacc32 := gl_ent_acc32 T hent
  have hvl : v.length = nCls T a := by
    rw [(RFt.nfs_shape T a.a.ms g.σ σ1 v hN).1]; rfl
  have hcs := gl_W_csAtc T W hN
  refine RFt.SatImp.of_entails ?_
  unfold gl_MN
  rw [pure_sepConj_pure_assoc, sepConj_pure_left_comm]
  refine pure_elim fun ⟨⟨hrt, hroom, hw11⟩, ⟨hax, hme⟩⟩ => ?_
  have h5 := gl_gN_slot5 T g s1.regs.rax.toBitVec v hw11
  have hmsE : msEnd T a (gl_gN T g s1.regs.rax.toBitVec v) - (slotW T (gl_gN T g s1.regs.rax.toBitVec v) 5).toNat =
      64 * nCls T a + 8 * a.a.tbl.length * nCls T a := by
    unfold msEnd; omega
  unfold ftPart gl_msPartW
  rw [hmsE, h5]
  rw [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun vs => ?_
  rw [gl_pp_front]
  refine pure_elim fun ⟨⟨hl, hm, _, hrt4, hhi, hwr⟩, ⟨_, hwA, hnf⟩⟩ => ?_
  simp only [slotW] at hrt4 hhi hwr ⊢
  have hk : (ftsM T a).length = kM T a := gl_fts_length a.a.toGenA
  have hm' : vs.map BitVec.toNat = RFt.fts T a := by
    rw [hm, List.take_of_length_le (by omega)]; rfl
  have hr : RdOK (g.w.getD 4 0#64) (4 * vs.length) := by rw [hl]; exact RdOK.of_wr hwr
  refine entails_trans (gl_xc_conv (x := a.a.toGenA) nd
    (gl_ms_loc (R32 := a.a.R32) (G4T.LocOf a.a.E) _ _ _ _ _ hcs)) ?_
  refine entails_trans (sepConj_mono_left (gl_W_cc_lend T nd (madeC T) W hin hacc hacc32)) ?_
  refine entails_trans ?_ (sepExists_intro vs)
  unfold gl_OC gl_RC gl_ZC
  refine entails_trans ?_ (sepConj_mono (sepConj_mono_left (pure_intro ⟨hm', hr, hvl, hwA, hnf⟩))
    (pure_intro ⟨hw11, hrt, hroom, hax, hme, hl, hrt4, hhi, hwr⟩))
  exact Entails.of_eq (by ac_rfl)

/-- **`lendC` at `P0C`**: formerTys and MS' owned lend their read-only views. -/
theorem gl_lendC_P0C {a : IArgs T GA} (W : GlW T a) (g : G T) (v : List TargetMajor) (A rt1 : BitVec 64)
    (vs : List (BitVec 32)) : Lends (gl_OC T W g v A rt1 vs) (gl_LC T a g v A rt1 vs) := by
  unfold gl_OC gl_LC
  exact gl_lends_pure_left fun ⟨hm, hr, hvl, hw, hn⟩ => Lends.sepConj (gl_lends_hs _ _ _ hm hr)
    (gl_lends_msWLc a.a.E W.msw hvl hw hn)

/-- **`roC` at `P0C`**. -/
theorem gl_roC_P0C {a : IArgs T GA} (W : GlW T a) (g : G T) (v : List TargetMajor) (A rt1 : BitVec 64)
    (vs : List (BitVec 32)) : ROPlain (gl_RC T W g v A rt1 vs) :=
  gl_roPlain_ccChunk _ _ _ _ _ _

/-- **`viewInC` at `P0C`** (`sC` = `ClassesCtors.ccSig n`, `xC` = `gl_xC W`). -/
theorem gl_viewInC_P0C (n : Nat) {a : IArgs T GA} (W : GlW T a) (g : G T) (v : List TargetMajor)
    (A rt1 : BitVec 64) (vs : List (BitVec 32)) :
    gl_LC T a g v A rt1 vs ∗ gl_RC T W g v A rt1 vs ⊢
      (G4T.ClassesCtors.ccSig n).xcells (gl_xC W (g.w.getD 4 0#64) v A) :=
  Entails.of_eq (gl_W_cc_cells T n W (g.w.getD 4 0#64) v A).symm

/-! ### `outC` -/

omit [XHost] in
theorem gl_outC_front {α : Type} (P Q S : SepProp) (R : α → SepProp) (φ χ : Prop) (ψ : α → Prop) :
    ((⌜φ⌝ ∗ P) ∗ Q) ∗ ((∃∗ r, ⌜ψ r⌝ ∗ R r) ∗ (⌜χ⌝ ∗ S)) = ∃∗ r, ⌜φ ∧ χ ∧ ψ r⌝ ∗ ((P ∗ Q) ∗ R r ∗ S) := by
  rw [sepExists_sepConj, sepConj_sepExists]
  congr 1; funext r
  rw [← pure_sepConj_pure_assoc, ← pure_sepConj_pure_assoc]
  ac_rfl

omit [XHost] in
theorem gl_outC_pull (P K S : SepProp) (F : Prop) : P ∗ ((⌜F⌝ ∗ K) ∗ S) = ⌜F⌝ ∗ (P ∗ (K ∗ S)) := by
  rw [sepConj_assoc, sepConj_pure_left_comm]

omit [XHost] in
theorem gl_outC_mid (Wd MM RC Cw Ns J X R1 R2 : SepProp) :
    ((Wd ∗ MM) ∗ RC) ∗ ((Cw ∗ Ns ∗ J) ∗ (X ∗ R1 ∗ R2)) = (RC ∗ X) ∗ (Cw ∗ Ns ∗ ((R1 ∗ Wd ∗ R2) ∗ MM ∗ J)) := by
  ac_rfl

/-- The room the entry has is writable (`ibC`'s `acc`: `IbRoomAcc`). -/
theorem gl_ent_room {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) : WrOK a.rt (a.rl.toNat - a.rt.toNat) := by
  obtain ⟨s0, -, hacc⟩ := h
  exact hacc.2.1.2.2.2

theorem gl_wrOK_in {lo hi c : BitVec 64} {n : Nat} (hw : WrOK lo (hi.toNat - lo.toNat)) (h1 : lo.toNat ≤ c.toNat)
    (h2 : c.toNat + n ≤ hi.toNat) : WrOK c n := by
  intro j hj
  have := hw (c.toNat - lo.toNat + j) (by omega)
  rw [show lo.toNat + (c.toNat - lo.toNat + j) = c.toNat + j by omega] at this
  exact this

theorem gl_rdOK_in {lo hi c : BitVec 64} {n : Nat} (hw : WrOK lo (hi.toNat - lo.toNat)) (h1 : lo.toNat ≤ c.toNat)
    (h2 : c.toNat + n ≤ hi.toNat) : RdOK c n := by
  refine RdOK.of_wr fun j hj => ?_
  have := hw (c.toNat - lo.toNat + j) (by omega)
  rw [show lo.toNat + (c.toNat - lo.toNat + j) = c.toNat + j by omega] at this
  exact this

/-- **`outC` at `P0C`**: formerTys and MS' back owned, the chunk back into `xcells`, and `ctorsOut`'s records split
at the CTORS record (`gl_roomRecs_split`) give `madeC .mc` at `gMc`. -/
theorem gl_outC_P0C (nd n : Nat) {a : IArgs T GA} (W : GlW T a) :
    ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (rt1 : BitVec 64) (u : List (List ClassCtor))
      (σ2 : RState) (s2 : MachineData) (rt2 : BitVec 64) (x2 : KImg T.V) (φ2 : Nat) (A C : BitVec 64)
      (z : List (BitVec 32)),
      g.j = kM T a → EntOK T (P0C T nd) a →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2) →
      C = s2.regs.rax.toBitVec →
      g.w.length = 11 → a.rt.toNat ≤ g.rt.toNat → g.rt.toNat ≤ rt1.toNat → rt1.toNat ≤ rt2.toNat →
      IbRoomOK a.rb rt1 a.rl → IbRoomOK a.rb rt2 a.rl →
      RFt.SatImp ((gl_OC T W g v A rt1 z ∗ gl_RC T W g v A rt1 z) ∗
          (G4T.ClassesCtors.ccSig n).out (gl_xC W (g.w.getD 4 0#64) v A) u s2 rt1 rt2 ∗ gl_ZC T nd a g v A rt1 z)
        ((P0C T nd).sig.xcells a.a ∗ (P0C T nd).made .mc a (RFt.gMc T g v u σ2 x2 φ2 rt2 A C)) := by
  intro g v σ1 rt1 u σ2 s2 rt2 x2 φ2 A C z _ hent hN hC hCe hw11 hart hrt1 hrt12 _ hroom2
  obtain ⟨hin, -, -, hacc⟩ := gl_ent T hent
  have hwr := gl_ent_room T hent
  have hvl : v.length = nCls T a := by
    rw [(RFt.nfs_shape T a.a.ms g.σ σ1 v hN).1]; rfl
  have hul : u.length = v.length := (gl_classesCtors_len T v 0 σ1 σ2 u hC).1
  refine RFt.SatImp.of_entails ?_
  show ((gl_OC T W g v A rt1 z ∗ gl_RC T W g v A rt1 z) ∗ G4T.ClassesCtors.ctorsOut u s2 rt1 rt2 ∗
    gl_ZC T nd a g v A rt1 z) ⊢ (P0C T nd).sig.xcells a.a ∗
      ccMade T a (RFt.gMc T g v u σ2 x2 φ2 rt2 A C) (callsPart T a (RFt.gMc T g v u σ2 x2 φ2 rt2 A C) rt2)
  unfold gl_OC gl_ZC G4T.ClassesCtors.ctorsOut
  rw [gl_outC_front]
  refine sepExists_elim fun rs => ?_
  refine pure_elim fun ⟨⟨hm', _, _, hwA, hnf⟩, ⟨_, _, _, hA, hme, hl, hrt4, hhi, hwr4⟩, hca⟩ => ?_
  rw [← hCe] at hca
  have hmE : msEnd T a (gl_gN T g A v) = A.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := by
    unfold msEnd; rw [gl_gN_slot5 T g A v hw11]
  have hlo : 64 * u.length ≤ rt1.toNat := by rw [hul, hvl, hme, hmE]; omega
  have hg6 : slotW T (RFt.gMc T g v u σ2 x2 φ2 rt2 A C) 6 = C := by
    simp only [slotW, RFt.gMc_w]; exact gl_getD_set_self _ _ _ _ (by rw [List.length_set]; omega)
  have hg5 : slotW T (RFt.gMc T g v u σ2 x2 φ2 rt2 A C) 5 = A := by
    simp only [slotW, RFt.gMc_w]
    rw [gl_getD_set_ne _ _ _ (by decide : (6 : Nat) ≠ 5)]
    exact gl_getD_set_self _ _ _ _ (by omega)
  have hg4 : slotW T (RFt.gMc T g v u σ2 x2 φ2 rt2 A C) 4 = g.w.getD 4 0#64 := by
    simp only [slotW, RFt.gMc_w]
    rw [gl_getD_set_ne _ _ _ (by decide : (6 : Nat) ≠ 4), gl_getD_set_ne _ _ _ (by decide : (5 : Nat) ≠ 4)]
  have hmE' : msEnd T a (RFt.gMc T g v u σ2 x2 φ2 rt2 A C) =
      A.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := by
    unfold msEnd; rw [hg5]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (gl_roomRecs_split (b := rt2) hca hlo))) ?_
  rw [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun cw => ?_
  rw [sepExists_sepConj, sepConj_sepExists]
  refine sepExists_elim fun J => ?_
  rw [gl_outC_pull]
  refine pure_elim fun ⟨hcwl, hCcw, hCl, hCh, hcb, hJ⟩ => ?_
  rw [gl_outC_mid]
  refine entails_trans (sepConj_mono_left (gl_W_cc_back T nd (madeC T) W)) (sepConj_mono_right ?_)
  unfold ccMade
  rw [hg6]
  refine entails_trans ?_ (sepExists_intro cw)
  have hrl : rt2.toNat ≤ a.rl.toNat := hroom2.le2
  refine entails_trans ?_ (pure_intro ⟨by rw [hcwl]; rfl,
    gl_rdOK_in hwr (by omega) (by omega),
    fun c hc => gl_rdOK_in hwr (by have := (hcb c hc).1; omega) (by have := (hcb c hc).2; omega)⟩)
  refine sepConj_mono_right (sepConj_mono_right ?_)
  unfold callsPart
  refine sepConj_mono ?_ (sepConj_mono ?_ ?_)
  ·
    rw [hg5]
    unfold ftPart
    rw [hg4]
    refine entails_trans ?_ (sepExists_intro z)
    have hk : (ftsM T a).length = kM T a := gl_fts_length a.a.toGenA
    refine entails_trans ?_ (pure_intro ⟨hl, by rw [List.take_of_length_le (by omega)]; exact hm', Nat.le_refl _,
      hrt4, by rw [hA]; exact hhi, hwr4⟩)
    rw [hA]
    exact Entails.of_eq (by ac_rfl)
  ·
    unfold msPart
    rw [hg5, hmE']
    have hlt : A.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a < 2 ^ 64 := by
      have := rt1.isLt; omega
    refine entails_trans ?_ (pure_intro ⟨hlt, by rw [show A.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a -
      A.toNat = 64 * nCls T a + 8 * a.a.tbl.length * nCls T a by omega]; exact hwA, hnf⟩)
    refine entails_trans (gl_msL_weaken _ _ _ _ _ _) ?_
    refine entails_trans (pure_intro (gl_W_msLink T W hN)) ?_
    show _ ⊢ ∃∗ msw, ⌜MsLink T a v msw⌝ ∗
      msMadeR a.a.as a.a.tbl A (A + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length v msw
    exact sepExists_intro (P := fun msw => ⌜MsLink T a v msw⌝ ∗
      msMadeR a.a.as a.a.tbl A (A + BitVec.ofNat 64 (64 * nCls T a)) a.a.tbl.length v msw) W.msw
  ·
    unfold ctRest
    rw [hg6, hmE']
    refine entails_trans ?_ (sepExists_intro rs)
    refine entails_trans ?_ (sepExists_intro J)
    have he : BitVec.ofNat 64 (A.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a) = rt1 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := rt1.isLt; omega)]
      omega
    rw [he]
    exact pure_intro ⟨by omega, gl_wrOK_in hwr (by omega) (by omega), hca, hCcw, hJ⟩

/-- `ib_classes_nfs`' signature with the out `O`. -/
def gl_sN (n : Nat) (O : G4.P3.ClassesNfs.Args → List TargetMajor → MachineData → BitVec 64 → BitVec 64 → SepProp) :
    ISig G4.P3.ClassesNfs.Args (List TargetMajor) :=
  { G4.P3.ClassesNfs.sig n with out := O }

/-- **`RFt.Laws` at `P0C T nd`**, `sN` = `gl_sN n O`, `sC` = `ccSig n`, `ζN` = `ζC` = formerTys' words. -/
noncomputable def gl_lawsFt_P0C (nd nN nC : Nat) (hnN : nN + 80 ≤ nd) (hnC : nC ≤ nd) (a : IArgs T GA) (ha : EntOK T (P0C T nd) a)
    (W : GlW T a) (xaC : IArgs T G4T.ClassesCtors.Cc → Prop)
    (O : G4.P3.ClassesNfs.Args → List TargetMajor → MachineData → BitVec 64 → BitVec 64 → SepProp)
    (hnoN : ∀ x v s rt rt', SepProp.NoRO (O x v s rt rt'))
    (houtN : ∀ (g : G T) (z : List (BitVec 32)) (v : List TargetMajor) (σ1 : RState) (s1 : MachineData)
      (rt1 : BitVec 64), g.j = kM T a → EntOK T (P0C T nd) a →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      g.w.length = 11 → a.rt.toNat ≤ g.rt.toNat → g.rt.toNat ≤ rt1.toNat → IbRoomOK a.rb g.rt a.rl →
      IbRoomOK a.rb rt1 a.rl →
      RFt.SatImp ((gl_ON T a g z ∗ gl_RN T W g z) ∗ O (gl_xN W (g.w.getD 4 0#64)) v s1 g.rt rt1 ∗ gl_ZN T nd a g z)
        ((P0C T nd).sig.xcells a.a ∗ gl_MN T W g v s1 rt1))
    (hxa : ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (x1 : KImg T.V) (φ1 : Nat) (rt1 A : BitVec 64),
      g.j = kM T a → EntOK T (P0C T nd) a →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      KRep T.V a.fe x1 σ1 → IGeom T a.x x1 → g.x.env = a.x.env →
      x1.env = g.x.env →
      xaC ⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl, gl_xC W (g.w.getD 4 0#64) v A⟩)
    (hlive : ∀ (σ0 σ1 σ2 : RState) (x0 : KImg T.V) (v : List TargetMajor) (u : List (List ClassCtor)),
      EntOK T (P0C T nd) a → a.σ.store.Ext σ0.store → KRep T.V a.fe x0 σ0 →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms σ0 = .ok (v, σ1) →
      @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.rd v 0 v σ1 = .ok (u, σ2) →
      a.σ.store.Ext σ2.store → (∀ xs ∈ u, ∀ y ∈ xs, LiveE σ2.store y.tyD) →
      ∀ xs ∈ u, ∀ y ∈ xs, G4.P2.CctLive σ2.store y) :
    RFt.Laws T (P0C T nd) a (gl_sN nN O) (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfs.model T) (G4T.ClassesCtors.ccSig nC)
      (fun (y : G4T.ClassesCtors.Cc) (fe : EnvV) => @classesCtorsF2 RState T.I y.mode fe y.p y.formerTys y.rd y.ms 0 y.ms)
      (List (BitVec 32)) (List (BitVec 32)) xaC where
  mw := W.mw
  X0 := (P0C T nd).sig.xcells a.a
  xc_mw := gl_ft_xc_mw nd (madeC T) W
  mw_rd := gl_ft_mw_rd W (gl_ent T ha).2.2.2
  mw_ty := gl_ft_mw_ty W
  ft_hole := gl_ft_hole_P0C T nd a
  X1 := ((a.a.wR + 16#64) ↦₆₄ᵣ W.rw.getD 2 0#64) ∗ ((a.a.wR + 24#64) ↦₆₄ᵣ W.rw.getD 3 0#64) ∗
    (P0C T nd).sig.xcells a.a
  xc_rd := gl_ft_xc_rd nd (madeC T) W
  rd_rd := (gl_ft_counts ha).1
  nslots_lt := (gl_ft_counts ha).2.1
  ncls_lt := (gl_ft_counts ha).2.2
  needN := gl_ft_need nd (madeC T) (gl_sN nN O) (by show nN + 80 ≤ nd; exact hnN)
  needC := gl_ft_need nd (madeC T) (G4T.ClassesCtors.ccSig nC) hnC
  xN := gl_xN W
  mN_eq := gl_ft_mN_eq W
  viewN := gl_ft_viewN nN W
  regsN := gl_ft_regsN nN nd (madeC T) W
  xaccN := gl_ft_xaccN nN nd (madeC T) W
  noRO_N := hnoN
  noRO_C := gl_noRO_C nC
  ON := gl_ON T a
  LN := gl_LN T a
  RN := gl_RN T W
  ZN := gl_ZN T nd a
  inN := gl_inN_P0C T nd W
  lendN := fun g z _ _ => gl_lendN_P0C T a g z
  roN := fun g z _ _ => gl_roN_P0C T W g z
  viewInN := fun g z _ _ => gl_viewInN_P0C T nN W g z
  MN := gl_MN T W
  outN := houtN
  xC := gl_xC W
  mC_eq := gl_ft_mC_eq W
  viewC := gl_ft_viewC nC W
  regsC := gl_ft_regsC nC nd (madeC T) W
  xaccC := fun g v A _ _ => gl_ft_xaccC nC W _ v A
  xargsC := hxa
  OC := gl_OC T W
  LC := gl_LC T a
  RC := gl_RC T W
  ZC := gl_ZC T nd a
  inC := gl_inC_P0C T nd W
  lendC := fun g v _ A rt1 z _ _ _ => gl_lendC_P0C T W g v A rt1 z
  roC := fun g v _ A rt1 z _ _ _ => gl_roC_P0C T W g v A rt1 z
  viewInC := fun g v _ A rt1 z _ _ _ => gl_viewInC_P0C T nC W g v A rt1 z
  outC := gl_outC_P0C T nd nC W
  live := gl_live_P0C T nd a
  ctors_fit := gl_ctors_fit_P0C T nd a
  resLive := fun _ _ _ h => h
  ctors_live := hlive

end C

end ConLecheX86.F2.Prove.F11.Dgen

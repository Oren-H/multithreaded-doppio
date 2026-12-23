import ConLecheX86.F2.Prove.F11.DgenLaws110C
import ConLecheX86.F2.Prove.F11.DgenNfsV3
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

section N

variable (T : TierI)

omit [XHost] in
/-- `targetMajorNfs` keeps entries of the table: no more than the table (P3Nfs' `tmn_length`, at `T.I`). -/
theorem gl_tmNfs_len {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts pfvs : List Handle}
    {us : Handle} {ds : List Handle} {ctors : List (CValH × Nat)} :
    ∀ (es : List NestCtorNf) (σ σ' : RState) (v : List NestCtorNf),
      @targetMajorNfsF2 RState T.I mode fe p fts pfvs us ds ctors es σ = .ok (v, σ') → v.length ≤ es.length
  | [], σ, σ', v, h => by
    simp only [targetMajorNfsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    simp
  | e :: es, σ, σ', v, h => by
    simp only [targetMajorNfsF2] at h
    obtain ⟨rest, σ1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    have ih := gl_tmNfs_len es σ σ1 rest h1
    split at h2
    · obtain ⟨b, σ2, -, h3⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
      split at h3
      · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h3; simp only [List.length_cons]; omega
      · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h3; simp only [List.length_cons]; omega
    · obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h2; simp only [List.length_cons]; omega

omit [XHost] in
/-- **Every class `classesNfs` makes has at most the table's entries.** -/
theorem gl_nfs_len {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {fts : List Handle}
    {tbl : List NestCtorNf} : ∀ (ms : List TargetMajor) (σ σ' : RState) (v : List TargetMajor),
      @classesNfsF2 RState T.I mode fe p fts tbl ms σ = .ok (v, σ') → ∀ M ∈ v, M.nfs.length ≤ tbl.length
  | [], σ, σ', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h
    intro M hM; cases hM
  | m :: ms, σ, σ', v, h => by
    simp only [classesNfsF2] at h
    obtain ⟨es, s1, h1, h2⟩ := ConLecheX86.Link.RM.bind_ok.mp h
    obtain ⟨rest, s2, h3, h4⟩ := ConLecheX86.Link.RM.bind_ok.mp h2
    obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.RM.pure_ok.mp h4
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact gl_tmNfs_len T tbl σ s1 es h1
    · exact gl_nfs_len ms s1 _ rest h3 M hM

omit [XHost] in
theorem gl_outN_front (FT RN MM XC M1 M2 : SepProp) (φ ψ χ : Prop) :
    ((⌜φ⌝ ∗ FT) ∗ RN) ∗ ((⌜ψ⌝ ∗ MM) ∗ (⌜χ⌝ ∗ (XC ∗ M1 ∗ M2))) =
      ⌜φ ∧ ψ ∧ χ⌝ ∗ ((RN ∗ XC) ∗ ((M1 ∗ FT ∗ M2) ∗ MM)) := by
  rw [← pure_sepConj_pure_assoc, ← pure_sepConj_pure_assoc]
  ac_rfl

/-- **The [57] chunk holds one copy of the input classes and of the table's cells** (`msMade_toR`'s read-only
half). -/
theorem gl_nfsChunk_ro (x : GenA) (hdr mw : List (BitVec 64)) (msA : BitVec 64) (msw : List (List (BitVec 64))) :
    gl_nfsChunk x hdr mw msA msw ⊢ (G4.P3.msROw msA x.ms msw ∗ nfsCellsRO x.as x.tbl) ∗ anyHeap := by
  unfold gl_nfsChunk gl_tblW
  have e : ∀ (S P4 P6 Mr W C : SepProp) (φ : Prop),
      S ∗ P4 ∗ P6 ∗ Mr ∗ (⌜φ⌝ ∗ W ∗ C) = (Mr ∗ C) ∗ (S ∗ P4 ∗ P6 ∗ ⌜φ⌝ ∗ W) := by
    intros; ac_rfl
  rw [e]
  exact sepConj_mono_right (entails_anyHeap _)

theorem gl_nfs_toR {x : GenA} {hdr mw : List (BitVec 64)} {msA : BitVec 64} {msw : List (List (BitVec 64))}
    {A q : BitVec 64} {n : Nat} {v : List TargetMajor} (hl : v.length = x.ms.length)
    (hk : ∀ i (h1 : i < v.length) (h2 : i < x.ms.length), v[i] = { x.ms[i] with nfs := v[i].nfs }) :
    gl_nfsChunk x hdr mw msA msw ∗ G4.P3.msMade x.as x.tbl A q n v msw ⊢
      gl_nfsChunk x hdr mw msA msw ∗ (msMadeR x.as x.tbl A q n v msw ∗ anyHeap) := by
  refine entails_trans (sepConj_mono_left (entails_trans (gl_nfsChunk_dup x hdr mw msA msw)
    (sepConj_mono_right (gl_nfsChunk_ro x hdr mw msA msw)))) ?_
  have e : ∀ (C Ro H MM : SepProp), (C ∗ (Ro ∗ H)) ∗ MM = C ∗ ((MM ∗ Ro) ∗ H) := by
    intros; ac_rfl
  rw [e]
  refine sepConj_mono_right (entails_trans
    (sepConj_mono_left (msMade_toR x.as x.tbl n A q msA v x.ms msw hl hk)) ?_)
  rw [sepConj_assoc]
  refine pure_elim fun _ => ?_
  rw [sepConj_assoc]
  exact sepConj_mono_right (entails_anyHeap _)

/-- The out's MS' replaced, beside `RN`, by the MS' with its copies (and a heap left over). -/
theorem gl_outN_toR {ON RN ZN MM MMR : SepProp} {ψ : Prop} (h : RN ∗ MM ⊢ RN ∗ (MMR ∗ anyHeap)) :
    (ON ∗ RN) ∗ (⌜ψ⌝ ∗ MM) ∗ ZN ⊢ ((ON ∗ RN) ∗ (⌜ψ⌝ ∗ MMR) ∗ ZN) ∗ anyHeap := by
  have e1 : (ON ∗ RN) ∗ (⌜ψ⌝ ∗ MM) ∗ ZN = (RN ∗ MM) ∗ (ON ∗ ⌜ψ⌝ ∗ ZN) := by ac_rfl
  have e2 : (RN ∗ (MMR ∗ anyHeap)) ∗ (ON ∗ ⌜ψ⌝ ∗ ZN) = ((ON ∗ RN) ∗ (⌜ψ⌝ ∗ MMR) ∗ ZN) ∗ anyHeap := by ac_rfl
  rw [e1, ← e2]
  exact sepConj_mono_left h

theorem gl_outN_P0C (nd n : Nat) {a : IArgs T GA} (W : GlW T a) :
    ∀ (g : G T) (z : List (BitVec 32)) (v : List TargetMajor) (σ1 : RState) (s1 : MachineData)
      (rt1 : BitVec 64), g.j = kM T a → EntOK T (P0C T nd) a →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (RFt.fts T a) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      g.w.length = 11 → a.rt.toNat ≤ g.rt.toNat → g.rt.toNat ≤ rt1.toNat → IbRoomOK a.rb g.rt a.rl →
      IbRoomOK a.rb rt1 a.rl →
      RFt.SatImp ((gl_ON T a g z ∗ gl_RN T W g z) ∗
          (G4.P3.ClassesNfs.sig n).out (gl_xN W (g.w.getD 4 0#64)) v s1 g.rt rt1 ∗ gl_ZN T nd a g z)
        ((P0C T nd).sig.xcells a.a ∗ gl_MN T W g v s1 rt1) := by
  intro g z v σ1 s1 rt1 _ hent hN hw11 hart hrt1 _ hroom1
  obtain ⟨hin, -, -, -⟩ := gl_ent T hent
  have hwr := gl_ent_room T hent
  have hnf : ∀ M ∈ v, M.nfs.length ≤ a.a.tbl.length := gl_nfs_len T a.a.ms g.σ σ1 v hN
  have hkeep := RFt.nfsV3_keep T a.a.ms g.σ σ1 v hN
  refine RFt.SatImp.trans (RFt.SatImp.of_entails ?_) (RFt.satImp_drop_any _)
  show ((gl_ON T a g z ∗ gl_RN T W g z) ∗
    (⌜s1.regs.rax.toBitVec = g.rt ∧
        rt1.toNat = g.rt.toNat + 64 * a.a.ms.length + 8 * a.a.tbl.length * a.a.ms.length⌝ ∗
      G4.P3.msMade a.a.as a.a.tbl g.rt (g.rt + BitVec.ofNat 64 (64 * a.a.ms.length)) a.a.tbl.length v W.msw) ∗
    gl_ZN T nd a g z) ⊢ _
  refine entails_trans (gl_outN_toR (gl_nfs_toR (x := a.a.toGenA) (hdr := W.hdr) (mw := W.mw) (msA := a.a.msA)
    hkeep.1 hkeep.2)) (sepConj_mono_left ?_)
  unfold gl_ON gl_ZN gl_RN
  rw [gl_outN_front]
  refine pure_elim fun ⟨⟨hm, _⟩, ⟨hax, hrt1e⟩, ⟨hl, hrt4, hhi, hwr4⟩⟩ => ?_
  refine sepConj_mono (gl_W_nfs_back T nd (madeC T) W hin) ?_
  have h5 := gl_gN_slot5 T g s1.regs.rax.toBitVec v hw11
  have hmE : msEnd T a (gl_gN T g s1.regs.rax.toBitVec v) =
      g.rt.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := by
    unfold msEnd; rw [h5, hax]
  have hrl : rt1.toNat ≤ a.rl.toNat := hroom1.le2
  have hrt1e' : rt1.toNat = g.rt.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a := hrt1e
  unfold gl_MN
  refine entails_trans ?_ (pure_intro ⟨hrt1, hroom1, hw11⟩)
  refine entails_trans ?_ (pure_intro ⟨hax, by rw [hmE]; exact hrt1e'⟩)
  refine sepConj_mono ?_ ?_
  ·
    unfold ftPart
    refine entails_trans ?_ (sepExists_intro z)
    have hk : (ftsM T a).length = kM T a := gl_fts_length a.a.toGenA
    refine entails_trans ?_ (pure_intro ⟨hl, by rw [List.take_of_length_le (by omega)]; exact hm, Nat.le_refl _,
      hrt4, hhi, hwr4⟩)
    exact fun _ hh => hh
  ·
    unfold gl_msPartW
    rw [hmE, h5, hax]
    have hlt : g.rt.toNat + 64 * nCls T a + 8 * a.a.tbl.length * nCls T a < 2 ^ 64 := by
      rw [← hrt1e']; exact rt1.isLt
    refine entails_trans ?_ (pure_intro ⟨hlt, gl_wrOK_in hwr hart (by omega), hnf⟩)
    exact fun _ hh => hh

noncomputable def gl_lawsFt_P0C_out (nd nN nC : Nat) (hnN : nN + 80 ≤ nd) (hnC : nC ≤ nd) (a : IArgs T GA)
    (ha : EntOK T (P0C T nd) a) (W : GlW T a) (xaC : IArgs T G4T.ClassesCtors.Cc → Prop)
    (hnoN : ∀ x v s rt rt', SepProp.NoRO ((G4.P3.ClassesNfs.sig nN).out x v s rt rt'))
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
    RFt.Laws T (P0C T nd) a (gl_sN nN (G4.P3.ClassesNfs.sig nN).out) (ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfs.model T)
      (G4T.ClassesCtors.ccSig nC)
      (fun (y : G4T.ClassesCtors.Cc) (fe : EnvV) => @classesCtorsF2 RState T.I y.mode fe y.p y.formerTys y.rd y.ms 0 y.ms)
      (List (BitVec 32)) (List (BitVec 32)) xaC :=
  gl_lawsFt_P0C T nd nN nC hnN hnC a ha W xaC (G4.P3.ClassesNfs.sig nN).out hnoN (gl_outN_P0C T nd nN W) hxa hlive

end N

end ConLecheX86.F2.Prove.F11.Dgen

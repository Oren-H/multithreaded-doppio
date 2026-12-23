import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.Prove.F11.StreamKCheckC
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.Prove.F11.RecK
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2F
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2V
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2O
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.F2.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F11.G2.IdxSortsE
import ConLecheX86.F2.Prove.F11.G2.ConsEnvKeep
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Compose.Bridge.Ovl
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsCheck
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Bound
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.G2.OvlPushKeep
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv

variable [XHost]

/-- **`ib_stream_k_check` with the OUT's owned chunks `Ro` lent read-only** (`meets_lend`): the caller passes `Ro`
owned and the other chunks `RnR` read-only, with the stack area; it has `Ro` owned and the stack area back. -/
theorem kc_lend {V : RecK.ShapeV} {f : Int64} (h_kc : (StreamKCheck.kcC V).Meets 0 f) (Ro RnR : RO) :
    (lendC (StreamKCheck.kcC V) (fun _ _ => Dgen.ownCells Ro)
      (fun x t => ⌜x.R = Ro ++ RnR⌝ ∗ (ROCells RnR ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)))
      (fun x t _ => memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))).Meets 0 f := by
  refine meets_lend h_kc _ (fun _ _ => ROCells Ro) _ _ (fun _ _ => lends_own Ro) ?_ ?_
    (fun _ _ _ => SepProp.NoRO.memRegion _ _)
  · intro x t
    dsimp only [StreamKCheck.kcC]
    rw [sepConj_pure_left_comm]
    refine pure_elim fun h => ?_
    rw [h, roCells_append]
    xent
  · intro x t s
    dsimp only [StreamKCheck.kcC]
    rw [sepConj_comm]
    exact Lend.post_keep_left _ _

omit [XHost] in
theorem nr_false_of_and4 {v : BitVec 64} (h' : BitVec.setWidth 32 v &&& 4#32 = 0#32) :
    ((BitVec.setWidth 32 v).getLsbD 2 && !(BitVec.setWidth 32 v).getLsbD 0) = false := by
  have e := congrArg (fun x => BitVec.getLsbD x 2) h'
  simp only [BitVec.getLsbD_and] at e
  have e4 : (4#32).getLsbD 2 = true := by decide
  have e0 : (0#32).getLsbD 2 = false := by decide
  rw [e4, e0, Bool.and_true] at e
  rw [e, Bool.false_and]

omit [XHost] in
theorem nr_false_of_and1 {v : BitVec 64} (h : (BitVec.setWidth 32 v &&& 1#32 == 0#32) = false) :
    ((BitVec.setWidth 32 v).getLsbD 2 && !(BitVec.setWidth 32 v).getLsbD 0) = false := by
  have h' : BitVec.setWidth 32 v &&& 1#32 ≠ 0#32 := by simpa using h
  have e : (BitVec.setWidth 32 v).getLsbD 0 = true := by
    apply Classical.byContradiction
    intro hn
    apply h'
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases hi0 : i = 0
    · subst hi0; simp only [Bool.not_eq_true] at hn; rw [hn]; decide
    · have : (1#32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow_of_ne (Ne.symm hi0)]
        simp
      rw [this, Bool.and_false]; simp
  rw [e]; simp

omit [XHost] in
theorem nr_true_of {v : BitVec 64} (h4 : (BitVec.setWidth 32 v &&& 4#32 == 0#32) = false)
    (h1' : BitVec.setWidth 32 v &&& 1#32 = 0#32) :
    ((BitVec.setWidth 32 v).getLsbD 2 && !(BitVec.setWidth 32 v).getLsbD 0) = true := by
  have e1 := congrArg (fun x => BitVec.getLsbD x 0) h1'
  simp only [BitVec.getLsbD_and] at e1
  have a1 : (1#32).getLsbD 0 = true := by decide
  have z0 : (0#32).getLsbD 0 = false := by decide
  rw [a1, z0, Bool.and_true] at e1
  have h4' : BitVec.setWidth 32 v &&& 4#32 ≠ 0#32 := by simpa using h4
  have e2 : (BitVec.setWidth 32 v).getLsbD 2 = true := by
    apply Classical.byContradiction
    intro hn
    apply h4'
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases hi2 : i = 2
    · subst hi2; simp only [Bool.not_eq_true] at hn; rw [hn]; decide
    · have : (4#32).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat, show (4 : Nat) = 2 ^ 2 from rfl, Nat.testBit_two_pow_of_ne (Ne.symm hi2)]
        simp
      rw [this, Bool.and_false]; simp
  rw [e1, e2]; rfl

omit [XHost] in
/-- **The room's bytes since the tail's entry**: four used spans, the generated family's room beside its owned
chunks, the span of `ib_cons_recs_bare`, with the owned chunks, are the bytes `[r0, r6)`. -/
theorem room_join6 {Ro : RO} {r0 r1 r2 r3 r4 r5 r6 : BitVec 64} (h1 : r0.toNat ≤ r1.toNat)
    (h2 : r1.toNat ≤ r2.toNat) (h3 : r2.toNat ≤ r3.toNat) (h4 : r3.toNat ≤ r4.toNat) (h5 : r4.toNat ≤ r5.toNat)
    (h6 : r5.toNat ≤ r6.toNat) :
    (Dgen.ownCells Ro ∗ (memRegion r0 (r1.toNat - r0.toNat) ∗ memRegion r1 (r2.toNat - r1.toNat) ∗
      memRegion r2 (r3.toNat - r2.toNat) ∗ memRegion r3 (r4.toNat - r3.toNat) ∗ Dgen.RoomRest Ro r4 r5 ∗
      memRegion r5 (r6.toNat - r5.toNat))) ⊢ memRegion r0 (r6.toNat - r0.toNat) := by
  have hRR : (Dgen.ownCells Ro ∗ Dgen.RoomRest Ro r4 r5) ⊢ memRegion r4 (r5.toNat - r4.toNat) := by
    unfold Dgen.RoomRest
    rw [sepExists_sepConj_right]
    refine Entails.sepExists_elim fun J0 => ?_
    rw [sepConj_pure_left_comm]
    exact pure_elim fun hJ => hJ
  rw [← sepConj_assoc (memRegion r0 _) (memRegion r1 _), junk_join h1 h2,
    ← sepConj_assoc (memRegion r0 _) (memRegion r2 _), junk_join (Nat.le_trans h1 h2) h3,
    ← sepConj_assoc (memRegion r0 _) (memRegion r3 _), junk_join (Nat.le_trans (Nat.le_trans h1 h2) h3) h4,
    sepConj_left_comm (Dgen.ownCells Ro), ← sepConj_assoc (Dgen.ownCells Ro)]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hRR)) ?_
  rw [← sepConj_assoc, junk_join (a := r0) (by omega) h5, junk_join (a := r0) (b := r5) (by omega) h6]
  exact entails_refl _

/-! ### `ib_rule_out_all` with the OUT's owned chunks lent read-only -/

/-- A contract with the frame `F` held across the call (pre and post). -/
def frameC {α : Type} (c : Contract α) (F : α → MachineData → SepProp) : Contract α :=
  { c with pre := fun x t => c.pre x t ∗ F x t, post := fun x t s => c.post x t s ∗ F x t }

/-- **The frame rule of contracts.** -/
theorem meets_frameC {α : Type} {c : Contract α} {d : Nat} {entry : Int64} (hc : c.Meets d entry)
    (F : α → MachineData → SepProp) : (frameC c F).Meets d entry := by
  intro x R ra t hcall hargs hacc hstk
  have e1 : ((frameC c F).pre x t.noMem ∗ R) = (c.pre x t.noMem ∗ (F x t.noMem ∗ R)) := sepConj_assoc _ _ _
  rw [e1] at hcall
  refine eventually_weaken _ _ _ _ (fun st hout => ?_) (hc x (F x t.noMem ∗ R) ra t hcall hargs hacc hstk)
  rcases hout with ⟨hpc, hret, hkept, hres⟩ | ⟨hends, hend⟩
  · refine Or.inl ⟨hpc, ?_, hkept, hres⟩
    have e2 : ((frameC c F).post x t.noMem st.data.noMem ∗ R) =
        (c.post x t.noMem st.data.noMem ∗ (F x t.noMem ∗ R)) := sepConj_assoc _ _ _
    rw [e2]
    exact hret
  · refine Or.inr ⟨hends, ?_⟩
    rw [← sepConj_assoc] at hend
    exact Satisfies.mono (sepConj_mono_left (SepProp.entails_anyHeap _)) hend

omit [XHost] in
/-- The TMAJs' read-only views are in the chunks. -/
theorem ro_tmajs {R : RO} : ∀ (tas : List (BitVec 64)) (tms : List (List (BitVec 64))),
    (∀ i, i < tas.length → InRO R (tas.getD i 0#64) (tms.getD i [])) →
    (ROCells R ∗ OutAll.tmajsRO tas tms) = ROCells R
  | [], _, _ => by
    show (ROCells R ∗ emp) = ROCells R
    rw [sepConj_emp]
  | _ :: _, [], _ => by
    show (ROCells R ∗ emp) = ROCells R
    rw [sepConj_emp]
  | a :: as, w :: ws, h => by
    have h0 : InRO R a w := by simpa using h 0 (by simp)
    have hs : ∀ i, i < as.length → InRO R (as.getD i 0#64) (ws.getD i []) := fun i hi => by
      simpa using h (i + 1) (by simp; omega)
    show (ROCells R ∗ ((a ↦₆₄ᵣ* w) ∗ OutAll.tmajsRO as ws)) = ROCells R
    rw [← sepConj_assoc, ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq h0, ro_tmajs as ws hs]

omit [XHost] in
/-- What the lent call of `ib_rule_out_all` asks of the OUT's views: they are runs of the chunks. -/
def RoIn (R : RO) (x : OutAll.Args) : Prop :=
  InRO R x.a x.ows ∧ ∀ i, i < x.tas.length → InRO R (x.tas.getD i 0#64) (x.tms.getD i [])

/-- **`ib_rule_out_all` with the OUT's owned chunks `Ro` lent read-only** (`meets_lend` over `frameC`): the caller
passes `Ro` owned, the other chunks `RnR` read-only, the room and the stack area; it has `Ro` owned, the room
advanced with the new OUT and TMAJs owned, and the stack area back. -/
theorem ro_lend {OV : OutAll.OutV} {f : Int64} (h_out : (OutAll.roC OV).Meets 0 f) (Ro RnR : RO) :
    (lendC (frameC (OutAll.roC OV) (fun _ _ => ROCells (Ro ++ RnR))) (fun _ _ => Dgen.ownCells Ro)
      (fun x t => ⌜RoIn (Ro ++ RnR) x⌝ ∗
        (ROCells RnR ∗ (IbRoom x.S x.base x.top x.lim ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))))
      (fun x t _ => IbRoom x.S x.base (x.top + BitVec.ofNat 64 x.nb) x.lim ∗
        ((x.top ↦₆₄* (BitVec.ofNat 64 x.out.length :: OutAll.doneE x.ows x.T x.out.length)) ∗
          ((x.T ↦₆₄* OutAll.doneT x.tms x.out.length) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat))))).Meets 0 f := by
  refine meets_lend (meets_frameC h_out _) _ (fun _ _ => ROCells Ro) _ _ (fun _ _ => lends_own Ro) ?_ ?_ ?_
  · intro x t
    dsimp only [frameC, OutAll.roC]
    rw [sepConj_pure_left_comm]
    refine pure_elim fun ⟨ha, ht⟩ => ?_
    rw [← sepConj_assoc (ROCells Ro), ← roCells_append]
    conv => lhs; rw [← ConLecheX86.F2.Prove.F11.Drv.ConsRecsBare.ro_eq ha, ← ro_tmajs _ _ ht]
    xent
  · intro x t s
    dsimp only [frameC, OutAll.roC]
    refine entails_trans
      (Q := _ ∗ ((x.a ↦₆₄ᵣ* x.ows) ∗ (OutAll.tmajsRO x.tas x.tms ∗ ROCells (Ro ++ RnR)))) ?_
      (Lend.post_keep_left _ _)
    xent
  · intro x t s
    exact (IbRoom_noRO _ _ _ _).sepConj ((SepProp.NoRO.pointsToWords64 _ _).sepConj
      ((SepProp.NoRO.pointsToWords64 _ _).sepConj (SepProp.NoRO.memRegion _ _)))

theorem r2_gtm_keepE {R R32 b} {E E' : ConLecheX86.Prove.Env.EnvImg} {a M} (hk : Nest.EnvPfxKeep E E')
    (h : Dgen.GTm R R32 b E a M) : Dgen.GTm R R32 b E' a M := by
  obtain ⟨tm, cw, nw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨tm, cw, nw, h1, h2, h3, h4, h5, h6, h7, fun j hj hm => Nest.LpsEnv_keep hk (h8 j hj hm), h9, h10, h11⟩

theorem r2_grd_keepE {R R32 b} {E E' : ConLecheX86.Prove.Env.EnvImg} {o rd ms} (hk : Nest.EnvPfxKeep E E')
    (h : Dgen.GRd R R32 b E o rd ms) :
    Dgen.GRd R R32 b E' o rd ms := by
  obtain ⟨rws, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨rws, h1, h2, h3, h4, h5, h6, fun c hc => r2_gtm_keepE hk (h7 c hc)⟩

/-- **`GenIn` at a later environment image** whose prefix keeps the ghost's (`EnvPfxKeep`). -/
theorem r2_genIn_keepE {y : Dgen.GenA} {E' : ConLecheX86.Prove.Env.EnvImg} (hk : Nest.EnvPfxKeep y.E E')
    (h : Dgen.GenIn y) : Dgen.GenIn { y with E := E' } := by
  unfold Dgen.GenIn at h ⊢
  exact ⟨h.1, r2_grd_keepE hk h.2.1, h.2.2⟩

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail

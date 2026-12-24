import ConLecheX86.F2.Prove.F11.DgenInst
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.F11.TierLend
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
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RFc
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen ConLecheX86.Prove.F11.Dgen.RFc

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)

variable (T : TierI)

/-- `SH_ELIM` (byte 16, u32): the elimination level's parameter name `p.elim`. -/
def ShElim (p : BlockShape) (hdr : List (BitVec 64)) : Prop := (lo32 hdr 2).toNat = p.elim

/-- The ghost after a round: the callee's state, image, fuel, room top; `c + 1`; the former type appended. -/
def gStep (g : G T) (v : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) : G T :=
  { g with σ := σ', x := x', φ := φ', rt := rt', j := g.j + 1, ftc := g.ftc ++ [v] }

/-- The ghost at `ed`: the maker's state, image, fuel; the elimination level. -/
def gEd (g : G T) (e : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat) : G T :=
  { g with σ := σ', x := x', φ := φ', elim := e }

/-- The TMAJ of class `c` in MS' (slot 5) and the u32 cell `c` of formerTysC (slot 7). -/
abbrev tmA (g : G T) : BitVec 64 := g.w.getD 5 0#64 + BitVec.ofNat 64 (64 * g.j)
abbrev ftA (g : G T) : BitVec 64 := g.w.getD 7 0#64 + BitVec.ofNat 64 (4 * g.j)

@[simp] theorem gStep_σ (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').σ = σ' := rfl
@[simp] theorem gStep_x (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').x = x' := rfl
@[simp] theorem gStep_φ (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').φ = φ' := rfl
@[simp] theorem gStep_rt (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').rt = rt' := rfl
@[simp] theorem gStep_j (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').j = g.j + 1 := rfl
@[simp] theorem gStep_w (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').w = g.w := rfl
@[simp] theorem gStep_ftc (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').ftc = g.ftc ++ [v] := rfl
@[simp] theorem gEd_σ (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').σ = σ' := rfl
@[simp] theorem gEd_x (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').x = x' := rfl
@[simp] theorem gEd_φ (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').φ = φ' := rfl
@[simp] theorem gEd_rt (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').rt = g.rt := rfl
@[simp] theorem gEd_w (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').w = g.w := rfl
@[simp] theorem gEd_elim (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').elim = e := rfl
@[simp] theorem gEd_ms2 (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').ms2 = g.ms2 := rfl
@[simp] theorem gEd_ctors (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').ctors = g.ctors := rfl
@[simp] theorem gEd_ftc (g : G T) e σ' x' φ' : (gEd T g e σ' x' φ').ftc = g.ftc := rfl
@[simp] theorem gStep_ms2 (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').ms2 = g.ms2 := rfl
@[simp] theorem gStep_ctors (g : G T) v σ' x' φ' rt' : (gStep T g v σ' x' φ' rt').ctors = g.ctors := rfl

/-! ## The model's two edges of the region -/

/-- **A round** [100]: one more step of `ms2.mapM (classFormerTy ..)`. -/
theorem fcDone_step (a : IArgs T GA) {ms2 : List TargetMajor} {ctors : List (List ClassCtor)} {ftc : List Handle}
    {j : Nat} {σ σ' : RState} {M : TargetMajor} {v : Handle} (h : FcDone T a ms2 ctors ftc j σ)
    (hM : ms2[j]? = some M)
    (hf : @classFormerTyF2 RState T.I a.a.mode a.fe a.a.p.formers M σ = .ok (v, σ')) :
    FcDone T a ms2 ctors (ftc ++ [v]) (j + 1) σ' := by
  intro rest σa elim σb hmap hel
  obtain ⟨hj, hMj⟩ := List.getElem?_eq_some_iff.1 hM
  have hd : ms2.drop j = M :: ms2.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hj, hMj]
  have hmap' : (ms2.drop j).mapM (@classFormerTyF2 RState T.I a.a.mode a.fe a.a.p.formers) σ =
      .ok (v :: rest, σa) := by
    rw [hd, List.mapM_cons]
    exact ConLecheX86.Link.RM.bind_ok.2 ⟨v, σ', hf, ConLecheX86.Link.RM.bind_ok.2 ⟨rest, σa, hmap,
      ConLecheX86.Link.RM.pure_ok.2 ⟨rfl, rfl⟩⟩⟩
  have := h _ _ _ _ hmap' hel
  simpa [List.append_assoc] using this

/-- **The exit** [105-110]: the `mapM` is done; the elimination level made. -/
theorem fcDone_ed (a : IArgs T GA) {ms2 : List TargetMajor} {ctors : List (List ClassCtor)} {ftc : List Handle}
    {j : Nat} {σ σ' : RState} {e : Handle} (h : FcDone T a ms2 ctors ftc j σ) (hj : ms2.length ≤ j)
    (hel : @structElimLevelF2 RState T.I a.a.p.elim a.a.p.large σ = .ok (e, σ')) :
    EdDone T a ms2 ctors ftc e σ' := by
  have hmap : (ms2.drop j).mapM (@classFormerTyF2 RState T.I a.a.mode a.fe a.a.p.formers) σ = .ok ([], σ) := by
    rw [List.drop_eq_nil_of_le hj]; rfl
  simpa using h [] σ e σ' hmap hel

variable [XHost]

/-- **The law of a round on `made`** ([100] the TMAJ of class `c`, [102] the u32 cell `c` of formerTysC). `made`
keeps MS' OWNED, and `ib_class_former_ty` reads the TMAJ READ-ONLY (`fySig`'s `TmajRO`): a weakening of the owned
cells to read-only ones and back is no entailment and no memory-level `SatImp` either (with a frame holding a
read-only copy of the TMAJ words, `m ⊨ TmajRO ∗ F` holds and `m ⊨ owned ∗ F` cannot), so the TMAJ is LENT: `made` opens into `Own z ∗ Xr z` (the owned cells `Own z`, lent as `Lent z`, and a
read-only rest `Xr z`, held twice), the cell `c` and the rest `Y z`, one witness `z` shared by all of them (the TMAJ
words link the owned words to the read-only lists); `Lent z ∗ Xr z` is the callee's TMAJ. After the round (the model's
step, the store grown, the room top raised, the handle a u32: `ib_class_former_ty`'s result is live), the same pieces
with the cell holding the handle and the callee's new room bytes `[g.rt, rt')` are `made` at the next ghost. Both
directions are plain entailments. -/
def MadeStep (made : K → IArgs T GA → G T → SepProp) (a : IArgs T GA) : Prop :=
  ∀ (g : G T) (M : TargetMajor), Prog T a .fc g → g.ms2[g.j]? = some M →
    ∃ (α : Type) (Own Lent Xr Y : α → SepProp),
      (made .fc a g ⊢ ⌜WrOK (ftA T g) 4⌝ ∗ ∃∗ z, (Own z ∗ Xr z) ∗ memRegion (ftA T g) 4 ∗ Y z) ∧
      (∀ z, Lends (Own z) (Lent z)) ∧ (∀ z, ROPlain (Xr z)) ∧ (∀ z, Lent z ∗ Xr z ⊢ TmajRO (tmA T g) M) ∧
      ∀ (z : α) (v : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64),
        @classFormerTyF2 RState T.I a.a.mode a.fe a.a.p.formers M g.σ = .ok (v, σ') → g.σ.store.Ext σ'.store →
        g.rt.toNat ≤ rt'.toNat → v < 2 ^ 32 →
        ((Own z ∗ Xr z) ∗ (ftA T g ↦₃₂ BitVec.ofNat 32 v) ∗ Y z) ∗ memRegion g.rt (rt'.toNat - g.rt.toNat) ⊢
          made .fc a (gStep T g v σ' x' φ' rt')

/-- **The laws the region `fc` needs and the cuts do not give** (each field: the instruction that needs
it). `nFy`, `nP`, `nZ`: the stack needs of `ib_class_former_ty`, `st_mk_lparam`, `st_mk_lzero`. The facts of the
arguments assume `EntOK` (the regions are needed only at such arguments); the facts of `made` are about `made`
alone (a pure part inside its entailment); none quantifies over the ghosts that satisfy `Prog`. -/
structure Laws (P : Ph T) (a : IArgs T GA) (nFy nP nZ : Nat) : Prop where
  /-- [94] (`movl 4(%rbp)`: RD_NCLS, `hi32` of RD's word 0), [100] (`ib_class_former_ty`'s SHAPE header and member
  array), [105] (`testl $1, 24(%rbx)`: SHB_LARGE), [107] (`movl 16(%rbx)`: SH_ELIM): the argument records in
  `xcells`, read-only, with their access facts (at `genRecC`: `GenIn`'s `GShape` and `GRd` records of the chunks,
  `ro_take` / `ro_give`, `ROAcc`). -/
  xcells : EntOK T P a → ∃ (hdr mw rw : List (BitVec 64)) (X : SepProp),
    P.sig.xcells a.a = (a.a.pa ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw) ∗ (a.a.rdA ↦₆₄ᵣ* rw) ∗ X ∧
    hdr.length = shWords ∧ ShK a.a.p hdr ∧ MsTypes a.a.p mw ∧ ShLarge a.a.p hdr ∧ ShElim a.a.p hdr ∧
    RdOK a.a.pa (8 * shWords) ∧ RdOK (shMembers hdr) (8 * mw.length) ∧
    1 ≤ rw.length ∧ (hi32 rw 0).toNat = nCls T a ∧ RdOK a.a.rdA (8 * rw.length)
  /-- [100] (`ib_class_former_ty`'s `regs`): the formers' types live in the entry's store (at `genRecC`:
  `GenLive`'s `G2.ShapeLive`); `Common`'s `Store.Ext` carries them to the cut. -/
  members_live : EntOK T P a → ∀ i (hi : i < a.a.p.members.length), LiveE a.σ.store (a.a.p.members[i]).cvT.type
  /-- [108] (`st_mk_lparam`'s `regs`): the elimination parameter's name decodes in the entry's store (at `genRecC`:
  `GenLive`'s `Leaf.LiveNm st x.p.elim`). -/
  elim_live : EntOK T P a → a.a.p.large = true → Leaf.LiveNm a.σ.store a.a.p.elim
  /-- [100] (`ib_class_former_ty`'s TMAJ, lent read-only) and [102] (the u32 cell `c` of formerTysC, written):
  `MadeStep`. -/
  made_step : MadeStep T P.made a
  /-- [105-110]: the makers (the model's `structElimLevel`, the store grown) make nothing in the room. -/
  made_ed : ∀ (g : G T) (e : Handle) (σ' : RState) (x' : KImg T.V) (φ' : Nat), Prog T a .fc g →
    g.j = nCls T a → @structElimLevelF2 RState T.I a.a.p.elim a.a.p.large g.σ = .ok (e, σ') →
    g.σ.store.Ext σ'.store → P.made .fc a g ⊢ P.made .ed a (gEd T g e σ' x' φ')
  /-- [100], [108], [110]: each call's return cell at `rsp0 - 128` and the callee's need below it. -/
  need : 128 + nFy ≤ P.sig.need ∧ 128 + nP ≤ P.sig.need ∧ 128 + nZ ≤ P.sig.need

omit [XHost] in
theorem nameNode_of_decodeN {st : Store} {n : Handle} (hd : (st.decodeN n).isSome) :
    G4T.FSpec.NameNode st n := by
  cases hv : st.viewN? n with
  | none =>
    rw [Store.decodeN.eq_def, hv] at hd
    simp at hd
  | some nv =>
    refine ⟨nv, ?_⟩
    unfold Store.viewN? at hv
    cases hn : st.node? n with
    | none => rw [hn] at hv; cases hv
    | some w =>
      rw [hn] at hv
      cases w with
      | n x => simp only [Option.some.injEq] at hv; rw [hv]
      | e x => cases hv
      | l x => cases hv
      | ls x => cases hv
      | s x => cases hv
      | bs x => cases hv

omit [XHost] in
/-- A handle whose level list decodes holds a level-list node (`ib_class_former_ty`'s `LsNode`). -/
theorem lsNode_of_decodeLs {st : Store} {h : Handle} (hd : (st.decodeLs h).isSome) : G4T.FSpec.LsNode st h := by
  cases hv : st.viewLs? h with
  | none =>
    rw [Store.decodeLs, hv] at hd
    simp at hd
  | some us => exact ⟨us, hv⟩

syntax "xdropF " term : tactic
macro_rules
  | `(tactic| xdropF $h) => `(tactic| (have h0 := ConLecheX86.Prove.F7.any_frame $h; repeat (first | with_reducible exact h0 | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

omit [XHost] in
/-- An entailment of the 11th factor of a right-nested `∗`. -/
theorem mono10 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 F G : SepProp} (h : F ⊢ G) :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ F) ⊢ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ G) :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right h)))))))))

omit [XHost] in
/-- The same with a pure fact of the 11th factor's head brought to the front. -/
theorem mono10p {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 F Z G : SepProp} {W : Prop} (h : F ⊢ ⌜W⌝ ∗ G) :
    (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ (F ∗ Z)) ⊢
      ⌜W⌝ ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ (G ∗ Z)) := by
  have h1 := mono10 (A1 := A1) (A2 := A2) (A3 := A3) (A4 := A4) (A5 := A5) (A6 := A6) (A7 := A7) (A8 := A8)
    (A9 := A9) (A10 := A10) (sepConj_mono_left (Q := Z) h)
  rw [sepConj_assoc ⌜W⌝ G Z] at h1
  simpa only [sepConj_pure_left_comm] using h1

/-- An existential of the 11th factor's head opened in a `wpS` goal's memory. -/
theorem wpS_ex10 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 Z : SepProp} {W : α → SepProp}
    (h : ∀ z, wpS p Q E s (SepProp.Satisfies (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ (W z ∗ Z)))) :
    wpS p Q E s (SepProp.Satisfies (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ ((∃∗ z, W z) ∗ Z))) := by
  simp only [sepExists_sepConj, sepConj_sepExists]
  intro m ⟨hh, ⟨y, hy⟩, hk⟩
  exact h y m ⟨hh, hy, hk⟩

omit [XHost] in
/-- `testl $1` on a u32: zero exactly when bit 0 is clear. -/
theorem and1_beq (x : BitVec 32) : ((x &&& 1#32) == 0#32) = !x.getLsbD 0 := by
  have h1 : (x &&& 1#32).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  have h2 : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> simp [h]
  rw [h2]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h
  · have : (x &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1, h]; rfl)
    simp [this, h]
  · have : (x &&& 1#32) ≠ 0#32 := fun e => by
      have := congrArg BitVec.toNat e; rw [h1, h] at this; simp at this
    simp [this, h]

omit [XHost] in
/-- A live level handle lies below `2^32`. -/
theorem LiveL.lt32 {st : Store} {h : Handle} (hwf : st.WF) (hl : Leaf.LiveL st h) : h < 2 ^ 32 := by
  unfold Leaf.LiveL Store.viewL? at hl
  split at hl
  · exact (handle_bounds hwf ‹_›).2
  · simp at hl

omit [XHost] in
/-- A live expression handle lies below `2^32`. -/
theorem LiveE.lt32 {st : Store} {h : Handle} (hwf : st.WF) (hl : LiveE st h) : h < 2 ^ 32 := by
  unfold LiveE Store.viewE? at hl
  split at hl
  · exact (handle_bounds hwf ‹_›).2
  · simp at hl

/-- The memory assertion of a `wpS` goal weakened along an entailment. -/
theorem wpS_ent' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A pure fact at the front of a `wpS` goal's memory. -/
theorem wpS_pure_front {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {ψ : Prop} {B : SepProp} (h : ψ → wpS p Q E s (SepProp.Satisfies B)) :
    wpS p Q E s (SepProp.Satisfies (⌜ψ⌝ ∗ B)) := by
  intro m hm
  rw [pure_sepConj] at hm
  obtain ⟨hh, ⟨hψ, hp⟩, hk⟩ := hm
  exact h hψ m ⟨hh, hp, hk⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_fc {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (nB nF nI nP nZ : Nat)
    (hfy : (ConLecheX86.F2.Prove.F11.G4T.FSpec.formerTyC T a.a.mode nB nF nI).Meets 0 (Kraken.Labels.label! "ib_class_former_ty"))
    (hlp : (ConLecheX86.F2.Prove.F11.Leaf.mkLParamK T nP).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (hlz : (ConLecheX86.F2.Prove.F11.Leaf.mkLZeroK T nZ).Meets 0 (Kraken.Labels.label! "st_mk_lzero"))
    (L : Laws T P a (G4T.FSpec.fySig nB nF nI).need nP nZ) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.fc g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hj, hr13, hftc, hctl, hpar, hftl, hmsl, hctr⟩, hprog⟩ := hpre
  have hent : EntOK T P a := ⟨s0, hargs, hacc⟩
  obtain ⟨hdr, mw, rw, X, hxc, hhl, hK, hMT, hLg, hEl, hrh, hrm, hrw1, hnc, hrr⟩ := L.xcells hent
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + P.sig.need ≤ t.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hnFy, hnP, hnZ⟩ := L.need
  have hs120 : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by lia)
  rw [hts] at hsr hsw
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 128) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hn32 : nCls T a < 2 ^ 32 := by rw [← hnc]; exact BitVec.isLt _
  have hhl3 : 3 < hdr.length := by rw [hhl]; decide
  rw [← hhl] at hrh
  simp only [Mem] at hmem ⊢
  rw [hxc, ← hrbx, ← hrbp]
  rw [← hrbp] at hrr
  rw [← hrbx] at hrh
  xrun hk
  case h.h.hf.h.h.h =>
    rename_i hne _ _ _ _
    have hjn : g.j < nCls T a := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have h2 : (BitVec.setWidth 64 (BitVec.setWidth 32 (rw.getD 0 0#64 >>> 32))).toNat = nCls T a := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact hnc
      rcases Nat.lt_or_ge g.j (nCls T a) with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by lia)) h1
    have hjl : g.j < g.ms2.length := by rw [hprog.2]; exact hjn
    obtain ⟨M, hM⟩ : ∃ M, g.ms2[g.j]? = some M := ⟨g.ms2[g.j], List.getElem?_eq_getElem hjl⟩
    have hMm : M ∈ g.ms2 := List.mem_of_getElem? hM
    obtain ⟨α, Own, Lent, Xr, Y, hfront, hlends, hro, hlent, hback⟩ := L.made_step g M hprog hM
    have hlive : ∀ i (hi : i < a.a.p.members.length), LiveE g.σ.store (a.a.p.members[i]).cvT.type :=
      fun i hi => (L.members_live hent i hi).ext hext
    have hout : M.member = none → G4T.FSpec.NameNode g.σ.store M.ind ∧ G4T.FSpec.LsNode g.σ.store M.lvls :=
      fun _ => ⟨nameNode_of_decodeN (hmsl M hMm).1.1, lsNode_of_decodeLs (hmsl M hMm).1.2⟩
    refine wpS_ent' (mono10p hfront) ?_
    apply wpS_pure_front
    intro hwr
    refine wpS_ex10 fun z => ?_
    xcallIL (fun _ _ _ _ _ => SepProp.NoRO.memRegion _ _) hfy with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim,
        a.rb, g.rt, a.rl, ⟨s.regs.rbx.toBitVec, a.a.p, hdr, mw, tmA T g, M⟩⟩ : IArgs T G4T.FSpec.FyA) (Own z) (Lent z)
        ((s.regs.rbx.toBitVec ↦₆₄ᵣ* hdr) ∗ (shMembers hdr ↦₆₄ᵣ* mw) ∗ Xr z) (frame := F1)
    case hl => exact hlends z
    case hx =>
      delta G4T.FSpec.fySig
      dsimp only
      rw [pure_sepConj_of_true ⟨hhl, hK, hMT, by rw [← hhl]; exact hrh, hrm⟩]
      refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (hlent z)))
      xent
    case hdup =>
      exact Lend.dup ((ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (hro z)))
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, ?_, hlive, hout⟩
      show g.w.getD 5 0#64 + s.regs.r13.toBitVec * 64#64 = g.w.getD 5 0#64 + BitVec.ofNat 64 (64 * g.j)
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, hr13, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [Nat.mul_comm]
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + _ + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropF hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      delta IAt G4T.FSpec.fySig
      dsimp only
      have hft : ftA T g = g.w.getD 7 0#64 + s.regs.r13.toBitVec * 4#64 := by
        show g.w.getD 7 0#64 + BitVec.ofNat 64 (4 * g.j) = _
        congr 1
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, hr13, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [Nat.mul_comm]
      rw [hft]
      rw [hft] at hwr
      xrun hk stops ["ib_gen_rec_check__fc", "ib_gen_rec_check__ed"]
      have hv : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hcell : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 v := by
        rw [← BitVec.ofNat_toNat, hv]
      have hM1' : @classFormerTyF2 RState T.I a.a.mode a.fe a.a.p.formers M g.σ = .ok (v, σ1) := hM1
      xcut (.fc (gStep T g v σ1 x1 φ1 rt1))
      · simp only [Common, Regs, Prog, gStep_σ, gStep_x, gStep_φ, gStep_rt, gStep_j, gStep_w, gStep_ftc, gStep_ms2,
          gStep_ctors]
        refine ⟨⟨htsp, hrbx, hrbp, h14, h15, trivial, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2,
          hw3, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), Nat.le_trans hrt hrt1,
          hroom1⟩, ⟨by lia, ?_, by simp [hftc], hctl, fun h hh => (hpar h hh).ext hext1, ?_,
          fun M hM' => (hmsl M hM').ext hext1, fun xs hxs x hx => (hctr xs hxs x hx).ext hext1⟩,
          ⟨fcDone_step T a hprog.1 hM hM1', hprog.2⟩⟩
        · rw [BitVec.toNat_add, hr13, BitVec.toNat_ofNat]
          lia
        · intro h hh
          rcases List.mem_append.1 hh with hh | hh
          · exact (hftl h hh).ext hext1
          · rw [List.mem_singleton.1 hh]; exact hres1.2
      · simp only [Mem, gStep_x, gStep_φ, gStep_rt, gStep_w]
        rw [hxc, ← hrbx, ← hrbp]
        refine Satisfies.mono (mono10 (sepConj_mono_left
          (hback z v σ1 x1 φ1 rt1 hM1' hext1 hrt1 (ConLecheX86.F2.Prove.F11.Dgen.RFc.LiveE.lt32 hrep1.1.wf hres1.2)))) ?_
        rw [← hft, hcell] at hm
        xsep hm
      · simp only [rank, rem, gStep_j]
        lia
  case ht.h.hf.h =>
    rename_i heq _ hbit
    have hjeq : g.j = nCls T a := by
      have := congrArg BitVec.toNat heq
      rw [hr13, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at this
      exact this.trans hnc
    have hlarge : a.a.p.large = true := by
      rw [← hLg]
      rw [BitVec.ushiftRight_zero, and1_beq] at hbit
      simpa using hbit
    xcallK hlp with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨a.a.p.elim⟩⟩ : KArgs T.V N1) (frame := F2)
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, (L.elim_live hent hlarge).ext hext⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 2 0#64 >>> 0))).toNat = a.a.p.elim
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hEl
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nP + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropF hm'
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk stops ["ib_gen_rec_check__fc", "ib_gen_rec_check__ed"]
      have hv : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F11.Dgen.RFc.LiveL.lt32 hrep1.1.wf hres1.2
      have hm1' : @structElimLevelF2 RState T.I a.a.p.elim a.a.p.large g.σ = .ok (v, σ1) := by
        simp only [structElimLevelF2, hlarge, ite_true]; exact hm1
      xcut (.ed (gEd T g v σ1 x1 φ1))
      · simp only [Common, Regs, Prog, gEd_σ, gEd_x, gEd_φ, gEd_rt, gEd_w, gEd_elim, gEd_ms2, gEd_ctors, gEd_ftc]
        refine ⟨⟨htsp, hrbx, hrbp, h14, h15, trivial, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2,
          hw3, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom⟩, ⟨?_, hprog.2, hftc.trans hjeq, hctl, ?_⟩,
          fcDone_ed T a hprog.1 (by rw [hprog.2, hjeq]; exact Nat.le_refl _) hm1'⟩
        · rw [BitVec.toNat_setWidth, hv, Nat.mod_eq_of_lt hv32]
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hres1.2
          exact ⟨fun h hh => (hpar h hh).ext hext1, fun h hh => (hftl h hh).ext hext1,
            fun _ hh => (by simp [g0Of] at hh), fun M hM' => (hmsl M hM').ext hext1,
            ConLecheX86.Link.decodeL_isSome_of_view hrep1.1.wf hw, fun xs hxs x hx => (hctr xs hxs x hx).ext hext1⟩
      · simp only [Mem, gEd_x, gEd_φ, gEd_rt, gEd_w]
        rw [hxc, ← hrbx, ← hrbp]
        refine Satisfies.mono (mono10 (sepConj_mono_left (L.made_ed g v σ1 x1 φ1 hprog hjeq hm1' hext1))) ?_
        xsep hm
      · simp only [rank, rem, B]
        lia
  case ht =>
    rename_i heq _ hbit
    have hjeq : g.j = nCls T a := by
      have := congrArg BitVec.toNat heq
      rw [hr13, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at this
      exact this.trans hnc
    have hsmall : a.a.p.large = false := by
      have hb : ((BitVec.setWidth 32 (hdr.getD 3 0#64 >>> 0) &&& 1#32) == 0#32) = true := beq_iff_eq.mpr hbit
      rw [← hLg]
      rw [BitVec.ushiftRight_zero, and1_beq] at hb
      simpa using hb
    xcallK hlz with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨⟩⟩ : KArgs T.V Leaf.U0) (frame := F3)
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs => trivial
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nZ + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hka
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · xdropF hm'
    case hret =>
      intro s1 v σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk stops ["ib_gen_rec_check__fc", "ib_gen_rec_check__ed"]
      have hv : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F11.Dgen.RFc.LiveL.lt32 hrep1.1.wf hres1.2
      have hm1' : @structElimLevelF2 RState T.I a.a.p.elim a.a.p.large g.σ = .ok (v, σ1) := by
        simp only [structElimLevelF2, hsmall, Bool.false_eq_true, ite_false]; exact hm1
      xcut (.ed (gEd T g v σ1 x1 φ1))
      · simp only [Common, Regs, Prog, gEd_σ, gEd_x, gEd_φ, gEd_rt, gEd_w, gEd_elim, gEd_ms2, gEd_ctors, gEd_ftc]
        refine ⟨⟨htsp, hrbx, hrbp, h14, h15, trivial, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2,
          hw3, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, hext.trans hext1,
          Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), hrt, hroom⟩, ⟨?_, hprog.2, hftc.trans hjeq, hctl, ?_⟩,
          fcDone_ed T a hprog.1 (by rw [hprog.2, hjeq]; exact Nat.le_refl _) hm1'⟩
        · rw [BitVec.toNat_setWidth, hv, Nat.mod_eq_of_lt hv32]
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hres1.2
          exact ⟨fun h hh => (hpar h hh).ext hext1, fun h hh => (hftl h hh).ext hext1,
            fun _ hh => (by simp [g0Of] at hh), fun M hM' => (hmsl M hM').ext hext1,
            ConLecheX86.Link.decodeL_isSome_of_view hrep1.1.wf hw, fun xs hxs x hx => (hctr xs hxs x hx).ext hext1⟩
      · simp only [Mem, gEd_x, gEd_φ, gEd_rt, gEd_w]
        rw [hxc, ← hrbx, ← hrbp]
        refine Satisfies.mono (mono10 (sepConj_mono_left (L.made_ed g v σ1 x1 φ1 hprog hjeq hm1' hext1))) ?_
        xsep hm
      · simp only [rank, rem, B]
        lia

end ConLecheX86.F2.Prove.F11.Dgen.RFc

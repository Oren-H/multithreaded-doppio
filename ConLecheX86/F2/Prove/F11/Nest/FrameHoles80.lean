import ConLecheX86.F2.Prove.F11.Nest.Frame
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.Prove.F11.Nest.Freeze
import ConLecheX86.Prove.F11.NestN.RootFlat
import ConLecheX86.Prove.F11.Nest.ROForms
import ConLecheX86.Prove.F11.NestN.Root
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F10.B3Read
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Frame
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Frame

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestFrame)

section Openers
variable [XHost]

/-! ## Two `wpS` openers -/

theorem wpS_sepEx80 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ v, wpS p Q E s (P v).Satisfies) :
    wpS p Q E s (∃∗ v, P v).Satisfies :=
  fun m ⟨hh, ⟨v, hv⟩, hk⟩ => h v m ⟨hh, hv, hk⟩

theorem wpS_pureL80 {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) :
    wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- A factor brought to the front of the assertion; the rest found by `xent` (an implicit, so assignable). -/
theorem wpS_front80 {A P R : SepProp} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (hP : P ⊢ A ∗ R) (h : wpS p Q E s (A ∗ R).Satisfies) : wpS p Q E s P.Satisfies :=
  ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent hP h

/-- A read-only factor brought to the front and doubled. -/
theorem wpS_dupRO80 {A P R : SepProp} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} (hA : ROPlain A) (hP : P ⊢ A ∗ R) (h : wpS p Q E s (A ∗ (A ∗ R)).Satisfies) :
    wpS p Q E s P.Satisfies := by
  refine ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent (entails_trans hP ?_) h
  refine entails_trans (sepConj_mono_left (dupRO hA)) ?_
  rw [sepConj_assoc]
  exact entails_refl _

/-- A view `∃∗ a, ⌜φ a⌝ ∗ X a` at the front, opened. -/
theorem wpS_openEx80 {α : Type} {φ : α → Prop} {X : α → SepProp} {F : SepProp} {p : Program}
    {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ a, φ a → wpS p Q E s (X a ∗ F).Satisfies) :
    wpS p Q E s ((∃∗ a, ⌜φ a⌝ ∗ X a) ∗ F).Satisfies := by
  rw [sepExists_sepConj]
  refine wpS_sepEx80 fun a => ?_
  rw [sepConj_assoc]
  exact wpS_pureL80 fun ha => h a ha

/-- A sub-assertion replaced inside the memory of a `wpS` goal. -/
theorem wpS_rw80 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P A B Rest : SepProp} (h1 : P ⊢ A ∗ Rest) (h2 : A ⊢ B) (h : wpS p Q E s (Satisfies (B ∗ Rest))) :
    wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => Satisfies.mono (entails_trans h1 (sepConj_mono_left h2)) hm) h

/-- Owned cells that nothing writes again, presented read-only (`Frame.sat_freeze'`, a one-way move). -/
theorem wpS_freeze80 {Own Lent P R : SepProp} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} (hl : Lends Own Lent) (hP : P ⊢ Own ∗ R)
    (h : wpS p Q E s (Lent ∗ R).Satisfies) : wpS p Q E s P.Satisfies :=
  wpS_conseq (fun _ hm => sat_freeze' hl (Satisfies.mono hP hm)) h

/-- A u32 list read-only closed into `HsRO`. -/
theorem hs_close80 {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)}
    (hf : vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) : (L ↦₃₂ᵣ* vs) ⊢ HsRO L hs := by
  unfold HsRO
  exact entails_trans (pure_intro (φ := vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) hf)
    (sepExists_intro (P := fun vs : List (BitVec 32) => ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗
      (L ↦₃₂ᵣ* vs)) vs)

theorem roPlain_CsRO80 (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem frame_mk80 (b C P hiw usw dsp ndsw nmp nnw hp fuelw : BitVec 64) (fr : NFrame)
    (hhi : hiw.toNat = fr.hi) (hus : usw.toNat = fr.us) (hnds : ndsw.toNat = fr.ds.length)
    (hnn : nnw.toNat = fr.names.length) (hhl : fr.holes.length = fr.names.length)
    (hfu : fuelw.toNat = fr.fuel) (hroot : fr.root = false) (hrd : RdOK (b + 72#64) 128) :
    ((b + 192#64) ↦₆₄ nnw) ∗ ((b + 184#64) ↦₆₄ hp) ∗ ((b + 176#64) ↦₆₄ ndsw) ∗ ((b + 168#64) ↦₆₄ dsp) ∗
      ((b + 160#64) ↦₆₄ 1#64) ∗ ((b + 152#64) ↦₆₄ 0#64) ∗ ((b + 144#64) ↦₆₄ fuelw) ∗
      ((b + 136#64) ↦₆₄ hp) ∗ ((b + 128#64) ↦₆₄ nnw) ∗ ((b + 120#64) ↦₆₄ nmp) ∗
      ((b + 112#64) ↦₆₄ ndsw) ∗ ((b + 104#64) ↦₆₄ dsp) ∗ ((b + 96#64) ↦₆₄ usw) ∗ ((b + 88#64) ↦₆₄ hiw) ∗
      ((b + 80#64) ↦₆₄ P) ∗ ((b + 72#64) ↦₆₄ C) ∗
      HsRO dsp fr.ds ∗ HsRO nmp fr.names ∗ HsRO hp fr.holes ∗ HsRO dsp fr.ds ∗ HsRO hp fr.holes ⊢
    FrameCells (b + 72#64) C P fr := by
  have hfm : RdOK (b + 72#64 + 88#64) 40 := hrd.sub 88 40 (by omega)
  unfold FrameCells Rfv.FvOwn
  refine Entails.sepExists_right [C, P, hiw, usw, dsp, ndsw, nmp, nnw, hp, fuelw, 0#64] ?_
  refine entails_trans ?_ (pure_intro ⟨rfl, rfl, rfl, hhi, hus, hnds, hnn, hhl, hfu, by rw [hroot]; rfl, hrd⟩)
  simp only [sepConj_sepExists]
  refine Entails.sepExists_right [1#64, dsp, ndsw, hp, nnw] ?_
  simp only [sepConj_pure_left_comm]
  refine entails_trans ?_ (pure_intro ⟨rfl, rfl, hnds, hnn.trans hhl.symm, hfm⟩)
  simp only [pointsToWords64_cons, pointsToWords64_nil, List.getD_cons_succ, List.getD_cons_zero]
  xnormt
  xent

/-! ## The frame given back at the return -/

/-- An owned word list is owned bytes. -/
theorem words64_memRegion47 : ∀ (a : BitVec 64) (ws : List (BitVec 64)), ws.length < 2 ^ 61 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | a, w :: ws, hl => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 _ (by simp only [List.length_cons] at hl; omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _)
      (words64_memRegion47 _ ws (by simp only [List.length_cons] at hl; omega))

/-- The key map's five words are 40 owned bytes (its lists read-only, dropped). -/
theorem fvOwnKey_region47 (M : BitVec 64) (ds holes : List Handle) :
    Rfv.FvOwn M (.keyMap ds holes) ⊢ memRegion M 40 ∗ anyHeap := by
  unfold Rfv.FvOwn
  refine sepExists_elim fun mw => pure_elim fun hm => ?_
  have h := words64_memRegion47 M mw (by rw [hm.1]; decide)
  rw [hm.1] at h
  exact sepConj_mono h (entails_anyHeap _)

/-- **The FRAME record is 128 owned bytes** (its lists read-only, dropped). -/
theorem frameCells_region47 (F C P : BitVec 64) (fr : NFrame) :
    FrameCells F C P fr ⊢ memRegion F 128 ∗ anyHeap := by
  unfold FrameCells
  refine sepExists_elim fun fw => pure_elim fun hf => ?_
  have h1 : (F ↦₆₄* fw) ⊢ memRegion F 88 := by
    have h := words64_memRegion47 F fw (by rw [hf.1]; decide)
    rw [hf.1] at h
    exact h
  rw [show (128 : Nat) = 88 + 40 from rfl, memRegion_split F 88 40 (by omega), sepConj_assoc]
  refine sepConj_mono h1 ?_
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (fvOwnKey_region47 _ _ _)))) ?_
  rw [sepConj_left_comm _ (memRegion (F + 88#64) 40), sepConj_left_comm _ (memRegion (F + 88#64) 40),
    sepConj_left_comm _ (memRegion (F + 88#64) 40)]
  exact sepConj_mono_right (entails_anyHeap _)

/-- **The nine slots and the FRAME record are the frame's 200 bytes** (`ib_nest_frame`'s `rbp`-relative cells, in
the forms the stores leave). -/
theorem frame_back47 (b w0 w1 w2 w3 w4 w5 w6 w7 w8 C P : BitVec 64) (fr : NFrame) :
    ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗ ((b + 32#64) ↦₆₄ w4) ∗
      ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7) ∗ ((b + 64#64) ↦₆₄ w8)) ∗
      FrameCells (b + 72#64) C P fr ⊢ memRegion b 200 ∗ anyHeap := by
  have hs : ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗
      ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7) ∗
      ((b + 64#64) ↦₆₄ w8)) ⊢ memRegion b 72 := by
    have h : (b ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7, w8]) ⊢ memRegion b 72 :=
      words64_memRegion47 b [w0, w1, w2, w3, w4, w5, w6, w7, w8] (by simp)
    refine entails_trans ?_ h
    simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
    xnormt
    xent
  rw [show (200 : Nat) = 72 + 128 from rfl, memRegion_split b 72 128 (by omega)]
  refine entails_trans (sepConj_mono hs (frameCells_region47 _ _ _ _)) ?_
  rw [sepConj_assoc]
  exact entails_refl _

/-- The GRP record closed again (`GrpRO`'s body, its facts `h`). -/
theorem grp_close47 {G : BitVec 64} {grp : List (Handle × Handle)} {gw : List (BitVec 64)}
    (h : gw.length = grp.length ∧
      (∀ i (hi : i < grp.length), (lo32 gw i).toNat = (grp[i]).1 ∧ (hi32 gw i).toNat = (grp[i]).2) ∧
      RdOK G (8 * (grp.length + 1)) ∧ 8 * (grp.length + 1) ≤ 2 ^ 64) :
    ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* gw)) ⊢ GrpRO G grp := by
  unfold GrpRO
  exact entails_trans (pure_intro h) (Entails.sepExists_right gw (entails_refl _))

/-- The CTS record closed again. -/
theorem cts_close47 {X : BitVec 64} {cs : List (CValH × Nat)} (Loc : BitVec 64 → List Handle → Prop)
    (h : cs.length < 2 ^ 64 ∧ RdOK X 8 ∧ 24 * cs.length + 8 < 2 ^ 64) :
    ((X ↦₆₄ᵣ BitVec.ofNat 64 cs.length) ∗ CsRO (X + 8#64) cs Loc) ⊢ CtsRO X cs := by
  unfold CtsRO
  exact entails_trans (sepConj_mono_right (csRO_forget _ _ _)) (pure_intro h)

/-- A true pure fact on the right drops. -/
theorem sep_pure_of47 {φ : Prop} (hφ : φ) (P : SepProp) : (P ∗ ⌜φ⌝) = P := by
  rw [sepConj_comm, pure_sepConj]
  cases P
  congr
  funext h
  exact propext ⟨fun x => x.2, fun x => ⟨hφ, x⟩⟩

/-- The FRAME record closed again after a read (`FrameCells`' body, its facts `h`; the key map's address `M`). -/
theorem frame_close47 {F C P M : BitVec 64} {fr : NFrame} {fw : List (BitVec 64)} (hM : F + 88#64 = M)
    (h : fw.length = 11 ∧ fw.getD 0 0#64 = C ∧ fw.getD 1 0#64 = P ∧
      (fw.getD 2 0#64).toNat = fr.hi ∧ (fw.getD 3 0#64).toNat = fr.us ∧ (fw.getD 5 0#64).toNat = fr.ds.length ∧
      (fw.getD 7 0#64).toNat = fr.names.length ∧ fr.holes.length = fr.names.length ∧
      (fw.getD 9 0#64).toNat = fr.fuel ∧ fw.getD 10 0#64 = (if fr.root then 1#64 else 0#64) ∧ RdOK F 128) :
    ((F ↦₆₄* fw) ∗ HsRO (fw.getD 4 0#64) fr.ds ∗ HsRO (fw.getD 6 0#64) fr.names ∗ HsRO (fw.getD 8 0#64) fr.holes ∗
      Rfv.FvOwn M (.keyMap fr.ds fr.holes)) ⊢ FrameCells F C P fr := by
  subst hM
  unfold FrameCells
  exact entails_trans (pure_intro h) (Entails.sepExists_right fw (entails_refl _))

end Openers

theorem nestCtors_length_map80 {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat))
    (ns : NestState) (outs : List (List NestFieldKind × Handle)) :
    (fun r => r.1.length) <$>
        (nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs : AM σ _) =
      (fun _ => outs.length + cs.length) <$>
        nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns outs := by
  induction cs generalizing ns outs with
  | nil => rw [nestCtorsF2]; simp
  | cons c cs ih =>
    obtain ⟨cv, nF⟩ := c
    rw [nestCtorsF2]
    simp only [ConLecheX86.Prove.F11.NestN.map_ite', map_bind, ConLecheX86.Prove.F11.NestN.map_fail']
    split
    · rfl
    · congr 1; funext cty; congr 1; funext o
      cases o with
      | none => rfl
      | some crest =>
        simp only [ih, ConLecheX86.Prove.F11.NestN.map_ite', ConLecheX86.Prove.F11.NestN.map_dite', map_bind,
          ConLecheX86.Prove.F11.NestN.map_fail', List.length_append,
          List.length_cons, List.length_nil, Nat.add_assoc, Nat.add_comm 1]

theorem nestCtors_length80 {σ : Type} [IndCtx σ] (mode : ConLeche.CheckMode) (fe : EnvV) (ctx : NestCtx)
    (root : Bool) (fuel : Nat) (prog : List NestHole) (hi : Nat) (us : Handle)
    (ds : List Handle) (names : List Handle) (holes : List Handle) (cs : List (CValH × Nat))
    (ns ns' : NestState) (o : List (List NestFieldKind × Handle)) (s s' : σ)
    (h : nestCtorsF2 mode fe ctx root fuel prog hi us ds names holes cs ns [] s =
      .ok ((o, ns'), s')) :
    o.length = cs.length := by
  have h1 := ConLecheX86.Prove.F11.NestN.map_run_of_ok (g := fun r => r.1.length) h
  have h2 := ConLecheX86.Prove.F11.NestN.map_run_of_ok (g := fun _ => ([] : List (List NestFieldKind × Handle)).length +
    cs.length) h
  rw [nestCtors_length_map80] at h1
  rw [h1] at h2
  simpa using h2

/-! ## Store facts -/

theorem dec_of_live80 {st : Store} {h : Handle} (hwf : st.WF2) (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf.toWF hv

/-- **The hole map of `prog ++ nhs`** at a store where the entry's map of `prog` holds and the new holes' keys
are `⟨c, lvls, ds⟩` for a group name `c`, each name and the levels decoding, the ds live. -/
theorem fv_holeImg80 {st : Store} {ctx : NestCtx} {prog nhs : List NestHole} {grp : List (Handle × Handle)}
    {lvls : Handle} {ds : List Handle} (hwf : st.WF2)
    (hfv : Replace.FvMapOK st (.holeImg ctx prog prog.length))
    (hk : ∀ hl ∈ nhs, ∃ g ∈ grp, hl.key = ⟨g.1, lvls, ds⟩)
    (hgn : ∀ g ∈ grp, (st.decodeN g.1).isSome) (hlv : (st.decodeLs lvls).isSome) (hds : ∀ d ∈ ds, LiveE st d) :
    Replace.FvMapOK st (.holeImg ctx (prog ++ nhs) (prog ++ nhs).length) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := hfv
  refine ⟨Nat.le_refl _, h1, h2, h3, fun hl hm => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  · exact h4 hl hm
  · obtain ⟨g, hg, hkey⟩ := hk hl hm
    rw [hkey]
    exact ⟨hgn g hg, hlv, fun d hd => dec_of_live80 hwf (hds d hd)⟩

/-! ## Small facts -/

theorem round8_ge80 (n : Nat) : n ≤ round8 n := by unfold round8; omega

theorem region_take4' (b : BitVec 64) (j n : Nat) (hj : 4 * j + 4 ≤ n) (hn : n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 (4 * j)) (n - 4 * j) =
      (memRegion (b + BitVec.ofNat 64 (4 * j)) 4 ∗
        memRegion (b + BitVec.ofNat 64 (4 * (j + 1))) (n - 4 * (j + 1))) := by
  have e : n - 4 * j = 4 + (n - 4 * (j + 1)) := by omega
  have ea : b + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 4 = b + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
  rw [e, memRegion_split _ 4 _ (by omega), ea]

theorem getD_set_eq80 (l : List (BitVec 64)) (i : Nat) (v : BitVec 64) (h : i < l.length) :
    (l.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]

theorem getD_set_ne80 (l : List (BitVec 64)) (i j : Nat) (v : BitVec 64) (h : j ≠ i) :
    (l.set i v).getD j 0#64 = l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set,
    if_neg (show ¬ (i = j) from fun hh => h hh.symm)]

theorem IGeom.trans80 (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-! ## The model, one fvar at a time -/

theorem am_bind_ok {α β : Type} {y : AM RState α} {g : α → AM RState β} {σ σ' : RState} {b : β}
    (h : (y >>= g) σ = .ok (b, σ')) : ∃ a σ1, y σ = .ok (a, σ1) ∧ g a σ1 = .ok (b, σ') := by
  have e : (y >>= g) σ = (y σ) >>= (fun p => g p.1 p.2) := rfl
  rw [e] at h
  cases hy : y σ with
  | error e => rw [hy] at h; cases h
  | ok p => rw [hy] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem am_bind_run {α β : Type} {y : AM RState α} {g : α → AM RState β} {σ σ1 : RState} {a : α}
    (h : y σ = .ok (a, σ1)) : (y >>= g) σ = g a σ1 := by
  have e : (y >>= g) σ = (y σ) >>= (fun p => g p.1 p.2) := rfl
  rw [e, h]; rfl

theorem am_pure_ok {α : Type} {a b : α} {σ σ' : RState} (h : (pure a : AM RState α) σ = .ok (b, σ')) :
    a = b ∧ σ = σ' := by
  have e : (pure a : AM RState α) σ = .ok (a, σ) := rfl
  rw [e] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h

theorem am_bind_intro {α β : Type} {y : AM RState α} {g : α → AM RState β} {σ σ1 σ' : RState} {a : α} {b : β}
    (h1 : y σ = .ok (a, σ1)) (h2 : g a σ1 = .ok (b, σ')) : (y >>= g) σ = .ok (b, σ') := by
  rw [am_bind_run h1]; exact h2

/-- Every result of a `mapM` comes from an element of the list (through `fn`'s own fact). -/
theorem mapM_mem80 {α β : Type} (P : α → β → Prop) (fn : α → AM RState β)
    (hfn : ∀ a σ b σ', fn a σ = .ok (b, σ') → P a b) :
    ∀ (l : List α) (σ σ' : RState) (r : List β), l.mapM fn σ = .ok (r, σ') → ∀ b ∈ r, ∃ a ∈ l, P a b
  | [], σ, σ', r, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := am_pure_ok h
    intro b hb; cases hb
  | a :: l, σ, σ', r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b1, σ1, h1, h⟩ := am_bind_ok h
    obtain ⟨r2, σ2, h2, h⟩ := am_bind_ok h
    obtain ⟨rfl, -⟩ := am_pure_ok h
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, by simp, hfn a σ b σ1 h1⟩
    · obtain ⟨a', ha', hp⟩ := mapM_mem80 P fn hfn l σ1 σ2 r2 h2 b hb
      exact ⟨a', by simp [ha'], hp⟩

section Spans
variable [XHost]

/-- `ret_mem_b232`'s cells with every other factor given up: an open `Rest` at the end, dropped. -/
theorem ret_drop47 {m : DataMem} {a1 a2 a3 a4 a5 M1 M2 A B C D N R Rest : SepProp}
    (h : m ⊨ a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R ∗ Rest) :
    m ⊨ a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R := by
  have e : (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R ∗ Rest) =
      (Rest ∗ (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ M1 ∗ M2 ∗ A ∗ B ∗ C ∗ D ∗ N ∗ R)) := by
    rw [sepConj_comm R Rest, sepConj_left_comm N Rest, sepConj_left_comm D Rest, sepConj_left_comm C Rest,
      sepConj_left_comm B Rest, sepConj_left_comm A Rest, sepConj_left_comm M2 Rest, sepConj_left_comm M1 Rest,
      sepConj_left_comm a5 Rest, sepConj_left_comm a4 Rest, sepConj_left_comm a3 Rest, sepConj_left_comm a2 Rest,
      sepConj_left_comm a1 Rest]
  rw [e] at h
  exact SepProp.Satisfies.drop_left h

theorem mid_ah47 {A B C : SepProp} : A ∗ ((B ∗ anyHeap) ∗ C) ⊢ (A ∗ B ∗ C) ∗ anyHeap := by
  rw [sepConj_assoc B anyHeap C, sepConj_comm anyHeap C, ← sepConj_assoc B C anyHeap,
    ← sepConj_assoc A (B ∗ C) anyHeap]
  try exact entails_refl _

/-- **A PROG segment's holes are their 32-byte records** (each hole's `ds` list given up). -/
theorem holesN_room47 : ∀ (H : BitVec 64) (hs : List NestHole), 32 * hs.length ≤ 2 ^ 64 →
    HolesNRO H hs ⊢ RoomBytes H (32 * hs.length) ∗ anyHeap
  | H, [], _ => by
    simp only [HolesNRO, List.length_nil, Nat.mul_zero, roomBytes_zero, emp_sepConj]
    exact entails_anyHeap _
  | H, hl :: hs, hlen => by
    simp only [List.length_cons] at hlen
    have h1 : HoleNRO H hl ⊢ RoomBytes H 32 ∗ anyHeap := by
      unfold HoleNRO
      refine sepExists_elim fun hw => pure_elim fun hp => ?_
      have h := roomBytes_of_words64RO H hw (by rw [hp.1.1]; decide)
      rw [hp.1.1] at h
      exact sepConj_mono h (entails_anyHeap _)
    have h2 := holesN_room47 (H + 32#64) hs (by omega)
    rw [show 32 * (hl :: hs).length = 32 + 32 * hs.length by simp only [List.length_cons]; omega,
      roomBytes_split H 32 (32 * hs.length) (by omega)]
    simp only [HolesNRO]
    refine entails_trans (sepConj_mono h1 h2) ?_
    rw [sepConj_assoc (RoomBytes H 32) anyHeap, sepConj_assoc (RoomBytes H 32)]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm anyHeap]
    exact sepConj_mono_right (entails_anyHeap _)

/-- **A PROG segment is its `8 + 32 |prog|` bytes** (the holes' `ds` lists given up). -/
theorem prog_room47 (P : BitVec 64) (prog : List NestHole) (h : 8 + 32 * prog.length ≤ 2 ^ 64) :
    ProgRO P prog ⊢ RoomBytes P (8 + 32 * prog.length) ∗ anyHeap := by
  unfold ProgRO
  refine sepExists_elim fun w => pure_elim fun _ => ?_
  rw [roomBytes_split P 8 (32 * prog.length) h]
  refine entails_trans (sepConj_mono (roomBytes_of_word64RO P w) (holesN_room47 (P + 8#64) prog (by omega))) ?_
  rw [sepConj_assoc (RoomBytes P 8)]
  try exact entails_refl _

/-- **OUTS is its 16 bytes per entry** (the kinds arrays given up). -/
theorem outs_room47 : ∀ (O : BitVec 64) (L : List (List NestFieldKind × Handle)), 16 * L.length ≤ 2 ^ 64 →
    OutsCells O L ⊢ RoomBytes O (16 * L.length) ∗ anyHeap
  | O, [], _ => by
    simp only [OutsCells, List.length_nil, Nat.mul_zero, roomBytes_zero, emp_sepConj]
    exact entails_anyHeap _
  | O, (ks, closed) :: rest, hlen => by
    simp only [List.length_cons] at hlen
    have h2 := outs_room47 (O + 16#64) rest (by omega)
    rw [show 16 * ((ks, closed) :: rest).length = 16 + 16 * rest.length by simp only [List.length_cons]; omega,
      roomBytes_split O 16 (16 * rest.length) (by omega)]
    simp only [OutsCells]
    refine sepExists_elim fun w0 => sepExists_elim fun kp => pure_elim fun _ => ?_
    have h1 : (O ↦₆₄* [w0, kp]) ⊢ RoomBytes O 16 :=
      entails_trans (words64_memRegion47 O [w0, kp] (by simp)) (memRegion_entails_roomBytes O 16)
    refine entails_trans (sepConj_mono h1 (sepConj_mono (entails_anyHeap _) h2)) ?_
    rw [sepConj_assoc (RoomBytes O 16)]
    refine sepConj_mono_right ?_
    rw [sepConj_left_comm anyHeap]
    exact sepConj_mono_right (entails_anyHeap _)

/-- **The room below OUTS at the return**: the span below the new PROG segment, the segment, the span between it
and the holes list, the holes list with its padding, and the span above it are the one span `[rt, rtj)`. -/
theorem span_lo47 {rt w5 w7 rtj : BitVec 64} {prog : List NestHole} {seg : Nat} {fvs : List Handle} {g : Nat}
    (h1 : rt.toNat ≤ w5.toNat) (hseg : 8 + 32 * prog.length = seg) (h2 : w5.toNat + seg ≤ w7.toNat)
    (hfg : fvs.length = g) (h3 : w7.toNat + round8 (4 * g) ≤ rtj.toNat) :
    RoomBytes rt (w5.toNat - rt.toNat) ∗ ProgRO w5 prog ∗
      RoomBytes (w5 + BitVec.ofNat 64 seg) (w7.toNat - (w5 + BitVec.ofNat 64 seg).toNat) ∗
      (HsRO w7 fvs ∗ memRegion (w7 + BitVec.ofNat 64 (4 * fvs.length)) (round8 (4 * g) - 4 * fvs.length)) ∗
      RoomBytes (w7 + BitVec.ofNat 64 (round8 (4 * g))) (rtj.toNat - (w7 + BitVec.ofNat 64 (round8 (4 * g))).toNat)
    ⊢ RoomBytes rt (rtj.toNat - rt.toNat) ∗ anyHeap := by
  subst hseg hfg
  have hw7 := w7.isLt
  have hrtj := rtj.isLt
  have hr8 := round8_ge80 (4 * fvs.length)
  have e5 : (w5 + BitVec.ofNat 64 (8 + 32 * prog.length)).toNat = w5.toNat + (8 + 32 * prog.length) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e7 : (w7 + BitVec.ofNat 64 (round8 (4 * fvs.length))).toNat = w7.toNat + round8 (4 * fvs.length) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hP : ProgRO w5 prog ⊢
      RoomBytes w5 ((w5 + BitVec.ofNat 64 (8 + 32 * prog.length)).toNat - w5.toNat) ∗ anyHeap := by
    rw [e5, Nat.add_sub_cancel_left]
    exact prog_room47 w5 prog (by omega)
  have hH : HsRO w7 fvs ∗ memRegion (w7 + BitVec.ofNat 64 (4 * fvs.length)) (round8 (4 * fvs.length) - 4 * fvs.length)
      ⊢ RoomBytes w7 ((w7 + BitVec.ofNat 64 (round8 (4 * fvs.length))).toNat - w7.toNat) := by
    refine entails_trans (sepConj_mono (NestN.NctxRet.roomBytes_of_hsRO w7 fvs (by omega))
      (memRegion_entails_roomBytes _ _)) ?_
    rw [← roomBytes_split w7 (4 * fvs.length) (round8 (4 * fvs.length) - 4 * fvs.length) (by omega), e7,
      Nat.add_sub_cancel_left, show 4 * fvs.length + (round8 (4 * fvs.length) - 4 * fvs.length) =
        round8 (4 * fvs.length) by omega]
    try exact entails_refl _
  refine entails_trans (sepConj_mono_right (sepConj_mono hP (sepConj_mono_right (sepConj_mono_left hH)))) ?_
  refine entails_trans mid_ah47 (sepConj_mono_left ?_)
  exact roomChain_span (bs := [w5, w5 + BitVec.ofNat 64 (8 + 32 * prog.length), w7,
    w7 + BitVec.ofNat 64 (round8 (4 * fvs.length))])
    ⟨h1, by rw [e5]; omega, by rw [e5]; omega, by rw [e7]; omega, by simp only [AddrChain]; omega⟩

/-- **The room up to a callee's out**: the span below OUTS, OUTS, and the callee's span `[rtj + 16 n, rt')`. -/
theorem span_hi47 {rt rtj rt' : BitVec 64} {outs : List (List NestFieldKind × Handle)} {n : Nat}
    (h1 : rt.toNat ≤ rtj.toNat) (hn : outs.length = n) (h4 : rtj.toNat + 16 * n ≤ rt'.toNat) :
    RoomBytes rt (rtj.toNat - rt.toNat) ∗ OutsCells rtj outs ∗
      RoomBytes (rtj + BitVec.ofNat 64 (16 * n)) (rt'.toNat - (rtj + BitVec.ofNat 64 (16 * n)).toNat)
    ⊢ RoomBytes rt (rt'.toNat - rt.toNat) ∗ anyHeap := by
  subst hn
  have hr := rt'.isLt
  have e : (rtj + BitVec.ofNat 64 (16 * outs.length)).toNat = rtj.toNat + 16 * outs.length := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hO : OutsCells rtj outs ⊢
      RoomBytes rtj ((rtj + BitVec.ofNat 64 (16 * outs.length)).toNat - rtj.toNat) ∗ anyHeap := by
    rw [e, Nat.add_sub_cancel_left]
    exact outs_room47 rtj outs (by omega)
  refine entails_trans (sepConj_mono_right (sepConj_mono_left hO)) ?_
  refine entails_trans mid_ah47 (sepConj_mono_left ?_)
  exact roomChain_span (bs := [rtj, rtj + BitVec.ofNat 64 (16 * outs.length)])
    ⟨h1, by rw [e]; omega, by simp only [AddrChain]; omega⟩

/-- **A callee's owned out after the span**: `ib_nest_frame_sorts`' `[rt', rt5)`. -/
theorem span_fs47 {rt r1 r2 : BitVec 64} (h1 : rt.toNat ≤ r1.toNat) (h2 : r1.toNat ≤ r2.toNat) :
    RoomBytes rt (r1.toNat - rt.toNat) ∗ memRegion r1 (r2.toNat - r1.toNat) ⊢ RoomBytes rt (r2.toNat - rt.toNat) :=
  entails_trans (sepConj_mono_right (memRegion_entails_roomBytes _ _)) (roomSpan_join h1 h2)

end Spans

section Regions

variable [XHost] (T : TierI) (c : Nat)

/-- The `.holes` cut's memory with the group's record taken out of `XC` (it stands in front). -/
def HolesRest (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (xj : KImg T.V)
    (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64)) (fvs : List Handle) (nhs : List NestHole)
    (cs : List (CValH × Nat)) (rsp : BitVec 64) : SepProp :=
  FrameF ra t b w ∗
    ((KCells T.V x.S x.B xj ∗ KnotWords x.S x.lim φj false ∗ IbRoom x.S x.rb rtj x.rl ∗
      (NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc ∗
        NsCells x.a.C x.a.ns) ∗
      ProgRO (w.getD 5 0#64) (x.a.prog ++ nhs) ∗ HsRO x.rt (x.a.grp.map (·.1)) ∗
      CtsROL (LpsEnv (EL.img x.x.env)) (w.getD 6 0#64) cs ∗ HolesOut (w.getD 7 0#64) x.a.grp.length fvs ∗
      RoomBytes x.rt ((w.getD 5 0#64).toNat - x.rt.toNat) ∗
      RoomBytes (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length)))
        ((w.getD 7 0#64).toNat -
          (w.getD 5 0#64 + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length))).toNat) ∗
      RoomBytes (w.getD 7 0#64 + BitVec.ofNat 64 (round8 (4 * x.a.grp.length)))
        (rtj.toNat - (w.getD 7 0#64 + BitVec.ofNat 64 (round8 (4 * x.a.grp.length))).toNat) ∗
      memRegion x.lo (rsp.toNat - x.lo.toNat)) ∗ R)

/-- **One more hole fvar** in `HolesModel`: the model's fold over `grp.zipIdx`, one step further. -/
theorem holesModel_step {x : IArgs T NFA} {i : Nat} {nhs : List NestHole} {cs : List (CValH × Nat)}
    {fvs : List Handle} {σj σ2 : RState} {v : Handle} (hi : i < x.a.grp.length)
    (hm : HolesModel T x i nhs cs fvs σj)
    (hv : @internFVarEF2 RState T.I (x.a.hi + i) (x.a.grp[i]).2 σj = .ok (v, σ2)) :
    HolesModel T x (i + 1) nhs cs (fvs ++ [v]) σ2 := by
  unfold HolesModel at hm ⊢
  obtain ⟨u, σa, hA, hm⟩ := am_bind_ok hm
  obtain ⟨fr, σb, hB, hm⟩ := am_bind_ok hm
  obtain ⟨ctors, σc, hC, hm⟩ := am_bind_ok hm
  obtain ⟨hs, σd, hD, hm⟩ := am_bind_ok hm
  obtain ⟨he, rfl⟩ := am_pure_ok hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rw [am_bind_run hA, am_bind_run hB, am_bind_run hC]
  have htake : x.a.grp.zipIdx.take (i + 1) = x.a.grp.zipIdx.take i ++ [(x.a.grp[i], i)] := by
    rw [List.take_add_one, List.getElem?_zipIdx, List.getElem?_eq_getElem hi]
    simp
  rw [htake, List.mapM_append, bind_assoc, am_bind_run hD]
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  rw [am_bind_run hv]
  rfl

/-- The new holes of `HolesModel` (its `fr`): each key is `⟨c, lvls, ds⟩` for a name `c` of the group. -/
theorem nhs_keys80 {x : IArgs T NFA} {i : Nat} {nhs : List NestHole} {cs : List (CValH × Nat)}
    {fvs : List Handle} {σj : RState} (hm : HolesModel T x i nhs cs fvs σj) :
    ∀ hl ∈ nhs, ∃ g ∈ x.a.grp, hl.key = ⟨g.1, x.a.key.lvls, x.a.key.ds⟩ := by
  unfold HolesModel at hm
  obtain ⟨u, σa, hA, hm⟩ := am_bind_ok hm
  obtain ⟨fr, σb, hB, hm⟩ := am_bind_ok hm
  obtain ⟨ctors, σc, hC, hm⟩ := am_bind_ok hm
  obtain ⟨hs, σd, hD, hm⟩ := am_bind_ok hm
  obtain ⟨he, rfl⟩ := am_pure_ok hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine mapM_mem80 (fun g hl => hl.key = ⟨g.1, x.a.key.lvls, x.a.key.ds⟩) _ ?_ _ _ _ _ hB
  rintro ⟨c, ty⟩ σ0 b σ1 h
  obtain ⟨p, σ2, -, h⟩ := am_bind_ok h
  obtain ⟨rfl, -⟩ := am_pure_ok h
  rfl

/-- **The frame's model, whole**: `HolesModel` at the group's end, then `nestCtors`, then the bound's sorts. -/
theorem frame_model80 {x : IArgs T NFA} {nhs : List NestHole} {cs : List (CValH × Nat)} {fvs : List Handle}
    {σj σc σd : RState} {outs : List (List NestFieldKind × Handle)} {ns2 : NestState}
    (hm : HolesModel T x x.a.grp.length nhs cs fvs σj)
    (hc : @nestCtorsF2 RState T.I x.a.mode x.fe x.a.ctx false x.a.fuel (x.a.prog ++ nhs)
      (x.a.hi + x.a.grp.length) x.a.key.lvls x.a.key.ds (x.a.grp.map (·.1)) fvs cs x.a.ns [] σj =
        .ok ((outs, ns2), σc))
    (hs : (if x.a.ctx.bound then
        @nestFrameSortsF2 RState T.I x.a.mode x.fe x.a.ctx.sort (x.a.hi + x.a.grp.length) cs outs
      else (pure () : AM RState Unit)) σc = .ok ((), σd)) :
    @nestFrameF2 RState T.I x.a.mode x.fe x.a.ctx x.a.fuel x.a.prog x.a.hi x.a.key.lvls x.a.key.ds x.a.nPc
      x.a.grp x.a.ns x.σ = .ok (ns2, σd) := by
  unfold HolesModel at hm
  obtain ⟨u, σa, hA, hm⟩ := am_bind_ok hm
  obtain ⟨fr, σb, hB, hm⟩ := am_bind_ok hm
  obtain ⟨ctors, σc', hC, hm⟩ := am_bind_ok hm
  obtain ⟨hs', σd', hD, hm⟩ := am_bind_ok hm
  obtain ⟨he, rfl⟩ := am_pure_ok hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rw [List.take_of_length_le (by simp)] at hD
  unfold nestFrameF2
  refine am_bind_intro hA ?_
  refine am_bind_intro hB ?_
  refine am_bind_intro hC ?_
  refine am_bind_intro hD ?_
  refine am_bind_intro hc ?_
  dsimp only
  by_cases hb : x.a.ctx.bound = true
  · rw [if_pos hb] at hs ⊢
    refine am_bind_intro hs ?_
    rfl
  · rw [if_neg hb] at hs ⊢
    obtain ⟨-, rfl⟩ := am_pure_ok hs
    rfl

theorem ncs_meets80 {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {nd f : Nat} {e : Int64} (h : (ncsCf T EL nd f).Meets 0 e) :
    (ibKWC T (ncsSig nd) (fun x : NCsA => NsCells x.C x.ns ∗ memRegion x.O (16 * x.cs.length))
      (fun x fe => @nestCtorsF2 RState T.I x.mode fe x.ctx x.fr.root x.fr.fuel x.prog x.fr.hi x.fr.us x.fr.ds
        x.fr.names x.fr.holes x.cs x.ns [])
      (fun a => (nestW T (fun y : NCsA => y.ns) a ∧ ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL a.a.lk a.x) ∧
        (a.a.fr.root = false ∧ a.a.fr.fuel ≤ f))).Meets 0 e :=
  fun x R ra t hcall hargs hacc hstk => h x R ra t hcall ⟨⟨hargs.1, hargs.2.1⟩, hargs.2.2⟩ hacc hstk

variable (nd f : Nat)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 40000 in
/-- **The fvar loop and the tail** (69 instructions): `st_mk_fvar` per group entry into the holes list; then the
FRAME record with its inline FVMAP, `ib_nest_ctors`, the `NC_BOUND` test with `ib_nest_frame_sorts`, and the
return. -/
theorem r_holes80_of {k : Nat} (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hk : XInfixAt fnIbNestFrame k)
    (hc : c + 240 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfv : (ConLecheX86.F2.Prove.F11.Leaf.mkFVarIK T c).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hcs : (ncsCf T EL c f).Meets 0 (Kraken.Labels.label! "ib_nest_ctors"))
    (hfs : ∀ mode, (frameSortsKC T mode c).Meets 0 (Kraken.Labels.label! "ib_nest_frame_sorts"))
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (fvs : List Handle) (nhs : List NestHole) (cs : List (CValH × Nat)) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t)
      (.holes i σj xj φj rtj w fvs nhs cs) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hrbx, hrbp, hr13⟩,
    ⟨hS, hB, hal16, hneed, harea, hlimt, hlim, hφt, hka0, hracc, hnsacc, hnsr, hhi, hlive, hwf, hdsl, hlvl, hgname, hsz6,
      hFv, hSort, hrb, hfuel, hfu64, hgn, hlvd⟩,
    hwl, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, hile, hfvl, hr12, hnhl, hmodel, hw8, hw0, hw1, hw2, hw3,
    hw4, hsize, hw5, hw7lo, hw7hi, hR1a, hR1b, hfvL, hcty, henv⟩ := hpre
  refine ConLecheX86.F2.Prove.F11.Leaf.CloseTele.wpS_ent
    (P' := GrpRO x.a.G x.a.grp ∗ HolesRest T EL x R ra t s.regs.rbp.toBitVec xj φj rtj w fvs nhs cs
      s.regs.rsp.toBitVec) ?_ ?_
  · simp only [HolesRest]
    xent
  unfold GrpRO
  rw [sepExists_sepConj]
  refine wpS_sepEx80 fun gw => ?_
  rw [sepConj_assoc]
  refine wpS_pureL80 fun hgw => ?_
  have hslack : cStackSlack = 1048576 := rfl
  have h240 : x.lo.toNat + 240 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 240 t.regs.rsp.toBitVec := harea.guard h240
  have hbt : s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 240 + 8#64 := by
    rw [hrbp]; bv_omega
  have hbr : RdOK s.regs.rbp.toBitVec 232 := by rw [hbt]; exact hsr.sub 8 232 (by omega)
  have hbw : WrOK s.regs.rbp.toBitVec 232 := by rw [hbt]; exact hsw.sub 8 232 (by omega)
  have hGzero : (x.a.G - x.a.G).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have hGr : RdOK (w.getD 3 0#64) 8 := by rw [hw3]; exact hgw.2.2.1.within (by omega)
  rw [show (x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) = (w.getD 3 0#64 ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length)
    by rw [hw3]]
  have hrl : rtj.toNat ≤ x.rl.toNat := hroom.le2
  have hrtl := rtj.isLt
  have hsub : (t.regs.rsp.toBitVec - 232#64).toNat = t.regs.rsp.toBitVec.toNat - 232 := by
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 232 := by rw [hsp, hsub]
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 240) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 240 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega]
      at this
  simp only [HolesRest, FrameF]
  xrun hk
  case ht.h =>
    rename_i hnlt
    have hgl : gw.length = x.a.grp.length := hgw.1
    have hg64 := hgw.2.2.2
    have hieq : i = x.a.grp.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hnlt
      omega
    subst hieq
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, rfl⟩ :
        ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 : BitVec 64, w = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
      match w, hwl with
      | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rfl⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hw0 hw1 hw2 hw3 hw4 hw5 hw8 hw7lo hw7hi hR1a hR1b hGr ⊢
    simp only [CtsROL, sepConj_assoc,
      sepConj_pure_left_comm _ (cs.length < 2 ^ 64 ∧ RdOK w6 8 ∧ 24 * cs.length + 8 < 2 ^ 64)]
    refine wpS_pureL80 fun ⟨hcs64, hcsr, hcs24⟩ => ?_
    xrun hk
    have harea8 : x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
    have hracc' : IbRoomAcc x.S rtj x.rl := by
      refine ⟨hracc.1, hracc.2.1, hracc.2.2.1, ?_⟩
      have h0 := hracc.2.2.2.sub (rtj.toNat - x.rt.toNat) (x.rl.toNat - rtj.toNat) (by omega)
      have e : x.rt + BitVec.ofNat 64 (rtj.toNat - x.rt.toNat) = rtj := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rwa [e] at h0
    refine X86WP.wpS_callHe (x := (⟨x.rb, rtj, x.rl⟩ : AllocArgs)) (F := ?F1) ?htgt hal (by omega) ?hmem
      ?hal0 hdf hroom ?hret ?hend ?hacc ?hstk
    case htgt => xtgt
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8)
      exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)
    case hmem =>
      simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, BitVec.sub_zero,
        memRegion_zero, emp_sepConj]
      rw [h14, hS, memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := 8) harea8]
      xent
    case hal0 =>
      show s.regs.rsp.toBitVec.toNat % 16 = 0
      omega
    case hacc =>
      simpa only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14, hS] using hracc'
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hends ?_ ?_ ?_,
        ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
      · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using h14
      · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using h15
      · simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hkept
    case hret =>
      intro s' hres
      obtain ⟨hrax, hrdi⟩ := hres
      simp only [ibAllocC, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        BitVec.sub_zero, memRegion_zero, emp_sepConj] at hrax hrdi ⊢
      rw [pure_mid_eq]
      refine wpS_pureL80 fun hrl1 => ?_
      obtain ⟨hreq, hrax'⟩ := hrl1
      have h16 : (BitVec.ofNat 64 cs.length * 16#64).toNat = 16 * cs.length := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hr16 : round8 (16 * cs.length) = 16 * cs.length := by unfold round8; omega
      rw [h16] at hreq
      simp only [h16, hr16, show s.regs.r14.toBitVec = x.S by rw [h14, hS]]
      refine wpS_front80 (A := memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat))
        (by rw [memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := 8) harea8]; xent) ?_
      refine wpS_front80 (A := memRegion (s.regs.rbp.toBitVec + 72#64) 128) (by xent) ?_
      refine wpS_wordsK (k := 16) rfl (by decide) fun fw hfw => ?_
      obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, rfl⟩ :
          ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : BitVec 64,
            fw = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15] := by
        match fw, hfw with
        | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
          exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩
      refine wpS_dupRO80 (A := KeyPRO x.a.K x.a.key x.a.nPc) (roPlain_KeyPRO _ _ _) (by xent) ?_
      refine wpS_openEx80 fun kw hkw => ?_
      obtain ⟨k0, k1, k2, rfl⟩ : ∃ a b c : BitVec 64, kw = [a, b, c] := by
        match kw, hkw.1.1 with
        | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      have hKr : RdOK s.regs.r13.toBitVec 24 := by rw [hr13]; exact hkw.1.2.2.2.2
      have hK4 : RdOK (s.regs.r13.toBitVec + 4#64) 4 := hKr.sub 4 4 (by omega)
      have hK8 : RdOK (s.regs.r13.toBitVec + 8#64) 8 := hKr.sub 8 8 (by omega)
      have hK16 : RdOK (s.regs.r13.toBitVec + 16#64) 4 := hKr.sub 16 4 (by omega)
      rw [← hr13]
      simp only [pointsToWords64_cons, pointsToWords64_nil, pointsToWords64RO_cons, pointsToWords64RO_nil,
        sepConj_emp, List.getD_cons_zero, List.getD_cons_succ]
      xrun hk
      subst hw0 hw1 hw2 hw3 hw4
      have hwfj : σj.store.WF := hrep.1.wf
      have hwfj2 : σj.store.WF2 := hrep.1.wf2
      have hrl64 := x.rl.isLt
      have hw7l := w7.isLt
      have hr8g := round8_ge80 (4 * x.a.grp.length)
      have hfv32 : ∀ v ∈ fvs, v < 2 ^ 32 := fun v hv => (hfvL v hv).lt32 hwfj
      have hfvm : (fvs.map (BitVec.ofNat 32)).map BitVec.toNat = fvs := by
        rw [List.map_map]
        refine Eq.trans (List.map_congr_left (g := id) fun v hv => ?_) (List.map_id fvs)
        simp only [Function.comp_apply, BitVec.toNat_ofNat, id_eq]
        exact Nat.mod_eq_of_lt (hfv32 v hv)
      have hw7r : RdOK w7 (4 * fvs.length) := by
        have h0 := hracc.2.2.2.sub (w7.toNat - x.rt.toNat) (4 * fvs.length) (by omega)
        have e : x.rt + BitVec.ofNat 64 (w7.toNat - x.rt.toNat) = w7 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [e] at h0
        exact RdOK.of_wr h0
      simp only [HolesOut]
      refine wpS_freeze80 (ConLecheX86.Prove.F11.lends_words32 w7 (fvs.map (BitVec.ofNat 32))) (by xent) ?_
      refine wpS_rw80 (by xent)
        (hs_close80 (L := w7) (hs := fvs) ⟨hfvm, by simpa only [List.length_map] using hw7r⟩) ?_
      refine wpS_dupRO80 (A := HsRO w7 fvs) (roPlain_HsRO _ _) (by xent) ?_
      refine wpS_dupRO80 (A := HsRO w7 fvs) (roPlain_HsRO _ _) (by xent) ?_
      refine wpS_dupRO80 (A := HsRO k1 x.a.key.ds) (roPlain_HsRO _ _) (by xent) ?_
      refine wpS_dupRO80 (A := CsRO (w6 + 8#64) cs (LpsEnv (EL.img x.x.env))) (roPlain_CsRO80 _ _ _) (by xent) ?_
      refine wpS_dupRO80 (A := NctxFix x.a.C x.a.ctx x.a.nh) (roPlain_NctxFix _ _ _) (by xent) ?_
      refine wpS_openEx80 fun cw hcw => ?_
      obtain ⟨hcl, hc0, hc1, -, -, -, -, -, -, -, hc8, -, hcr⟩ := hcw
      rw [hrbx]
      have hfrd : RdOK (s.regs.rbp.toBitVec + 72#64) 128 := hbr.sub 72 128 (by omega)
      have hlv32 : x.a.key.lvls < 2 ^ 32 := by rw [← hkw.1.2.2.1]; exact BitVec.isLt _
      have hds32 : x.a.key.ds.length < 2 ^ 32 := by rw [← hkw.1.2.2.2.1]; exact BitVec.isLt _
      have hfhi : (BitVec.ofNat 64 x.a.grp.length + BitVec.ofNat 64 x.a.hi).toNat = x.a.hi + x.a.grp.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      have hfus : (BitVec.setWidth 64 (BitVec.setWidth 32 (k0 >>> 32))).toNat = x.a.key.lvls := by
        rw [NestN.Root.zx32_toNat]; exact hkw.1.2.2.1
      have hfds : (BitVec.setWidth 64 (BitVec.setWidth 32 k2)).toNat = x.a.key.ds.length := by
        rw [NestN.Root.zx32_toNat]; exact hkw.1.2.2.2.1
      have hfnn : (BitVec.ofNat 64 x.a.grp.length).toNat = (x.a.grp.map (·.1)).length := by
        rw [BitVec.toNat_ofNat, List.length_map]; omega
      have hfhl : fvs.length = (x.a.grp.map (·.1)).length := by rw [List.length_map]; exact hfvl
      have hffu : (BitVec.ofNat 64 x.a.fuel).toNat = x.a.fuel := by rw [BitVec.toNat_ofNat]; omega
      refine wpS_rw80 (by xent) (frame_mk80 s.regs.rbp.toBitVec x.a.C w5
        (BitVec.ofNat 64 x.a.grp.length + BitVec.ofNat 64 x.a.hi) (BitVec.setWidth 64 (BitVec.setWidth 32 (k0 >>> 32)))
        k1 (BitVec.setWidth 64 (BitVec.setWidth 32 k2)) x.rt (BitVec.ofNat 64 x.a.grp.length) w7
        (BitVec.ofNat 64 x.a.fuel)
        ⟨x.a.hi + x.a.grp.length, x.a.key.lvls, x.a.key.ds, x.a.grp.map (·.1), fvs, x.a.fuel, false⟩
        hfhi hfus hfds hfnn hfhl hffu rfl hfrd) ?_
      have hrt16 : (rtj + BitVec.ofNat 64 (16 * cs.length)).toNat = rtj.toNat + 16 * cs.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      refine wpS_callKWC T (F := ?F3) (by xtgt) (ncs_meets80 T hcs)
        (⟨x.S, x.B, x.fe, xj, σj, φj, x.lo, x.lim, x.rb, rtj + BitVec.ofNat 64 (16 * cs.length), x.rl,
          ⟨x.a.mode, s.regs.rbp.toBitVec + 72#64,
            ⟨x.a.hi + x.a.grp.length, x.a.key.lvls, x.a.key.ds, x.a.grp.map (·.1), fvs, x.a.fuel, false⟩,
            x.a.C, x.a.ctx, x.a.nh, w5, x.a.prog ++ nhs, w6 + 8#64, cs, rtj, x.a.ns, .env (EL.img x.x.env)⟩⟩ :
          IArgs T NCsA)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret
        ?hend
      case hmem =>
        delta IAt ncsSig
        dsimp only
        simp only [CsLk, ← lpsEnv_f2_rec]
        xent
      case h14 => show s.regs.r14.toBitVec = x.S; rw [h14, hS]
      case h15 => show s.regs.r15.toBitVec = x.B; rw [h15, hB]
      case hregs =>
        refine ⟨rfl, rfl, ?_, hrax', hcs24, by simp only [List.length_map]; omega, hlv32, hds32,
          fun d hd => (hdsl d hd).ext hext, ?_, ?_, hcty, ?_, ?_, hSort.ext hext,
          by show x.a.hi + x.a.grp.length < 2 ^ 63; omega⟩
        · show (BitVec.ofNat 64 cs.length).toNat = cs.length
          rw [BitVec.toNat_ofNat]; omega
        · exact fv_holeImg80 hwfj2 (Replace.FvMapOK.mono hext hFv) (nhs_keys80 T hmodel)
            (fun g hg => ConLecheX86.Link.isSome_decodeN_ext hext (hgn g hg))
            (ConLecheX86.Link.isSome_decodeLs_ext hext hlvd) (fun d hd => (hdsl d hd).ext hext)
        · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlvl
          show (σj.store.viewLs? x.a.key.lvls).isSome
          rw [hext.viewLs? hv]; rfl
        · intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact dec_of_live80 hwfj2 ((hdsl y hy).ext hext)
          · exact dec_of_live80 hwfj2 (hfvL y hy)
        · have h1 := (hi32 cw 0).isLt
          have h2 := (lo32 cw 0).isLt
          rw [hc1] at h1
          rw [hc0] at h2
          show x.a.ctx.nP + x.a.ctx.names.length + (x.a.prog ++ nhs).length < 2 ^ 64
          rw [List.length_append, hnhl]; omega
      case hrep => exact hrep
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hroom =>
        show IbRoomOK x.rb (rtj + BitVec.ofNat 64 (16 * cs.length)) x.rl
        have hq1 := hroom.le1
        have hq2 := hroom.le2
        have hq3 := hroom.al_top
        exact ⟨by rw [hrt16]; omega, by rw [hrt16]; omega, by rw [hrt16]; omega, hroom.al_lim⟩
      case hw =>
        refine ⟨⟨⟨hrb, ?_⟩, ?_⟩, rfl, hfuel⟩
        · exact hnsr.mono (by rw [hrt16]; omega)
        · show EL.img xj.env = EL.img x.x.env
          rw [henv]
      case hacc => exact hka
      case hracc =>
        refine ⟨hracc.1, hracc.2.1, hracc.2.2.1, ?_⟩
        have h0 := hracc.2.2.2.sub (rtj.toNat + 16 * cs.length - x.rt.toNat)
          (x.rl.toNat - (rtj.toNat + 16 * cs.length)) (by omega)
        have e : x.rt + BitVec.ofNat 64 (rtj.toNat + 16 * cs.length - x.rt.toNat) =
            rtj + BitVec.ofNat 64 (16 * cs.length) := by
          apply BitVec.eq_of_toNat_eq
          rw [hrt16]
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [e] at h0
        show WrOK (rtj + BitVec.ofNat 64 (16 * cs.length)) (x.rl.toNat - (rtj + BitVec.ofNat 64 (16 * cs.length)).toNat)
        rw [hrt16]
        exact h0
      case hxacc =>
        refine ⟨hnsacc, ?_, trivial⟩
        have h0 := hracc'.2.2.2.sub 0 (16 * cs.length) (by omega)
        rwa [show rtj + BitVec.ofNat 64 0 = rtj from BitVec.add_zero rtj] at h0
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s3 hg' hm'
        refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ ?_, ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · first | exact hkept | simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hkept
      case hret =>
        intro s3 v σ' x' φ' rt' hM hres' hrep' hgeo' hka' hext' hφ' hext'_pk hrt' hroom' henv'
        obtain ⟨o, ns'⟩ := v
        dsimp only at hM hres' hrep' hgeo' hka' hext' hφ' hext'_pk hrt' hroom' henv'
        simp only [IAt, ncsSig, nsOutR, CsLk]
        refine wpS_front80 (A := ⌜NsRoomOK ns' rt'⌝) (by xent) ?_
        refine wpS_pureL80 fun hnsr' => ?_
        have hol : o.length = cs.length := @nestCtors_length80 RState T.I _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM
        have h4 : rtj.toNat + 16 * cs.length ≤ rt'.toNat := by have := hrt'; rw [hrt16] at this; exact this
        refine wpS_rw80 (by xent) (span_lo47 (prog := x.a.prog ++ nhs) hR1a
          (by rw [List.length_append, hnhl]) hR1b hfvl hw7hi) ?_
        rw [← hrbx]
        rw [← hrbx] at hcr
        have hsb : s.regs.rsp.toBitVec = s.regs.rbp.toBitVec := by rw [hsp, hrbp]
        have htb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 232#64 := by rw [hrbp]; bv_omega
        have hc64 : RdOK (s.regs.rbx.toBitVec + 64#64) 8 := hcr.sub 64 8 (by omega)
        have hra : RdOK (s.regs.rbp.toBitVec + 232#64) 8 := by
          have h0 := hsr.sub 240 8 (by omega)
          rwa [show t.regs.rsp.toBitVec - 240#64 + BitVec.ofNat 64 240 = s.regs.rbp.toBitVec + 232#64 by
            rw [hrbp]; bv_omega] at h0
        cases hbd : x.a.ctx.bound
        ·
          rw [hbd] at hc8
          simp only [Bool.false_eq_true, if_false, ite_false] at hc8
          refine wpS_rw80 (by xent) (span_hi47 hrt hol h4) ?_
          try rw [← hrbx]
          refine wpS_rw80 (by xent) (frame_back47 s.regs.rbp.toBitVec (BitVec.ofNat 64 x.a.fuel) x.a.P
            (BitVec.ofNat 64 x.a.hi) x.a.G x.rt w5 w6 w7 s'.regs.rax.toBitVec s.regs.rbx.toBitVec w5 ⟨x.a.hi + x.a.grp.length, x.a.key.lvls, x.a.key.ds, x.a.grp.map (·.1), fvs, x.a.fuel, false⟩) ?_
          refine wpS_rw80 (by xent) (grp_close47 hgw) ?_
          xrun hk
          all_goals first
            | exact hcr.sub 64 8 (by omega)
            | exact hc64
            | exact hra
            | skip
          xend
          try rw [hrbx] at hm
          try rw [hr13] at hm
          try rw [hsb] at hm
          rw [nfCf, restrict_outcome]
          refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret (T := T) ns' σ' x' φ' rt' ?_ ?_ ⟨rfl, rfl, rfl, rfl, h14, h15⟩
            (by first | exact hkept | assumption)
            ⟨?_, trivial, hrep', ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo hgeo', hka', ?_, Nat.le_trans hφ' hφ,
              ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk, ?_, hroom'⟩ (henv'.trans henv) ?_
          · show s.regs.rbp.toBitVec + 240#64 = t.regs.rsp.toBitVec + 8#64
            rw [htb]; bv_omega
          · first | exact hdf | rfl | assumption
          · exact frame_model80 T hmodel hM (by first | (simp only [hbd, Bool.false_eq_true, ↓reduceIte]; rfl) | (rw [hbd]; rfl))
          · exact ⟨fun h e he => hext'.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext'.top,
              hext'.cap.trans hext.cap⟩
          · have := hrt'; rw [hrt16] at this; omega
          · simp only [nfSig, nsOutR, sep_pure_of47 hnsr']
            rw [htb]
            exact ret_mem_b232 (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
              (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (by rw [← htb]; omega)
              (ret_drop47 (SepProp.Satisfies.mono (by xent) hm))
        ·
          rw [hbd] at hc8
          simp only [ite_true] at hc8
          try rw [← hrbx]
          xrun hk
          all_goals first
            | exact hcr.sub 64 8 (by omega)
            | exact hc64
            | (rename_i hz; rw [hc8] at hz; exact absurd hz (by decide))
            | skip
          refine wpS_front80 (A := FrameCells (s.regs.rbp.toBitVec + 72#64) s.regs.rbx.toBitVec w5 ⟨x.a.hi + x.a.grp.length, x.a.key.lvls, x.a.key.ds, x.a.grp.map (·.1), fvs, x.a.fuel, false⟩) (by xent) ?_
          unfold FrameCells
          refine wpS_openEx80 fun fw hfw => ?_
          have hfw' := hfw
          obtain ⟨hfl, -, -, hf2, -, -, -, -, -, -, hfrd⟩ := hfw'
          have hf88 : RdOK (s.regs.rbp.toBitVec + 88#64) 8 := hbr.sub 88 8 (by omega)
          xrun hk
          all_goals first
            | exact hf88
            | exact hfrd.sub 16 8 (by omega)
            | skip
          have hcl := frame_close47 (F := s.regs.rbp.toBitVec + 72#64) (C := s.regs.rbx.toBitVec) (P := w5)
            (fr := ⟨x.a.hi + x.a.grp.length, x.a.key.lvls, x.a.key.ds, x.a.grp.map (·.1), fvs, x.a.fuel, false⟩)
            (M := s.regs.rbp.toBitVec + 160#64) (by bv_omega) hfw
          dsimp only at hcl
          refine wpS_rw80 (by xent) hcl ?_
          try rw [hrbx]
          refine wpS_rw80 (by xent) (cts_close47 (LpsEnv (EL.img x.x.env)) ⟨hcs64, hcsr, hcs24⟩) ?_
          have hext2 : x.σ.store.Ext σ'.store :=
            ⟨fun h e he => hext'.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext'.top,
              hext'.cap.trans hext.cap⟩
          have hrtq : x.rt.toNat ≤ rt'.toNat := by have := hrt'; rw [hrt16] at this; omega
          refine F2.Prove.F11.wpS_callIE _ (F := ?F6) (by xtgt) (hfs x.a.mode)
            (⟨x.S, x.B, x.fe, x', σ', φ', x.lo, x.lim, x.rb, rt', x.rl,
              ⟨x.a.C, x.a.ctx, x.a.nh, x.a.hi + x.a.grp.length, w6, cs, rtj, o⟩⟩ : IArgs T FS)
            ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
            ?hret ?hend
          case hmem =>
            delta IAt fsSig
            dsimp only
            xent
          case h14 => show s.regs.r14.toBitVec = x.S; rw [h14, hS]
          case h15 => show s.regs.r15.toBitVec = x.B; rw [h15, hB]
          case hregs =>
            refine ⟨?_, ?_, (by
              show x.a.hi + x.a.grp.length < 2 ^ 59
              have h1 := rtj.isLt
              have h2 := round8_ge80 (4 * x.a.grp.length)
              omega), ?_, ?_, hol, hcs24, hSort.ext hext2, hres'⟩
            · first | exact hrbx | (show s.regs.rbx.toBitVec = x.a.C; exact hrbx)
            · first | exact hf2 | (show (fw.getD 2 0#64).toNat = x.a.hi + x.a.grp.length; exact hf2)
            · first | rfl | (show w6 = w6; rfl)
            · first | exact hrax' | rfl | (show s'.regs.rax.toBitVec = rtj; exact hrax')
          case hxargs => trivial
          case hrep => exact hrep'
          case htop => exact Nat.le_trans hφ' (Nat.le_trans hφ hφt)
          case hlo => exact hlim
          case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
          case hroom => exact hroom'
          case hacc => exact hka'
          case hracc =>
            have hq2 := hroom'.le2
            have hrl := x.rl.isLt
            have hrt'l := rt'.isLt
            refine ⟨hracc.1, hracc.2.1, hracc.2.2.1, ?_⟩
            have h0 := hracc.2.2.2.sub (rt'.toNat - x.rt.toNat) (x.rl.toNat - rt'.toNat) (by omega)
            have e : x.rt + BitVec.ofNat 64 (rt'.toNat - x.rt.toNat) = rt' := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega
            rwa [e] at h0
          case hxacc =>
            show RdOK rtj (16 * o.length)
            have h0 := hracc'.2.2.2.sub 0 (16 * cs.length) (by omega)
            rw [show rtj + BitVec.ofNat 64 0 = rtj from BitVec.add_zero rtj] at h0
            rw [hol]
            exact RdOK.of_wr h0
          case harea => exact harea'
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s5 hg' hm'
            refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ ?_, ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · first | exact hkept | simpa only [callEntry, Reg64s.get64, Reg64s.set64] using hkept
          case hret =>
            intro s5 v5 σ5 x5 φ5 rt5 hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt5 hroom5 henv5
            cases v5
            simp only [IAt, fsSig]
            refine wpS_rw80 (by xent) (span_hi47 hrt hol h4) ?_
            refine wpS_rw80 (by xent) (span_fs47 hrtq hrt5) ?_
            have hext5' : x.σ.store.Ext σ5.store :=
              ⟨fun h e he => hext5.nodes h e (hext2.nodes h e he), Nat.le_trans hext2.top hext5.top,
                hext5.cap.trans hext2.cap⟩
            try rw [← hrbx]
            refine wpS_rw80 (by xent) (frame_back47 s.regs.rbp.toBitVec (BitVec.ofNat 64 x.a.fuel) x.a.P
              (BitVec.ofNat 64 x.a.hi) x.a.G x.rt w5 w6 w7 s'.regs.rax.toBitVec s.regs.rbx.toBitVec w5 ⟨x.a.hi + x.a.grp.length, x.a.key.lvls, x.a.key.ds, x.a.grp.map (·.1), fvs, x.a.fuel, false⟩) ?_
            refine wpS_rw80 (by xent) (grp_close47 hgw) ?_
            xrun hk
            all_goals first
              | exact hra
              | skip
            xend
            try rw [hrbx] at hm
            try rw [hr13] at hm
            try rw [hsb] at hm
            rw [nfCf, restrict_outcome]
            refine ConLecheX86.F2.Prove.F11.ibKWC.out_ret (T := T) ns' σ5 x5 φ5 rt5 ?_ ?_ ⟨rfl, rfl, rfl, rfl, h14, h15⟩
              (by first | exact hkept | assumption)
              ⟨?_, trivial, hrep5, ConLecheX86.F2.Prove.F11.IGeom.trans _ (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo hgeo') hgeo5, hka5, ?_, Nat.le_trans hφ5 (Nat.le_trans hφ' hφ),
                ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext5 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk) hext5_pk, ?_, hroom5⟩ (henv5.trans (henv'.trans henv)) ?_
            · show s.regs.rbp.toBitVec + 240#64 = t.regs.rsp.toBitVec + 8#64
              rw [htb]; bv_omega
            · first | exact hdf | rfl | assumption
            · exact frame_model80 T hmodel hM (by first | (simp only [hbd, ↓reduceIte]; exact hM5) | (rw [hbd]; exact hM5))
            · exact hext5'
            · exact Nat.le_trans hrtq hrt5
            · simp only [nfSig, nsOutR, sep_pure_of47 (hnsr'.mono hrt5)]
              rw [htb]
              exact ret_mem_b232 (ra := ra.toBitVec) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
                (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (by rw [← htb]; omega)
                (ret_drop47 (SepProp.Satisfies.mono (by xent) hm))
  rename_i hult
  have hgl : gw.length = x.a.grp.length := hgw.1
  have hg64 := hgw.2.2.2
  have hilt : i < x.a.grp.length := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hult
    omega
  have hE : x.a.G + 8#64 + BitVec.ofNat 64 (8 * i) = w.getD 8 0#64 := hw8.symm
  rw [WordList.wordsRO_cell (x.a.G + 8#64) gw i (by omega), hE]
  have hEr : RdOK (w.getD 8 0#64) 8 := by
    have h0 := hgw.2.2.1.sub (8 + 8 * i) 8 (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, hE] at h0
  have hEr4 : RdOK (w.getD 8 0#64 + 4#64) 4 := hEr.sub 4 4 (by omega)
  have hr8 := round8_ge80 (4 * x.a.grp.length)
  have hr8b : round8 (4 * x.a.grp.length) ≤ 2 ^ 64 := by unfold round8; omega
  simp only [HolesOut, hfvl]
  rw [region_take4' (w.getD 7 0#64) i (round8 (4 * x.a.grp.length)) (by omega) hr8b]
  have hr12e : s.regs.r12.toBitVec = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq; rw [hr12, BitVec.toNat_ofNat]; omega
  have hea : w.getD 7 0#64 + BitVec.ofNat 64 (4 * i) = w.getD 7 0#64 + s.regs.r12.toBitVec * 4#64 := by
    rw [hr12e]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  rw [hea]
  have hwH : WrOK (w.getD 7 0#64 + s.regs.r12.toBitVec * 4#64) 4 := by
    rw [← hea]
    have h0 := hracc.2.2.2.sub ((w.getD 7 0#64).toNat - x.rt.toNat + 4 * i) 4 (by omega)
    have e : x.rt + BitVec.ofNat 64 ((w.getD 7 0#64).toNat - x.rt.toNat + 4 * i) =
        w.getD 7 0#64 + BitVec.ofNat 64 (4 * i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rwa [e] at h0
  have hgi : (x.a.grp[i]) ∈ x.a.grp := List.getElem_mem hilt
  have hty := (hgw.2.1 i hilt).2
  xrun hk
  xcallK hfv with (⟨x.S, x.B, x.fe, xj, σj, φj, false, x.lo, x.lim,
      (⟨x.a.hi + i, (x.a.grp[i]).2⟩ : ConLecheX86.Prove.F7.NH)⟩ : KArgs T.V ConLecheX86.Prove.F7.NH)
    (frame := F2)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, (hlive _ hgi).ext hext⟩
    · show (s.regs.r12.toBitVec + w.getD 2 0#64).toNat = x.a.hi + i
      rw [BitVec.toNat_add, hw2, hr12, BitVec.toNat_ofNat]
      omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (gw.getD i 0#64 >>> 32))).toNat = (x.a.grp[i]).2
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hty
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show x.lo.toNat + c + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ ?_, ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)⟩))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact hkept
  case hret =>
    intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    dsimp only at hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
    obtain ⟨hr2, hl2⟩ : s2.regs.rax.toBitVec.toNat = v2 ∧ LiveE σ2.store v2 := hres2
    have hv32 : @LT.lt Nat _ v2 (2 ^ 32) := hl2.lt32 hrep2.1.wf
    have hcell : BitVec.ofNat 32 v2 = BitVec.setWidth 32 s2.regs.rax.toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, hr2]
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xrun hk
    xcut (.holes (i + 1) σ2 x2 φ2 rtj (w.set 8 (x.a.G + 8#64 + BitVec.ofNat 64 (8 * i) + 8#64))
      (fvs ++ [v2]) nhs cs)
    · refine ⟨⟨hsp, rfl, hkept, h14, h15, hrbx, hrbp, hr13⟩,
        ⟨hS, hB, hal16, hneed, harea, hlimt, hlim, hφt, hka0, hracc, hnsacc, hnsr, hhi, hlive, hwf, hdsl, hlvl, hgname, hsz6,
          hFv, hSort, hrb, hfuel, hfu64, hgn, hlvd⟩,
        by simpa using hwl,
        ⟨hrep2, IGeom.trans80 T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo2, hext.trans hext2,
          by omega, ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk, hrt, hroom⟩,
        by omega, by simp [hfvl], ?_, hnhl, holesModel_step T hilt hmodel hM2, ?_, ?_, ?_, ?_, ?_, ?_, hsize, ?_, ?_, ?_,
        ?_, ?_, holes_facts_step ⟨hfvL, hcty, henv⟩ hext2 hl2 hgeo2⟩
      · show (s.regs.r12.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; omega
      · rw [getD_set_eq80 w 8 _ (by omega)]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [getD_set_ne80 w 8 0 _ (by decide)]; exact hw0
      · rw [getD_set_ne80 w 8 1 _ (by decide)]; exact hw1
      · rw [getD_set_ne80 w 8 2 _ (by decide)]; exact hw2
      · rw [getD_set_ne80 w 8 3 _ (by decide)]; exact hw3
      · rw [getD_set_ne80 w 8 4 _ (by decide)]; exact hw4
      · rw [getD_set_ne80 w 8 5 _ (by decide)]; exact hw5
      · rw [getD_set_ne80 w 8 7 _ (by decide)]; exact hw7lo
      · rw [getD_set_ne80 w 8 7 _ (by decide)]; exact hw7hi
      · rw [getD_set_ne80 w 8 5 _ (by decide)]; exact hR1a
      · rw [getD_set_ne80 w 8 5 _ (by decide), getD_set_ne80 w 8 7 _ (by decide)]; exact hR1b
    · rw [← hea, ← hcell, ← hE, ← WordList.wordsRO_cell (x.a.G + 8#64) gw i (by omega), hw3] at hm
      refine Satisfies.mono (?_ : GrpRO x.a.G x.a.grp ∗ HolesRest T EL x R ra t s.regs.rbp.toBitVec x2 φ2 rtj
        (w.set 8 (x.a.G + 8#64 + BitVec.ofNat 64 (8 * i) + 8#64)) (fvs ++ [v2]) nhs cs s.regs.rsp.toBitVec ⊢ _) ?_
      · simp only [HolesRest, XC]
        xent
      refine Satisfies.mono (sepConj_mono_left (ConLecheX86.F2.Prove.F11.Nest.Frame.grpRO_close hgw)) ?_
      simp only [HolesRest, FrameF, HolesOut, getD_set_ne80 w 8 5 _ (by decide : (5 : Nat) ≠ 8),
        getD_set_ne80 w 8 6 _ (by decide : (6 : Nat) ≠ 8), getD_set_ne80 w 8 7 _ (by decide : (7 : Nat) ≠ 8),
        List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons, List.length_nil,
        hfvl, WordList.words32_append, List.length_map, X86WP.Heap.pointsToWords32_cons,
        X86WP.Heap.pointsToWords32_nil, sepConj_emp]
      xsep hm
    · show x.a.grp.length - (i + 1) < x.a.grp.length - i
      omega

end Regions

end ConLecheX86.F2.Prove.F11.Nest.Frame

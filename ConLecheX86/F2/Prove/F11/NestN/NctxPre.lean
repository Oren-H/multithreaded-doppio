import ConLecheX86.F2.Prove.F11.NestN.NctxJoin
import ConLecheX86.F2.Prove.F11.NestN.NctxRegion
import ConLecheX86.F2.Prove.F11.NestN.NctxModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.NestN.NctxRes158
import ConLecheX86.F2.Prove.F11.NestN.NctxCloseOut258
import ConLecheX86.F2.Prove.F11.NestN.NctxHolesLive179
import ConLecheX86.Prove.F11.RoomTile
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Compose.Bridge.B14
import X86WP.Loop.Tactic

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive ShapeHdr MsIn AlA FlA shMembers shCtors)
open ConLecheX86.F2.Prove.F11.G2 (allocIC flagsAtG)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)
open ConLecheX86.F2.Prove.F11.NestN.NctxCode (code b0 b1 b2)

variable [XHost]

set_option maxRecDepth 20000

/-! ## Small shared pieces -/

omit [XHost] in
/-- At a give-up the handed memory is any heap beside the caller's frame, used after
`simp only [← SepProp.sepConj_assoc]` has made the frame the one right-hand factor. -/
theorem give_mem {m : DataMem} {P R : SepProp} (hm : m ⊨ P ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

omit [XHost] in
/-- One factor next to `anyHeap` absorbed into it. -/
theorem abs1 {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact give_mem hm

/-- `xabs h`: `h` is the callee's give-up memory `anyHeap ∗ F`, the goal `anyHeap ∗ R` with `R` the last
factor of `F`; absorb as many factors as it takes. -/
syntax "xabs " ident : tactic
macro_rules
  | `(tactic| xabs $h) =>
    `(tactic| first
      | exact $h
      | exact abs1 $h
      | exact abs1 (abs1 $h)
      | exact abs1 (abs1 (abs1 $h))
      | exact abs1 (abs1 (abs1 (abs1 $h)))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 $h))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h)))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h))))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h)))))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h))))))))
      | exact abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 (abs1 $h))))))))))

/-- A pure factor at the head of the assertion is a fact the rest of the block may use (the assertion is
unsatisfiable without it, so nothing is lost). -/
theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {φ : Prop} {P : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P))) :
    wpS p Q E s (SepProp.Satisfies (⌜φ⌝ ∗ P)) := by
  intro m hm
  refine h ?_ m hm
  obtain ⟨h0, hh, _⟩ := hm
  rw [pure_sepConj] at hh
  exact hh.1

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P')
    (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- An existential at the head of the assertion is opened. -/
theorem wpS_ex {α : Sort _} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (P x))) :
    wpS p Q E s (SepProp.Satisfies (∃∗ x, P x)) := by
  intro m hm
  obtain ⟨h0, ⟨x, hx⟩, hk⟩ := hm
  exact h x m ⟨h0, hx, hk⟩

/-- The NAMES array of a record at `X`. -/
abbrev aNm (X : BitVec 64) : BitVec 64 := X + BitVec.ofNat 64 128

/-- The NIDXS array. -/
abbrev aIx (X : BitVec 64) (n : Nat) : BitVec 64 := aNm X + BitVec.ofNat 64 (4 * n)

/-- The FORMER-TYPES array. -/
abbrev aFm (X : BitVec 64) (n : Nat) : BitVec 64 := aIx X n + BitVec.ofNat 64 (4 * n)

omit [XHost] in
theorem pure_left0 {φ : Prop} {A B Q : SepProp} (h : φ → (A ∗ B) ⊢ Q) : ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc]; exact Entails.pure_left h

omit [XHost] in
theorem pure_left1 {φ : Prop} {C A B Q : SepProp} (h : φ → (C ∗ A ∗ B) ⊢ Q) :
    (C ∗ (⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc, sepConj_pure_left_comm]; exact Entails.pure_left h

omit [XHost] in
theorem pure_left2 {φ : Prop} {C D A B Q : SepProp} (h : φ → (C ∗ D ∗ A ∗ B) ⊢ Q) :
    (C ∗ D ∗ (⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm]; exact Entails.pure_left h

omit [XHost] in
theorem pure_left3 {φ : Prop} {C D E A B Q : SepProp} (h : φ → (C ∗ D ∗ E ∗ A ∗ B) ⊢ Q) :
    (C ∗ D ∗ E ∗ (⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm]
  exact Entails.pure_left h

@[irreducible] def Pad (X : BitVec 64) (n : Nat) : SepProp :=
  memRegion (X + BitVec.ofNat 64 (128 + 12 * n)) (round8 (128 + 12 * n) - (128 + 12 * n))

/-- **The four u32 arrays' bytes held a second time**, as one atom: the NAMES, PARAMS,
NIDXS and FORMER-TYPES arrays frozen into `NctxPre` give their bytes to room spans (`nctxPre_freezes_own_room`).
Irreducible, like `Pad`, so that the region's stepping and frame tactics see one opaque factor (a first build
with the plain factors in the frame ran the region's elaboration past 27 minutes and 28 GB). -/
@[irreducible] def ArrRoom (Anm Apar Anx Afm : BitVec 64) (lnm lpv lnx lfm : Nat) : SepProp :=
  RoomBytes Anm (4 * lnm) ∗ RoomBytes Apar (4 * lpv) ∗ RoomBytes Anx (4 * lnx) ∗ RoomBytes Afm (4 * lfm)

theorem room_split_front (X : BitVec 64) (n : Nat) (hn : 128 + 12 * n + 7 ≤ 2 ^ 64) :
    memRegion X (round8 (128 + 12 * n)) ⊢
      ∃∗ cw : List (BitVec 64), ∃∗ nm : List (BitVec 32), ∃∗ nx : List (BitVec 32),
        ∃∗ fm : List (BitVec 32),
          ⌜cw.length = 16 ∧ nm.length = n ∧ nx.length = n ∧ fm.length = n⌝ ∗
            ((X ↦₆₄* cw) ∗ IbList (aNm X) nm ∗ IbList (aIx X n) nx ∗ IbList (aFm X n) fm ∗ Pad X n) := by
  refine entails_trans (nctx_room_split_round8 X n hn) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun fm => Entails.sepExists_elim fun nx =>
    Entails.sepExists_elim fun nm => Entails.sepExists_elim fun cw => ?_
  refine pure_left0 fun h1 => pure_left1 fun h2 => pure_left2 fun h3 => pure_left3 fun h4 => ?_
  refine Entails.sepExists_right cw (Entails.sepExists_right nm (Entails.sepExists_right nx
    (Entails.sepExists_right fm ?_)))
  refine entails_trans ?_ (SepProp.pure_intro (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · show _ ⊢ (X ↦₆₄* cw) ∗ IbList (aNm X) nm ∗ IbList (aIx X n) nx ∗ IbList (aFm X n) fm ∗ Pad X n
    show _ ⊢ (X ↦₆₄* cw) ∗ IbList (X + BitVec.ofNat 64 128) nm ∗
      IbList (X + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * n)) nx ∗
      IbList (X + BitVec.ofNat 64 128 + BitVec.ofNat 64 (4 * n) + BitVec.ofNat 64 (4 * n)) fm ∗ Pad X n
    rw [fold_addr X 128 (4 * n), fold_addr X (128 + 4 * n) (4 * n),
      show 128 + 4 * n + 4 * n = 128 + 8 * n by omega]
    unfold Pad
    exact Entails.refl _
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- `(l.set i v).getD i d = v` at an index the list has. -/
theorem getD_set_self2 {α : Type _} (l : List α) (i : Nat) (v d : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  have hi' : i < (l.set i v).length := by rw [List.length_set]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem_set_self]
  rfl

/-- `set` leaves the other entries alone. -/
theorem getD_set_other {α : Type _} (l : List α) (i j : Nat) (v d : α) (h : j ≠ i) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

/-- A shift by zero (the form a `movl` at byte 0 of a word leaves). -/
theorem shiftRight_zero64 (x : BitVec 64) : x >>> 0 = x := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The `j`-th entry of a list made by `map`. -/
theorem getD_map_at {α β : Type _} (f : α → β) (l : List α) (j : Nat) (d : β) (hj : j < l.length) :
    (l.map f).getD j d = f l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

syntax "xdropG " term : tactic
macro_rules
  | `(tactic| xdropG $h) => `(tactic| first
      | exact ConLecheX86.Prove.F7.any_frame $h
      | (apply ConLecheX86.Prove.F7.any_absorb; xdropG $h))

/-! The tail's small pieces. -/

omit [XHost] in
/-- A u32 field zero-extended to 64 bits keeps its value (the form every `movl` of the tail leaves). -/
theorem zx32' (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]

omit [XHost] in
/-- Two lists are equal when they have the same length and the same entries (by `getD`). -/
theorem list_ext_getD {α : Type _} [Inhabited α] :
    ∀ (l l' : List α), l.length = l'.length → (∀ j, j < l.length → l.getD j default = l'.getD j default) →
      l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hg => by
    have h0 := hg 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    refine h0 ▸ congrArg (y :: ·) (list_ext_getD xs ys (by simpa using h) fun j hj => ?_)
    have := hg (j + 1) (by simpa using hj)
    simpa using this

/-- **A u32 array read-only is a handle list** (`HsRO`): the entries' values are the handles. -/
theorem hsRO_of_roWords32 (L : BitVec 64) (vs : List (BitVec 32)) (hs : List Handle)
    (hmap : vs.map BitVec.toNat = hs) (hrd : RdOK L (4 * vs.length)) :
    pointsToWords32RO L vs ⊢ HsRO L hs :=
  Entails.sepExists_right vs (SepProp.pure_intro ⟨hmap, hrd⟩)

/-- The handle list of a u32 array whose entries are given one by one. -/
theorem map_toNat_eq (vs : List (BitVec 32)) (hs : List Handle) (hl : vs.length = hs.length)
    (hg : ∀ j, j < vs.length → (vs.getD j 0#32).toNat = hs.getD j 0) : vs.map BitVec.toNat = hs := by
  refine list_ext_getD _ _ (by simpa using hl) fun j hj => ?_
  rw [List.length_map] at hj
  rw [getD_map_at _ _ _ _ hj]
  have h := hg j hj
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h

/-- A list of handles below `2 ^ 32` written as u32 and read back. -/
theorem map_ofNat_toNat (hs : List Handle) (h : ∀ x ∈ hs, x < 2 ^ 32) :
    (hs.map (BitVec.ofNat 32)).map BitVec.toNat = hs := by
  induction hs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rw [show (BitVec.ofNat 32 x).toNat = x from by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (h x (List.mem_cons_self ..))]

/-- **The access facts of the room at a higher top.** -/
theorem room_acc_mono' {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

omit [XHost] in
theorem words64_append :
    ∀ (l₁ l₂ : List (BitVec 64)) (a : BitVec 64),
      (a ↦₆₄* (l₁ ++ l₂)) = (a ↦₆₄* l₁) ∗ ((a + BitVec.ofNat 64 (8 * l₁.length)) ↦₆₄* l₂)
  | [], l₂, a => by
    have h0 : a + BitVec.ofNat 64 (8 * ([] : List (BitVec 64)).length) = a := by
      apply BitVec.eq_of_toNat_eq
      simp only [List.length_nil, Nat.mul_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.isLt; omega
    rw [List.nil_append, h0, pointsToWords64_nil, emp_sepConj]
  | w :: ws, l₂, a => by
    have h8 : a + 8#64 + BitVec.ofNat 64 (8 * ws.length) =
        a + BitVec.ofNat 64 (8 * (w :: ws).length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons,
      words64_append ws l₂ (a + 8#64), sepConj_assoc, h8]

omit [XHost] in
/-- **The sixteen record words cut as the holes call wants them**: the words 0-8, `NC_HOLES` (word 9),
`NC_PROG0` (word 10) and the five state words 11-15 (`NC_KEYS` ... `NC_KFLAT`). -/
theorem record_cut (C : BitVec 64) (cw : List (BitVec 64)) (hl : cw.length = 16) :
    (C ↦₆₄* cw) = (C ↦₆₄* cw.take 9) ∗ ((C + 72#64) ↦₆₄ cw.getD 9 0#64) ∗
      ((C + 80#64) ↦₆₄ cw.getD 10 0#64) ∗ ((C + 88#64) ↦₆₄* cw.drop 11) := by
  have h9 : (cw.take 9).length = 9 := by rw [List.length_take]; omega
  have e72 : C + BitVec.ofNat 64 (8 * (cw.take 9).length) = C + 72#64 := by rw [h9]
  have e80 : C + 72#64 + 8#64 = C + 80#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := C.isLt; omega
  have e88 : C + 80#64 + 8#64 = C + 88#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := C.isLt; omega
  have hd9 : cw.drop 9 = cw.getD 9 0#64 :: cw.getD 10 0#64 :: cw.drop 11 := by
    have h9' : 9 < cw.length := by omega
    have h10' : 10 < cw.length := by omega
    rw [List.drop_eq_getElem_cons h9', List.drop_eq_getElem_cons h10',
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h9',
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h10']
    rfl
  refine Eq.trans (congrArg (fun l => (C ↦₆₄* l)) (List.take_append_drop 9 cw).symm) ?_
  rw [words64_append, e72, hd9, pointsToWords64_cons, pointsToWords64_cons, e80, e88]

/-- **A freeze inside a `wpS` goal**: the assertion `P` splits as `A ∗ Rest`, the part `A` freezes to `B`, and
the rest of the block runs with `B ∗ Rest`. The `Freezes` twin of `wpS_rw`, which can only rewrite by an
entailment and so cannot hand owned cells over read-only. -/
theorem wpS_freeze {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P A B Rest : SepProp} (h1 : P ⊢ A ∗ Rest) (hf : Freezes A B)
    (h : wpS p Q E s (Satisfies (B ∗ Rest))) : wpS p Q E s (Satisfies P) :=
  wpS_conseq (fun _ hm => hf.sat (Satisfies.mono h1 hm)) h

theorem freezes_hsRO (L : BitVec 64) (vs : List (BitVec 32)) (hs : List Handle)
    (hmap : vs.map BitVec.toNat = hs) (hrd : RdOK L (4 * vs.length)) :
    Freezes (IbList L vs) (HsRO L hs) :=
  (ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.words32 L vs).mono (hsRO_of_roWords32 L vs hs hmap hrd)

/-- **`nhSig.xacc`**: the `NC_HOLES` cell may be written, from the room's `WrOK` for the whole record
(`RoomAt`'s last conjunct, `WrOK X (128 + 12 * n)`). -/
theorem holes_wrok {C : BitVec 64} {n : Nat} (h : WrOK C (128 + 12 * n)) : WrOK (C + 72#64) 8 :=
  h.sub 72 8 (by omega)

/-- `Nest.NctxPre` is a read-only view (as `Nest.NctxFix` is), so it freezes to itself and can stand beside
the cells the callee wrote. -/
theorem roPlain_nctxPre (C : BitVec 64) (ctx : NestCtx) : ROPlain (Nest.NctxPre C ctx) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((ROPlain.pointsTo64RO _ _).sepConj ((ConLecheX86.F2.Prove.F11.NestN.Nctx.RO.hsRO _ _).sepConj
      ((ConLecheX86.F2.Prove.F11.NestN.Nctx.RO.lpsRO _ _).sepConj ((ConLecheX86.F2.Prove.F11.NestN.Nctx.RO.hsRO _ _).sepConj
        ((ConLecheX86.F2.Prove.F11.NestN.Nctx.RO.hsRO _ _).sepConj (ConLecheX86.F2.Prove.F11.NestN.Nctx.RO.hsRO _ _)))))))

/-! ## The tail's own pieces: reading a `set`-updated record, and the two store orders -/

omit [XHost] in
/-- An entry inside the prefix a `take` keeps. -/
theorem getD_take {α : Type _} [Inhabited α] :
    ∀ (l : List α) (n j : Nat) (d : α), j < n → (l.take n).getD j d = l.getD j d
  | [], _, _, _, _ => by simp
  | _ :: _, 0, _, _, h => by omega
  | _ :: _, _ + 1, 0, _, _ => by simp
  | x :: xs, n + 1, j + 1, d, h => by
    simp only [List.take_succ_cons, List.getD_cons_succ]
    exact getD_take xs n j d (by omega)

syntax "xpeel " term : tactic
macro_rules
  | `(tactic| xpeel $h) => `(tactic| simp only [lo32, hi32, getD_take, getD_set_other, getD_set_self2,
      List.length_set, $h:term, Nat.reduceLT, Nat.reduceEqDiff, ne_eq, not_false_eq_true])

omit [XHost] in
/-- **The low half after `movl u, 0(..)` then `movl v, 4(..)`**. -/
theorem putW_lh_lo (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v)).toNat = u.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt; have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt; have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, h2]
  omega

omit [XHost] in
/-- The high half of that word. -/
theorem putW_lh_hi (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v >>> 32)).toNat = v.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 .W32 u) 4 .W32 v (by decide)
  have hu := u.isLt; have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt; have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem putW_hl_lo (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 4 .W32 v) 0 .W32 u)).toNat = u.toNat := by
  have h1 := toNat_putW w 4 .W32 v (by decide)
  have h2 := toNat_putW (putW w 4 .W32 v) 0 .W32 u (by decide)
  have hu := u.isLt; have hv := v.isLt
  have hy := (putW w 4 Width.W32 v).isLt; have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, h2]
  omega

omit [XHost] in
/-- The high half of that word. -/
theorem putW_hl_hi (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 4 .W32 v) 0 .W32 u >>> 32)).toNat = v.toNat := by
  have h1 := toNat_putW w 4 .W32 v (by decide)
  have h2 := toNat_putW (putW w 4 .W32 v) 0 .W32 u (by decide)
  have hu := u.isLt; have hv := v.isLt
  have hy := (putW w 4 Width.W32 v).isLt; have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem shr1_and1 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 w >>> 1 &&& 1#32) =
      (if w.getLsbD 1 then 1#64 else 0#64) := by
  have hb : BitVec.setWidth 32 w >>> 1 &&& 1#32 = (if w.getLsbD 1 then 1#32 else 0#32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases hw : w.getLsbD 1 <;>
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hw,
        if_true, if_false] <;>
      (rcases i with _ | i <;> simp_all)
  rw [hb]
  cases hw : w.getLsbD 1 <;> simp

omit [XHost] in
theorem decodeLs_lt32 {st : Store} {u : Handle} (hwf : st.WF) (h : (st.decodeLs u).isSome) :
    u < 2 ^ 32 := by
  rcases hn : st.node? u with _ | v
  · exfalso
    simp [ConLecheX86.Model.Store.decodeLs, ConLecheX86.Model.Store.viewLs?, hn] at h
  · exact (handle_bounds hwf hn).2

/-- **The level-parameter record handed over as the counted view**: the words are read-only already, so the
freeze is the entailment `B14.lps_split` on a read-only prop. Used to put `LpsRO` into the
assertion, with the padding u32 after the list left standing in the frame. -/
theorem lpsRO_split (L : BitVec 64) (lps : List Handle) (lw : List (BitVec 64))
    (hlat : LpsAt lps lw) (hrd : RdOK L (4 * (lps.length + 1))) :
    Freezes (L ↦₆₄ᵣ* lw) (LpsRO L lps ∗ ConLecheX86.Compose.Bridge.B14.lpsRest L lps lw) :=
  (ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.of_roPlain (ROPlain.pointsToWords64RO L lw)).mono
    (ConLecheX86.Compose.Bridge.B14.lps_split hlat hrd)

/-- **`nctxPre_freezes_own` with the four u32 arrays' bytes kept as room bytes**: each
array frozen read-only into `NctxPre` is held a second time (a read-only cell may be held twice,
`NctxRoom.hsRO_room`) and gives its bytes to a `RoomBytes` span, which the region carries past the holes call
to `ctxSig.out`'s span `[X + 128, rt')`. -/
theorem nctxPre_freezes_own_room (C : BitVec 64) (ctx : NestCtx) (cw : List (BitVec 64)) (w10 : BitVec 64)
    (Anm Alps Apar Anx Afm : BitVec 64) (lps : List Handle) (nm pv nx fm : List (BitVec 32))
    (hlps : ctx.lps = lps)
    (hl : cw.length = 9) (hw10 : w10 = 0#64) (hrd : RdOK C 88)
    (e1 : cw.getD 1 0#64 = Anm) (e2 : cw.getD 2 0#64 = Alps) (e4 : cw.getD 4 0#64 = Apar)
    (e5 : cw.getD 5 0#64 = Anx) (e6 : cw.getD 6 0#64 = Afm)
    (hnm : nm.map BitVec.toNat = ctx.names) (hrnm : RdOK Anm (4 * nm.length))
    (hpv : pv.map BitVec.toNat = ctx.params) (hrpv : RdOK Apar (4 * pv.length))
    (hnx : nx.map BitVec.toNat = ctx.nIdxs) (hrnx : RdOK Anx (4 * nx.length))
    (hfm : fm.map BitVec.toNat = ctx.formers.map (·.type)) (hrfm : RdOK Afm (4 * fm.length))
    (hk0 : (lo32 cw 0).toNat = ctx.names.length) (hnp : (hi32 cw 0).toNat = ctx.nP)
    (hpar : ctx.params.length = ctx.nP) (hnid : ctx.nIdxs.length = ctx.names.length)
    (hform : ctx.formers.length = ctx.names.length)
    (hnlps : (cw.getD 3 0#64).toNat = ctx.lps.length)
    (hsort : (lo32 cw 7).toNat = ctx.sort) (hlvls : (hi32 cw 7).toNat = ctx.lvls)
    (hbd : cw.getD 8 0#64 = (if ctx.bound then 1#64 else 0#64))
    (hbnm : 4 * nm.length ≤ 2 ^ 64) (hbpv : 4 * pv.length ≤ 2 ^ 64) (hbnx : 4 * nx.length ≤ 2 ^ 64)
    (hbfm : 4 * fm.length ≤ 2 ^ 64) :
    Freezes ((C ↦₆₄* cw) ∗ ((C + 80#64) ↦₆₄ w10) ∗ IbList Anm nm ∗ LpsRO Alps lps ∗
        IbList Apar pv ∗ IbList Anx nx ∗ IbList Afm fm)
      (Nest.NctxPre C ctx ∗ ArrRoom Anm Apar Anx Afm nm.length pv.length nx.length fm.length) := by
  subst hlps; subst hw10; subst e1; subst e2; subst e4; subst e5; subst e6
  have lnm : ctx.names.length = nm.length := by rw [← hnm, List.length_map]
  have lpv : ctx.params.length = pv.length := by rw [← hpv, List.length_map]
  have lnx : ctx.nIdxs.length = nx.length := by rw [← hnx, List.length_map]
  have lfm : (ctx.formers.map (·.type)).length = fm.length := by rw [← hfm, List.length_map]
  refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.mono
    (Pro := (C ↦₆₄ᵣ* cw) ∗ ((C + 80#64) ↦₆₄ᵣ 0#64) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗
      LpsRO (cw.getD 2 0#64) ctx.lps ∗ HsRO (cw.getD 4 0#64) ctx.params ∗
      NsRO (cw.getD 5 0#64) ctx.nIdxs ∗ HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type))) ?_ ?_
  · refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.words64 _ _) ?_
    refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.pointsTo64 _ _) ?_
    refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (freezes_hsRO _ _ _ hnm hrnm) ?_
    refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.of_roPlain (ConLecheX86.F2.Prove.F11.NestN.Nctx.RO.lpsRO _ _)) ?_
    refine ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (freezes_hsRO _ _ _ hpv hrpv) ?_
    exact ConLecheX86.F2.Prove.F11.NestN.Nctx.Freezes.sepConj (freezes_hsRO _ _ _ hnx hrnx) (freezes_hsRO _ _ _ hfm hrfm)
  · have d1 := ConLecheX86.F2.Prove.F11.NestN.NctxRet.hsRO_room (cw.getD 1 0#64) ctx.names (by rw [lnm]; exact hbnm)
    have d4 := ConLecheX86.F2.Prove.F11.NestN.NctxRet.hsRO_room (cw.getD 4 0#64) ctx.params (by rw [lpv]; exact hbpv)
    have d5 := ConLecheX86.F2.Prove.F11.NestN.NctxRet.hsRO_room (cw.getD 5 0#64) ctx.nIdxs (by rw [lnx]; exact hbnx)
    have d6 := ConLecheX86.F2.Prove.F11.NestN.NctxRet.hsRO_room (cw.getD 6 0#64) (ctx.formers.map (·.type)) (by rw [lfm]; exact hbfm)
    rw [lnm] at d1
    rw [lpv] at d4
    rw [lnx] at d5
    rw [lfm] at d6
    refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono d1
      (sepConj_mono_right (sepConj_mono d4 (sepConj_mono d5 d6)))))) ?_
    refine entails_trans (by xent :
      ((C ↦₆₄ᵣ* cw) ∗ ((C + 80#64) ↦₆₄ᵣ 0#64) ∗
          (HsRO (cw.getD 1 0#64) ctx.names ∗ RoomBytes (cw.getD 1 0#64) (4 * nm.length)) ∗
          LpsRO (cw.getD 2 0#64) ctx.lps ∗
          (HsRO (cw.getD 4 0#64) ctx.params ∗ RoomBytes (cw.getD 4 0#64) (4 * pv.length)) ∗
          (NsRO (cw.getD 5 0#64) ctx.nIdxs ∗ RoomBytes (cw.getD 5 0#64) (4 * nx.length)) ∗
          (HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type)) ∗ RoomBytes (cw.getD 6 0#64) (4 * fm.length))) ⊢
        ((C ↦₆₄ᵣ* cw) ∗ ((C + 80#64) ↦₆₄ᵣ 0#64) ∗ HsRO (cw.getD 1 0#64) ctx.names ∗
          LpsRO (cw.getD 2 0#64) ctx.lps ∗ HsRO (cw.getD 4 0#64) ctx.params ∗
          NsRO (cw.getD 5 0#64) ctx.nIdxs ∗ HsRO (cw.getD 6 0#64) (ctx.formers.map (·.type))) ∗
        (RoomBytes (cw.getD 1 0#64) (4 * nm.length) ∗ RoomBytes (cw.getD 4 0#64) (4 * pv.length) ∗
          RoomBytes (cw.getD 5 0#64) (4 * nx.length) ∗ RoomBytes (cw.getD 6 0#64) (4 * fm.length))) ?_
    refine sepConj_mono ?_ (by unfold ArrRoom; exact Entails.refl _)
    rw [Nest.NctxPre]
    refine Entails.sepExists_right cw ?_
    exact Entails.pure_right ⟨hl, hk0, hnp, hpar, hnid, hform, hnlps, hsort, hlvls, hbd, hrd⟩
      (SepProp.entails_refl _)

omit [XHost] in
theorem record_cut5 (C : BitVec 64) (cw : List (BitVec 64)) (w9 w10 w11 w12 w13 w14 w15 : BitVec 64)
    (hl : cw.length = 16) (h9 : cw.getD 9 0#64 = w9) (h10 : cw.getD 10 0#64 = w10)
    (h11 : cw.getD 11 0#64 = w11) (h12 : cw.getD 12 0#64 = w12) (h13 : cw.getD 13 0#64 = w13)
    (h14 : cw.getD 14 0#64 = w14) (h15 : cw.getD 15 0#64 = w15) :
    (C ↦₆₄* cw) = (C ↦₆₄* cw.take 9) ∗ ((C + 72#64) ↦₆₄ w9) ∗ ((C + 80#64) ↦₆₄ w10) ∗
      ((C + 88#64) ↦₆₄ w11) ∗ ((C + 96#64) ↦₆₄ w12) ∗ ((C + 104#64) ↦₆₄ w13) ∗
      ((C + 112#64) ↦₆₄ w14) ∗ ((C + 120#64) ↦₆₄ w15) := by
  have g11 : 11 < cw.length := by omega
  have g12 : 12 < cw.length := by omega
  have g13 : 13 < cw.length := by omega
  have g14 : 14 < cw.length := by omega
  have g15 : 15 < cw.length := by omega
  have e96 : C + 88#64 + 8#64 = C + 96#64 := by bv_omega
  have e104 : C + 96#64 + 8#64 = C + 104#64 := by bv_omega
  have e112 : C + 104#64 + 8#64 = C + 112#64 := by bv_omega
  have e120 : C + 112#64 + 8#64 = C + 120#64 := by bv_omega
  have hd : cw.drop 11 = [cw.getD 11 0#64, cw.getD 12 0#64, cw.getD 13 0#64, cw.getD 14 0#64,
      cw.getD 15 0#64] := by
    rw [List.drop_eq_getElem_cons g11, List.drop_eq_getElem_cons g12,
      List.drop_eq_getElem_cons g13, List.drop_eq_getElem_cons g14,
      List.drop_eq_getElem_cons g15, List.drop_eq_nil_of_le (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g11,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g12,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g13,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g14,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem g15]
    rfl
  rw [record_cut C cw hl, h9, h10, hd, h11, h12, h13, h14, h15, pointsToWords64_cons,
    pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_nil, sepConj_emp, e96, e104, e112, e120]

/-- **The hole list in the room is readable**: from the room's access facts at the new top (`IbRoomAcc` gives
`WrOK` for everything between the top and the limit, and `RdOK.of_wr` reads it), for a list that the holes
call's `ListOut` places below the new top. -/
theorem holes_rdok {S rt rt' rl H : BitVec 64} {n : Nat} (h : IbRoomAcc S rt rl)
    (h1 : rt.toNat ≤ H.toNat) (h2 : H.toNat + 4 * n ≤ rt'.toNat) (h3 : rt'.toNat ≤ rl.toNat) :
    RdOK H (4 * n) := by
  refine RdOK.of_wr (h.2.2.2.within ?_)
  have e : (H - rt).toNat = H.toNat - rt.toNat := by
    have := H.isLt; have := rt.isLt
    simp only [BitVec.toNat_sub]; omega
  rw [e]; omega

section Cuts

variable (T : TierI)

structure GL where
  i : Nat
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  X : BitVec 64
  M : BitVec 64
  cw : List (BitVec 64)
  nm : List (BitVec 32)
  nx : List (BitVec 32)
  fm : List (BitVec 32)

inductive Cut (T : TierI) | entry | lists (g : GL T) | listed (g : GL T)

def Made (n : Nat) (g : GL T) : SepProp :=
  (g.X ↦₆₄* g.cw) ∗ IbList (aNm g.X) g.nm ∗ IbList (aIx g.X n) g.nx ∗ IbList (aFm g.X n) g.fm ∗ Pad g.X n

def Fill (p : BlockShape) (g : GL T) : Prop :=
  g.cw.length = 16 ∧ g.nm.length = p.members.length ∧ g.nx.length = p.members.length ∧
    g.fm.length = p.members.length ∧
    g.cw.getD 1 0#64 = aNm g.X ∧ g.cw.getD 5 0#64 = aIx g.X p.members.length ∧
    g.cw.getD 6 0#64 = aFm g.X p.members.length ∧
    ∀ j, j < g.i → (g.nm.getD j 0#32).toNat = p.memberNames.getD j 0 ∧
      (g.nx.getD j 0#32).toNat = p.nIdxs.getD j 0 ∧
      (g.fm.getD j 0#32).toNat = (p.formers.map (·.type)).getD j 0

/-- The frame's facts after the prologue (`rsp` = the entry's `- 40`). -/
def Fr (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T NcA) (t s : MachineData) :
    Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rbx.toBitVec = a.a.pa ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (ctxC T FA nd).args a s0 ∧ (ctxC T FA nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory after the prologue at `rsp = r`, with the room's records `O`. -/
def CM (a : IArgs T NcA) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) (x : KImg T.V)
    (φ : Nat) (rt : BitVec 64) (O : SepProp) : SepProp :=
  ((r + 40#64) ↦₆₄ ra.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion r 8 ∗
    KCells T.V a.S a.B x ∗ KnotWords a.S a.lim φ false ∗ IbRoom a.S a.rb rt a.rl ∗
    ROCells a.a.R ∗ O ∗ memRegion a.lo (r.toNat - a.lo.toNat) ∗ R

/-- The image facts every cut past the entry keeps (the model state is still `a.σ`: `ib_alloc` has no
model step). -/
def Img (a : IArgs T NcA) (x : KImg T.V) (φ : Nat) (rt : BitVec 64) : Prop :=
  KRep T.V a.fe x a.σ ∧ IGeom T a.x x ∧ KAcc T.V a.S a.B x ∧ φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img x.img ∧ a.rt.toNat ≤ rt.toNat ∧
    IbRoomOK a.rb rt a.rl

def RoomAt (a : IArgs T NcA) (g : GL T) : Prop :=
  a.rt.toNat = g.X.toNat ∧ g.X.toNat + round8 (128 + 12 * a.a.p.members.length) = g.rt.toNat ∧
    0 < a.a.p.members.length ∧ a.a.p.members.length < 2 ^ 24 ∧
    WrOK g.X (128 + 12 * a.a.p.members.length)

def ShapeAtM (a : IArgs T NcA) (g : GL T) : Prop :=
  ∃ hdr, InRO a.a.R a.a.pa hdr ∧ ShapeHdr a.a.R a.a.b a.a.p hdr ∧
    ConLecheX86.Prove.F11.G2.shMembers hdr = g.M

def cuts2 (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T NcA) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab
    | .entry => "ib_block_nest_ctx"
    | .lists _ => "ib_block_nest_ctx__lists"
    | .listed _ => "ib_block_nest_ctx__listed"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧
        Kept t s ∧ s.regs.rdi = t.regs.rdi ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        (ctxC T FA nd).args a s ∧ (ctxC T FA nd).acc a s ∧ RdOK s.regs.rsp.toBitVec 8
    | .lists g => fun s => Fr T FA nd a t s ∧ Img T a g.x g.φ g.rt ∧ RoomAt T a g ∧ ShapeAtM T a g ∧
        Fill T a.a.p g ∧ s.regs.rbp.toBitVec = g.X ∧
        s.regs.r12.toBitVec.toNat = a.a.p.members.length ∧ s.regs.rcx.toBitVec.toNat = g.i ∧
        g.i ≤ a.a.p.members.length ∧ s.regs.r13.toBitVec = g.M + BitVec.ofNat 64 (40 * g.i) ∧
        s.regs.rdx.toBitVec = aNm g.X ∧ s.regs.rsi.toBitVec = aIx g.X a.a.p.members.length ∧
        s.regs.rdi.toBitVec = aFm g.X a.a.p.members.length
    | .listed g => fun s => Fr T FA nd a t s ∧ Img T a g.x g.φ g.rt ∧ RoomAt T a g ∧ ShapeAtM T a g ∧
        Fill T a.a.p g ∧ s.regs.rbp.toBitVec = g.X ∧
        s.regs.r12.toBitVec.toNat = a.a.p.members.length ∧ g.i = a.a.p.members.length
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ctxC T FA nd).pre a t.noMem ∗ R))
    | .lists g => fun s => SepProp.Satisfies
        (CM T a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt (Made T a.a.p.members.length g))
    | .listed g => fun s => SepProp.Satisfies
        (CM T a R ra t s.regs.rsp.toBitVec g.x g.φ g.rt (Made T a.a.p.members.length g))
  meas
    | .entry => fun _ => 2 ^ 64
    | .lists g => fun _ => a.a.p.members.length - g.i + 1
    | .listed _ => fun _ => 0

end Cuts

end ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf

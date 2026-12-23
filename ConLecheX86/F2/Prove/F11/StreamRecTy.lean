import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F11.StreamPreModel
import ConLecheX86.F2.Prove.F11.StreamRecTyCode
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.WalkArena
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.StreamRecTyCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model, step by step -/

section Model

variable (T : TierI)

/-- The residues' test (the tail of `recTyOpened`). -/
def tl (mode : ConLeche.CheckMode) (fe : EnvV) (n : Nat) (sr gr : Handle) : RM Unit := do
  unless ← @isDefEqCore RState T.I mode fe checkFuel n sr gr do
    (fail (σ := RState) (α := Unit)
      (.invalid "the type of the recursor  is not the generated one: its body after the major differs"))

/-- What is left of the model after the first `j` domains (`k` to go). -/
def Rem (mode : ConLeche.CheckMode) (fe : EnvV) (n : Nat) (sv gv : List Handle) (sr gr : Handle) (j k : Nat) :
    RM Unit := do
  @recDomsAt RState T.I mode fe sv gv j k
  tl T mode fe n sr gr

theorem opened_eq (mode : ConLeche.CheckMode) (fe : EnvV) (n : Nat) (sv gv : List Handle) (sr gr : Handle) :
    @recTyOpened RState T.I mode fe n (some (sv, sr)) (some (gv, gr)) = Rem T mode fe n sv gv sr gr 0 n := rfl

/-- **The model up to the opened types**: the five callees' runs give the model's run from `recTyOpened`. -/
theorem model_entry (mode : ConLeche.CheckMode) (fe : EnvV) (lps : List Handle) (n : Nat) (s g : Handle)
    {σ0 σ1 σ2 σ3 σ4 σ5 : RState} {st lv : Handle} {so go : Option (List Handle × Handle)}
    (h1 : @streamPre RState T.I "the type of the recursor" fe lps s g σ0 = .ok ((), σ1))
    (h2 : (T.K fe knotFuel false).infer 0 s σ1 = .ok (st, σ2))
    (h3 : T.I.ensureSort fe 0 st σ2 = .ok (lv, σ3))
    (h4 : @openPisAtFvarsFF2 RState T.I n s 0 σ3 = .ok (so, σ4))
    (h5 : @openPisAtFvarsFF2 RState T.I n g 0 σ4 = .ok (go, σ5)) :
    @recTyCheckF2 RState T.I mode fe lps n s g σ0 = @recTyOpened RState T.I mode fe n so go σ5 := by
  rw [@recTyCheck_eq RState T.I]
  have h2' : (@inferTypeCore RState T.I mode fe checkFuel 0 s) σ1 = .ok (st, σ2) := by
    show T.I.infer fe 0 s σ1 = _
    rw [T.infer_eq]; exact h2
  have h3' : (@ensureSortCore RState T.I mode fe checkFuel 0 st) σ2 = .ok (lv, σ3) := h3
  rw [RM.bind_ok h1, RM.bind_ok h2', RM.bind_ok h3', RM.bind_ok h4, RM.bind_ok h5]

/-- `fvarTypeD` of an fvar node: its type, the state unchanged. -/
theorem fvarTypeD_fvar {σ : RState} {f i ty : Handle} (hv : σ.store.viewE? f = some (.fvar i ty)) :
    @fvarTypeD RState T.I f σ = .ok (ty, σ) := by
  have hs : T.I.store σ = σ.store := T.store_eq σ
  unfold fvarTypeD tagOf viewFVarTy getStore
  simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure, Except.bind, Except.pure,
    hs, hv]

/-- **One domain**: the `j`-th fvars' types are `defeq` (answer `true`). -/
theorem rem_step (mode : ConLeche.CheckMode) (fe : EnvV) (n : Nat) (sv gv : List Handle) (sr gr : Handle)
    {j k : Nat} {σ σ' : RState} {a b : Handle} (hs : j < sv.length) (hg : j < gv.length)
    (ha : @fvarTypeD RState T.I sv[j] σ = .ok (a, σ)) (hb : @fvarTypeD RState T.I gv[j] σ = .ok (b, σ))
    (hd : (T.K fe knotFuel false).defeq j a b σ = .ok (true, σ')) :
    Rem T mode fe n sv gv sr gr j (k + 1) σ = Rem T mode fe n sv gv sr gr (j + 1) k σ' := by
  have hd' : (@isDefEqCore RState T.I mode fe checkFuel j a b) σ = .ok (true, σ') := by
    show T.I.defeq fe j a b σ = _
    rw [T.defeq_eq]; exact hd
  unfold Rem
  simp only [recDomsAt, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hg, bind_assoc]
  rw [RM.bind_ok ha, RM.bind_ok hb, RM.bind_ok hd']
  rfl

/-- **The residues** (no domain left): `defeq` at depth `n` answers `true`. -/
theorem rem_last (mode : ConLeche.CheckMode) (fe : EnvV) (n : Nat) (sv gv : List Handle) (sr gr : Handle)
    {j : Nat} {σ σ' : RState} (hd : (T.K fe knotFuel false).defeq n sr gr σ = .ok (true, σ')) :
    Rem T mode fe n sv gv sr gr j 0 σ = .ok ((), σ') := by
  have hd' : (@isDefEqCore RState T.I mode fe checkFuel n sr gr) σ = .ok (true, σ') := by
    show T.I.defeq fe n sr gr σ = _
    rw [T.defeq_eq]; exact hd
  unfold Rem tl
  simp only [recDomsAt, pure_bind]
  show (do let c ← @isDefEqCore RState T.I mode fe checkFuel n sr gr; _ : RM Unit) σ = _
  rw [RM.bind_ok hd']
  rfl

end Model

/-! ## Memory facts -/

section Mem

/-- One 8-byte cell off the bottom of a region. -/
theorem region_8 (a : BitVec 64) (k : Nat) (h : 8 + k ≤ 2 ^ 64) :
    memRegion a (8 + k) = memRegion a 8 ∗ memRegion (a + 8#64) k :=
  memRegion_split a 8 k h

/-- **The frame of `ib_rec_ty_check`**: four pushed words and 24 bytes of locals below the entry's `rsp` `r`. -/
theorem frame7 {lo r : BitVec 64} (h : lo.toNat + 56 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
        (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
          memRegion lo ((r - 56#64).toNat - lo.toNat))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 56) h]
  have e0 : r - BitVec.ofNat 64 56 = r - 56#64 := rfl
  rw [e0, show (56 : Nat) = 8 + 48 from rfl, region_8 _ 48 (by decide), show (48 : Nat) = 8 + 40 from rfl,
    region_8 _ 40 (by decide), show (40 : Nat) = 8 + 32 from rfl, region_8 _ 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, region_8 _ 24 (by decide), show (24 : Nat) = 8 + 16 from rfl,
    region_8 _ 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, region_8 _ 8 (by decide)]
  have e1 : r - 56#64 + 8#64 = r - 48#64 := by bv_omega
  have e2 : r - 48#64 + 8#64 = r - 40#64 := by bv_omega
  have e3 : r - 40#64 + 8#64 = r - 32#64 := by bv_omega
  have e4 : r - 32#64 + 8#64 = r - 24#64 := by bv_omega
  have e5 : r - 24#64 + 8#64 = r - 16#64 := by bv_omega
  have e6 : r - 16#64 + 8#64 = r - 8#64 := by bv_omega
  have e7 : r.toNat - (8 + (8 + (8 + (8 + (8 + (8 + 8)))))) - lo.toNat = (r - 56#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

/-- The frame at the loop's `rsp` `r` (the entry's `r + 56`). -/
theorem frame7s {lo r : BitVec 64} (h : lo.toNat + 56 ≤ (r + 56#64).toNat) :
    memRegion lo ((r + 56#64).toNat - lo.toNat) =
      memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ (memRegion (r + 16#64) 8 ∗ (memRegion (r + 24#64) 8 ∗
        (memRegion (r + 32#64) 8 ∗ (memRegion (r + 40#64) 8 ∗ (memRegion (r + 48#64) 8 ∗
          memRegion lo (r.toNat - lo.toNat))))))) := by
  rw [frame7 h]
  have e0 : r + 56#64 - 56#64 = r := by bv_omega
  have e1 : r + 56#64 - 48#64 = r + 8#64 := by bv_omega
  have e2 : r + 56#64 - 40#64 = r + 16#64 := by bv_omega
  have e3 : r + 56#64 - 32#64 = r + 24#64 := by bv_omega
  have e4 : r + 56#64 - 24#64 = r + 32#64 := by bv_omega
  have e5 : r + 56#64 - 16#64 = r + 40#64 := by bv_omega
  have e6 : r + 56#64 - 8#64 = r + 48#64 := by bv_omega
  rw [e0, e1, e2, e3, e4, e5, e6]

/-- A list of 32-bit cells is a region of its bytes. -/
theorem ib_region (a : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    (a ↦₃₂* vs) ⊢ memRegion a (4 * vs.length) := by
  induction vs generalizing a with
  | nil => rw [pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact entails_refl _
  | cons v vs ih =>
    rw [pointsToWords32_cons, List.length_cons, show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega,
      memRegion_split a 4 _ (by simp at h; omega)]
    refine sepConj_mono ?_ (ih _ (by simp at h; omega))
    have := pointsToBytes_memRegion a (unpack32 v)
    rw [← pointsTo32_eq_pointsToBytes, unpack32_length] at this
    exact this

/-- The room's used bytes besides the two lists (`ib_stream_pre`'s and the two openings'). -/
def Junk (r0 r1 sL r2 gL r3 : BitVec 64) (n : Nat) : SepProp :=
  memRegion r0 (r1.toNat - r0.toNat) ∗ memRegion r1 (sL.toNat - r1.toNat) ∗
    memRegion (sL + BitVec.ofNat 64 (4 * n)) (r2.toNat - (sL.toNat + 4 * n)) ∗
    memRegion r2 (gL.toNat - r2.toNat) ∗ memRegion (gL + BitVec.ofNat 64 (4 * n)) (r3.toNat - (gL.toNat + 4 * n))

/-- The order of the room's parts. -/
def RoomOrd (r0 r1 sL r2 gL r3 : BitVec 64) (n : Nat) : Prop :=
  r0.toNat ≤ r1.toNat ∧ r1.toNat ≤ sL.toNat ∧ sL.toNat + 4 * n ≤ r2.toNat ∧ r2.toNat ≤ gL.toNat ∧
    gL.toNat + 4 * n ≤ r3.toNat

/-- **The room forgotten**: its used parts and the two lists are one region. -/
theorem room_join {r0 r1 sL r2 gL r3 : BitVec 64} {n : Nat} {sv gv : List (BitVec 32)}
    (hs : sv.length = n) (hg : gv.length = n) (ho : RoomOrd r0 r1 sL r2 gL r3 n) :
    (Junk r0 r1 sL r2 gL r3 n ∗ (sL ↦₃₂* sv) ∗ (gL ↦₃₂* gv)) ⊢ memRegion r0 (r3.toNat - r0.toNat) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ho
  have hr3 := r3.isLt
  have hsn : (sL + BitVec.ofNat 64 (4 * n)).toNat = sL.toNat + 4 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hgn : (gL + BitVec.ofNat 64 (4 * n)).toNat = gL.toNat + 4 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esF2 : (sL ↦₃₂* sv) ⊢ memRegion sL ((sL + BitVec.ofNat 64 (4 * n)).toNat - sL.toNat) := by
    rw [hsn, show sL.toNat + 4 * n - sL.toNat = 4 * sv.length by omega]; exact ib_region _ _ (by omega)
  have eg : (gL ↦₃₂* gv) ⊢ memRegion gL ((gL + BitVec.ofNat 64 (4 * n)).toNat - gL.toNat) := by
    rw [hgn, show gL.toNat + 4 * n - gL.toNat = 4 * gv.length by omega]; exact ib_region _ _ (by omega)
  unfold Junk
  have j1 := junk_join h1 h2
  have j2 := junk_join (a := r0) (b := sL) (c := sL + BitVec.ofNat 64 (4 * n)) (by omega) (by omega)
  have j3 := junk_join (a := sL + BitVec.ofNat 64 (4 * n)) (b := r2) (c := gL) (by omega) h4
  have j4 := junk_join (a := r0) (b := sL + BitVec.ofNat 64 (4 * n)) (c := gL) (by omega) (by omega)
  have j5 := junk_join (a := r0) (b := gL) (c := gL + BitVec.ofNat 64 (4 * n)) (by omega) (by omega)
  have j6 := junk_join (a := r0) (b := gL + BitVec.ofNat 64 (4 * n)) (c := r3) (by omega) (by omega)
  rw [hsn] at j2 j3 j4 esF2
  rw [hgn] at j5 j6 eg
  refine entails_trans (sepConj_mono_right (sepConj_mono esF2 eg)) ?_
  rw [← j6, ← j5, ← j4, ← j3, ← j2, ← j1]
  exact Entails.of_eq (by ac_rfl)

/-- A give-up's memory: the frame `R` at the right end of `F`, everything else dropped. -/
theorem any_base (R : SepProp) : R ⊢ anyHeap ∗ R := by
  have := sepConj_mono_left (Q := R) (entails_anyHeap emp)
  rwa [emp_sepConj] at this

theorem any_step {A B R : SepProp} (h : B ⊢ anyHeap ∗ R) : A ∗ B ⊢ anyHeap ∗ R := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (entails_anyHeap _)

theorem any_out {m : Mem 64} {F R : SepProp} (h : F ⊢ anyHeap ∗ R) (hm : m ⊨ anyHeap ∗ F) : m ⊨ anyHeap ∗ R := by
  refine Satisfies.mono ?_ hm
  refine entails_trans (sepConj_mono_right h) ?_
  rw [← sepConj_assoc]
  exact sepConj_mono_left (entails_anyHeap _)

/-- A pure fact at the front of a memory fact. -/
theorem sat_pure {m : Mem 64} {φ : Prop} {P : SepProp} (h : m ⊨ ⌜φ⌝ ∗ P) : φ ∧ m ⊨ P := by
  obtain ⟨hh, hp, hk⟩ := h
  rw [pure_sepConj] at hp
  exact ⟨hp.1, hh, hp.2, hk⟩

/-- An exit whose memory starts with a pure fact: the fact may be used. -/
theorem exitS_pure {E : Int64 → MachineData → Prop} {a : Int64} {s : MachineData} {φ : Prop} {P : SepProp}
    (h : φ → ExitS E a s (SepProp.Satisfies P)) : ExitS E a s (SepProp.Satisfies (⌜φ⌝ ∗ P)) :=
  fun m hm => (sat_pure hm).elim fun hφ hm' => h hφ m hm'

theorem bv_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

/-- An opening's record in the room, its facts in front (the list's length `n`). -/
theorem open_some_eq (rt rt' L : BitVec 64) (n : Nat) (fvs : List Handle) :
    (⌜fvs.length = n⌝ ∗ RoomWith rt rt' L (4 * fvs.length) (IbList L (fvs.map (BitVec.ofNat 32)))) =
      (⌜fvs.length = n ∧ rt.toNat ≤ L.toNat ∧ L.toNat + 4 * n ≤ rt'.toNat⌝ ∗
        (memRegion rt (L.toNat - rt.toNat) ∗ (L ↦₃₂* fvs.map (BitVec.ofNat 32)) ∗
          memRegion (L + BitVec.ofNat 64 (4 * n)) (rt'.toNat - (L.toNat + 4 * n)))) := by
  by_cases hl : fvs.length = n
  · subst hl; unfold RoomWith; rw [pure_sepConj_pure_assoc]
  · rw [pure_sepConj, pure_sepConj]; ext h; simp [hl]

end Mem

/-! ## The arena of the store, its first word list apart -/

section Arena

open ConLecheX86.Prove.Store in
/-- `KCells` without the arena's word list. -/
def KRest (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V) : SepProp :=
  (((S + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗
    HotCellsApp2 S x.img.tapp ∗
    HotCellsLam2 S x.img.tlam ∗
    HotCellsPi2 S x.img.tpi) ∗ V.T.cells S x.tv ∗ V.envCells S B x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) x.hs ∗ V.keptCells S B x.kept

open ConLecheX86.Prove.Store in
theorem kcells_at {V : ConLecheX86.F2.Prove.F7.KView} {S B B' : BitVec 64} {x : ConLecheX86.F2.Prove.F7.KImg V}
    (h : B' = B) :
    ConLecheX86.F2.Prove.F7.KCells V S B x = (X86WP.Heap.pointsToWords32 B' x.img.us) ∗ KRest V S B x := by
  subst h; unfold ConLecheX86.F2.Prove.F7.KCells StoreCells2 KRest; simp only [sepConj_assoc]

open ConLecheX86.Prove.Store in
/-- **An fvar node in the arena**: its unit 3 is a unit of the list, and it is the fvar's type
(`FieldsOK2`: `u64At us (f + 2) = pack i ty`, the type in the high unit). -/
theorem fvar_word {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {f i ty : Handle}
    (hv : st.viewE? f = some (.fvar i ty)) :
    f + 3 < us.length ∧ (BitVec.setWidth 64 (us.getD (f + 3) 0#32)).toNat = ty ∧
      f < 2 ^ 32 ∧ ty < 2 ^ 32 := by
  obtain ⟨hs1, hs2⟩ := viewE_span hwf har hv
  have h3 := words_e_ge (.fvar i ty)
  have hfl : u64At us (f + 2) = pack i ty := viewE_fields har hv
  obtain ⟨ent, he, hn⟩ := entry_of_viewE hv
  have hfit := hwf.toWF.fits f ent he
  rw [hn] at hfit
  have hi : i < 2 ^ 32 := by simpa [Node.fits] using hfit
  have hty : ty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf (echildF hwf.toWF hv).1
  have hf : f < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf (by unfold LiveE; rw [hv]; rfl)
  have hu : (Node.e (.fvar i ty)).units = 2 * (Node.e (.fvar i ty)).words := units_big rfl
  have hs3 : f + 2 * (Node.e (.fvar i ty)).words ≤ us.length := hu ▸ hs2
  refine ⟨by simp only [Handle] at hs3 ⊢; omega, ?_, hf, hty⟩
  exact unit_val (u64At_pack hfl hi hty).2 hty

/-- The bytes of an arena read `12(%B,%idx,4)` at a zero-extended 32-bit handle `f`. -/
theorem ix_rd [XHost] {B : BitVec 64} {len f : Nat} (h : WrOK B (4 * len)) (hf : f + 3 < len) (hf32 : f < 2 ^ 32) :
    RdOK (B + BitVec.setWidth 64 (BitVec.ofNat 32 f) * 4#64 + 12#64) 4 := by
  apply RdOK.within_wr h
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := B.isLt
  omega

theorem ix_val {f : Nat} (hf32 : f < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat = f := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem take_succ_cells (b : BitVec 64) (l : List Handle) (j : Nat) (h : j < l.length) :
    (b ↦₃₂* (l.map (BitVec.ofNat 32)).take (j + 1)) =
      ((b ↦₃₂* (l.map (BitVec.ofNat 32)).take j) ∗ ((b + BitVec.ofNat 64 (4 * j)) ↦₃₂ BitVec.ofNat 32 l[j])) := by
  have h' : j < (l.map (BitVec.ofNat 32)).length := by simpa using h
  rw [List.take_succ_eq_append_getElem h', WordList.words32_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt h'), pointsToWords32_cons, pointsToWords32_nil, sepConj_emp, List.getElem_map]

theorem drop_map_cons (l : List Handle) (j : Nat) (h : j < l.length) :
    (l.map (BitVec.ofNat 32)).drop j = BitVec.ofNat 32 l[j] :: (l.map (BitVec.ofNat 32)).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_map]

end Arena

/-! ## The cuts -/

section Proof

variable [XHost] (T : TierI)

/-- Every handle of the list is an fvar node whose type is a live node. -/
def FvOK (st : ConLecheX86.Model.Store) (fs : List Handle) : Prop :=
  ∀ f ∈ fs, ∃ i ty, st.viewE? f = some (.fvar i ty) ∧ LiveE st ty

omit [XHost] in
theorem FvOK.ext {st st' : ConLecheX86.Model.Store} {fs : List Handle} (hx : st.Ext st') (h : FvOK st fs) :
    FvOK st' fs := by
  intro f hf
  obtain ⟨i, ty, hv, hl⟩ := h f hf
  exact ⟨i, ty, hx.viewE? hv, hl.ext hx⟩

/-- The ghost of the loop head and of the residue block: the domains done, the model state, the image, the fuel
word; the two openings (fvars and residues), their lists' addresses and the room's tops. -/
structure G where
  j : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  sv : List Handle
  gv : List Handle
  sr : Handle
  gr : Handle
  r1 : BitVec 64
  sL : BitVec 64
  r2 : BitVec 64
  gL : BitVec 64
  r3 : BitVec 64

inductive Cut (T : TierI) | entry | dom (g : G T) | body (g : G T)

/-- What holds at the loop head and at the residue block besides the loop's registers. -/
def Common (nd : Nat) (a : IArgs T RecTyArgs) (t : MachineData) (g : G T) : Prop :=
  t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (recTyIC T nd).args a s0 ∧ (recTyIC T nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ a.a.n < 2 ^ 64 ∧ g.sv.length = a.a.n ∧ g.gv.length = a.a.n ∧
    @recTyCheckF2 RState T.I a.a.mode a.fe a.a.lps a.a.n a.a.s a.a.g a.σ =
      Rem T a.a.mode a.fe a.a.n g.sv g.gv g.sr g.gr g.j (a.a.n - g.j) g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    FvOK g.σ.store g.sv ∧ FvOK g.σ.store g.gv ∧ LiveE g.σ.store g.sr ∧ LiveE g.σ.store g.gr ∧
    RoomOrd a.rt g.r1 g.sL g.r2 g.gL g.r3 a.a.n ∧ IbRoomOK a.rb g.r3 a.rl

/-- The loop head's registers after `g.j` domains. -/
def LoopRegs (nd : Nat) (a : IArgs T RecTyArgs) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
    s.regs.rbx.toBitVec = g.sL + BitVec.ofNat 64 (4 * g.j) ∧
    s.regs.r12.toBitVec = g.gL + BitVec.ofNat 64 (4 * g.j) ∧
    s.regs.r13.toBitVec.toNat = g.j ∧ s.regs.rbp.toBitVec.toNat = a.a.n - g.j ∧ g.j < a.a.n ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ Common T nd a t g

/-- The residue block's registers (all domains done). -/
def BodyRegs (nd : Nat) (a : IArgs T RecTyArgs) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ g.j = a.a.n ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ Common T nd a t g

def cuts (nd : Nat) (a : IArgs T RecTyArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_rec_ty_check" | .dom _ => "ib_rec_ty_check__dom" | .body _ => "ib_rec_ty_check__body"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (recTyIC T nd).args a s ∧ (recTyIC T nd).acc a s
    | .dom g => fun s => LoopRegs T nd a t s g
    | .body g => fun s => BodyRegs T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((recTyIC T nd).pre a t.noMem ∗ R))
    | .dom g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.n) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 g.gr) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.sr) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.r3 a.rl ∗ ROCells a.a.R ∗
        Junk a.rt g.r1 g.sL g.r2 g.gL g.r3 a.a.n ∗
        (g.sL ↦₃₂* (g.sv.map (BitVec.ofNat 32)).take g.j) ∗
        (s.regs.rbx.toBitVec ↦₃₂* (g.sv.map (BitVec.ofNat 32)).drop g.j) ∗
        (g.gL ↦₃₂* (g.gv.map (BitVec.ofNat 32)).take g.j) ∗
        (s.regs.r12.toBitVec ↦₃₂* (g.gv.map (BitVec.ofNat 32)).drop g.j) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .body g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ BitVec.ofNat 64 a.a.n) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 g.gr) ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.sr) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.r3 a.rl ∗ ROCells a.a.R ∗
        Junk a.rt g.r1 g.sL g.r2 g.gL g.r3 a.a.n ∗
        (g.sL ↦₃₂* g.sv.map (BitVec.ofNat 32)) ∗ (g.gL ↦₃₂* g.gv.map (BitVec.ofNat 32)) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64 + 1
    | .dom g => fun _ => a.a.n - g.j + 1
    | .body _ => fun _ => 0

variable {T}

theorem pre_eq (nd : Nat) (a : IArgs T RecTyArgs) (t : MachineData) :
    (recTyIC T nd).pre a t.noMem = (KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      ROCells a.a.R ∗ memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) := rfl

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (np ne no nd : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortKC T ne).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hO : (openPisIC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hnd : 64 + np ≤ nd ∧ 64 + ne ≤ nd ∧ 64 + no ≤ nd)
    (a : IArgs T RecTyArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((recTyIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hls, hlg, hlps, hdn⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  rw [pre_eq, ← hsp, frame7 h56]
  xrun hk
  have hr56 : (s.regs.rsp.toBitVec - 56#64).toNat = s.regs.rsp.toBitVec.toNat - 56 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := s.regs.rsp.toBitVec.isLt; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 56#64 - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 56#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0 := by omega
  have h14t := hsaved.2.2.2.2.1
  have h15t := hsaved.2.2.2.2.2
  xcallI hP with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨a.a.R, a.a.mode, "the type of the recursor", a.a.L, a.a.lps, a.a.s, a.a.g⟩⟩ : IArgs T PreArgs) (frame := F1)
  case hmem =>
    delta IAt streamPreIC
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, hdx, hcx, hls, hlg, hlps, hdn⟩
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + np + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact hxa
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14t
    · rw [F7.callEntry_r15]; exact h15t
    · exact any_out (by repeat (first | exact any_base _ | refine any_step ?_)) hm'
  case hret =>
  intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
  cases v1
  delta IAt streamPreIC
  dsimp only
  xrun hk
  dsimp only at hM1 hrep1
  have hφ1' : φ1 ≤ fuelTop := Nat.le_trans hφ1 hφ
  xcallK hI with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim, ⟨a.a.s, false, 0⟩⟩ : KArgs T.V HFD)
    (frame := F2)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdx, rfl, rfl, hls.ext hext1⟩
  case hrep => exact hrep1
  case hn => exact hφ1'
  case htop => exact hφ1'
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
  case hacc => exact hka1
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14t
    · rw [F7.callEntry_r15]; exact h15t
    · exact any_out (by repeat (first | exact any_base _ | refine any_step ?_)) hm'
  case hret =>
  intro s2 st σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  xrun hk
  have hφ2' : φ2 ≤ fuelTop := Nat.le_trans hφ2 hφ1'
  have hka2 : KAcc T.V a.S a.B x2 := hka1.of_geom hgeo2
  xcallK hE with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim, ⟨st, 0⟩⟩ : KArgs T.V HD) (frame := F3)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hres2.1, rfl, hres2.2⟩
  case hrep => exact hrep2
  case hn => exact hφ2'
  case htop => exact hφ2'
  case hlo => exact hlim
  case hneed => show a.lo.toNat + ne + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
  case hacc => exact hka2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14t
    · rw [F7.callEntry_r15]; exact h15t
    · exact any_out (by repeat (first | exact any_base _ | refine any_step ?_)) hm'
  case hret =>
  intro s3 lv σ3 x3 φ3 hM3 _ hrep3 hgeo3 hext3 hφ3 hext3_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  xrun hk
  have hφ3' : φ3 ≤ fuelTop := Nat.le_trans hφ3 hφ2'
  have hka3 : KAcc T.V a.S a.B x3 := hka2.of_geom hgeo3
  have hext13 : σ1.store.Ext σ3.store := hext2.trans hext3
  have hext13_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk)
  xcallI hO with (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, rt1, a.rl, ⟨a.a.n, a.a.s, 0⟩⟩ : IArgs T OpA)
    (frame := F4)
  case hmem =>
    delta IAt openPisIC
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hsi, hdx, rfl, (hls.ext hext1).ext hext13⟩
  case hrep => exact hrep3
  case htop => exact hφ3'
  case hlo => exact hlim
  case hneed => show a.lo.toNat + no + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
  case hroom => exact hroom1
  case hacc => exact hka3
  case hracc => exact hra.mono hrt1 hroom1.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14t
    · rw [F7.callEntry_r15]; exact h15t
    · exact any_out (by repeat (first | exact any_base _ | refine any_step ?_)) hm'
  case hret =>
  intro s4 v4 σ4 x4 φ4 rt2 hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt2 hroom2
  delta IAt openPisIC
  dsimp only
  dsimp only at hM4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt2 hroom2
  xrun hk
  have hφ4' : φ4 ≤ fuelTop := Nat.le_trans hφ4 hφ3'
  have hext14 : σ1.store.Ext σ4.store := hext13.trans hext4
  have hext14_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext13 hext4 hext13_pk hext4_pk)
  xcallI hO with (⟨a.S, a.B, a.fe, x4, σ4, φ4, a.lo, a.lim, a.rb, rt2, a.rl, ⟨a.a.n, a.a.g, 0⟩⟩ : IArgs T OpA)
    (frame := F5)
  case hmem =>
    delta IAt openPisIC
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hsi, hcx, rfl, (hlg.ext hext1).ext hext14⟩
  case hrep => exact hrep4
  case htop => exact hφ4'
  case hlo => exact hlim
  case hneed => show a.lo.toNat + no + 8 ≤ (s.regs.rsp.toBitVec - 56#64).toNat; omega
  case hroom => exact hroom2
  case hacc => exact hka4
  case hracc => exact hra.mono (Nat.le_trans hrt1 hrt2) hroom2.le2
  case hxacc => trivial
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14t
    · rw [F7.callEntry_r15]; exact h15t
    · exact any_out (by repeat (first | exact any_base _ | refine any_step ?_)) hm'
  case hret =>
  intro s5 v5 σ5 x5 φ5 rt3 hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt3 hroom3
  delta IAt openPisIC
  dsimp only
  dsimp only at hM5 hres5 hrep5 hgeo5 hka5 hext5 hφ5 hext5_pk hrt3 hroom3
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14t h15t (by first | rfl | exact hdf) hkept
      (Satisfies.mono (by repeat (first | exact any_base _ | refine any_step ?_)) hm)
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14t h15t (by first | rfl | exact hdf) hkept
      (Satisfies.mono (by repeat (first | exact any_base _ | refine any_step ?_)) hm)
  all_goals
    have hne4 : (s4.regs.rax.toBitVec == 0#64) = false := by assumption
    have hne5 : (s5.regs.rax.toBitVec == 0#64) = false := by assumption
    rcases v4 with _ | ⟨sv, sr⟩
    · exact absurd (BitVec.eq_of_toNat_eq (by exact hres4)) (beq_eq_false_iff_ne.1 hne4)
    rcases v5 with _ | ⟨gv, gr⟩
    · exact absurd (BitVec.eq_of_toNat_eq (by exact hres5)) (beq_eq_false_iff_ne.1 hne5)
    have hr4 : s4.regs.rax.toBitVec.toNat = sr ∧ LiveE σ4.store sr ∧ FvOK σ4.store sv := hres4
    have hr5 : s5.regs.rax.toBitVec.toNat = gr ∧ LiveE σ5.store gr ∧ FvOK σ5.store gv := hres5
    dsimp only
    rw [open_some_eq, open_some_eq]
    simp only [sepConj_assoc]
    repeat (first | rw [pure_sepConj_pure_assoc] | rw [sepConj_pure_left_comm])
    refine exitS_pure (fun hp => ?_)
    obtain ⟨⟨hgl, hg1, hg2⟩, hsl, hs1, hs2⟩ := hp
    have hn0 : a.a.n < 2 ^ 64 := by rw [← hsi]; exact BitVec.isLt _
    have h2 : (T.K a.fe knotFuel false).infer 0 a.a.s σ1 = .ok (st, σ2) := hM2
    have h3 : T.I.ensureSort a.fe 0 st σ2 = .ok (lv, σ3) := hM3
    have hC : Common T nd a t ⟨0, σ5, x5, φ5, sv, gv, sr, gr, rt1, s4.regs.rdx.toBitVec, rt2,
        s5.regs.rdx.toBitVec, rt3⟩ := by
      refine ⟨by rw [← h14t]; exact h14, by rw [← h15t]; exact h15, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, hn0, hsl, hgl, ?_, hrep5, ?_, hka5, ?_, ?_, ?_, hr4.2.2.ext hext5, hr5.2.2,
        hr4.2.1.ext hext5, hr5.2.1, ⟨hrt1, hs1, hs2, hg1, hg2⟩, hroom3⟩
      · show _ = Rem T _ _ _ _ _ _ _ 0 (a.a.n - 0) σ5
        rw [Nat.sub_zero, ← opened_eq]
        exact model_entry T a.a.mode a.fe a.a.lps a.a.n a.a.s a.a.g hM1 h2 h3 hM4 hM5
      · exact ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2))
          (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo3)) hgeo4) hgeo5
      · exact hext1.trans (hext13.trans (hext4.trans hext5))
      · exact Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)))
      · exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 ((hext13.trans hext4).trans hext5) hext1_pk
          (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext13.trans hext4) hext5 hext14_pk hext5_pk)
    have hrsi : s.regs.rsi.toBitVec = BitVec.ofNat 64 a.a.n := bv_of_toNat hsi
    have hr4v : s4.regs.rax.toBitVec = BitVec.ofNat 64 sr := bv_of_toNat hr4.1
    have hr5v : s5.regs.rax.toBitVec = BitVec.ofNat 64 gr := bv_of_toNat hr5.1
    obtain ⟨hbx, hbp, h12s, h13s, -, -⟩ := hsaved
    rw [hbx, hbp, h12s, h13s, hrsi, hr4v, hr5v]
  · have hz : s.regs.rsi.toBitVec = 0#64 := by assumption
    have hn : a.a.n = 0 := by rw [← hsi, hz]; rfl
    xcut (.body ⟨0, σ5, x5, φ5, sv, gv, sr, gr, rt1, s4.regs.rdx.toBitVec, rt2, s5.regs.rdx.toBitVec, rt3⟩)
    · unfold BodyRegs
      refine ⟨?_, hn.symm, h14t, h15t, ?_, hkept, hC⟩
      · rw [← hsp]; try bv_omega
      · first | rfl | exact hdf
    · unfold Junk
      xsep hm
  · have hnz : (s.regs.rsi.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < a.a.n := by
      have := beq_eq_false_iff_ne.1 hnz
      rcases Nat.eq_zero_or_pos a.a.n with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hsi, h]; rfl)) this
      · exact h
    xcut (.dom ⟨0, σ5, x5, φ5, sv, gv, sr, gr, rt1, s4.regs.rdx.toBitVec, rt2, s5.regs.rdx.toBitVec, rt3⟩)
    · unfold LoopRegs
      refine ⟨?_, ?_, ?_, ?_, ?_, hpos, h14t, h15t, ?_, hkept, hC⟩
      · rw [← hsp]; try bv_omega
      · simp
      · simp
      · rfl
      · rw [Nat.sub_zero]; exact hsi
      · first | rfl | exact hdf
    · simp only [List.take_zero, pointsToWords32_nil, emp_sepConj]
      unfold Junk
      xsep hm
    · omega

set_option maxHeartbeats 8000000 in
theorem r_dom {k : Nat} (hk : XInfixAt code k) (np ne no nd : Nat)
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 64 + np ≤ nd ∧ 64 + ne ≤ nd ∧ 64 + no ≤ nd)
    (a : IArgs T RecTyArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((recTyIC T nd).Outcome 0 a R ra t) (.dom g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hr12, hr13, hrbp, hjn, h14, h15, hdf, hkept, hC⟩ := hpre
  obtain ⟨hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hn64, hsl, hgl, hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hfs, hfg, hlr,
    hlg, hord, hroom⟩ := id hC
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  have hjs : g.j < g.sv.length := by omega
  have hjg : g.j < g.gv.length := by omega
  obtain ⟨i1, ty1, hv1, hl1⟩ := hfs _ (List.getElem_mem hjs)
  obtain ⟨i2, ty2, hv2, hl2⟩ := hfg _ (List.getElem_mem hjg)
  obtain ⟨hw1, hty1, hf1, hty1'⟩ := fvar_word hrep.1.wf2 hrep.1.arena hv1
  obtain ⟨hw2, hty2, hf2, hty2'⟩ := fvar_word hrep.1.wf2 hrep.1.arena hv2
  obtain ⟨o1, o2, o3, o4, o5⟩ := id hord
  have hr3l := hroom.le2
  have hbxN : s.regs.rbx.toBitVec.toNat = g.sL.toNat + 4 * g.j := by
    rw [hrbx, BitVec.toNat_add, BitVec.toNat_ofNat]; have := g.r2.isLt; omega
  have h12N : s.regs.r12.toBitVec.toNat = g.gL.toNat + 4 * g.j := by
    rw [hr12, BitVec.toNat_add, BitVec.toNat_ofNat]; have := g.r3.isLt; omega
  have a1 : RdOK s.regs.rbx.toBitVec 4 :=
    RdOK.within_wr hra.2.2.2 (by rw [BitVec.toNat_sub]; have := a.rt.isLt; omega)
  have a3 : RdOK s.regs.r12.toBitVec 4 :=
    RdOK.within_wr hra.2.2.2 (by rw [BitVec.toNat_sub]; have := a.rt.isLt; omega)
  have aB : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15, hB]; exact hka.1.2.1
  have a2 := ix_rd aB hw1 hf1
  have a4 := ix_rd aB hw2 hf2
  have hx1 := ix_val hf1
  have hx2 := ix_val hf2
  rw [drop_map_cons _ _ hjs, drop_map_cons _ _ hjg, pointsToWords32_cons, pointsToWords32_cons,
    kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15]; exact hB)]
  have hb1 : (BitVec.setWidth 64 (BitVec.ofNat 32 g.sv[g.j])).toNat + 3 < g.x.img.us.length := by
    rw [hx1]; exact hw1
  have hb2 : (BitVec.setWidth 64 (BitVec.ofNat 32 g.gv[g.j])).toNat + 3 < g.x.img.us.length := by
    rw [hx2]; exact hw2
  xrun hk
  have hd1 : (BitVec.setWidth 64
      (g.x.img.us.getD ((BitVec.setWidth 64 (BitVec.ofNat 32 g.sv[g.j])).toNat + 3) 0#32)).toNat = ty1 := by
    rw [hx1]; exact hty1
  have hd2 : (BitVec.setWidth 64
      (g.x.img.us.getD ((BitVec.setWidth 64 (BitVec.ofNat 32 g.gv[g.j])).toNat + 3) 0#32)).toNat = ty2 := by
    rw [hx2]; exact hty2
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by rw [hs0]; omega)
    rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
      rw [hs0, htsp]; bv_omega] at this
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hφ' : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
  xcallK hD with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨ty1, ty2, g.j⟩⟩ : KArgs T.V HHD)
    (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    rw [kcells_at (B' := s.regs.r15.toBitVec) (by rw [h15]; exact hB)]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs => exact ⟨hd1, hd2, hr13, hl1, hl2⟩
  case hrep => exact hrep
  case hn => exact hφ'
  case htop => exact hφ'
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact any_out (by repeat (first | exact any_base _ | refine any_step ?_)) hm'
  case hret =>
  intro s1 v σ1 x1 φ1 hM hres hrep1 hgeo1 hext1 hφ1 hext1_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
      (Satisfies.mono (by repeat (first | exact any_base _ | refine any_step ?_)) hm)
  all_goals
    have hb : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
    have hv : v = true := resB_true hres hb
    subst hv
    have hM' : (T.K a.fe knotFuel false).defeq g.j ty1 ty2 g.σ = .ok (true, σ1) := hM
    have hb64 := s.regs.rbp.toBitVec.isLt
    have hrbp' : (s.regs.rbp.toBitVec - 1#64).toNat = a.a.n - (g.j + 1) := by
      rw [BitVec.toNat_sub, hrbp]; simp only [BitVec.toNat_ofNat]; omega
    have hmod' : @recTyCheckF2 RState T.I a.a.mode a.fe a.a.lps a.a.n a.a.s a.a.g a.σ =
        Rem T a.a.mode a.fe a.a.n g.sv g.gv g.sr g.gr (g.j + 1) (a.a.n - (g.j + 1)) σ1 := by
      rw [hmod, show a.a.n - g.j = (a.a.n - (g.j + 1)) + 1 by omega]
      exact rem_step T a.a.mode a.fe a.a.n g.sv g.gv g.sr g.gr hjs hjg (fvarTypeD_fvar T hv1)
        (fvarTypeD_fvar T hv2) hM'
    have hC' : Common T nd a t ⟨g.j + 1, σ1, x1, φ1, g.sv, g.gv, g.sr, g.gr, g.r1, g.sL, g.r2, g.gL, g.r3⟩ :=
      ⟨hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hn64, hsl, hgl, hmod', hrep1,
        ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, hext.trans hext1, Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk),
        hfs.ext hext1, hfg.ext hext1, hlr.ext hext1, hlg.ext hext1, hord, hroom⟩
  · have hnz : (s.regs.rbp.toBitVec - 1#64 == 0#64) = false := by assumption
    have hlt : g.j + 1 < a.a.n := by
      have hne := beq_eq_false_iff_ne.1 hnz
      have : (s.regs.rbp.toBitVec - 1#64).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
      omega
    xcut (.dom ⟨g.j + 1, σ1, x1, φ1, g.sv, g.gv, g.sr, g.gr, g.r1, g.sL, g.r2, g.gL, g.r3⟩)
    · unfold LoopRegs
      refine ⟨htsp, ?_, ?_, ?_, hrbp', hlt, h14, h15, ?_, hkept, hC'⟩
      · show s.regs.rbx.toBitVec + 4#64 = _
        rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show s.regs.r12.toBitVec + 4#64 = _
        rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show (s.regs.r13.toBitVec + 1#64).toNat = _
        rw [BitVec.toNat_add, hr13]; simp only [BitVec.toNat_ofNat]; omega
      · first | rfl | exact hdf
    · rw [take_succ_cells _ _ _ hjs, take_succ_cells _ _ _ hjg, ← hrbx, ← hr12]
      xsep hm
    · omega
  · have hz : s.regs.rbp.toBitVec - 1#64 = 0#64 := by assumption
    have heq : g.j + 1 = a.a.n := by
      have : (s.regs.rbp.toBitVec - 1#64).toNat = 0 := by rw [hz]; rfl
      omega
    xcut (.body ⟨g.j + 1, σ1, x1, φ1, g.sv, g.gv, g.sr, g.gr, g.r1, g.sL, g.r2, g.gL, g.r3⟩)
    · unfold BodyRegs
      exact ⟨htsp, heq, h14, h15, by first | rfl | exact hdf, hkept, hC'⟩
    · have hd1 : (g.sv.map (BitVec.ofNat 32)).drop (g.j + 1) = [] := List.drop_of_length_le (by simp; omega)
      have hd2 : (g.gv.map (BitVec.ofNat 32)).drop (g.j + 1) = [] := List.drop_of_length_le (by simp; omega)
      have ht1 : (g.sv.map (BitVec.ofNat 32)).take (g.j + 1) = g.sv.map (BitVec.ofNat 32) :=
        List.take_of_length_le (by simp; omega)
      have ht2 : (g.gv.map (BitVec.ofNat 32)).take (g.j + 1) = g.gv.map (BitVec.ofNat 32) :=
        List.take_of_length_le (by simp; omega)
      rw [hd1, hd2, pointsToWords32_nil, pointsToWords32_nil] at hm
      rw [← ht1, ← ht2, take_succ_cells _ _ _ hjs, take_succ_cells _ _ _ hjg, ← hrbx, ← hr12]
      xsep hm
    · omega

set_option maxHeartbeats 8000000 in
theorem r_body {k : Nat} (hk : XInfixAt code k) (np ne no nd : Nat)
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 64 + np ≤ nd ∧ 64 + ne ≤ nd ∧ 64 + no ≤ nd)
    (a : IArgs T RecTyArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cuts T nd a R ra t).Region ((recTyIC T nd).Outcome 0 a R ra t) (.body g) := by
  xenter hk
  obtain ⟨htsp, hjn, h14, h15, hdf, hkept, hC⟩ := hpre
  obtain ⟨hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hn64, hsl, hgl, hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hfs, hfg, hlr,
    hlg, hord, hroom⟩ := id hC
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  obtain ⟨o1, o2, o3, o4, o5⟩ := id hord
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by rw [hs0]; omega)
    rwa [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by
      rw [hs0, htsp]; bv_omega] at this
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by rw [hs0]; omega)
  rw [show s0.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec by rw [hs0, htsp]; bv_omega] at hsr hsw
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hφ' : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
  have hsrN : (BitVec.ofNat 64 g.sr).toNat = g.sr := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlr) (by decide))
  have hgrN : (BitVec.ofNat 64 g.gr).toNat = g.gr := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlg) (by decide))
  have hnN : (BitVec.ofNat 64 a.a.n).toNat = a.a.n := by rw [BitVec.toNat_ofNat]; omega
  xrun hk
  xcallK hD with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨g.sr, g.gr, a.a.n⟩⟩ : KArgs T.V HHD)
    (frame := F1)
  case hmem =>
    delta ConLecheX86.F2.Prove.F7.KAt
    dsimp only
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs => exact ⟨hsrN, hgrN, hnN, hlr, hlg⟩
  case hrep => exact hrep
  case hn => exact hφ'
  case htop => exact hφ'
  case hlo => exact hlim
  case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact any_out (by repeat (first | exact any_base _ | refine any_step ?_)) hm'
  case hret =>
  intro s1 v σ1 x1 φ1 hM hres hrep1 hgeo1 hext1 hφ1 hext1_pk
  delta ConLecheX86.F2.Prove.F7.KAt
  dsimp only
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept
      (Satisfies.mono (by repeat (first | exact any_base _ | refine any_step ?_)) hm)
  have hb : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
  have hv : v = true := resB_true hres hb
  subst hv
  have hM' : (T.K a.fe knotFuel false).defeq a.a.n g.sr g.gr g.σ = .ok (true, σ1) := hM
  xend
  have hmodel : @recTyCheckF2 RState T.I a.a.mode a.fe a.a.lps a.a.n a.a.s a.a.g a.σ = .ok ((), σ1) := by
    rw [hmod, hjn, Nat.sub_self]
    exact rem_last T a.a.mode a.fe a.a.n g.sv g.gv g.sr g.gr hM'
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () σ1 x1 φ1 g.r3 (by rw [htsp]; bv_omega) (by first | rfl | exact hdf)
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmodel, trivial, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), hka.of_geom hgeo1, hext.trans hext1,
      Nat.le_trans hφ1 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk), by omega, hroom⟩ ?_
  have hsl' : (g.sv.map (BitVec.ofNat 32)).length = a.a.n := by simp [hsl]
  have hgl' : (g.gv.map (BitVec.ofNat 32)).length = a.a.n := by simp [hgl]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (room_join hsl' hgl' hord)))))))) ?_
  dsimp only
  rw [htsp, frame7s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; omega)]
  xsep hm

end Proof

/-! ## The result -/

section Result

variable [XHost] (T : TierI)

/-- `ib_rec_ty_check`'s code meets `recTyIC T nd`, relative to its five callees' contracts. -/
theorem rec_ty_meets_code {k : Nat} (hk : XInfixAt code k) (np ne no nd : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortKC T ne).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hO : (openPisIC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 64 + np ≤ nd ∧ 64 + ne ≤ nd ∧ 64 + no ≤ nd) :
    (recTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_rec_ty_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry hk np ne no nd hP hI hE hO hnd x R ra t
         | .dom g => r_dom hk np ne no nd hD hnd x R ra t g
         | .body g => r_body hk np ne no nd hD hnd x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_rec_ty_check` meets its contract (THE RESULT).** The code of `ib_rec_ty_check` read from the pinned text, placed anywhere in any host program, meets `recTyIC T nd` whenever the code at
`ib_stream_pre`, `infer`, `ensure_sort`, `ib_open_pis` and `defeq` meets those functions' contracts and `nd` covers
the stack the callees need below the frame (`hnd`): the call returns with M4b's `recTyCheck mode fe lps n s g` run
from the state the bytes stand for (the room's bytes from the entry's top to the new top given back as `memRegion`),
or ends at a give-up. -/
theorem ib_rec_ty_check_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.ib_rec_ty_check k)
    (np ne no nd : Nat)
    (hP : (streamPreIC T np).Meets 0 (Kraken.Labels.label! "ib_stream_pre"))
    (hI : (inferC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "infer"))
    (hE : (ensureSortKC T ne).Meets 0 (Kraken.Labels.label! "ensure_sort"))
    (hO : (openPisIC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hD : (defeqC T.V T.K knotFuel).Meets 0 (Kraken.Labels.label! "defeq"))
    (hnd : 64 + np ≤ nd ∧ 64 + ne ≤ nd ∧ 64 + no ≤ nd) :
    (recTyIC T nd).Meets 0 (Kraken.Labels.label! "ib_rec_ty_check") :=
  rec_ty_meets_code T (code_eq_text ▸ hk) np ne no nd hP hI hE hO hD hnd

end Result

end ConLecheX86.F2.Prove.F11.StreamRecTy

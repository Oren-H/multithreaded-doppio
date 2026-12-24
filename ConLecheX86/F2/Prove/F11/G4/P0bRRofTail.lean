-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.G4.P0bRofLend
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.Store.RoRd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRRof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)

set_option linter.unusedSectionVars false

variable [XHost] (T : TierI)

omit [XHost] in
theorem sat_pure_sepConj {φ : Prop} {P : SepProp} {m : Mem 64} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ m ⊨ P := by
  rw [pure_sepConj]
  exact ⟨fun ⟨h, ⟨hφ, hp⟩, hk⟩ => ⟨hφ, h, hp, hk⟩, fun ⟨hφ, h, hp, hk⟩ => ⟨h, ⟨hφ, hp⟩, hk⟩⟩

omit [XHost] in
theorem sepExists_pure_eq {α : Type _} (p : α → Prop) (P : α → SepProp) :
    (∃∗ x, ⌜p x⌝ ∗ P x) = ∃∗ y : {x // p x}, P y.1 := by
  ext h; constructor
  · rintro ⟨x, hx⟩; dsimp only at hx; rw [pure_sepConj] at hx; exact ⟨⟨x, hx.1⟩, hx.2⟩
  · rintro ⟨⟨x, hpx⟩, hx⟩; refine ⟨x, ?_⟩; dsimp only; rw [pure_sepConj]; exact ⟨hpx, hx⟩

theorem hsRO_sub (L : BitVec 64) (hs : List Handle) :
    HsRO L hs = ∃∗ y : {vs : List (BitVec 32) // vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)},
      ConLecheX86.Prove.F9.pointsToWords32RO L y.1 := by
  unfold HsRO; exact sepExists_pure_eq _ _

omit [XHost] in
theorem roomHas_sub (rt rt' : BitVec 64) (R : SepProp) :
    P2.RoomHas rt rt' R = ∃∗ y : {J : SepProp // R ∗ J ⊢ memRegion rt (rt'.toNat - rt.toNat)}, R ∗ y.1 := by
  unfold P2.RoomHas; exact sepExists_pure_eq _ _

@[xside] theorem MemRd.of_words32RO_ix0 {P F : SepProp} {a idx ea e : BitVec 64} {vs : List (BitVec 32)}
    (hk : ea = e) (hf : X86WP.Heap.Ix0Form e a idx 4) (h : P ⊢ ConLecheX86.Prove.F9.pointsToWords32RO a vs ∗ F)
    (hb : idx.toNat < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (vs.getD idx.toNat 0#32) := by
  subst hk; simp only [X86WP.Heap.Ix0Form] at hf; subst hf
  rw [ConLecheX86.Prove.F9.words32RO_splitB a idx vs hb] at h
  refine X86WP.Heap.MemRd.of_pts32RO (F := ConLecheX86.Prove.F9.pointsToWords32RO a (vs.take idx.toNat) ∗
    ConLecheX86.Prove.F9.pointsToWords32RO (a + idx * 4#64 + 4#64) (vs.drop (idx.toNat + 1)) ∗ F) (entails_trans h ?_)
  rw [show ∀ A B C D : SepProp, ((A ∗ B ∗ C) ∗ D) = (B ∗ (A ∗ C ∗ D)) from fun A B C D => by ac_rfl]
  exact entails_refl _

omit [XHost] in
/-- A word of a list rewritten at another index is read back unchanged (for the stepper's normaliser: the frame's
words written by `movq`, read at other offsets). -/
theorem getD_set_ne64 (l : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

omit [XHost] in
/-- The same as a normaliser lemma: the index test is decided on the literals (`Nat.reduceEqDiff`, `reduceIte`). -/
@[xnorm] theorem getD_set64_ite (l : List (BitVec 64)) (i j : Nat) (v d : BitVec 64) :
    (l.set i v).getD j d = if i = j then (if j < l.length then v else d) else l.getD j d := by
  split
  · rename_i h; subst h
    rw [List.getD_eq_getElem?_getD]
    split
    · rw [List.getElem?_set_self ‹_›]; rfl
    · rw [List.getElem?_eq_none (by simp; lia)]; rfl
  · exact getD_set_ne64 l i j v d ‹_›

theorem hsOut_sub (L : BitVec 64) (hs : List Handle) :
    P1.HsOut L hs = ∃∗ y : {vs : List (BitVec 32) // vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)},
      X86WP.Heap.pointsToWords32 L y.1 := by
  unfold P1.HsOut; exact sepExists_pure_eq _ _

/-- A u32 cell of a list read as a handle: the handle at the same index. -/
theorem getD_toNat {vs : List (BitVec 32)} {hs : List Handle} (hv : vs.map BitVec.toNat = hs) (j : Nat)
    (hj : j < vs.length) : (vs.getD j 0#32).toNat = hs.getD j 0 := by
  subst hv
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

omit [XHost] in
theorem getD_mem {hs : List Handle} {j : Nat} (hj : j < hs.length) : hs.getD j 0 ∈ hs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

/-! ## The model's steps -/

omit [XHost] in
theorem am_bind_ok {α β : Type} {x : AM RState α} {f : α → AM RState β} {a : α} {σ σ' : RState}
    (h : x σ = .ok (a, σ')) : (x >>= f) σ = f a σ' := by
  show StateT.bind x f σ = _
  simp only [StateT.bind, h]
  rfl

omit [XHost] in
theorem am_bind_inv {α β : Type} {x : AM RState α} {f : α → AM RState β} {b : β} {σ σ' : RState}
    (h : (x >>= f) σ = .ok (b, σ')) : ∃ a σ1, x σ = .ok (a, σ1) ∧ f a σ1 = .ok (b, σ') := by
  change StateT.bind x f σ = _ at h
  simp only [StateT.bind] at h
  revert h
  cases hx : x σ with
  | error e => intro h; exact nomatch h
  | ok p => intro h; exact ⟨p.1, p.2, rfl, h⟩

omit [XHost] in
theorem classRecOf_some {recCls : List Nat} {cvGs : List CValH} {t r : Nat} (hr : r < cvGs.length)
    (heq : recCls.getD r 0 = t) (hnot : ∀ r', r' < r → recCls.getD r' 0 ≠ t) :
    classRecOf recCls cvGs t = some (cvGs.getD r default).name := by
  unfold classRecOf
  have : (List.range cvGs.length).find? (fun r => recCls.getD r 0 == t) = some r := by
    rw [List.find?_range_eq_some]
    refine ⟨by simpa [List.getD_eq_getElem?_getD] using heq, List.mem_range.2 hr, fun j hj => ?_⟩
    have := hnot j hj
    simpa [List.getD_eq_getElem?_getD] using this
  rw [this]; rfl

omit [XHost] in
theorem classRecOf_none {recCls : List Nat} {cvGs : List CValH} {t : Nat}
    (hnot : ∀ r', r' < cvGs.length → recCls.getD r' 0 ≠ t) : classRecOf recCls cvGs t = none := by
  unfold classRecOf
  have : (List.range cvGs.length).find? (fun r => recCls.getD r 0 == t) = none := by
    rw [List.find?_range_eq_none]
    intro j hj
    have := hnot j hj
    simpa [List.getD_eq_getElem?_getD] using this
  rw [this]; rfl

variable {T} in
theorem mkAppN_cons (f a : Handle) (cs : List Handle) :
    @mkAppNF2 RState T.I f (a :: cs) = (do let g ← @internEF2 RState T.I (.app f a); @mkAppNF2 RState T.I g cs) := rfl

variable {T} in
theorem mkAppN_append_ok {f g h : Handle} {as bs : List Handle} {σ σ1 σ2 : RState}
    (h1 : @mkAppNF2 RState T.I f as σ = .ok (g, σ1)) (h2 : @mkAppNF2 RState T.I g bs σ1 = .ok (h, σ2)) :
    @mkAppNF2 RState T.I f (as ++ bs) σ = .ok (h, σ2) := by
  induction as generalizing f σ with
  | nil =>
    have e : @mkAppNF2 RState T.I f [] σ = .ok (f, σ) := rfl
    rw [e] at h1; cases h1; exact h2
  | cons a as ih =>
    rw [List.cons_append, mkAppN_cons]
    rw [mkAppN_cons] at h1
    obtain ⟨g', σ', hg, hr⟩ := am_bind_inv h1
    rw [am_bind_ok hg]
    exact ih hr

variable {T} in
theorem mkAppN_single_ok {f a h : Handle} {σ σ' : RState}
    (h1 : @internEF2 RState T.I (.app f a) σ = .ok (h, σ')) : @mkAppNF2 RState T.I f [a] σ = .ok (h, σ') := by
  rw [mkAppN_cons, am_bind_ok h1]; rfl

omit [XHost] in
theorem mapM_length_ok {f : Handle → AM RState Handle} : ∀ {xs bs : List Handle} {σ σ' : RState},
    xs.mapM f σ = .ok (bs, σ') → bs.length = xs.length
  | [], bs, σ, σ', h => by
    have e : ([] : List Handle).mapM f σ = .ok ([], σ) := rfl
    rw [e] at h; cases h; rfl
  | x :: xs, bs, σ, σ', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, σ1, hb, h⟩ := am_bind_inv h
    obtain ⟨bs', σ2, hbs, h⟩ := am_bind_inv h
    have hq := mapM_length_ok hbs
    change Except.ok (b :: bs', σ2) = _ at h
    cases h
    simp [hq]

omit [XHost] in
variable {T} in
theorem exprGetD_ok {xs : List Handle} {i : Nat} (h : i < xs.length) (σ : RState) :
    @exprGetDF2 RState T.I xs i σ = .ok (xs.getD i 0, σ) := by
  unfold exprGetDF2
  rw [List.getElem?_eq_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

omit [XHost] in
theorem name_at {vsN : List (BitVec 32)} {cvGs : List CValH} (hv : vsN.map BitVec.toNat = cvGs.map (·.name))
    {r : Nat} (hr : r < cvGs.length) : (vsN.getD r 0#32).toNat = (cvGs.getD r default).name := by
  have hl : vsN.length = cvGs.length := by simpa using congrArg List.length hv
  have hr' : r < vsN.length := by lia
  have h1 := congrArg (fun l => l[r]?) hv
  simp only [List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr',
    Option.map_some, Option.some.injEq] at h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr',
    List.getElem?_eq_getElem hr]
  exact h1

omit [XHost] in
/-- A `movl`'s value, zero-extended. -/
theorem rtn64_32 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := x.isLt; lia)

omit [XHost] in
/-- `movl %eax, %e..`: a handle in `rax` below `2^32` read back through the low half. -/
theorem tn_eax {x : BitVec 64} {v : Nat} (h : x.toNat = v) (hv : v < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 x)).toNat = v := by
  rw [rtn64_32, BitVec.toNat_setWidth, h]; exact Nat.mod_eq_of_lt hv

omit [XHost] in
theorem rsat_ex {α : Sort _} {P : α → SepProp} {m : Mem 64} : (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x :=
  ⟨fun ⟨h, ⟨x, hx⟩, hk⟩ => ⟨x, h, hx, hk⟩, fun ⟨x, h, hx, hk⟩ => ⟨h, ⟨x, hx⟩, hk⟩⟩

omit [XHost] in
theorem sat_swap {m : Mem 64} {P X Y Q : SepProp} (hm : m ⊨ P) (hP : P ⊢ X ∗ Q) (h : X ⊢ Y) : m ⊨ Y ∗ Q :=
  Satisfies.mono (entails_trans hP (sepConj_mono_left h)) hm

/-- An owned list of handles at its cells (the twin of `hsRO_eq_of`). -/
theorem hsOut_eq_of {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)} (hv : vs.map BitVec.toNat = hs)
    (hr : RdOK L (4 * vs.length)) : P1.HsOut L hs = X86WP.Heap.pointsToWords32 L vs := by
  ext h
  simp only [P1.HsOut]
  constructor
  · rintro ⟨vs', hw⟩
    dsimp only at hw
    rw [pure_sepConj] at hw
    obtain ⟨⟨hv', _⟩, hp⟩ := hw
    have e : vs' = vs := (List.map_inj_right (fun a b h => BitVec.eq_of_toNat_eq h)).mp (hv'.trans hv.symm)
    subst e; exact hp
  · intro hp
    refine ⟨vs, ?_⟩
    dsimp only
    rw [pure_sepConj]; exact ⟨⟨hv, hr⟩, hp⟩

omit [XHost] in
theorem rbytes_disj_swap {A : BitVec 64} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length) {K : Heap}
    (hd : (Heap.bytesK .rw A bs).Disjoint K) : (Heap.bytesK .rw A bs').Disjoint K := by
  refine ⟨fun x => ?_, fun x => Or.inl rfl⟩
  by_cases hx : (x - A).toNat < bs.length
  · have h1 := hd.1 x
    simp only [Heap.bytesK, dif_pos hx] at h1
    rcases h1 with h1 | h1 | ⟨b, h1, -⟩
    · exact absurd h1 (by simp)
    · exact Or.inr (Or.inl h1)
    · cases h1
  · left
    simp only [Heap.bytesK, dif_neg (show ¬ (x - A).toNat < bs'.length by lia)]

omit [XHost] in
theorem rregion_swap {A rt : BitVec 64} {n : Nat} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length)
    {K : Heap} (hr : (memRegion rt n).holds ((Heap.bytesK .rw A bs).union K)) :
    (memRegion rt n).holds ((Heap.bytesK .rw A bs').union K) := by
  obtain ⟨f, hf⟩ := hr
  have hp := congrArg Heap.phys hf
  have hm := congrArg Heap.mapped hf
  refine ⟨fun x => if hx : (x - A).toNat < bs'.length then bs'[(x - A).toNat] else f x, ?_⟩
  show _ = regionHeap rt n _
  apply Heap.ext
  · funext x
    have hpx := congrFun hp x
    simp only [Heap.union_phys, regionHeap] at hpx ⊢
    by_cases hx : (x - A).toNat < bs'.length
    · have hx' : (x - A).toNat < bs.length := by lia
      simp only [Heap.bytesK, dif_pos hx', Option.some_or] at hpx
      simp only [Heap.bytesK, dif_pos hx, Option.some_or]
      by_cases hin : InRegion rt n x
      · simp [hin, hx]
      · simp [hin] at hpx
    · have hx' : ¬ (x - A).toNat < bs.length := by lia
      simp only [Heap.bytesK, dif_neg hx', Option.none_or] at hpx
      simp only [Heap.bytesK, dif_neg hx, Option.none_or]
      try simp only [hx, dite_false]
      exact hpx
  · funext x
    have hmx := congrFun hm x
    simp only [Heap.union_mapped, Heap.bytesK_mapped] at hmx ⊢
    exact hmx

omit [XHost] in
theorem rbytes_frame_swap {A rt : BitVec 64} {n : Nat} {bs bs' : List (BitVec 8)} (hl : bs'.length = bs.length)
    {K : SepProp} (h : ((A ↦ₛ bs) ∗ K) ⊢ memRegion rt n) : ((A ↦ₛ bs') ∗ K) ⊢ memRegion rt n := by
  intro hh hx
  obtain ⟨h1, h2, hd, rfl, h1x, h2k⟩ := hx
  obtain ⟨hlen, rfl⟩ := pointsToBytes_holds.1 h1x
  have hd0 : (Heap.bytesK .rw A bs).Disjoint h2 := rbytes_disj_swap hl.symm hd
  have hr := h _ ⟨_, h2, hd0, rfl, pointsToBytes_holds.2 ⟨by lia, rfl⟩, h2k⟩
  exact rregion_swap hl hr

/-- The bytes of a u32 list, little-endian. -/
def rw32bytes : List (BitVec 32) → List (BitVec 8)
  | [] => []
  | v :: vs => bytesW .W32 v ++ rw32bytes vs

omit [XHost] in
theorem rw32bytes_length (vs : List (BitVec 32)) : (rw32bytes vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [rw32bytes, List.length_append, bytesW_length, ih, List.length_cons]
    show 4 + 4 * vs.length = 4 * (vs.length + 1); lia

omit [XHost] in
theorem rptw32_eq_bytes (A : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 A vs = (A ↦ₛ rw32bytes vs) := by
  induction vs generalizing A with
  | nil => rfl
  | cons v vs ih =>
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons, rw32bytes, pointsToBytes_append, ih,
      ← ptsW_eq .W32 A v, bytesW_length]
    rfl

omit [XHost] in
/-- A u32 list inside the room's records rewritten with one of the same length. -/
theorem rw32_room_swap {F J : SepProp} {A rt : BitVec 64} {n : Nat} {vs vs' : List (BitVec 32)}
    (hl : vs'.length = vs.length)
    (h : (F ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs) ∗ J ⊢ memRegion rt n) :
    (F ∗ ConLecheX86.Prove.Store.pointsToWords32 A vs') ∗ J ⊢ memRegion rt n := by
  have e : ∀ X : SepProp, (F ∗ X) ∗ J = X ∗ (F ∗ J) := fun X => by ac_rfl
  rw [e, rptw32_eq_bytes] at h ⊢
  exact rbytes_frame_swap (by rw [rw32bytes_length, rw32bytes_length, hl]) h

omit [XHost] in
theorem rwords32_splitB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs =
      ((a + j * 4#64) ↦₃₂ vs.getD j.toNat 0#32) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 a (vs.take j.toNat) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mul_comm]
  have := ConLecheX86.Prove.Store.words32_cell a vs j.toNat hj
  rw [e] at this; exact this

omit [XHost] in
theorem rwords32_setB (a j : BitVec 64) (vs : List (BitVec 32)) (hj : j.toNat < vs.length) (v : BitVec 32) :
    ((a + j * 4#64) ↦₃₂ v) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 a (vs.take j.toNat) ∗
          ConLecheX86.Prove.Store.pointsToWords32 (a + j * 4#64 + 4#64) (vs.drop (j.toNat + 1))) =
      ConLecheX86.Prove.Store.pointsToWords32 a (vs.set j.toNat v) := by
  have e : BitVec.ofNat 64 (4 * j.toNat) = j * 4#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    rw [Nat.mul_comm]
  have := ConLecheX86.Prove.Store.words32_cell_set a vs j.toNat hj v
  rw [e] at this; exact this

omit [XHost] in
/-- The stack area at the entry's `rsp` (`r + 152`): the area below the frame, the 15 locals, the four saved words. -/
theorem rframe_area {lo r : BitVec 64} (h : lo.toNat + 152 ≤ (r + 152#64).toNat) :
    memRegion lo ((r + 152#64).toNat - lo.toNat) = memRegion r 120 ∗ (memRegion (r + 120#64) 8 ∗
      (memRegion (r + 128#64) 8 ∗ (memRegion (r + 136#64) 8 ∗ (memRegion (r + 144#64) 8 ∗
        memRegion lo (r.toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 152) h]
  have e0 : r + 152#64 - BitVec.ofNat 64 152 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hle : (r + 152#64).toNat = r.toNat + 152 := by
    have := (r + 152#64).isLt
    rw [BitVec.toNat_add] at h ⊢; simp only [BitVec.toNat_ofNat] at h ⊢; lia
  have e1 : (r + 152#64).toNat - 152 - lo.toNat = r.toNat - lo.toNat := by lia
  rw [e0, e1, show (152 : Nat) = 120 + 32 from rfl, memRegion_split _ 120 32 (by lia),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by lia),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by lia),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by lia)]
  have f1 : r + BitVec.ofNat 64 120 = r + 120#64 := rfl
  have f2 : r + 120#64 + BitVec.ofNat 64 8 = r + 128#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have f3 : r + 128#64 + BitVec.ofNat 64 8 = r + 136#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have f4 : r + 136#64 + BitVec.ofNat 64 8 = r + 144#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [f1, f2, f3, f4]
  simp only [sepConj_assoc]

omit [XHost] in
theorem rlocals_region (r : BitVec 64) (lw : List (BitVec 64)) (hl : lw.length = 15) :
    (r ↦₆₄* lw) ⊢ memRegion r 120 := by
  rw [pointsToWords64_eq_pointsToBytes]
  have := pointsToBytes_memRegion r (unpackL lw)
  rwa [unpackL_length, hl] at this

/-- The argument records of `ib_class_gen_rule` as the region holds them (GRO's and CctRO's pure parts out, the
names and recCls lists closed), folded back. -/
theorem rxc_fold (nd : Nat) (a : IArgs T GrA) (cw : List (BitVec 64))
    (hgp : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧
      G4T.MinorSlot.RdFits a.a.q.rd a.a.q.Ps ∧ RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length))
    (hcp : CctOK a.a.x cw ∧ RdOK a.a.xA 24 ∧ RdOK (cctKinds cw) (8 * a.a.x.kinds.length)) :
    (((a.a.G ↦₆₄ᵣ* a.a.q.gw) ∗ HsRO (gParams a.a.q.gw) a.a.g.params ∗ msRO (gMS a.a.q.gw) a.a.g.cls ∗
        HsRO (gFormers a.a.q.gw) a.a.g.formerTys ∗
        G4T.MinorSlot.RdRO (gRD a.a.q.gw) a.a.q.rd a.a.g.cls.length a.a.q.SA a.a.q.RC a.a.q.Ps ∗
        CtorsRO (gCtors a.a.q.gw) a.a.g.ctors ∗ HsRO (gPre a.a.q.gw) a.a.g.pre) ∗
      HsRO a.a.namesA (a.a.cvGs.map (·.name)) ∗ HsRO a.a.q.RC a.a.q.rd.recCls ∗ (a.a.xA ↦₆₄ᵣ* cw) ∗
        (cctKinds cw ↦₆₄ᵣ* a.a.x.kinds.map kindWord)) ⊢ (genRuleSig nd).xcells a.a := by
  simp only [genRuleSig, GRO, GROw, CctRO]
  refine sepConj_mono (pure_intro hgp) (sepConj_mono_right (sepConj_mono_right ?_))
  exact Entails.sepExists_right cw (pure_intro hcp)

theorem rret_none (nd : Nat) (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t s st : MachineData)
    (lw : List (BitVec 64)) (b0 b1 b2 b3 : BitVec 64) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (htsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 152#64)
    (hlo : a.lo.toNat + 152 ≤ t.regs.rsp.toBitVec.toNat) (hlwl : lw.length = 15)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 160#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec = 0#64)
    (hres : grM T a a.σ = .ok (none, σ') ∧ KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hm : st.dmem ⊨ (((s.regs.rsp.toBitVec + 152#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 144#64) ↦₆₄ b0) ∗
        ((s.regs.rsp.toBitVec + 136#64) ↦₆₄ b1) ∗ ((s.regs.rsp.toBitVec + 128#64) ↦₆₄ b2) ∗
        ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ b3) ∗ (s.regs.rsp.toBitVec ↦₆₄* lw)) ∗
      KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ (genRuleSig nd).xcells a.a ∗
      memRegion a.rt (rt'.toNat - a.rt.toNat) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) :
    (genRuleC T nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  obtain ⟨hmod, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := hres
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ' x' φ' rt' ?_ hdf hsaved hkept
    ⟨hmod, show st.regs.rax.toBitVec.toNat = 0 by rw [hrax]; rfl, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ ?_
  · rw [hrsp, htsp, BitVec.add_assoc]; rfl
  · have hlo' : a.lo.toNat + 152 ≤ (s.regs.rsp.toBitVec + 152#64).toNat := htsp ▸ hlo
    rw [htsp, rframe_area hlo']
    have hm' := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
      (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (rlocals_region _ _ hlwl))))))) hm
    simp only [genRuleSig] at hm' ⊢
    xsep hm'

theorem bindOut_noRO : ∀ a v s rt rt', SepProp.NoRO (P1.bindSig.out a v s rt rt') := by
  intro a v s rt rt'
  simp only [P1.bindSig, P1.HsOut]
  exact (SepProp.NoRO.pure _).sepConj ((SepProp.NoRO.sepExists fun _ =>
    (SepProp.NoRO.pure _).sepConj (words32_noRO _ _)).sepConj (SepProp.NoRO.memRegion _ _))

theorem clOut_noRO (nd : Nat) : ∀ a v s rt rt', SepProp.NoRO ((closeLamsSig nd).out a v s rt rt') := by
  intro a v s rt rt'
  exact SepProp.NoRO.pure _

/-- **The model at `calls` after the recursive field `i`**: the rof cut's rest with the seven calls' answers. -/
theorem gdone_next (a : IArgs T GrA) (g : GG T) {rn : Handle}
    (hcls : classRecOf a.a.q.rd.recCls a.a.cvGs g.t = some rn) (hgi : g.i < g.fvs.length)
    {v1 v2 v3 v4 v5 v7 : Handle} {bs : List Handle} {σ1 σ2 σ3 σ4 σ5 σ6 σ7 : RState}
    (h1 : @mkAppNF2 RState T.I (g.fvs.getD g.i 0) g.xs g.σ = .ok (v1, σ1))
    (h2 : @internEF2 RState T.I (.const rn a.a.rlvls) σ1 = .ok (v2, σ2))
    (h3 : @mkAppNF2 RState T.I v2 g.pv σ2 = .ok (v3, σ3))
    (h4 : @mkAppNF2 RState T.I v3 g.idx σ3 = .ok (v4, σ4))
    (h5 : @internEF2 RState T.I (.app v4 v1) σ4 = .ok (v5, σ5))
    (h6 : g.xs.mapM (@ClassGen.binder RState T.I a.a.g) σ5 = .ok (bs, σ6))
    (h7 : @closeLamsF2 RState T.I bs (rP T a + nF T a) v5 σ6 = .ok (v7, σ7))
    (hd : GDone T a (do
      match classRecOf a.a.q.rd.recCls a.a.cvGs g.t with
      | none => pure none
      | some rn => do
        let f ← @exprGetDF2 RState T.I g.fvs g.i
        let fx ← @mkAppNF2 RState T.I f g.xs
        let rc ← @internEF2 RState T.I (.const rn a.a.rlvls)
        let app ← @mkAppNF2 RState T.I rc (g.pv ++ g.idx ++ [fx])
        let bs ← g.xs.mapM (@ClassGen.binder RState T.I a.a.g)
        let call ← @closeLamsF2 RState T.I bs (rP T a + nF T a) app
        grFromCalls T a g.s g.fvs g.ws g.pv (g.i + 1) (g.ihs ++ [call])) g.σ) :
    GDone T a (grFromCalls T a g.s g.fvs g.ws g.pv (g.i + 1) (g.ihs ++ [v7])) σ7 := by
  intro v σ' h
  apply hd v σ'
  simp only [hcls]
  rw [am_bind_ok (exprGetD_ok hgi _), am_bind_ok h1, am_bind_ok h2,
    am_bind_ok (mkAppN_append_ok (mkAppN_append_ok h3 h4) (mkAppN_single_ok h5)), am_bind_ok h6, am_bind_ok h7]
  exact h

omit [XHost] in
/-- H's words after `H[l] := call`: the first `l + 1` stand for `ihs ++ [call]`. -/
theorem w32_step {w32 : List (BitVec 32)} {ihs : List Handle} {v : BitVec 32} {c : Handle}
    (hl : ihs.length < w32.length) (hw : ∀ j, j < ihs.length → (w32.getD j 0#32).toNat = ihs.getD j 0)
    (hv : v.toNat = c) :
    ∀ j, j < (ihs ++ [c]).length → ((w32.set ihs.length v).getD j 0#32).toNat = (ihs ++ [c]).getD j 0 := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j ihs.length with h | h
  · have e1 : (w32.set ihs.length v).getD j 0#32 = w32.getD j 0#32 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia)]
    have e2 : (ihs ++ [c]).getD j 0 = ihs.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    rw [e1, e2]; exact hw j h
  · have hj' : j = ihs.length := by lia
    subst hj'
    have e1 : (w32.set ihs.length v).getD ihs.length 0#32 = v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hl]; rfl
    have e2 : (ihs ++ [c]).getD ihs.length 0 = c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [e1, e2]; exact hv

omit [XHost] in
theorem live_append {st : Store} {ihs : List Handle} {c : Handle} (h : ∀ x ∈ ihs, LiveE st x) (hc : LiveE st c) :
    ∀ x ∈ ihs ++ [c], LiveE st x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact hc

omit [XHost] in
theorem rlt32_of_decodeLs {st : Store} (hwf : st.WF) {h : Handle} (hd : (st.decodeLs h).isSome) : h < 2 ^ 32 := by
  have hne : st.viewLs? h ≠ none := by
    intro h0
    rw [Store.decodeLs, h0] at hd
    simp at hd
  unfold Store.viewLs? at hne
  split at hne
  · exact (handle_bounds hwf ‹_›).2
  · exact absurd rfl hne

/-- **A callee's give-up** inside the region: the function's give-up (its frame `R` kept beside anything). -/
theorem gr_end (nd : Nat) (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) {s : MachineData}
    {F X : SepProp} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hF : anyHeap ∗ F ⊢ R ∗ X) :
    ∀ (ra' a' : Int64) (s' : MachineData), ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra').noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) →
      Runs a' s' ((gcuts T nd a R ra t).Tgt ((genRuleC T nd).Outcome 0 a R ra t) n) := by
  intro ra' a' s' hg hm'
  refine Runs.done (Or.inl ?_)
  refine ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept (end_any' hm' hF)
  · rw [F7.callEntry_r14]; exact h14
  · rw [F7.callEntry_r15]; exact h15

/-- A weaker memory assertion for `wpS` (as `wpS_sat_pure` without the pure part). -/
theorem wpS_sat_imp {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : wpS p Q E s (SepProp.Satisfies P'))
    (hi : ∀ m, SepProp.Satisfies P m → SepProp.Satisfies P' m) : wpS p Q E s (SepProp.Satisfies P) :=
  fun m hm => h m (hi m hm)

/-- A pure fact of the memory assertion, read without changing the assertion. -/
theorem twpS_sat_fact {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (he : P ⊢ ⌜φ⌝ ∗ anyHeap)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m hm

omit [XHost] in
theorem tpa_here {φ : Prop} {Q : SepProp} : (⌜φ⌝ ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem tpa_r {φ : Prop} {P Q : SepProp} (h : Q ⊢ ⌜φ⌝ ∗ anyHeap) : (P ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [sepConj_pure_left_comm]
  exact sepConj_mono_right (entails_anyHeap _)

omit [XHost] in
theorem tpa_l {φ : Prop} {P Q : SepProp} (h : P ⊢ ⌜φ⌝ ∗ anyHeap) : (P ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := by
  rw [sepConj_comm]; exact tpa_r h

omit [XHost] in
/-- The store family's u32 list is the heap layer's (P0bRPvLib's `st_w32`, the same text). -/
theorem tst_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => rw [Store.pointsToWords32_cons, ih]; rfl

/-- `ib_gen_binders`' answer and its padding are the bytes `[rt, rt6)`. -/
theorem tbs_region {rt rt6 : BitVec 64} {vsB : List (BitVec 32)} {n : Nat} (hl : vsB.length = n)
    (h6 : rt6.toNat = rt.toNat + round8 (4 * n)) :
    X86WP.Heap.pointsToWords32 rt vsB ∗ memRegion (rt + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ⊢
      memRegion rt (rt6.toNat - rt.toNat) := by
  have h8 : 4 * n ≤ round8 (4 * n) := by unfold round8; lia
  have := rt6.isLt
  rw [← tst_w32, show rt6.toNat - rt.toNat = 4 * n + (round8 (4 * n) - 4 * n) by lia,
    memRegion_split _ _ _ (by lia)]
  refine sepConj_mono_left ?_
  have := words32_region rt vsB (by lia)
  rwa [hl] at this

omit [XHost] in
theorem tadd_ofNat_sub {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by lia : b.toNat - a.toNat < 2 ^ 64)]
  rw [show a.toNat + (b.toNat - a.toNat) = b.toNat by lia, Nat.mod_eq_of_lt this]

omit [XHost] in
theorem tregion_join {a b c : BitVec 64} (hab : a.toNat ≤ b.toNat) (hbc : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by lia,
    memRegion_split _ _ _ (by lia), tadd_ofNat_sub hab]

/-- **The room at `calls` after the recursive field**: the rof cut's records with H's words replaced (same length),
the IHP's records and the old rest `J` kept in the new rest, with `ib_gen_binders`' answer and padding at
`[g.rt, rt6)`; `ib_close_lams` gave the room back (`rt7 = rt6`). -/
theorem troom_next {g : GG T} {rtA rt6 rt7 : BitVec 64} {J : SepProp} {vsB w' : List (BitVec 32)} {n : Nat}
    (hJ : rofRm T g ∗ J ⊢ memRegion rtA (g.rt.toNat - rtA.toNat)) (hart : rtA.toNat ≤ g.rt.toNat)
    (hl : vsB.length = n) (h6 : rt6.toNat = g.rt.toNat + round8 (4 * n)) (h7 : rt7.toNat = rt6.toNat)
    (hw' : w'.length = g.w32.length) :
    (P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗ P1.HsOut (g.lw.getD 4 0#64) g.pv ∗
        ConLecheX86.Prove.Store.pointsToWords32 (g.lw.getD 5 0#64) w') ∗
      ((((g.lw.getD 8 0#64 ↦₆₄* g.iw) ∗ P1.HsOut (ihpXs g.iw) g.xs ∗ P1.HsOut (ihpIdx g.iw) g.idx) ∗ J) ∗
        (X86WP.Heap.pointsToWords32 g.rt vsB ∗
          memRegion (g.rt + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n))) ⊢
      memRegion rtA (rt7.toNat - rtA.toNat) := by
  have hb := tbs_region hl h6
  have h66 : g.rt.toNat ≤ rt6.toNat := by lia
  rw [show rt7.toNat - rtA.toNat = rt6.toNat - rtA.toNat by lia, ← tregion_join hart h66, ← sepConj_assoc]
  refine sepConj_mono ?_ hb
  have hJ' := hJ
  simp only [rofRm, callsRm] at hJ'
  have e1 : ∀ X : SepProp, ((P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗
      P1.HsOut (g.lw.getD 4 0#64) g.pv ∗ X) ∗ (g.lw.getD 8 0#64 ↦₆₄* g.iw) ∗ P1.HsOut (ihpXs g.iw) g.xs ∗
      P1.HsOut (ihpIdx g.iw) g.idx) ∗ J =
      ((P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗ P1.HsOut (g.lw.getD 4 0#64) g.pv) ∗ X) ∗
        (((g.lw.getD 8 0#64 ↦₆₄* g.iw) ∗ P1.HsOut (ihpXs g.iw) g.xs ∗ P1.HsOut (ihpIdx g.iw) g.idx) ∗ J) :=
    fun X => by simp only [sepConj_assoc]
  have e2 : ∀ X : SepProp, (P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗
      P1.HsOut (g.lw.getD 4 0#64) g.pv ∗ X) ∗
      (((g.lw.getD 8 0#64 ↦₆₄* g.iw) ∗ P1.HsOut (ihpXs g.iw) g.xs ∗ P1.HsOut (ihpIdx g.iw) g.idx) ∗ J) =
      ((P1.HsOut (g.lw.getD 2 0#64) g.fvs ∗ P1.HsOut (g.lw.getD 3 0#64) g.ws ∗ P1.HsOut (g.lw.getD 4 0#64) g.pv) ∗ X) ∗
        (((g.lw.getD 8 0#64 ↦₆₄* g.iw) ∗ P1.HsOut (ihpXs g.iw) g.xs ∗ P1.HsOut (ihpIdx g.iw) g.idx) ∗ J) :=
    fun X => by simp only [sepConj_assoc]
  rw [e1] at hJ'
  rw [e2]
  exact rw32_room_swap hw' hJ'

omit [XHost] in
/-- The low half of a word after a 32-bit store at its byte 0 is the stored value. -/
theorem lo32_putW (x : BitVec 64) (v : BitVec 32) : BitVec.setWidth 32 (putW x 0 Width.W32 v) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_putW x 0 Width.W32 v (by decide)]
  simp only [Width.bytes, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.mul_one, Nat.zero_add]
  have := v.isLt
  lia

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem rof_tail {k' : Nat} (hk : XInfixAt gCode k') (nd : Nat)
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hcl : (closeLamsC T nd).Meets 0 (Kraken.Labels.label! "ib_close_lams"))
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GG T) (r : Nat)
    (s : MachineData) (hpre : RofRegs T nd a t s g r) (hrn : r < a.a.cvGs.length)
    (hrecr : a.a.q.rd.recCls.getD r 0 = g.t)
    (u : MachineData) (lw4 : List (BitVec 64)) (hfr : GFrame T nd a t u lw4) (hsp : u.regs.rsp = s.regs.rsp)
    (hlw4 : ∀ j, j ≠ 9 → j ≠ 10 → lw4.getD j 0#64 = g.lw.getD j 0#64)
    (hlw10 : (lw4.getD 10 0#64).toNat = r)
    {v1 v2 v3 v4 : Handle} {σ1 σ2 σ3 σ4 : RState}
    (hlw9 : (BitVec.setWidth 32 (lw4.getD 9 0#64)).toNat = v1)
    (hrax : u.regs.rax.toBitVec.toNat = v4) (x4 : KImg T.V) (φ4 : Nat)
    (h1 : @mkAppNF2 RState T.I (g.fvs.getD g.i 0) g.xs g.σ = .ok (v1, σ1))
    (h2 : @internEF2 RState T.I (.const (a.a.cvGs.getD r default).name a.a.rlvls) σ1 = .ok (v2, σ2))
    (h3 : @mkAppNF2 RState T.I v2 g.pv σ2 = .ok (v3, σ3))
    (h4 : @mkAppNF2 RState T.I v3 g.idx σ3 = .ok (v4, σ4))
    (hrep4 : KRep T.V a.fe x4 σ4) (hg4 : KGeom T.V g.x x4) (hxg4 : g.σ.store.Ext σ4.store)
    (hx14 : σ1.store.Ext σ4.store)
    (hxg4_pk : ConLecheX86.F2.Prove.F7.KPadsKept g.σ.store σ4.store g.x.img x4.img) (hφ4 : φ4 ≤ a.φ) (hlv1 : LiveE σ1.store v1) (hlv4 : LiveE σ4.store v4) :
    wpS (List.drop 26 ConLecheX86.F2.Prove.F11.G4.P0bCode.g10)
      (fun s' => Runs (Host.addrOf (k' + ConLecheX86.F2.Prove.F11.G4.P0bCode.g0.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g1.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g2.length +
        ConLecheX86.F2.Prove.F11.G4.P0bCode.g3.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g4.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g5.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g6.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g7.length +
        ConLecheX86.F2.Prove.F11.G4.P0bCode.g8.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g9.length + ConLecheX86.F2.Prove.F11.G4.P0bCode.g10.length)) s'
        ((gcuts T nd a R ra t).Tgt ((genRuleC T nd).Outcome 0 a R ra t)
          (2 ^ 34 + (nF T a - g.i) * (a.a.cvGs.length + 2) + a.a.cvGs.length - r)))
      (fun a' s' => Runs a' s' ((gcuts T nd a R ra t).Tgt ((genRuleC T nd).Outcome 0 a R ra t)
          (2 ^ 34 + (nF T a - g.i) * (a.a.cvGs.length + 2) + a.a.cvGs.length - r)))
      u (SepProp.Satisfies (gMem T a R ra t s lw4 x4 φ4 g.rt (rofRm T g))) := by
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hlwl, hlw0⟩,
    ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, ⟨hs, hhit, hnohit, hfl, hwl, hfvlive, hwslive, hlw1⟩, hlw7, hi, hpvl,
    hpvlive, hlw6, hihl, hihlive, hw32l, hHin, hw32, hkind, hlw13, hlw12, hxsl, hxslive, hidxlive, hiok, hIin, hrcx,
    hrdx, hr, hrax0, hnot, hdone⟩ := hpre
  obtain ⟨htspu, hrbxu, hrbpu, hr12u, hr13u, h14u, h15u, hdfu, hkeptu, -, -, -, -, hlwlu, hlw0u⟩ := hfr
  obtain ⟨-, -, ⟨hdi, hsi, hdx, hcx, hr8, hr9, hnrc, hcv, hlvls, hglive, hcct, hnames⟩, hrep0, hφt, hlim, hneed,
    hroom0⟩ := id hargs
  obtain ⟨hka0, hra0, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 152#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 152) (by lia)
  rw [hts] at hsr hsw
  rw [← hsp] at hsr hsw hs152 hts htsp
  have hal0 : u.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea a.lo (u.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 160) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = u.regs.rsp.toBitVec - 8#64 by
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have e5 := hlw4 5 (by decide) (by decide)
  have e6 := hlw4 6 (by decide) (by decide)
  have e7 := hlw4 7 (by decide) (by decide)
  have e8 := hlw4 8 (by decide) (by decide)
  have e12 := hlw4 12 (by decide) (by decide)
  simp only [gMem, gFrameMem, rofRm, callsRm, genRuleSig, GRO, GROw, CctRO]
  rw [← hsp]
  refine twpS_sat_fact (tpa_r (tpa_r (tpa_r (tpa_r (tpa_l (tpa_l tpa_here)))))) (fun hf => ?_)
  rw [pure_sepConj_of_true hf, sepExists_pure_eq, roomHas_sub]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_ex (entails_refl _) fun ⟨J, hJ⟩ => wpS_sat_ex (entails_refl _) fun ⟨cw, hcw, hrdC, hrdK⟩ => ?_
  dsimp only
  rw [hsOut_sub (ihpXs g.iw)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sat_ex (entails_refl _) fun ⟨vsX, hvX, hrdX⟩ => ?_
  dsimp only
  have hgi : g.i < g.fvs.length := by lia
  have hgwl : a.a.q.gw.length = 8 := hf.1.len
  have hcwl : cw.length = 3 := hcw.len
  have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a := by
    rw [rtn64_32]; exact hf.1.npre
  have hnf : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = nF T a := by
    rw [rtn64_32]; exact hcw.nf
  have hrP32 : rP T a < 2 ^ 32 := by
    have h1 := (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)).isLt
    rw [rtn64_32] at hnp; lia
  have hnF32 : nF T a < 2 ^ 32 := by
    have h1 := (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)).isLt
    rw [rtn64_32] at hnf; lia
  have htele : g.tele < 2 ^ 32 := by
    have hl : g.i < a.a.x.kinds.length := by rw [hcw.nkinds]; exact hi
    have hkm : a.a.x.kinds.getD g.i .ordinary ∈ a.a.x.kinds := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    have := hcw.kinds _ hkm
    simp only [hkind] at this
    exact this.2
  have hjA : (lw4.getD 6 0#64).toNat < g.w32.length := by rw [e6]; lia
  have hwrH : WrOK (lw4.getD 5 0#64 + lw4.getD 6 0#64 * 4#64) 4 := by
    have hw : WrOK (g.lw.getD 5 0#64) (4 * nF T a) := by
      refine WrOK.within hra0.2.2.2 ?_
      have := hHin.1; have := hHin.2; have := hroom.le2
      have := (g.lw.getD 5 0#64).isLt
      simp only [BitVec.toNat_sub]; lia
    refine hw.within ?_
    rw [e5, e6, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_mul, hlw6]
    simp only [BitVec.toNat_ofNat]
    lia
  have hrdIW : RdOK (lw4.getD 8 0#64) 24 := by
    rw [e8]
    refine RdOK.within_wr hra0.2.2.2 ?_
    have := hIin.1; have := hIin.2; have := hroom.le2
    have := (g.lw.getD 8 0#64).isLt
    simp only [BitVec.toNat_sub]; lia
  have hrdG : RdOK u.regs.rbx.toBitVec 64 := hrbxu ▸ hf.2.1
  have hrdXc : RdOK u.regs.rbp.toBitVec 24 := hrbpu ▸ hrdC
  have hφ0 : φ4 ≤ fuelTop := Nat.le_trans hφ4 hφt
  have hv4 : v4 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep4.1.wf2 hlv4
  have hv1 : v1 < 2 ^ 32 := by rw [← hlw9]; exact BitVec.isLt _
  have hSu : u.regs.r14.toBitVec = a.S := by rw [h14u]; exact hS
  have hBu : u.regs.r15.toBitVec = a.B := by rw [h15u]; exact hB
  have hka4 : KAcc T.V a.S a.B x4 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg4
  rw [← e5, ← e8, rwords32_splitB (lw4.getD 5 0#64) (lw4.getD 6 0#64) g.w32 hjA, ← hrbxu, ← hrbpu]
  have hM := And.intro h1 (And.intro h2 (And.intro h3 h4))
  clear h1 h2 h3 h4
  first
    | (conv in List.drop 26 ConLecheX86.F2.Prove.F11.G4.P0bCode.g10 => simp only [ConLecheX86.F2.Prove.F11.G4.P0bCode.g10, List.drop_succ_cons, List.drop_zero])
    | (show wpS (_ :: _) _ _ _ _)
  xrun hk
  xcallK hap with (@ConLecheX86.F2.Prove.F7.KArgs.mk T.V HH a.S a.B a.fe x4 σ4 φ4 false a.lo a.lim ⟨v4, v1⟩) (frame := F5)
  case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
  case h14 => exact (congrArg (·.toBitVec) h14u).trans hS
  case h15 => exact (congrArg (·.toBitVec) h15u).trans hB
  case hregs =>
    refine ⟨?_, ?_, hlv4, LiveE.ext hx14 hlv1⟩
    · first | exact tn_eax hrax hv4
    · exact (show (BitVec.setWidth 64 (BitVec.setWidth 32 (lw4.getD 9 0#64))).toNat = v1 by
        rw [rtn64_32]; exact hlw9)
  case hrep => exact hrep4
  case hn => exact hφ0
  case htop => exact hφ0
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
  case hacc => exact hka4
  case hxacc => trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdfu
  case hend => exact gr_end T nd a R ra t _ h14u h15u hkeptu (by xent)
  case hret =>
    intro s5 v5 σ5 x5 φ5 hm5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    obtain ⟨hrax5, hlv5⟩ := hres5
    have hrax5' : s5.regs.rax.toBitVec.toNat = v5 := hrax5
    have hv5 : v5 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep5.1.wf2 hlv5
    have hxa5 : a.σ.store.Ext σ5.store := (hext.trans hxg4).trans hext5
    have hxa5_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ5.store a.x.img x5.img :=
      ConLecheX86.F2.Prove.F7.KPadsKept.trans (hext.trans hxg4) hext5
        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hxg4 hext_pk hxg4_pk) hext5_pk
    have hxg5 : g.σ.store.Ext σ5.store := hxg4.trans hext5
    have hg5 : KGeom T.V g.x x5 := hg4.trans hgeo5
    have hφa5 : φ5 ≤ a.φ := Nat.le_trans hφ5 hφ4
    have hka5 : KAcc T.V a.S a.B x5 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hg5
    have hracc5 : IbRoomAcc a.S g.rt a.rl := IbRoomAcc.mono hra0 hrt hroom.le2
    have hiwl : g.iw.length = 3 := hiok.len
    have hM5 := And.intro hm5 hM
    clear hm5 hM
    first
      | (conv in List.drop _ ConLecheX86.F2.Prove.F11.G4.P0bCode.g10 => simp only [ConLecheX86.F2.Prove.F11.G4.P0bCode.g10, List.drop_succ_cons, List.drop_zero])
      | (show wpS (_ :: _) _ _ _ _)
    refine wpS_mov (OpRdM.of_rm RdM.reg32) (WrM.mem AddrEq.base_disp
      (RoRd.wr_lo32 (a := u.regs.rsp.toBitVec) (ws := lw4) (i := 11) (c := 88) (by xent) rfl (by lia))
      (hsw.sub 88 4 (by decide))) ?_
    xnorm
    xrun hk
    xcallIL bindOut_noRO hbd with
      (⟨a.S, a.B, a.fe, x5, σ5, φ5, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨ihpXs g.iw, g.xs⟩⟩ : IArgs T P1.BindA)
      (X86WP.Heap.pointsToWords32 (ihpXs g.iw) vsX)
      (ConLecheX86.Prove.F9.pointsToWords32RO (ihpXs g.iw) vsX) emp (frame := F6)
    case hl => exact RofLend.lends_w32 _ _
    case hx => exact RofLend.hsRO_of_words hvX hrdX
    case hdup => rw [sepConj_emp]; exact entails_refl _
    case hmem => simp only [IAt]; xent
    case h14 => exact (congrArg (·.toBitVec) h14u).trans hS
    case h15 => exact (congrArg (·.toBitVec) h15u).trans hB
    case hregs =>
      refine ⟨?_, ?_, by show g.xs.length < 2 ^ 32; lia, fun h hh => LiveE.ext hxg5 (hxslive h hh)⟩
      · first | rfl | (simp only [ihpXs]; rfl)
      · first
          | (show (lw4.getD 12 0#64).toNat = g.xs.length; rw [e12]; lia)
    case hrep => exact hrep5
    case htop => exact Nat.le_trans hφa5 hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 32 + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka5
    case hracc => exact hracc5
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdfu
    case hend => exact gr_end T nd a R ra t _ h14u h15u hkeptu (by xent)
    case hret =>
      intro s6 bs σ6 x6 φ6 rt6 hm6 hres6 hrep6 hgeo6 hka6 hext6 hφ6 hext6_pk hrt6 hroom6
      simp only [IAt, P1.bindSig]
      rw [hsOut_sub g.rt bs]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_sat_ex (entails_refl _) fun ⟨vsB, hvB, hrdB⟩ => ?_
      dsimp only
      simp only [sepConj_assoc, sepConj_pure_left_comm]
      refine wpS_sat_pure (entails_refl _) fun ⟨hrax6, hrt6'⟩ => ?_
      have hbl : bs.length = g.xs.length := mapM_length_ok hm6
      have hxa6 : a.σ.store.Ext σ6.store := hxa5.trans hext6
      have hxa6_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ6.store a.x.img x6.img :=
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa5 hext6 hxa5_pk hext6_pk
      have hxg6 : g.σ.store.Ext σ6.store := hxg5.trans hext6
      have hφa6 : φ6 ≤ a.φ := Nat.le_trans hφ6 hφa5
      have hart6 : a.rt.toNat ≤ rt6.toNat := Nat.le_trans hrt hrt6
      have hracc6 : IbRoomAcc a.S rt6 a.rl := IbRoomAcc.mono hra0 hart6 hroom6.le2
      have hM6 := And.intro hm6 hM5
      clear hm6 hM5
      first
        | (conv in List.drop _ ConLecheX86.F2.Prove.F11.G4.P0bCode.g10 => simp only [ConLecheX86.F2.Prove.F11.G4.P0bCode.g10, List.drop_succ_cons, List.drop_zero])
        | (show wpS (_ :: _) _ _ _ _)
      xstep 2
      refine FixRun.wpS_rdU (RoRd.ro_hi (a := u.regs.rbx.toBitVec) (ea := u.regs.rbx.toBitVec + 52#64) (ws := a.a.q.gw) (i := 6)
        (by xent) (RoRd.off_eq _ rfl (by decide)) (by lia)) fun hGd => ?_
      have hGa : RdOK (u.regs.rbx.toBitVec + 52#64) 4 := hrdG.sub 52 4 (by decide)
      refine FixRun.wpS_rdU (RoRd.ro_hi (a := u.regs.rbp.toBitVec) (ea := u.regs.rbp.toBitVec + 4#64) (ws := cw) (i := 0)
        (by xent) (RoRd.off_eq _ rfl (by decide)) (by lia)) fun hCd => ?_
      have hCa : RdOK (u.regs.rbp.toBitVec + 4#64) 4 := hrdXc.sub 4 4 (by decide)
      xrun hk
      clear hGd hGa hCd hCa
      xcallIL (clOut_noRO nd) hcl with
        (⟨a.S, a.B, a.fe, x6, σ6, φ6, a.lo, a.lim, a.rb, rt6, a.rl,
          ⟨g.rt, bs, rP T a + nF T a, v5⟩⟩ : IArgs T P0b.ClA)
        (X86WP.Heap.pointsToWords32 g.rt vsB) (ConLecheX86.Prove.F9.pointsToWords32RO g.rt vsB) emp
        (frame := F7)
      case hl => exact RofLend.lends_w32 _ _
      case hx => exact RofLend.hsRO_of_words hvB hrdB
      case hdup => rw [sepConj_emp]; exact entails_refl _
      case hmem => simp only [IAt]; xent
      case h14 => exact (congrArg (·.toBitVec) h14u).trans hS
      case h15 => exact (congrArg (·.toBitVec) h15u).trans hB
      case hregs =>
        refine ⟨?_, ?_, ?_, ?_, by show bs.length < 2 ^ 62; lia, LiveE.ext hext6 hlv5, hres6⟩
        · first | exact hrax6
        · first
            | (show (lw4.getD 12 0#64).toNat = bs.length; rw [e12]; lia)
        · first
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a + nF T a; rw [BitVec.toNat_add, hnp, hnf]; lia)
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32)) + BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = rP T a + nF T a; rw [BitVec.toNat_add, hnp, hnf]; lia)
        · first
            | exact tn_eax hrax5' hv5
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (putW (lw4.getD 11 0#64) 0 Width.W32
                (BitVec.setWidth 32 s5.regs.rax.toBitVec) >>> 0))).toNat = v5
               rw [BitVec.ushiftRight_zero, lo32_putW]; exact tn_eax hrax5' hv5)
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (putW (lw4.getD 11 0#64) 0 Width.W32
                (BitVec.setWidth 32 s5.regs.rax.toBitVec)))).toNat = v5
               rw [lo32_putW]; exact tn_eax hrax5' hv5)
            | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (if 11 < lw4.length then putW (lw4.getD 11 0#64) 0 Width.W32
                (BitVec.setWidth 32 s5.regs.rax.toBitVec) else 0#64))).toNat = v5
               rw [if_pos (by rw [hlwlu]; decide), lo32_putW]; exact tn_eax hrax5' hv5)
      case hrep => exact hrep6
      case htop => exact Nat.le_trans hφa6 hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + (nd + 64) + 8 ≤ u.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom6
      case hacc => exact hka6
      case hracc => exact hracc6
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdfu
      case hend => exact gr_end T nd a R ra t _ h14u h15u hkeptu (by xent)
      case hret =>
        intro s7 v7 σ7 x7 φ7 rt7 hm7 hres7 hrep7 hgeo7 hka7 hext7 hφ7 hext7_pk hrt7 hroom7
        simp only [IAt, closeLamsSig]
        simp only [sepConj_assoc, sepConj_pure_left_comm]
        refine wpS_sat_pure (entails_refl _) fun hrt77 => ?_
        have hM7 := And.intro hm7 hM6
        clear hm7 hM6
        first
          | (conv in List.drop _ ConLecheX86.F2.Prove.F11.G4.P0bCode.g10 => simp only [ConLecheX86.F2.Prove.F11.G4.P0bCode.g10, List.drop_succ_cons, List.drop_zero])
          | (show wpS (_ :: _) _ _ _ _)
        xrun hk
        obtain ⟨hm7, hm6, hm5, h1, h2, h3, h4⟩ := hM7
        obtain ⟨hrax7, hlv7⟩ := hres7
        have hrax7' : s7.regs.rax.toBitVec.toNat = v7 := hrax7
        have hv7 : v7 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep7.1.wf2 hlv7
        have hxa7 : a.σ.store.Ext σ7.store := hxa6.trans hext7
        have hxa7_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ7.store a.x.img x7.img :=
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hxa6 hext7 hxa6_pk hext7_pk
        have hxg7 : g.σ.store.Ext σ7.store := hxg6.trans hext7
        have hsv7 : (BitVec.setWidth 32 s7.regs.rax.toBitVec).toNat = v7 := by
          rw [BitVec.toNat_setWidth, hrax7']; exact Nat.mod_eq_of_lt hv7
        have hm5' : @internEF2 RState T.I (.app v4 v1) σ4 = .ok (v5, σ5) := by
          rw [tier_internE T]; exact hm5
        have hcls := classRecOf_some hrn hrecr hnot
        have hgd := gdone_next T a g hcls hgi h1 h2 h3 h4 hm5' hm6 hm7 hdone
        have hrt67 : rt7.toNat = rt6.toNat := hrt77
        have hvBl : vsB.length = g.xs.length := by rw [← hbl, ← hvB, List.length_map]
        have hJ' := troom_next T (g := g) hJ hrt hvBl hrt6' hrt67
          (w' := g.w32.set (lw4.getD 6 0#64).toNat (BitVec.setWidth 32 s7.regs.rax.toBitVec)) (by simp)
        xcut (.calls ⟨σ7, x7, φ7, rt7, (((lw4.set 11 (putW (lw4.getD 11 0#64) 0 Width.W32 (BitVec.setWidth 32 s5.regs.rax.toBitVec))).set 6 (lw4.getD 6 0#64 + 1#64)).set 7 (lw4.getD 7 0#64 + 1#64)), g.s, g.fvs, g.ws, g.pv, g.ihs ++ [v7], g.i + 1,
          g.w32.set (lw4.getD 6 0#64).toNat (BitVec.setWidth 32 s7.regs.rax.toBitVec), g.t, g.tele, g.xs, g.idx, g.iw⟩)
        case pre =>
          refine ⟨⟨htsp, hrbxu, hrbpu, hr12u, hr13u, h14u, h15u, ?_, hkeptu, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
              ?_, ?_⟩,
            ⟨hrep7, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hg5) (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo6 hgeo7)),
              hka7, hxa7, Nat.le_trans hφ7 hφa6, hxa7_pk, Nat.le_trans hart6 (by lia), hroom7⟩,
            ⟨hs, hhit, hnohit, hfl, hwl, fun h hh => LiveE.ext hxg7 (hfvlive h hh),
              fun h hh => LiveE.ext hxg7 (hwslive h hh), ?_⟩,
            ?_, by show g.i + 1 ≤ nF T a; lia, hpvl, fun h hh => LiveE.ext hxg7 (hpvlive h hh), ?_,
            by show (g.ihs ++ [v7]).length ≤ g.i + 1; simp only [List.length_append, List.length_singleton]; lia,
            live_append (fun h hh => LiveE.ext hxg7 (hihlive h hh)) hlv7, by simp [hw32l], ?_, ?_, hgd⟩
          · first | rfl | exact hdfu
          · simp [hlwlu]
          · simp only [getD_set64_ite, List.length_set, hlwlu]; exact hlw0u
          · simp only [getD_set64_ite, List.length_set, hlwlu]; rw [hlw4 1 (by decide) (by decide)]; exact hlw1
          · simp +decide only [getD_set64_ite, List.length_set, hlwlu, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, ite_true, ite_false]
            rw [BitVec.toNat_add, e7, hlw7]; simp only [BitVec.toNat_ofNat]; lia
          · simp +decide only [getD_set64_ite, List.length_set, hlwlu, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, ite_true, ite_false]
            rw [BitVec.toNat_add, e6, hlw6]; simp only [BitVec.toNat_ofNat, List.length_append,
              List.length_singleton]; lia
          · simp +decide only [getD_set64_ite, List.length_set, hlwlu, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, ite_true, ite_false]
            rw [e5]; exact ⟨hHin.1, by have := hHin.2; lia⟩
          · dsimp only
            rw [e6, hlw6]
            exact w32_step (by lia) hw32 hsv7
        case mem =>
          rw [← hsOut_eq_of hvX hrdX, hrbxu, hrbpu, e5, e8] at hm
          simp +decide only [gMem, gFrameMem, callsRm, genRuleSig, GRO, GROw, CctRO, getD_set64_ite, List.length_set,
            hlwlu, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, ite_true, ite_false]
          try rw [← hsp]
          rw [hlw4 2 (by decide) (by decide), hlw4 3 (by decide) (by decide), hlw4 4 (by decide) (by decide), e5]
          rw [pure_sepConj_of_true hf, sepExists_pure_eq, roomHas_sub]
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          refine rsat_ex.2 ⟨⟨_, hJ'⟩, rsat_ex.2 ⟨⟨cw, hcw, hrdC, hrdK⟩, ?_⟩⟩
          dsimp only
          rw [← rwords32_setB (g.lw.getD 5 0#64) (lw4.getD 6 0#64) g.w32 hjA]
          first | xsep hm
        case meas =>
          have e : (nF T a - g.i) * (a.a.cvGs.length + 2) =
              (nF T a - (g.i + 1)) * (a.a.cvGs.length + 2) + (a.a.cvGs.length + 2) := by
            rw [show nF T a - g.i = (nF T a - (g.i + 1)) + 1 by lia, Nat.succ_mul]
          simp only [callsMeas]
          lia

end ConLecheX86.F2.Prove.F11.G4.P0bRRof

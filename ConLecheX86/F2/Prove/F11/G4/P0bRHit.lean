import ConLecheX86.F2.Prove.F11.G4.P0bCuts
import ConLecheX86.F2.Prove.F11.G4.P0bCLFacts
import ConLecheX86.F2.Prove.F11.G4.P0bGFacts
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.G4.P0bRPvLib
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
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
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.Store.RoRd

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P0bRHit
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4

open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.Prove.F11.G4.P0b
open ConLecheX86.F2.Prove.F11.G4.P0b ConLecheX86.F2.Prove.F11.G4.P0bCuts
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open ConLecheX86.Prove.F11.G4.P0bCuts hiding clCode clM clR gSlots grM nF rP
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4
open ConLecheX86.F2.Prove.F11.G4.P0bCode (code)
open ConLecheX86.Prove.F11.G4T.MinorSlot (slotArrRO slotCellsRO slotCellsRO_eq SlotCellsRO slotKind slotM slotA
  slotB SlotFits RdFits)

/-- `code` with its two halves unfolded: the append tree of all the blocks (what the loop tactics walk). -/
def codeF : Program := (ConLecheX86.F2.Prove.F11.G4.P0bCode.c0 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c1 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c2 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c3 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.c4) ++
  (ConLecheX86.F2.Prove.F11.G4.P0bCode.g0 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g1 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g2 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g3 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g4 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g5 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g6 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g7 ++
    ConLecheX86.F2.Prove.F11.G4.P0bCode.g8 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g9 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g10 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g11 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g12 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g13 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g14 ++
    ConLecheX86.F2.Prove.F11.G4.P0bCode.g15 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g16 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g17 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g18 ++ ConLecheX86.F2.Prove.F11.G4.P0bCode.g19)

/-! ## The model: the hit, and the runs up to `pv` -/

section Model

theorem zip_range_getElem {sl : List ClassSlot} {i : Nat} (h : i < ((List.range sl.length).zip sl).length) :
    ((List.range sl.length).zip sl)[i] = (i, sl.getD i default) := by
  have hi : i < sl.length := by simpa using h
  rw [List.getElem_zip, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem find_none {sl : List ClassSlot} {c C : Nat} {p : Nat × ClassSlot → Bool}
    (h : ∀ j, j < sl.length → hitP c C (sl.getD j default) = false) (hp : ∀ x, p x = hitP c C x.2) :
    ((List.range sl.length).zip sl).find? p = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [zip_range_getElem, hp]
  have hi' : i < sl.length := by simpa using hi
  show ¬ hitP c C (sl.getD i default) = true
  rw [h i hi']; decide

theorem find_some {sl : List ClassSlot} {c C s : Nat} {p : Nat × ClassSlot → Bool} (hs : s < sl.length)
    (hh : hitP c C (sl.getD s default) = true) (hb : ∀ j, j < s → hitP c C (sl.getD j default) = false)
    (hp : ∀ x, p x = hitP c C x.2) :
    ((List.range sl.length).zip sl).find? p = some (s, sl.getD s default) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by rw [hp]; exact hh, s, by simpa using hs, zip_range_getElem _, fun j hj => ?_⟩
  rw [zip_range_getElem, hp]
  show (!hitP c C (sl.getD j default)) = true
  rw [hb j hj]; rfl

/-- The state monad's runs (as M3b's `RM.bind_ok`, for any state and error type). -/
theorem SM.bind_ok {σ ε α β : Type} {x : StateT σ (Except ε) α} {f : α → StateT σ (Except ε) β} {s s' : σ}
    {r : β} : (x >>= f) s = .ok (r, s') ↔ ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (r, s') := by
  simp only [bind, StateT.bind]
  cases h : x s with
  | error e => simp [Except.bind]
  | ok p =>
    obtain ⟨a, s₁⟩ := p; simp only [Except.bind]
    exact ⟨fun h => ⟨a, s₁, rfl, h⟩, fun ⟨_, _, h1, h2⟩ => by cases h1; exact h2⟩

theorem SM.pure_ok {σ ε α : Type} {a r : α} {s s' : σ} :
    (pure a : StateT σ (Except ε) α) s = .ok (r, s') ↔ r = a ∧ s' = s := by
  show Except.ok (a, s) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem SM.throw_ok {σ ε α : Type} {e : ε} {r : α} {s s' : σ} :
    ¬ ((throw e : StateT σ (Except ε) α) s = .ok (r, s')) := by
  intro h; cases h

variable [XHost] (T : TierI)

/-- No hit: the model's answer is none, the state unchanged. -/
theorem cgr_none (a : IArgs T GrA)
    (h : ∀ j, j < (gSlots T a).length → hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j default) = false)
    (σ0 : RState) : grM T a σ0 = .ok (none, σ0) := by
  unfold grM classGenRuleF2
  rw [find_none h]
  · rfl
  · intro x; rcases x with ⟨_, sl⟩; cases sl <;> rfl

/-- The hit at `s`: the model is `ib_open_pis`, the domains walk, then the rest from the prefix variables. -/
theorem cgr_hit (a : IArgs T GrA) {s : Nat} (hs : s < (gSlots T a).length)
    (hh : hitP a.a.c a.a.x.cv.name ((gSlots T a).getD s default) = true)
    (hb : ∀ j, j < s → hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j default) = false) :
    grM T a = (do
      match ← @openPisAtFvarsFF2 RState T.I a.a.x.nF a.a.x.tyD a.a.g.pre.length with
      | none => pure none
      | some (fvs, _) =>
        match ← @targetPiDomsWithF2 RState T.I fvs a.a.x.tyN with
        | none => pure none
        | some ws => grFromPV T a s fvs ws [] 0) := by
  unfold grM classGenRuleF2
  rw [find_some hs hh hb]
  · simp only [grFromPV, grFromCalls, grTail, List.drop_zero, List.nil_append, Nat.sub_zero]
    rfl
  · intro x; rcases x with ⟨_, sl⟩; cases sl <;> rfl

theorem gdone_pv (a : IArgs T GrA) {s : Nat} (hs : s < (gSlots T a).length)
    (hh : hitP a.a.c a.a.x.cv.name ((gSlots T a).getD s default) = true)
    (hb : ∀ j, j < s → hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j default) = false)
    {fvs ws : List Handle} {r : Handle} {σ1 σ2 : RState}
    (hop : @openPisAtFvarsFF2 RState T.I a.a.x.nF a.a.x.tyD a.a.g.pre.length a.σ = .ok (some (fvs, r), σ1))
    (hpd : @targetPiDomsWithF2 RState T.I fvs a.a.x.tyN σ1 = .ok (some ws, σ2)) :
    GDone T a (grFromPV T a s fvs ws [] 0) σ2 := by
  intro v σ' h
  rw [cgr_hit T a hs hh hb]
  exact SM.bind_ok.2 ⟨_, _, hop, SM.bind_ok.2 ⟨_, _, hpd, h⟩⟩

theorem grm_op_none (a : IArgs T GrA) {s : Nat} (hs : s < (gSlots T a).length)
    (hh : hitP a.a.c a.a.x.cv.name ((gSlots T a).getD s default) = true)
    (hb : ∀ j, j < s → hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j default) = false) {σ1 : RState}
    (hop : @openPisAtFvarsFF2 RState T.I a.a.x.nF a.a.x.tyD a.a.g.pre.length a.σ = .ok (none, σ1)) :
    grM T a a.σ = .ok (none, σ1) := by
  rw [cgr_hit T a hs hh hb]
  exact SM.bind_ok.2 ⟨_, _, hop, rfl⟩

theorem grm_pd_none (a : IArgs T GrA) {s : Nat} (hs : s < (gSlots T a).length)
    (hh : hitP a.a.c a.a.x.cv.name ((gSlots T a).getD s default) = true)
    (hb : ∀ j, j < s → hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j default) = false)
    {fvs : List Handle} {r : Handle} {σ1 σ2 : RState}
    (hop : @openPisAtFvarsFF2 RState T.I a.a.x.nF a.a.x.tyD a.a.g.pre.length a.σ = .ok (some (fvs, r), σ1))
    (hpd : @targetPiDomsWithF2 RState T.I fvs a.a.x.tyN σ1 = .ok (none, σ2)) :
    grM T a a.σ = .ok (none, σ2) := by
  rw [cgr_hit T a hs hh hb]
  exact SM.bind_ok.2 ⟨_, _, hop, SM.bind_ok.2 ⟨_, _, hpd, rfl⟩⟩

/-- The domains walk answers one domain per field. -/
theorem tpdw_len : ∀ (xs : List Handle) (e : Handle) (σ σ' : RState) (ds : List Handle),
    @targetPiDomsWithF2 RState T.I xs e σ = .ok (some ds, σ') → ds.length = xs.length
  | [], e, σ, σ', ds, h => by
    have := (SM.pure_ok.1 h).1
    cases this; rfl
  | x :: xs, e, σ, σ', ds, h => by
    rw [@targetPiDomsWithF2.eq_2 RState T.I] at h
    obtain ⟨tg, σa, -, h⟩ := SM.bind_ok.1 h
    split at h
    · obtain ⟨vb, σb, -, h⟩ := SM.bind_ok.1 h
      split at h
      · exact absurd h SM.throw_ok
      · obtain ⟨b', σc, -, h⟩ := SM.bind_ok.1 h
        obtain ⟨r, σd, hr, h⟩ := SM.bind_ok.1 h
        split at h
        · rename_i ds'
          have e1 := (SM.pure_ok.1 h).1
          cases e1
          simp [tpdw_len xs _ _ _ _ hr]
        · cases (SM.pure_ok.1 h).1
    · cases (SM.pure_ok.1 h).1

end Model

/-! ## The SLOT array around slot `j` -/

theorem addr24_succ (A : BitVec 64) (j : Nat) :
    A + 24#64 + BitVec.ofNat 64 (24 * j) = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * j) = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  congr 1
  lia

theorem addr24_next (A : BitVec 64) (j : Nat) :
    A + BitVec.ofNat 64 (24 * j) + 24#64 = A + BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * (j + 1))
  rw [BitVec.ofNat_add_ofNat]
  exact congrArg _ (by lia)

theorem slotArr_split [XHost] (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)) (j : Nat)
    (hj : j < sls.length) (hP : Ps.length = sls.length) :
    slotArrRO A sls Ps =
      slotArrRO A (sls.take j) (Ps.take j) ∗ (slotCellsRO (A + BitVec.ofNat 64 (24 * j)) sls[j] (Ps.getD j 0#64) ∗
        slotArrRO (A + BitVec.ofNat 64 (24 * j) + 24#64) (sls.drop (j + 1)) (Ps.drop (j + 1))) := by
  induction j generalizing A sls Ps with
  | zero =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, _ =>
      simp [slotArrRO]
  | succ j ih =>
    match sls, Ps, hP with
    | sl :: sls, P :: Ps, hP =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hP hj
      have := ih (A + 24#64) sls Ps (by lia) hP
      simp only [slotArrRO, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ,
        List.getD_cons_succ]
      rw [this, addr24_succ, sepConj_assoc]

/-! ## The compares of the scan, on the model's slot -/

theorem setWidth64_slot32 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem hitn_kind {c C : Nat} {sl : ClassSlot} (h : (slotKind sl == 1#32) = false) : hitP c C sl = false := by
  cases sl with
  | motive _ => rfl
  | minor => simp [slotKind] at h

theorem hitn_b {c C : Nat} {sl : ClassSlot} {r8 : BitVec 64} (hfit : SlotFits sl) (hr8 : r8.toNat = c)
    (h : (BitVec.setWidth 64 (slotB sl) == r8) = false) : hitP c C sl = false := by
  cases sl with
  | motive _ => rfl
  | minor c' C' ihs =>
    obtain ⟨hc', -, -, -⟩ := hfit
    have hne : BitVec.setWidth 64 (BitVec.ofNat 32 c') ≠ r8 := fun e => by simp [slotB, e] at h
    have : c' ≠ c := by
      intro e; apply hne; apply BitVec.eq_of_toNat_eq; rw [setWidth64_slot32 hc', hr8, e]
    simp [hitP, this]

theorem hitn_a {c C : Nat} {sl : ClassSlot} {r11 : BitVec 64} (hfit : SlotFits sl)
    (hr11 : (BitVec.setWidth 32 r11).toNat = C)
    (h : (slotA sl == BitVec.setWidth 32 r11) = false) : hitP c C sl = false := by
  cases sl with
  | motive _ => rfl
  | minor c' C' ihs =>
    obtain ⟨-, hC', -, -⟩ := hfit
    have hne : BitVec.ofNat 32 C' ≠ BitVec.setWidth 32 r11 := fun e => by simp [slotA, e] at h
    have : C' ≠ C := by
      intro e; apply hne; apply BitVec.eq_of_toNat_eq; rw [hr11, BitVec.toNat_ofNat, ← e]
      exact Nat.mod_eq_of_lt hC'
    simp [hitP, this]

theorem hit_yes {c C : Nat} {sl : ClassSlot} {r8 r11 : BitVec 64} (hfit : SlotFits sl) (hr8 : r8.toNat = c)
    (hr11 : (BitVec.setWidth 32 r11).toNat = C) (hk : slotKind sl = 1#32)
    (hb : BitVec.setWidth 64 (slotB sl) = r8) (ha : slotA sl = BitVec.setWidth 32 r11) : hitP c C sl = true := by
  cases sl with
  | motive _ => simp [slotKind] at hk
  | minor c' C' ihs =>
    obtain ⟨hc', hC', -, -⟩ := hfit
    simp only [slotB, slotA] at hb ha
    have e1 : c' = c := by rw [← hr8, ← hb, setWidth64_slot32 hc']
    have e2 : C' = C := by
      rw [← hr11, ← ha, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt hC').symm
    simp [hitP, e1, e2]

theorem slots_getD {rs gs : List ClassSlot} (h : rs = gs) {j : Nat} (hj : j < rs.length) :
    gs.getD j default = rs[j] := by
  subst h; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

/-- The scan's invariant one slot on, from a slot that is no hit. -/
theorem nohit_succ {c C j : Nat} {gs : List ClassSlot}
    (hb : ∀ j', j' < j → hitP c C (gs.getD j' default) = false) (hj : hitP c C (gs.getD j default) = false) :
    ∀ j', j' < j + 1 → hitP c C (gs.getD j' default) = false := by
  intro j' hj'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
  · exact hb j' h
  · subst h; exact hj

/-- A `movl`'s value, zero-extended. -/
theorem tn64_32 (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := x.isLt; lia)

/-- `testl %eax, %eax` does not fall through when `rax = 0` (the forms its condition can take). -/
theorem hit_z_beq {w : BitVec 64} (h0 : w = 0#64) (h : (BitVec.setWidth 32 w == 0#32) = false) : False := by
  subst h0; exact absurd h (by decide)

/-- A pure fact of the memory assertion, read (the assertion kept). -/
theorem wpS_sat_fact [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (he : P ⊢ ⌜φ⌝ ∗ anyHeap)
    (h : φ → wpS p Q E s (SepProp.Satisfies P)) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m hm

theorem pa_here {φ : Prop} {Q : SepProp} : (⌜φ⌝ ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := sepConj_mono_right (entails_anyHeap _)

theorem pa_r {φ : Prop} {P Q : SepProp} (h : Q ⊢ ⌜φ⌝ ∗ anyHeap) : (P ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := by
  refine entails_trans (sepConj_mono_right h) ?_
  rw [sepConj_pure_left_comm]
  exact sepConj_mono_right (entails_anyHeap _)

theorem pa_l {φ : Prop} {P Q : SepProp} (h : P ⊢ ⌜φ⌝ ∗ anyHeap) : (P ∗ Q) ⊢ ⌜φ⌝ ∗ anyHeap := by
  rw [sepConj_comm]; exact pa_r h

/-- The store family's u32 list is the heap layer's (the same definition). -/
theorem st_w32 (a : BitVec 64) (vs : List (BitVec 32)) :
    ConLecheX86.Prove.Store.pointsToWords32 a vs = X86WP.Heap.pointsToWords32 a vs := by
  induction vs generalizing a with
  | nil => rfl
  | cons v vs ih => rw [Store.pointsToWords32_cons, X86WP.Heap.pointsToWords32_cons, ih]

theorem afterCall_rdx (s s' : MachineData) : (afterCall s s').noMem.regs.rdx = s'.regs.rdx := rfl
theorem afterCall_r14 (s s' : MachineData) : (afterCall s s').regs.r14 = s.regs.r14 := rfl
theorem afterCall_rsp (s s' : MachineData) : (afterCall s s').regs.rsp = s.regs.rsp := rfl

/-! ## The memory at the cut, opened -/

/-- The two pure parts of the hit cut's memory (GRO's, CctRO's) to the front. -/
theorem pull2 (F K W I : SepProp) (Gp : Prop) (Gr N C : SepProp) (Cp : Prop) (A B RH M R : SepProp) :
    (F ∗ K ∗ W ∗ I ∗ ((⌜Gp⌝ ∗ Gr) ∗ N ∗ C ∗ ⌜Cp⌝ ∗ A ∗ B) ∗ RH ∗ M ∗ R) =
      ⌜Gp ∧ Cp⌝ ∗ (F ∗ K ∗ W ∗ I ∗ (Gr ∗ N ∗ C ∗ A ∗ B) ∗ RH ∗ M ∗ R) := by
  simp only [sepConj_assoc]
  rw [sepConj_pure_left_comm C Cp, sepConj_pure_left_comm N Cp, sepConj_pure_left_comm Gr Cp,
    pure_sepConj_pure_assoc, sepConj_pure_left_comm I, sepConj_pure_left_comm W, sepConj_pure_left_comm K,
    sepConj_pure_left_comm F]

/-! ## The frame given back at the return -/

/-- The stack area at the entry's `rsp` (`r + 152`) is the area below the frame, the 15 locals and the four
saved words. -/
theorem frame_area {lo r : BitVec 64} (h : lo.toNat + 152 ≤ (r + 152#64).toNat) :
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

/-- The 15 local words are 120 bytes of the stack. -/
theorem locals_region (r : BitVec 64) (lw : List (BitVec 64)) (hl : lw.length = 15) :
    (r ↦₆₄* lw) ⊢ memRegion r 120 := by
  rw [pointsToWords64_eq_pointsToBytes]
  have := pointsToBytes_memRegion r (unpackL lw)
  rwa [unpackL_length, hl] at this

/-! ## The local words, the room's bytes at the return and at `pv` -/

theorem gd_ne (l : List (BitVec 64)) (i j : Nat) (x : BitVec 64) (h : i ≠ j) :
    (l.set i x).getD j 0#64 = l.getD j 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem gd_eq (l : List (BitVec 64)) (i : Nat) (x : BitVec 64) (h : i < l.length) :
    (l.set i x).getD i 0#64 = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

/-- Two adjacent regions, the second at the first's end. -/
theorem two_join (a : BitVec 64) (i j k : Nat) (hk : i + j = k) (h : k ≤ 2 ^ 64) :
    memRegion a i ∗ memRegion (a + BitVec.ofNat 64 i) j ⊢ memRegion a k := by
  rw [← hk, memRegion_split a i j (by lia)]; exact entails_refl _

/-- An owned u32 list is its bytes. -/
theorem ibList_region [XHost] (L : BitVec 64) (W : List (BitVec 32)) (h : 4 * W.length ≤ 2 ^ 64) :
    IbList L W ⊢ memRegion L (4 * W.length) := by
  show X86WP.Heap.pointsToWords32 L W ⊢ _
  rw [← st_w32]; exact ConLecheX86.Prove.F11.G4.P0bCuts.words32_region L W h

theorem hsOut_region [XHost] (L : BitVec 64) (hs : List Handle) (h : 4 * hs.length ≤ 2 ^ 64) :
    P1.HsOut L hs ⊢ memRegion L (4 * hs.length) := by
  unfold P1.HsOut
  refine Entails.sepExists_elim fun vs => Entails.pure_left fun hv => ?_
  have hl : vs.length = hs.length := by rw [← hv.1, List.length_map]
  rw [← hl]; exact ibList_region L vs (by rw [hl]; exact h)

theorem ibList_hsOut [XHost] {L : BitVec 64} {W : List (BitVec 32)} {hs : List Handle} (hW : W.map BitVec.toNat = hs)
    (hr : RdOK L (4 * W.length)) : IbList L W ⊢ P1.HsOut L hs := by
  unfold P1.HsOut; exact Entails.sepExists_right W (pure_intro ⟨hW, hr⟩)

/-- The fields' list given back to the room (the return after `ib_open_pis`): its bytes and the room's bytes
around it are the room's used part. -/
theorem list_join [XHost] {rtA fA rt1 : BitVec 64} {W : List (BitVec 32)} {n : Nat} (hW : W.length = n)
    (h1 : rtA.toNat ≤ fA.toNat) (h2 : fA.toNat + 4 * n ≤ rt1.toNat) :
    IbList fA W ∗ (memRegion rtA (fA.toNat - rtA.toNat) ∗
      memRegion (fA + BitVec.ofNat 64 (4 * n)) (rt1.toNat - (fA.toNat + 4 * n))) ⊢
      memRegion rtA (rt1.toNat - rtA.toNat) := by
  subst hW
  have hr := rt1.isLt
  rw [sepConj_left_comm]
  refine entails_trans (sepConj_mono_right (entails_trans (sepConj_mono_left (ibList_region fA W (by lia)))
    (two_join fA (4 * W.length) (rt1.toNat - (fA.toNat + 4 * W.length)) (rt1.toNat - fA.toNat) (by lia)
      (by lia)))) ?_
  rw [P0bRPv.region_join (c := rt1) h1 (by lia)]; exact entails_refl _

/-- **The room at `pv`**: the fields' list (at `fA`), their domains (at `rt1`, `ib_target_pi_doms_with`'s bytes)
and P's words (at `rt2`, `ib_alloc`'s bytes), with the room's bytes around them, are the room's records. -/
theorem pv_room [XHost] {rtA fA rt1 rt2 : BitVec 64} {W D P : List (BitVec 32)} {fvs ds : List Handle} {np : Nat}
    (hW : W.map BitVec.toNat = fvs) (hWr : RdOK fA (4 * W.length))
    (hD : D.map BitVec.toNat = ds) (hDr : RdOK rt1 (4 * D.length))
    (hdl : ds.length = fvs.length) (hP : P.length = np)
    (h1 : rtA.toNat ≤ fA.toNat) (h2 : fA.toNat + 4 * fvs.length ≤ rt1.toNat)
    (h3 : rt2.toNat = rt1.toNat + round8 (4 * fvs.length))
    (h4 : (rt2 + BitVec.ofNat 64 (round8 (4 * np))).toNat = rt2.toNat + round8 (4 * np)) :
    (IbList fA W ∗ IbList rt1 D ∗ ConLecheX86.Prove.Store.pointsToWords32 rt2 P) ∗
      (P2.RoomHas rtA rtA emp ∗ memRegion rtA (fA.toNat - rtA.toNat) ∗
        memRegion (fA + BitVec.ofNat 64 (4 * fvs.length)) (rt1.toNat - (fA.toNat + 4 * fvs.length)) ∗
        memRegion (rt1 + BitVec.ofNat 64 (4 * ds.length)) (round8 (4 * fvs.length) - 4 * ds.length) ∗
        memRegion (rt2 + BitVec.ofNat 64 (4 * np)) (round8 (4 * np) - 4 * np)) ⊢
      P2.RoomHas rtA (rt2 + BitVec.ofNat 64 (round8 (4 * np)))
        (P1.HsOut fA fvs ∗ P1.HsOut rt1 ds ∗ ConLecheX86.Prove.Store.pointsToWords32 rt2 P) := by
  subst hP
  have hr2 := rt2.isLt
  have hr3 := (rt2 + BitVec.ofNat 64 (round8 (4 * P.length))).isLt
  have hr8a : 4 * fvs.length ≤ round8 (4 * fvs.length) := by unfold round8; lia
  have hr8b : 4 * P.length ≤ round8 (4 * P.length) := by unfold round8; lia
  have hJ : (P1.HsOut fA fvs ∗ P1.HsOut rt1 ds ∗ ConLecheX86.Prove.Store.pointsToWords32 rt2 P) ∗
      (P2.RoomHas rtA rtA emp ∗ memRegion rtA (fA.toNat - rtA.toNat) ∗
        memRegion (fA + BitVec.ofNat 64 (4 * fvs.length)) (rt1.toNat - (fA.toNat + 4 * fvs.length)) ∗
        memRegion (rt1 + BitVec.ofNat 64 (4 * ds.length)) (round8 (4 * fvs.length) - 4 * ds.length) ∗
        memRegion (rt2 + BitVec.ofNat 64 (4 * P.length)) (round8 (4 * P.length) - 4 * P.length)) ⊢
      memRegion rtA ((rt2 + BitVec.ofNat 64 (round8 (4 * P.length))).toNat - rtA.toNat) := by
    refine entails_trans (sepConj_mono_right (sepConj_mono_left P2.RoomHas.forget)) ?_
    rw [Nat.sub_self, memRegion_zero, emp_sepConj]
    refine entails_trans (sepConj_mono_left (sepConj_mono (hsOut_region fA fvs (by lia))
      (sepConj_mono (hsOut_region rt1 ds (by lia))
        (ConLecheX86.Prove.F11.G4.P0bCuts.words32_region rt2 P (by lia))))) ?_
    rw [show ∀ A B C M1 M2 M3 M4 : SepProp, (A ∗ B ∗ C) ∗ (M1 ∗ M2 ∗ M3 ∗ M4) =
      (M1 ∗ (A ∗ M2)) ∗ ((B ∗ M3) ∗ (C ∗ M4)) from fun A B C M1 M2 M3 M4 => by ac_rfl]
    refine entails_trans (sepConj_mono (sepConj_mono_right
        (two_join fA (4 * fvs.length) (rt1.toNat - (fA.toNat + 4 * fvs.length)) (rt1.toNat - fA.toNat)
          (by lia) (by lia)))
      (sepConj_mono
        (two_join rt1 (4 * ds.length) (round8 (4 * fvs.length) - 4 * ds.length) (rt2.toNat - rt1.toNat)
          (by lia) (by lia))
        (two_join rt2 (4 * P.length) (round8 (4 * P.length) - 4 * P.length)
          ((rt2 + BitVec.ofNat 64 (round8 (4 * P.length))).toNat - rt2.toNat) (by lia) (by lia)))) ?_
    rw [P0bRPv.region_join (c := rt1) h1 (by lia),
      P0bRPv.region_join (a := rt1) (b := rt2) (c := rt2 + BitVec.ofNat 64 (round8 (4 * P.length))) (by lia)
        (by lia),
      P0bRPv.region_join (a := rtA) (b := rt1) (c := rt2 + BitVec.ofNat 64 (round8 (4 * P.length))) (by lia)
        (by lia)]
    exact entails_refl _
  unfold P2.RoomHas
  refine entails_trans ?_ (Entails.sepExists_right _ (pure_intro hJ))
  exact sepConj_mono_left (sepConj_mono (ibList_hsOut hW hWr) (sepConj_mono_left (ibList_hsOut hD hDr)))

variable [XHost] (T : TierI)

/-- The argument records of `ib_class_gen_rule` as the cut's memory holds them once opened (the G at `G`, the CCT
at `xA`, their pure parts taken out), folded back. -/
theorem xc_fold (nd : Nat) (a : IArgs T GrA) (cw : List (BitVec 64)) {G xA : BitVec 64} (hG : G = a.a.G)
    (hx : xA = a.a.xA)
    (hgp : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧ RdFits a.a.q.rd a.a.q.Ps ∧
      RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length))
    (hcp : CctOK a.a.x cw ∧ RdOK a.a.xA 24 ∧ RdOK (cctKinds cw) (8 * a.a.x.kinds.length)) :
    (((G ↦₆₄ᵣ* a.a.q.gw) ∗ HsRO (gParams a.a.q.gw) a.a.g.params ∗ msRO (gMS a.a.q.gw) a.a.g.cls ∗
        HsRO (gFormers a.a.q.gw) a.a.g.formerTys ∗
        (((gRD a.a.q.gw ↦₃₂ᵣ BitVec.ofNat 32 a.a.q.rd.slots.length) ∗
            ((gRD a.a.q.gw + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 a.a.g.cls.length) ∗
            ((gRD a.a.q.gw + 8#64) ↦₆₄ᵣ a.a.q.SA) ∗ ((gRD a.a.q.gw + 16#64) ↦₆₄ᵣ a.a.q.RC)) ∗
          slotArrRO a.a.q.SA a.a.q.rd.slots a.a.q.Ps) ∗
        CtorsRO (gCtors a.a.q.gw) a.a.g.ctors ∗ HsRO (gPre a.a.q.gw) a.a.g.pre) ∗
      HsRO a.a.namesA (a.a.cvGs.map (·.name)) ∗ HsRO a.a.q.RC a.a.q.rd.recCls ∗ (xA ↦₆₄ᵣ* cw) ∗
        (cctKinds cw ↦₆₄ᵣ* a.a.x.kinds.map kindWord)) ⊢ (genRuleSig nd).xcells a.a := by
  subst hG hx
  simp only [genRuleSig, GRO, GROw, CctRO, G4T.MinorSlot.RdRO, G4T.MinorSlot.RdCellsRO]
  refine sepConj_mono (pure_intro hgp) (sepConj_mono_right (sepConj_mono_right ?_))
  exact Entails.sepExists_right cw (pure_intro hcp)

/-- `xc_fold` with the SLOT array split at slot `j` (its cells at `o`). -/
theorem xc_fold_split (nd : Nat) (a : IArgs T GrA) (cw : List (BitVec 64)) {G xA o : BitVec 64} (j : Nat)
    (hG : G = a.a.G) (hx : xA = a.a.xA) (ho : o = a.a.q.SA + BitVec.ofNat 64 (24 * j))
    (hj : j < a.a.q.rd.slots.length)
    (hgp : GOK a.a.g a.a.q.gw ∧ RdOK a.a.G 64 ∧ a.a.q.rd.slots = a.a.g.slots ∧ RdFits a.a.q.rd a.a.q.Ps ∧
      RdOK (gRD a.a.q.gw) 24 ∧ RdOK a.a.q.SA (24 * a.a.q.rd.slots.length))
    (hcp : CctOK a.a.x cw ∧ RdOK a.a.xA 24 ∧ RdOK (cctKinds cw) (8 * a.a.x.kinds.length)) :
    (((G ↦₆₄ᵣ* a.a.q.gw) ∗ HsRO (gParams a.a.q.gw) a.a.g.params ∗ msRO (gMS a.a.q.gw) a.a.g.cls ∗
        HsRO (gFormers a.a.q.gw) a.a.g.formerTys ∗
        (((gRD a.a.q.gw ↦₃₂ᵣ BitVec.ofNat 32 a.a.q.rd.slots.length) ∗
            ((gRD a.a.q.gw + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 a.a.g.cls.length) ∗
            ((gRD a.a.q.gw + 8#64) ↦₆₄ᵣ a.a.q.SA) ∗ ((gRD a.a.q.gw + 16#64) ↦₆₄ᵣ a.a.q.RC)) ∗
          (slotArrRO a.a.q.SA (a.a.q.rd.slots.take j) (a.a.q.Ps.take j) ∗
            (((o ↦₃₂ᵣ slotKind a.a.q.rd.slots[j]) ∗ ((o + 4#64) ↦₃₂ᵣ slotM a.a.q.rd.slots[j]) ∗
              ((o + 8#64) ↦₃₂ᵣ slotA a.a.q.rd.slots[j]) ∗ ((o + 12#64) ↦₃₂ᵣ slotB a.a.q.rd.slots[j]) ∗
              ((o + 16#64) ↦₆₄ᵣ a.a.q.Ps.getD j 0#64)) ∗
              slotArrRO (o + 24#64) (a.a.q.rd.slots.drop (j + 1)) (a.a.q.Ps.drop (j + 1))))) ∗
        CtorsRO (gCtors a.a.q.gw) a.a.g.ctors ∗ HsRO (gPre a.a.q.gw) a.a.g.pre) ∗
      HsRO a.a.namesA (a.a.cvGs.map (·.name)) ∗ HsRO a.a.q.RC a.a.q.rd.recCls ∗ (xA ↦₆₄ᵣ* cw) ∗
        (cctKinds cw ↦₆₄ᵣ* a.a.x.kinds.map kindWord)) ⊢ (genRuleSig nd).xcells a.a := by
  refine entails_trans ?_ (xc_fold T nd a cw hG hx hgp hcp)
  rw [slotArr_split a.a.q.SA a.a.q.rd.slots a.a.q.Ps j hj hgp.2.2.2.1.1, slotCellsRO_eq, ← ho]
  exact entails_refl _

theorem ret_none (nd : Nat) (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t s st : MachineData)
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
    rw [htsp, frame_area hlo']
    have hm' := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono
      (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (locals_region _ _ hlwl))))))) hm
    simp only [genRuleSig] at hm' ⊢
    xsep hm'

/-- `ret_none` from the memory with the argument records in any form `X` that folds to them and the room's
records forgotten (`RoomHas a.rt a.rt emp`: nothing made before). -/
theorem ret_none_o (nd : Nat) (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t s st : MachineData)
    (lw : List (BitVec 64)) (b0 b1 b2 b3 : BitVec 64) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (X : SepProp) (hX : X ⊢ (genRuleSig nd).xcells a.a)
    (htsp : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 152#64)
    (hlo : a.lo.toNat + 152 ≤ t.regs.rsp.toBitVec.toNat) (hlwl : lw.length = 15)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 160#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrax : st.regs.rax.toBitVec = 0#64)
    (hres : grM T a a.σ = .ok (none, σ') ∧ KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧
      a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧ a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hm : st.dmem ⊨ (((s.regs.rsp.toBitVec + 152#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 144#64) ↦₆₄ b0) ∗
        ((s.regs.rsp.toBitVec + 136#64) ↦₆₄ b1) ∗ ((s.regs.rsp.toBitVec + 128#64) ↦₆₄ b2) ∗
        ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ b3) ∗ (s.regs.rsp.toBitVec ↦₆₄* lw)) ∗
      KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ X ∗
      P2.RoomHas a.rt a.rt emp ∗ memRegion a.rt (rt'.toNat - a.rt.toNat) ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) :
    (genRuleC T nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine ret_none T nd a R ra t s st lw b0 b1 b2 b3 σ' x' φ' rt' htsp hlo hlwl hrsp hdf hsaved hkept hrax hres
    (Satisfies.mono ?_ hm)
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono hX ?_))))
  refine entails_trans (sepConj_mono_left P2.RoomHas.forget) ?_
  rw [Nat.sub_self, memRegion_zero, emp_sepConj]
  exact entails_refl _

/-- The stack area holds the frame: `lo + 152 ≤ rsp0` (the contract's `need`). -/
theorem hlo152 (nd : Nat) (a : IArgs T GrA) (t s0 : MachineData) (hs0 : s0.regs.rsp = t.regs.rsp)
    (hargs : (genRuleC T nd).args a s0) : a.lo.toNat + 152 ≤ t.regs.rsp.toBitVec.toNat := by
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := hargs
  rw [hs0] at hneed
  have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
  lia

set_option hygiene false in
/-- The cut `hit` at `j + 1` after a slot that is no hit (`hno`), from the scan's state (`gr_hit`'s names). -/
local macro "hitn_tail" : tactic => `(tactic| (
  xcut (.hit (j + 1) lw)
  · refine ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hlwl, hlw0⟩,
      ?_, by omega, ?_, hr10, hr11, hr8, nohit_succ hnohit hno⟩
    · have e : (s.regs.rcx.toBitVec + 1#64).toNat = (s.regs.rcx.toBitVec.toNat + 1) % 2 ^ 64 := by
        rw [BitVec.toNat_add]; rfl
      rw [e, hrcx]; omega
    · rw [hr9, addr24_next]
  · show m ⊨ gMem T a R ra t s lw a.x a.φ a.rt emp
    refine Satisfies.mono ?_ hm
    simp only [gMem, gFrameMem]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
      (xc_fold_split T nd a cw j hbx hbp hr9 hjr ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩ ⟨hcct, hrdx, hrdk⟩)))))
  · omega))

/-- `movl c(%a), r` inside a read-only word list: half of word `j`. -/
theorem ro_rd32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} (c : Nat) {j sh : Nat}
    (h : P ⊢ (a ↦₆₄ᵣ* ws) ∗ F) (hj : c / 8 = j) (hs : 8 * (c % 8) = sh) (hc : c % 8 + 4 ≤ 8) (hb : j < ws.length)
    (hc2 : c < 2 ^ 64) : MemRd (Satisfies P) (a + BitVec.ofNat 64 c) .W32 ((ws.getD j 0#64 >>> sh).setWidth 32) := by
  subst hj hs
  exact MemRd.of_words64RO_in_at (w := .W32) h
    (by rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc2) hc hb

open ConLecheX86.F2.Prove.F11.G4.P0bCode in
theorem hitd_at {k : Nat} (hk : XInfixAt codeF k) :
    XInfixAt g3 (k + c0.length + c1.length + c2.length + c3.length + c4.length + g0.length + g1.length + g2.length) := by
  have h : XInfixAt g3 (k + (c0 ++ c1 ++ c2 ++ c3 ++ c4).length + g0.length + g1.length + g2.length) :=
    X86WP.infix_append_left (X86WP.infix_append_right (X86WP.infix_append_right (X86WP.infix_append_right
      (X86WP.infix_append_right (show XInfixAt codeF k from hk)))))
  simpa only [List.length_append, Nat.add_assoc] using h

/-- The words of the 15 locals at `pv` read back (`lw.set` at other indices skipped). -/
local macro "gdsimp" : tactic => `(tactic| simp (disch := first | decide | omega |
  (simp only [List.length_set]; omega)) only [gd_ne, gd_eq])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem gr_hit {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (a : IArgs T GrA) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (lw : List (BitVec 64)) :
    (gcuts T nd a R ra t).Region ((genRuleC T nd).Outcome 0 a R ra t) (.hit j lw) := by
  have hk : XInfixAt codeF k := hk
  xenter hk
  obtain ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16, hlwl, hlw0⟩,
    hrcx, hjle, hr9, hr10, hr11, hr8, hnohit⟩ := hpre
  obtain ⟨-, -, -, hrep, hφt, hlim, -, hroom⟩ := id hargs
  obtain ⟨hka, -, -, -⟩ := id hacc
  obtain ⟨hsr, hsw⟩ : RdOK s.regs.rsp.toBitVec (152 + 8) ∧ WrOK s.regs.rsp.toBitVec (152 + 8) := by
    obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
    obtain ⟨-, -, -, harea⟩ := id hacc
    rw [hs0] at hneed harea
    have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
        rw [htsp, BitVec.toNat_add]; rfl
      have := s.regs.rsp.toBitVec.isLt
      lia
    have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
      rw [htsp]; exact BitVec.add_sub_cancel _ _
    have hg := harea.guard (slack := 152) (by lia)
    rw [StackAt, hts] at hg
    exact hg
  refine wpS_sat_ex (by
    conv =>
      lhs
      simp only [gMem, gFrameMem, genRuleSig, GRO, GROw, CctRO, G4T.MinorSlot.RdRO, sepExists_sepConj,
        sepConj_sepExists]
    exact entails_refl _) (fun cw => ?_)
  refine wpS_sat_pure (by rw [pull2]; exact entails_refl _) (fun hpure => ?_)
  obtain ⟨⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩, hcct, hrdx, hrdk⟩ := hpure
  simp only [G4T.MinorSlot.RdCellsRO]
  rw [← hbx, ← hbp]
  have hrdG' : RdOK s.regs.rbx.toBitVec 64 := hbx ▸ hrdG
  have hrdx' : RdOK s.regs.rbp.toBitVec 24 := hbp ▸ hrdx
  by_cases hj : j = (gSlots T a).length
  ·
    xstep 3
    rotate_left 1
    · rename_i hne
      exfalso
      exact (beq_eq_false_iff_ne.1 hne) (BitVec.eq_of_toNat_eq (by lia))
    · xrun hk
      xend
      refine ret_none T nd a R ra t s _ lw t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec
        t.regs.r13.toBitVec a.σ a.x a.φ a.rt htsp (hlo152 T nd a t s0 hs0 hargs) hlwl ?_ hdf
        ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept rfl ⟨cgr_none T a (fun j' hj' => hnohit j' (by lia)) a.σ, hrep,
          ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩ ?_
      · rfl
      · refine Satisfies.mono ?_ hm
        refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono (xc_fold T nd a cw hbx hbp ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩ ⟨hcct, hrdx, hrdk⟩)
            (sepConj_mono_left ?_)))))
        rw [Nat.sub_self, memRegion_zero]
        exact entails_trans P2.RoomHas.forget (by rw [Nat.sub_self, memRegion_zero]; exact entails_refl _)
  ·
    have hjl : j < (gSlots T a).length := Nat.lt_of_le_of_ne hjle hj
    have hjr : j < a.a.q.rd.slots.length := by rw [hslots]; exact hjl
    have hr9r : RdOK s.regs.r9.toBitVec 24 := by
      rw [hr9]; exact hrdSA.sub (24 * j) 24 (by lia)
    rw [slotArr_split a.a.q.SA a.a.q.rd.slots a.a.q.Ps j hjr hfits.1, slotCellsRO_eq, ← hr9]
    simp only [G4T.MinorSlot.SlotCellsRO]
    have hfit : SlotFits a.a.q.rd.slots[j] := hfits.2.2 _ (List.getElem_mem hjr)
    have hgd : (gSlots T a).getD j default = a.a.q.rd.slots[j] := slots_getD hslots hjr
    have hn32 : (gSlots T a).length < 2 ^ 32 := by
      show a.a.g.slots.length < 2 ^ 32; rw [← hslots]; exact hfits.2.1
    have hgwl : a.a.q.gw.length = 8 := hgok.len
    have hcwl : cw.length = 3 := hcct.len
    refine FixRun.wpS_rdU (MemRd.of_pts32RO (a := s.regs.r9.toBitVec) (by xent)) fun hR0 => ?_
    refine FixRun.wpS_rdU (MemRd.of_pts32RO (a := s.regs.r9.toBitVec + 12#64) (by xent)) fun hR12 => ?_
    refine FixRun.wpS_rdU (MemRd.of_pts32RO (a := s.regs.r9.toBitVec + 8#64) (by xent)) fun hR8 => ?_
    have hA12 : RdOK (s.regs.r9.toBitVec + 12#64) 4 := hr9r.sub 12 4 (by decide)
    have hA8 : RdOK (s.regs.r9.toBitVec + 8#64) 4 := hr9r.sub 8 4 (by decide)
    xrun hk stops ["ib_class_gen_rule__none", "ib_class_gen_rule__hitd"]
    all_goals clear hR0 hR12 hR8 hA12 hA8
    ·
      rename_i heq
      exfalso; apply hj
      have := congrArg BitVec.toNat heq
      lia
    rotate_left
    ·
      rename_i hk1
      have hno := hitn_kind (c := a.a.c) (C := a.a.x.cv.name) hk1
      rw [← hgd] at hno
      hitn_tail
    ·
      rename_i hk1 hb
      have hno := hitn_b (C := a.a.x.cv.name) hfit hr8 hb
      rw [← hgd] at hno
      hitn_tail
    rotate_left
    ·
      rename_i hne hk1 hb ha
      have hhit : hitP a.a.c a.a.x.cv.name ((gSlots T a).getD j default) = true := by
        rw [hgd]; exact hit_yes hfit hr8 hr11 hk1 hb ha
      obtain ⟨-, -, hgr, -, -, -, hneed, -⟩ := id hargs
      obtain ⟨-, hra, -, harea⟩ := id hacc
      rw [hs0] at hneed harea
      have hneed' : a.lo.toNat + (nd + 224) ≤ t.regs.rsp.toBitVec.toNat := hneed
      have hs152 : s.regs.rsp.toBitVec.toNat + 152 = t.regs.rsp.toBitVec.toNat := by
        have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 152) % 2 ^ 64 := by
          rw [htsp, BitVec.toNat_add]; rfl
        have := s.regs.rsp.toBitVec.isLt
        lia
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 160) (by lia)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          at this
      have hS' : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
      have hB' : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
      have hcl : P2.CctLive a.σ.store a.a.x := hgr.2.2.2.2.2.2.2.2.2.2.1
      refine X86WP.Loop.exit_goto_at (hitd_at hk) (X86WP.Loop.label_head (hitd_at hk) rfl) rfl ?_
      xstep 1
      refine wpS_mov (OpRdM.of_rm RdM.reg64) (WrM.mem AddrEq.base_disp
        (RoRd.wr_64 (a := s.regs.rsp.toBitVec) (ws := lw) (i := 1) (c := 8) (by xent) rfl (by lia))
        (hsw.sub 8 8 (by decide))) ?_
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (ro_rd32 (a := s.regs.rbp.toBitVec) (ws := cw) 4 (j := 0) (sh := 32) (by xent) rfl rfl (by decide)
          (by rw [hcwl]; decide) (by decide)) (hrdx'.sub 4 4 (by decide)))) WrM.reg32 ?_
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (ro_rd32 (a := s.regs.rbp.toBitVec) (ws := cw) 8 (j := 1) (sh := 0) (by xent) rfl rfl (by decide)
          (by rw [hcwl]; decide) (by decide)) (hrdx'.sub 8 4 (by decide)))) WrM.reg32 ?_
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (ro_rd32 (a := s.regs.rbx.toBitVec) (ws := a.a.q.gw) 52 (j := 6) (sh := 32) (by xent) rfl rfl (by decide)
          (by rw [hgwl]; decide) (by decide)) (hrdG'.sub 52 4 (by decide)))) WrM.reg32 ?_
      xnorm
      xcallI hop with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
          ⟨nF T a, a.a.x.tyD, rP T a⟩⟩ : IArgs T OpA) (frame := F1)
      case hmem => delta IAt; dsimp only; xent
      case h14 => exact hS'
      case h15 => exact hB'
      case hregs =>
        refine ⟨?_, ?_, ?_, hcl.tyD⟩
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = a.a.x.nF
          rw [tn64_32]; exact hcct.nf
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 1 0#64 >>> 0))).toNat = a.a.x.tyD
          rw [tn64_32, BitVec.ushiftRight_zero]; exact hcct.tyD
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32))).toNat = a.a.g.pre.length
          rw [tn64_32]; exact hgok.npre
      case hrep => exact hrep
      case htop => exact hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hroom => exact hroom
      case hacc => exact hka
      case hracc => exact hra
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · exact end_any' hm' (by xent)
      case hret =>
        intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
        rcases v with _ | ⟨fvs, r⟩
        ·
          delta IAt; dsimp only
          have hM1p := And.intro hM1 True.intro
          clear hM1
          xstep 2
          rotate_left 1
          · rename_i hnz
            exfalso
            have h0 : s1.regs.rax.toBitVec.toNat = 0 := hres1
            exact (beq_eq_false_iff_ne.1 hnz) (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
          · xrun hk
            xend
            refine ret_none_o T nd a R ra t s _ (lw.set 1 s.regs.rcx.toBitVec) t.regs.rbx.toBitVec
              t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec σ1 x1 φ1 rt1 _
              (xc_fold_split T nd a cw j hbx hbp hr9 hjr ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩ ⟨hcct, hrdx, hrdk⟩)
              htsp (hlo152 T nd a t s0 hs0 hargs) (by rw [List.length_set]; exact hlwl) rfl
              (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept rfl
              ⟨grm_op_none T a hjl hhit hnohit hM1p.1, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩ ?_
            refine Satisfies.mono ?_ hm
            xent
        ·
          have hM1p := And.intro hM1 True.intro
          clear hM1
          delta IAt; dsimp only
          simp only [RoomWith, emp_sepConj, afterCall_rdx]
          refine wpS_sat_fact (pa_r (pa_r (pa_r (pa_l pa_here)))) (fun hfl => ?_)
          rw [pure_sepConj_of_true hfl]
          refine wpS_sat_fact (pa_r (pa_r (pa_r (pa_l pa_here)))) (fun hin => ?_)
          rw [pure_sepConj_of_true hin]
          obtain ⟨hrax1, hrl, hfv⟩ := hres1
          have hrax1' : s1.regs.rax.toBitVec.toNat = r := hrax1
          have hin' : a.rt.toNat ≤ s1.regs.rdx.toBitVec.toNat ∧
              s1.regs.rdx.toBitVec.toNat + 4 * fvs.length ≤ rt1.toNat := hin
          clear hrax1 hin
          have hwf1 := hrep1.1.wf
          have hfvlive : ∀ f ∈ fvs, LiveE σ1.store f := by
            intro f hf; obtain ⟨i, ty, hv, -⟩ := hfv f hf; show (σ1.store.viewE? f).isSome; rw [hv]; rfl
          have hmap : (fvs.map (BitVec.ofNat 32)).map BitVec.toNat = fvs := by
            rw [List.map_map]
            conv => rhs; rw [← List.map_id fvs]
            refine List.map_congr_left fun f hf => ?_
            show (BitVec.ofNat 32 f).toNat = f
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 (hfvlive f hf))
          have hnF32 : nF T a < 2 ^ 32 := by
            have := (hi32 cw 0).isLt; rw [hcct.nf] at this; exact this
          have hrdF : RdOK s1.regs.rdx.toBitVec (4 * (fvs.map (BitVec.ofNat 32)).length) := by
            rw [List.length_map]
            have hle2 : rt1.toNat ≤ a.rl.toNat := hroom1.le2
            obtain ⟨hi1, hi2⟩ := hin'
            refine RdOK.within_wr hra.2.2.2 ?_
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)]
            lia
          have hout : ∀ (a' : G4T.ACallees.PdArgs) (v : Option (List Handle)) (s' : MachineData)
              (rt rt' : BitVec 64), SepProp.NoRO (G4T.ACallees.pdOut a' v s' rt rt') := by
            intro a' v s' rt rt'
            cases v with
            | none => exact SepProp.NoRO.pure _
            | some ds => exact (SepProp.NoRO.pure _).sepConj ((words32_noRO _ _).sepConj (SepProp.NoRO.memRegion _ _))
          xstep 2
          rotate_left 1
          ·
            refine wpS_mov (OpRdM.of_rm RdM.reg64) (WrM.mem AddrEq.base_disp
              (RoRd.wr_64 (a := s.regs.rsp.toBitVec) (i := 2) (c := 16) (by xent) rfl
                (by rw [List.length_set]; lia)) (hsw.sub 16 8 (by decide))) ?_
            xstep 1
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
              (ro_rd32 (a := s.regs.rbp.toBitVec) (ws := cw) 4 (j := 0) (sh := 32) (by xent) rfl rfl (by decide)
                (by rw [hcwl]; decide) (by decide)) (hrdx'.sub 4 4 (by decide)))) WrM.reg32 ?_
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
              (ro_rd32 (a := s.regs.rbp.toBitVec) (ws := cw) 12 (j := 1) (sh := 32) (by xent) rfl rfl (by decide)
                (by rw [hcwl]; decide) (by decide)) (hrdx'.sub 12 4 (by decide)))) WrM.reg32 ?_
            xnorm
            xcallIL hout hpd with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
                ⟨s1.regs.rdx.toBitVec, fvs, a.a.x.tyN⟩⟩ : IArgs T G4T.ACallees.PdArgs)
              (IbList s1.regs.rdx.toBitVec (fvs.map (BitVec.ofNat 32)))
              (ConLecheX86.Prove.F9.pointsToWords32RO s1.regs.rdx.toBitVec (fvs.map (BitVec.ofNat 32))) emp
              (frame := F2)
            case hl => exact lends_words32 _ _
            case hx =>
              show _ ⊢ HsRO s1.regs.rdx.toBitVec fvs
              rw [sepConj_emp]; unfold HsRO
              exact Entails.sepExists_right _ (pure_intro ⟨hmap, hrdF⟩)
            case hdup => rw [sepConj_emp]; exact entails_refl _
            case hmem => delta IAt; dsimp only; xent
            case h14 => exact hS'
            case h15 => exact hB'
            case hregs =>
              refine ⟨rfl, ?_, ?_, hcl.tyN.ext hext1, hfvlive, show 4 * fvs.length < 2 ^ 62 by lia⟩
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 0 0#64 >>> 32))).toNat = fvs.length
                rw [tn64_32, hfl]; exact hcct.nf
              · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 1 0#64 >>> 32))).toNat = a.a.x.tyN
                rw [tn64_32]; exact hcct.tyN
            case hrep => exact hrep1
            case htop => exact Nat.le_trans hφ1 hφt
            case hlo => exact hlim
            case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
            case hroom => exact hroom1
            case hacc => exact hka1
            case hracc => exact hra.mono hrt1 hroom1.le2
            case hxacc => trivial
            case harea => exact harea'
            case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
            case hdf => rfl
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
              · rw [F7.callEntry_r14]; exact h14
              · rw [F7.callEntry_r15]; exact h15
              · exact end_any' hm' (by xent)
            case hret =>
              intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
              have hM2' : @targetPiDomsWithF2 RState T.I fvs a.a.x.tyN σ1 = .ok (v2, σ2) := hM2
              have hgeo12 : IGeom T a.x x2 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2
              have hext2' : σ1.store.Ext σ2.store := hext2
              have hext2'_pk := hext2_pk
              have hext12 : a.σ.store.Ext σ2.store := hext1.trans hext2'
              have hext12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2' hext1_pk hext2'_pk)
              have hφ12 : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1
              have hrt1' : a.rt.toNat ≤ rt1.toNat := hrt1
              have hrt12 : rt1.toNat ≤ rt2.toNat := hrt2
              have hroom2' : IbRoomOK a.rb rt2 a.rl := hroom2
              have hka2' : KAcc T.V a.S a.B x2 := hka2
              have hrep2' : KRep T.V a.fe x2 σ2 := hrep2
              clear hM2 hgeo2 hext2 hφ2 hrt2 hroom2 hka2 hrep2
              rcases v2 with _ | ds
              ·
                have hr2 : s2.regs.rax.toBitVec = 0#64 ∧ s2.regs.rdx.toBitVec = 0#64 := hres2
                delta IAt; dsimp only
                simp only [G4T.ACallees.pdOut, sepConj_emp]
                rw [sepConj_comm (IbList _ _) ⌜_⌝]
                refine wpS_sat_fact (pa_r (pa_r (pa_r (pa_l pa_here)))) (fun he => ?_)
                rw [pure_sepConj_of_true he, he]
                have hM2p := And.intro hM2' True.intro
                clear hM2'
                xstep 2
                rotate_left 1
                · exfalso
                  have h0 : s2.regs.rax.toBitVec = 0#64 := hr2.1
                  first
                    | exact hit_z_beq h0 (by assumption)
                    | exact hit_z_and h0 (by assumption)
                    | exact hit_z_ne h0 (by assumption)
                    | (rename_i hz hz'; first | (simp [h0] at hz; done) | (simp [h0] at hz'; done))
                    | (trace_state; fail "hit none: the fall-through condition was not found")
                · xrun hk
                  xend
                  refine ret_none_o T nd a R ra t s _ ((lw.set 1 s.regs.rcx.toBitVec).set 2 s1.regs.rdx.toBitVec)
                    t.regs.rbx.toBitVec t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec σ2 x2 φ2 rt1 _
                    (xc_fold_split T nd a cw j hbx hbp hr9 hjr ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩
                      ⟨hcct, hrdx, hrdk⟩)
                    htsp (hlo152 T nd a t s0 hs0 hargs) (by simp only [List.length_set]; exact hlwl) rfl
                    (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept rfl
                    ⟨grm_pd_none T a hjl hhit hnohit hM1p.1 hM2p.1, hrep2', hgeo12, hka2', hext12, hφ12, hext12_pk, hrt1',
                      he ▸ hroom2'⟩ ?_
                  refine Satisfies.mono ?_ hm
                  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
                      (list_join (W := fvs.map (BitVec.ofNat 32)) (n := fvs.length) (by rw [List.length_map])
                        hin'.1 hin'.2))))))))
                  xent
              ·
                obtain ⟨hrax2, hdlive⟩ : s2.regs.rax.toBitVec = 1#64 ∧ ∀ d ∈ ds, LiveE σ2.store d := hres2
                have hdl' : ds.length = fvs.length := tpdw_len T fvs a.a.x.tyN σ1 σ2 ds hM2'
                have hdl : ds.length = nF T a := hdl'.trans hfl
                have hM2p := And.intro hM2' True.intro
                clear hM2'
                delta IAt; dsimp only
                simp only [G4T.ACallees.pdOut, sepConj_emp]
                refine wpS_sat_fact (pa_r (pa_r (pa_r (pa_l (pa_r pa_here))))) (fun hpd => ?_)
                rw [pure_sepConj_of_true hpd]
                obtain ⟨hrdx2, hrt21, hd32⟩ := hpd
                have hrdx2' : s2.regs.rdx.toBitVec = rt1 := hrdx2
                clear hrdx2
                have hrP32 : rP T a < 2 ^ 32 := by
                  have := (hi32 a.a.q.gw 6).isLt; rw [hgok.npre] at this; exact this
                have hn4 : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)) <<< 2).toNat =
                    4 * rP T a := by
                  rw [BitVec.toNat_shiftLeft, tn64_32, Nat.shiftLeft_eq]
                  rw [show (BitVec.setWidth 32 (a.a.q.gw.getD 6 0#64 >>> 32)).toNat = rP T a from hgok.npre]
                  rw [Nat.mod_eq_of_lt (by lia)]
                  lia
                have hr0 := s.regs.rsp.toBitVec.isLt
                have hlo' : s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - a.lo.toNat) = a.lo := by
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
                have hr8b : round8 (4 * rP T a) ≤ 2 ^ 64 := by unfold round8; lia
                have hrt2' : a.rt.toNat ≤ rt2.toNat := Nat.le_trans hrt1' hrt12
                have hD32 : (G4T.MinorSlot.u32s ds).map BitVec.toNat = ds := by
                  show (ds.map (BitVec.ofNat 32)).map BitVec.toNat = ds
                  rw [List.map_map]
                  conv => rhs; rw [← List.map_id ds]
                  refine List.map_congr_left fun d hd => ?_
                  show (BitVec.ofNat 32 d).toNat = d
                  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hd32 d hd)
                have hrdD : RdOK rt1 (4 * (G4T.MinorSlot.u32s ds).length) := by
                  show RdOK rt1 (4 * (ds.map (BitVec.ofNat 32)).length)
                  rw [List.length_map]
                  have hle2 : rt2.toNat ≤ a.rl.toNat := hroom2'.le2
                  have h8 : 4 * fvs.length ≤ round8 (4 * fvs.length) := by unfold round8; lia
                  refine RdOK.within_wr hra.2.2.2 ?_
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)]
                  lia
                xstep 2
                rotate_left 1
                ·
                  refine wpS_mov (OpRdM.of_rm RdM.reg64) (WrM.mem AddrEq.base_disp
                    (RoRd.wr_64 (a := s.regs.rsp.toBitVec) (i := 3) (c := 24) (by xent) rfl
                      (by simp only [List.length_set]; lia)) (hsw.sub 24 8 (by decide))) ?_
                  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
                    (ro_rd32 (a := s.regs.rbx.toBitVec) (ws := a.a.q.gw) 52 (j := 6) (sh := 32) (by xent) rfl rfl (by decide)
                      (by rw [hgwl]; decide) (by decide)) (hrdG'.sub 52 4 (by decide)))) WrM.reg32 ?_
                  xrun hk
                  xcallRe hal with (⟨a.rb, rt2, a.rl⟩ : AllocArgs)
                  case room => exact s.regs.rsp.toBitVec.toNat - a.lo.toNat
                  case hroom => lia
                  case hD => lia
                  case hmem =>
                    simp only [Reg64s.get64, ibAllocC, callEntry_r14', F7.callEntry_r14, afterCall_r14,
                      afterCall_rsp]
                    rw [hlo', hS']
                    xent
                  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
                  case hdf => first | rfl | exact hdf
                  case hargs => exact hroom2'
                  case hacc =>
                    show IbRoomAcc _ _ _
                    try simp only [callEntry_r14', F7.callEntry_r14, afterCall_r14]
                    rw [hS']; exact hra.mono hrt2' hroom2'.le2
                  case hstk =>
                    have := harea'.guard (slack := 0) (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
                    try simp only [Reg64s.get64, afterCall_rsp]
                    exact this
                  case hend =>
                    intro ra' a' s' hg hm'
                    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
                    · rw [F7.callEntry_r14]; exact h14
                    · rw [F7.callEntry_r15]; exact h15
                    · exact end_any' hm' (by xent)
                  case hret =>
                    intro s3 hres3
                    obtain ⟨hrax3, -⟩ := hres3
                    have hrax3' : s3.regs.rax.toBitVec = rt2 := hrax3
                    clear hrax3
                    refine wpS_sat_pure (by
                      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
                      exact entails_refl _) (fun hal1 => ?_)
                    simp only [Reg64s.get64, F7.callEntry_r14, callEntry_rdi, callEntry_r14', callEntry_rdi', hn4,
                      afterCall_r14, afterCall_rsp] at hal1 ⊢
                    rw [hlo', hS', P0bRPv.alloc_sub rt2 (rP T a) hr8b]
                    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
                    refine wpS_sat_ex (entails_refl _) fun ⟨w32, hw32l⟩ => ?_
                    dsimp only
                    refine wpS_mov (OpRdM.of_rm RdM.reg64) (WrM.mem AddrEq.base_disp
                      (RoRd.wr_64 (a := s.regs.rsp.toBitVec) (i := 4) (c := 32) (by xent) rfl
                        (by simp only [List.length_set]; lia)) (hsw.sub 32 8 (by decide))) ?_
                    refine wpS_mov OpRdM.imm (WrM.mem AddrEq.base_disp
                      (RoRd.wr_64 (a := s.regs.rsp.toBitVec) (i := 7) (c := 56) (by xent) rfl
                        (by simp only [List.length_set]; lia)) (hsw.sub 56 8 (by decide))) ?_
                    xnorm
                    xrun hk
                    have hrl8 := hroom2'.al_lim
                    have hrt8 := hroom2'.al_top
                    have hrtl := hroom2'.le2
                    obtain ⟨hroom3, ht3⟩ := roomOK_alloc hroom2' (n := round8 (4 * rP T a))
                      (by unfold round8; lia) (by unfold round8; lia)
                    xcut (.pv ⟨σ2, x2, φ2, rt2 + BitVec.ofNat 64 (round8 (4 * rP T a)),
                      (((((lw.set 1 s.regs.rcx.toBitVec).set 2 s1.regs.rdx.toBitVec).set 3 s2.regs.rdx.toBitVec).set 4
                        s3.regs.rax.toBitVec).set 7 0#64), j, fvs, ds, [], [], 0, w32, 0, 0, [], [], []⟩)
                    ·
                      refine ⟨⟨htsp, hbx, hbp, h12, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                          ⟨s0, hs0, hargs, hacc⟩, hal16, by simp only [List.length_set]; exact hlwl, ?_⟩,
                        ⟨hrep2', hgeo12, hka2', hext12, hφ12, hext12_pk, ?_, hroom3⟩,
                        ⟨hjl, hhit, hnohit, hfl, hdl, ?_, hdlive, ?_⟩, ?_, Nat.zero_le _, rfl,
                        fun h hh => absurd hh (List.not_mem_nil), hw32l, ?_,
                        fun j hj => absurd hj (Nat.not_lt_zero _), gdone_pv T a hjl hhit hnohit hM1p.1 hM2p.1⟩
                      · try gdsimp
                        exact hlw0
                      · show a.rt.toNat ≤ (rt2 + BitVec.ofNat 64 (round8 (4 * rP T a))).toNat
                        lia
                      · exact fun h hh => (hfvlive h hh).ext hext2'
                      · try gdsimp
                        exact hrcx
                      · try gdsimp
                        rfl
                      · try gdsimp
                        try simp only [hrax3']
                        refine ⟨hrt2', ?_⟩
                        rw [ht3]; unfold round8; lia
                    ·
                      refine Satisfies.mono ?_ hm
                      simp only [gMem, gFrameMem, pvRm]
                      try gdsimp
                      try simp only [hrdx2', hrax3']
                      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
                        (sepConj_mono_right (sepConj_mono (xc_fold_split T nd a cw j hbx hbp hr9 hjr
                          ⟨hgok, hrdG, hslots, hfits, hrdRD, hrdSA⟩ ⟨hcct, hrdx, hrdk⟩)
                          (sepConj_mono_left (pv_room hmap hrdF hD32 hrdD hdl' hw32l hin'.1 hin'.2 hrt21 ht3)))))))
                      xent
                    · show 2 ^ 100 + rP T a - 0 < 2 ^ 101 + (gSlots T a).length - j
                      lia
                ·
                  rename_i hz
                  exfalso
                  first
                    | (rw [hrax2] at hz; exact absurd hz (by decide))
                    | simp [hrax2] at hz
          ·
            rename_i hz
            exfalso
            obtain ⟨v, hv⟩ := hrl.node
            have h1 := (handle_bounds hwf1 hv).1
            have : r = 0 := by rw [← hrax1', hz]; rfl
            rw [this] at h1
            exact absurd h1 (by decide)
    ·
      rename_i hk1 hb ha
      have hno := hitn_a (c := a.a.c) hfit hr11 ha
      rw [← hgd] at hno
      hitn_tail

end ConLecheX86.F2.Prove.F11.G4.P0bRHit

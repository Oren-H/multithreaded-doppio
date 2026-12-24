-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Heap.Store
import X86WP.Heap.LendContract
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F11.DreadFrame
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Gen.OpenIf
open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread

/-! ## The monad -/

section Monad
variable {σ : Type} [IndCtx σ]
set_option linter.unusedSectionVars false

theorem am_bind_ok {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s1 : σ} {v : α} (h : m s = .ok (v, s1)) :
    (m >>= f) s = f v s1 := by
  show (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) = _
  rw [h]; rfl

theorem am_bind_inv {α β : Type} {m : AM σ α} {f : α → AM σ β} {s s' : σ} {w : β}
    (h : (m >>= f) s = .ok (w, s')) : ∃ v s1, m s = .ok (v, s1) ∧ f v s1 = .ok (w, s') := by
  have e : (m >>= f) s = (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) := rfl
  rw [e] at h
  cases hm : m s with
  | error x => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem am_pure_inv {α : Type} {a b : α} {s s' : σ} (h : (pure a : AM σ α) s = .ok (b, s')) : a = b ∧ s = s' := by
  have e : (pure a : AM σ α) s = .ok (a, s) := rfl
  rw [e] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact h

theorem am_pure {α : Type} {a : α} {s : σ} : (pure a : AM σ α) s = .ok (a, s) := rfl

theorem fail_not_ok {α : Type} {e : CheckError} {s s' : σ} {v : α} : (fail e : AM σ α) s ≠ .ok (v, s') := by
  intro h; cases h

theorem failDanglingE_not_ok {α : Type} {s s' : σ} {v : α} : (failDanglingE : AM σ α) s ≠ .ok (v, s') :=
  fail_not_ok

/-! ## `classReadSlots` answers `n` slots -/

theorem classReadSlots_length (p : BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (mp : List Nat) (d : Nat) (e : Handle) (s s' : σ) (sls : List ClassSlot),
    classReadSlotsF2 p fe np n mp d e s = .ok (some sls, s') → sls.length = n
  | 0, mp, d, e, s, s', sls, h => by
    rw [classReadSlotsF2] at h
    obtain ⟨h1, -⟩ := am_pure_inv h
    cases h1; rfl
  | n + 1, mp, d, e, s, s', sls, h => by
    rw [classReadSlotsF2] at h
    obtain ⟨tg, s1, -, h2⟩ := am_bind_inv h
    split at h2
    · obtain ⟨vb, s2, -, h3⟩ := am_bind_inv h2
      split at h3
      · exact absurd h3 failDanglingE_not_ok
      · obtain ⟨vs, s3, -, h4⟩ := am_bind_inv h3
        split at h4
        · obtain ⟨h5, -⟩ := am_pure_inv h4; cases h5
        · rename_i slot _
          obtain ⟨fv, s4, -, h5⟩ := am_bind_inv h4
          obtain ⟨b22, s5, -, h6⟩ := am_bind_inv h5
          obtain ⟨vr, s6, h7, h8⟩ := am_bind_inv h6
          cases vr with
          | none => obtain ⟨h9, -⟩ := am_pure_inv h8; cases h9
          | some rest =>
            obtain ⟨h9, -⟩ := am_pure_inv h8
            cases h9
            simp only [List.length_cons, classReadSlots_length p fe np n _ _ _ s5 s6 rest h7]
    · obtain ⟨h5, -⟩ := am_pure_inv h2; cases h5

end Monad

/-! ## `classRead` in the text's order -/

section Rest
variable {σ : Type} [IndCtx σ]

/-- The rest of `classRead` once its slots `sls` and the classes `cs` of the first recursors are read:
`classReadRecCls` on the recursors left (`motPos` the slots' motive positions), the answer with the slots. -/
noncomputable def readRest (nP : Nat) (sls : List ClassSlot) (cs : List Nat) (rest : List RecShape) : AM σ (Option ClassRead) := do
  match ← classReadRecClsF2 nP (motPosOf sls) rest with
  | none => pure none
  | some cs' => pure (some ⟨sls, cs ++ cs'⟩)

/-- The rest of a round of `classReadRecCls` once the conclusion's head `o` (`fvarHead`) is read. -/
noncomputable def hdRest (nP : Nat) (sls : List ClassSlot) (cs : List Nat) (o : Option Nat) (rest : List RecShape) :
    AM σ (Option ClassRead) :=
  match o with
  | none => pure none
  | some q =>
    match classOfMotiveVar nP (motPosOf sls) q with
    | none => pure none
    | some c => readRest nP sls (cs ++ [c]) rest

theorem readRest_nil (nP : Nat) (sls : List ClassSlot) (cs : List Nat) (s : σ) :
    readRest nP sls cs [] s = .ok (some ⟨sls, cs⟩, s) := by
  unfold readRest
  rw [classReadRecClsF2, am_bind_ok am_pure]
  simp only [List.append_nil]; rfl

theorem addWord_ok {a b : Nat} (h : a + b < 2 ^ 64) (s : σ) : (addWord a b : AM σ Nat) s = .ok (a + b, s) := by
  unfold addWord
  rw [ite_eq_right_iff.mpr (by intro h; omega)]; rfl

theorem am_bind_err {α β : Type} {m : AM σ α} {f : α → AM σ β} {s : σ} {x : Exit} (h : m s = .error x) :
    (m >>= f) s = .error x := by
  show (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) = _
  rw [h]; rfl

theorem am_bind_congr {α β : Type} {m m' : AM σ α} {f : α → AM σ β} {s s' : σ} (h : m s = m' s') :
    (m >>= f) s = (m' >>= f) s' := by
  show (do let p ← m s; f p.1 p.2 : Except Exit (β × σ)) = (do let p ← m' s'; f p.1 p.2)
  rw [h]

/-- The tail of a round of `classReadRecCls` after the conclusion's head `o`. -/
noncomputable def hdCls (nP : Nat) (mp : List Nat) (o : Option Nat) (rest : List RecShape) : AM σ (Option (List Nat)) :=
  match o with
  | none => pure none
  | some p =>
    match classOfMotiveVar nP mp p with
    | none => pure none
    | some c => do
      match ← classReadRecClsF2 nP mp rest with
      | none => pure none
      | some cs => pure (some (c :: cs))

theorem recCls_cons_none {nP : Nat} {mp : List Nat} {rc : RecShape} {rest : List RecShape} {s s1 : σ}
    (hmi : rc.mI + 1 < 2 ^ 64) (h : openPisAtFvarsFF2 (rc.mI + 1) rc.cvR.type 0 s = .ok (none, s1)) :
    classReadRecClsF2 nP mp (rc :: rest) s = .ok (none, s1) := by
  rw [classReadRecClsF2, am_bind_ok (addWord_ok hmi s)]
  try dsimp only
  rw [am_bind_ok h]
  rfl

theorem recCls_cons_some {nP : Nat} {mp : List Nat} {rc : RecShape} {rest : List RecShape} {s s1 : σ}
    {fvs : List Handle} {concl : Handle} {o : Option Nat} (hmi : rc.mI + 1 < 2 ^ 64)
    (h : openPisAtFvarsFF2 (rc.mI + 1) rc.cvR.type 0 s = .ok (some (fvs, concl), s1))
    (hf : fvarHead concl s1 = .ok (o, s1)) :
    classReadRecClsF2 nP mp (rc :: rest) s = hdCls nP mp o rest s1 := by
  rw [classReadRecClsF2, am_bind_ok (addWord_ok hmi s)]
  try dsimp only
  rw [am_bind_ok h]
  dsimp only
  rw [am_bind_ok hf]
  rfl

/-- A round of `classReadRecCls` whose opener answers `none`. -/
theorem readRest_cons_none {nP : Nat} {sls : List ClassSlot} {cs : List Nat} {rc : RecShape}
    {rest : List RecShape} {s s1 : σ} (hmi : rc.mI + 1 < 2 ^ 64)
    (h : openPisAtFvarsFF2 (rc.mI + 1) rc.cvR.type 0 s = .ok (none, s1)) :
    readRest nP sls cs (rc :: rest) s = .ok (none, s1) := by
  unfold readRest
  rw [am_bind_ok (recCls_cons_none hmi h)]
  rfl

/-- A round of `classReadRecCls` whose opener answers `some (fvs, concl)`: the rest from the conclusion's head. -/
theorem readRest_cons_some {nP : Nat} {sls : List ClassSlot} {cs : List Nat} {rc : RecShape}
    {rest : List RecShape} {s s1 : σ} {fvs : List Handle} {concl : Handle} {o : Option Nat}
    (hmi : rc.mI + 1 < 2 ^ 64)
    (h : openPisAtFvarsFF2 (rc.mI + 1) rc.cvR.type 0 s = .ok (some (fvs, concl), s1))
    (hf : fvarHead concl s1 = .ok (o, s1)) :
    readRest nP sls cs (rc :: rest) s = hdRest nP sls cs o rest s1 := by
  unfold readRest
  rw [am_bind_congr (recCls_cons_some hmi h hf)]
  cases o with
  | none => rfl
  | some q =>
    dsimp only [hdRest, hdCls]
    cases classOfMotiveVar nP (motPosOf sls) q with
    | none => rfl
    | some c =>
      dsimp only
      unfold readRest
      cases hr : classReadRecClsF2 nP (motPosOf sls) rest s1 with
      | error e =>
        rw [am_bind_err (am_bind_err hr), am_bind_err hr]
      | ok r =>
        obtain ⟨v, s2⟩ := r
        rw [am_bind_congr (am_bind_ok hr), am_bind_ok hr]
        cases v with
        | none => rfl
        | some cs' =>
          show (pure (some ⟨sls, cs ++ c :: cs'⟩) : AM σ (Option ClassRead)) s2 =
            (pure (some ⟨sls, cs ++ [c] ++ cs'⟩) : AM σ (Option ClassRead)) s2
          simp only [List.append_assoc, List.singleton_append]

theorem classRead_nil (p : BlockShape) (fe : EnvV) (nP : Nat) (s : σ) :
    classReadF2 p fe nP [] s = .ok (none, s) := rfl

theorem classRead_open_none {p : BlockShape} {fe : EnvV} {nP : Nat} {rc0 : RecShape} {rs : List RecShape}
    {s s1 : σ} (h : openPisAtFvarsFF2 nP rc0.cvR.type 0 s = .ok (none, s1)) :
    classReadF2 p fe nP (rc0 :: rs) s = .ok (none, s1) := by
  unfold classReadF2
  dsimp only
  rw [am_bind_ok h]
  rfl

theorem classRead_slots_none {p : BlockShape} {fe : EnvV} {nP : Nat} {rc0 : RecShape} {rs : List RecShape}
    {s s1 s2 : σ} {fvs : List Handle} {body : Handle}
    (h1 : openPisAtFvarsFF2 nP rc0.cvR.type 0 s = .ok (some (fvs, body), s1))
    (h2 : classReadSlotsF2 p fe nP (rc0.rP - nP) [] nP body s1 = .ok (none, s2)) :
    classReadF2 p fe nP (rc0 :: rs) s = .ok (none, s2) := by
  unfold classReadF2
  dsimp only
  rw [am_bind_ok h1]
  dsimp only
  rw [am_bind_ok h2]
  rfl

theorem classRead_slots_some {p : BlockShape} {fe : EnvV} {nP : Nat} {rc0 : RecShape} {rs : List RecShape}
    {s s1 s2 : σ} {fvs : List Handle} {body : Handle} {sls : List ClassSlot}
    (h1 : openPisAtFvarsFF2 nP rc0.cvR.type 0 s = .ok (some (fvs, body), s1))
    (h2 : classReadSlotsF2 p fe nP (rc0.rP - nP) [] nP body s1 = .ok (some sls, s2)) :
    classReadF2 p fe nP (rc0 :: rs) s = readRest nP sls [] (rc0 :: rs) s2 := by
  unfold classReadF2
  dsimp only
  rw [am_bind_ok h1]
  dsimp only
  rw [am_bind_ok h2]
  rfl

end Rest

/-! ## The stack frame: four pushed words and 72 bytes, 13 cells of 8 bytes -/

/-- The stack area below `r` (the entry's `rsp`) as 13 cells of 8 bytes below `r` and the area below them. -/
theorem frameDown13 {lo r : BitVec 64} (hlo : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - 104#64) 8 ∗ memRegion (r - 96#64) 8 ∗ memRegion (r - 88#64) 8 ∗ memRegion (r - 80#64) 8 ∗
        memRegion (r - 72#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗
        memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗
        memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 104#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have h104 : (r - 104#64).toNat = r.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 104) hlo]
  rw [show r.toNat - 104 - lo.toNat = (r - 104#64).toNat - lo.toNat by rw [h104]]
  have e0 : r - BitVec.ofNat 64 104 = r - 104#64 := rfl
  rw [e0]
  have sp : ∀ (k : Nat), 8 ≤ k → k ≤ 104 → memRegion (r - BitVec.ofNat 64 k) k =
      memRegion (r - BitVec.ofNat 64 k) 8 ∗ memRegion (r - BitVec.ofNat 64 (k - 8)) (k - 8) := by
    intro k hk1 hk2
    rw [show k = 8 + (k - 8) by omega, memRegion_split _ 8 (k - 8) (by omega)]
    rw [show 8 + (k - 8) - 8 = k - 8 by omega]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [sp 104 (by omega) (by omega), sp 96 (by omega) (by omega), sp 88 (by omega) (by omega),
    sp 80 (by omega) (by omega), sp 72 (by omega) (by omega), sp 64 (by omega) (by omega),
    sp 56 (by omega) (by omega), sp 48 (by omega) (by omega), sp 40 (by omega) (by omega),
    sp 32 (by omega) (by omega), sp 24 (by omega) (by omega), sp 16 (by omega) (by omega)]
  simp only [Nat.reduceSub, sepConj_assoc]

/-! ## Regions of any bytes -/

theorem pts32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

theorem words32_region (a : BitVec 64) : ∀ (vs : List (BitVec 32)), 4 * vs.length ≤ 2 ^ 64 →
    (X86WP.Heap.pointsToWords32 a vs) ⊢ memRegion a (4 * vs.length)
  | [], _ => by rw [X86WP.Heap.pointsToWords32_nil]; simp only [List.length_nil, Nat.mul_zero, memRegion_zero];
                exact entails_refl _
  | v :: vs, h => by
    rw [X86WP.Heap.pointsToWords32_cons, List.length_cons,
      show 4 * (vs.length + 1) = 4 + 4 * vs.length by omega, memRegion_split _ 4 _ (by simp at h; omega)]
    exact sepConj_mono (pts32_region _ _)
      (words32_region (a + 4#64) vs (by simp at h; omega))

/-- Two adjacent regions are one. -/
theorem region_join (a b : BitVec 64) (n m : Nat) (hb : b.toNat = a.toNat + n) (hm : a.toNat + n + m ≤ 2 ^ 64) :
    memRegion a n ∗ memRegion b m ⊢ memRegion a (n + m) := by
  rw [memRegion_split a n m (by omega)]
  have : b = a + BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; have := a.isLt; omega
  subst this; exact entails_refl _

/-- A region holds a shorter one at its start (the rest dropped into `anyHeap`). -/
theorem region_shrink (a : BitVec 64) (n m : Nat) (hmn : m ≤ n) (hn : a.toNat + n ≤ 2 ^ 64) :
    memRegion a n ⊢ memRegion a m ∗ anyHeap := by
  rw [show n = m + (n - m) by omega, memRegion_split a m (n - m) (by omega)]
  exact sepConj_mono_right (entails_anyHeap _)

end ConLecheX86.F2.Prove.F11.Dread.ReadModel

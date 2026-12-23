import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.F2.Prove.Env.Base
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.Prove.F7.IotaRecB
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRecB
open_if_ns ConLecheX86.Prove.F7.IotaRecB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open ConLecheX86.F2.Prove.F7.IotaRec
open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The model of region B -/

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) (c us : Handle) (cv : CValH) (mI rP : Nat) (isK : Bool)
  (args : Array Handle) (cj usj : Handle) (cnP : Nat) (induct : Handle) (rl : RecRuleH) (margs : Array Handle)
  (usL : List Handle)

/-- The run after the comparand levels `cl`: case 3, then the rest of the certificate, then the reduct or `none`. -/
noncomputable def afterL (cl : List Handle) : RM (Option Handle) :=
  (do
    if ← iotaCase3HF2 fe eager k isK induct cl then okC fe eager k d cv mI rP args cj usj cnP rl margs usL cl
    else pure true : RM Bool) >>= fun ok => if ok then restD fe c us mI rP args cj margs cnP else pure none

noncomputable def subRest (ps : List Handle) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  Red.substLsHF2 cv.lps usL (ps.drop i) >>= fun cl =>
    afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL (ds ++ cl)

noncomputable def lpRest (L : List Handle) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  paramLsF2 (L.drop i) >>= fun ps => subRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL
    (ds ++ ps) 0 []

end Model

section Runs

variable {α β : Type}

theorem readS_run {f : Store → Option α} {σ : RState} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp only [Red.readS, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind, h]

theorem lsView_run {σ : RState} {h : Handle} {L : List Handle} (hv : σ.store.viewLs? h = some L) :
    Red.lsView h σ = .ok (L, σ) := readS_run hv

theorem findC_run {fe : EnvV} {σ : RState} {n : Handle} : Red.findC fe n σ = .ok (fe.findV σ.store n, σ) := rfl

theorem runW_of {f : Store → Option (α × Store)} {σ : RState} {a : α} {st' : Store}
    (h : f σ.store = some (a, st')) : Red.runW f σ = .ok (a, { σ with store := st' }) := by
  unfold Red.runW
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind, h, set, MonadStateOf.set, StateT.set]

theorem runW_none {f : Store → Option (α × Store)} {σ : RState} (h : f σ.store = none) :
    Red.runW f σ = .error .exhausted := by
  unfold Red.runW
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind, h]
  rfl

theorem runW_ok {f : Store → Option (α × Store)} {σ σ' : RState} {a : α} (h : Red.runW f σ = .ok (a, σ')) :
    ∃ st', f σ.store = some (a, st') ∧ σ' = { σ with store := st' } := by
  cases hf : f σ.store with
  | none => rw [runW_none hf] at h; cases h
  | some p =>
    obtain ⟨a', st'⟩ := p
    rw [runW_of hf] at h
    cases h
    exact ⟨st', rfl, rfl⟩

/-- **`substLsH` one level at a time**: its first level by `substLH`, then the rest. -/
theorem substLsH_cons_run {ks us : List Handle} {v : Handle} {vs : List Handle} {σ σ₁ : RState} {v' : Handle}
    {f : List Handle → RM β} (h : Red.substLHF2 ks us v σ = .ok (v', σ₁)) :
    (Red.substLsHF2 ks us (v :: vs) >>= f) σ = (Red.substLsHF2 ks us vs >>= fun r => f (v' :: r)) σ₁ := by
  obtain ⟨st₁, h1, rfl⟩ := runW_ok h
  unfold Red.substLsHF2
  cases h2 : substLsWF2 ks us st₁ vs with
  | none =>
    have e1 : substLsWF2 ks us σ.store (v :: vs) = none := by
      simp only [substLsWF2, h1, h2]
    rw [RM.bind_err (runW_none (f := fun st => substLsWF2 ks us st (v :: vs)) e1),
      RM.bind_err (runW_none (f := fun st => substLsWF2 ks us st vs) (σ := { σ with store := st₁ }) h2)]
  | some p =>
    obtain ⟨vs', st₂⟩ := p
    have e1 : substLsWF2 ks us σ.store (v :: vs) = some (v' :: vs', st₂) := by
      simp only [substLsWF2, h1, h2]
    rw [RM.bind_ok (runW_of e1), RM.bind_ok (runW_of (σ := { σ with store := st₁ }) h2)]

/-- `paramLs` one name at a time. -/
theorem paramLs_cons_run {p : Handle} {ps : List Handle} {σ σ₁ : RState} {h : Handle} {f : List Handle → RM β}
    (hm : Red.runW (·.mkLParam2 p) σ = .ok (h, σ₁)) :
    (paramLsF2 (p :: ps) >>= f) σ = (paramLsF2 ps >>= fun r => f (h :: r)) σ₁ := by
  show ((Red.runW (·.mkLParam2 p) >>= fun h => paramLsF2 ps >>= fun hs => pure (h :: hs)) >>= f) σ = _
  rw [bind_assoc, RM.bind_ok hm, bind_assoc]
  simp only [pure_bind]

end Runs

section ModelRuns

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {c us : Handle} {cv : CValH} {mI rP : Nat} {isK : Bool}
  {args : Array Handle} {cj usj : Handle} {cvj : CValH} {cnP : Nat} {induct : Handle} {rl : RecRuleH}
  {margs : Array Handle} {usL : List Handle} {σ σ' : RState}

/-- `iotaNoCertH` at a K recursor. -/
theorem noCert_K {fe : EnvV} {induct : Handle} {n : Nat} {σ : RState} :
    iotaNoCertH fe true induct n σ = .ok (true, σ) := rfl

/-- `iotaNoCertH` elsewhere: the lookup of the constructor's type, its never-zero fact and its level count. -/
theorem noCert_notK {fe : EnvV} {induct : Handle} {n : Nat} {σ : RState} :
    iotaNoCertH fe false induct n σ =
      .ok ((match fe.findV σ.store induct with
        | some (.indInfo cvT caps) => caps.neverZero && cvT.lps.length == n
        | _ => false), σ) := by
  unfold iotaNoCertH ctorFamilyH
  simp only [Bool.false_eq_true, ite_false]
  rw [bind_assoc, RM.bind_ok ConLecheX86.F2.Prove.F7.IotaRecB.findC_run]
  cases hf : fe.findV σ.store induct with
  | none => rfl
  | some ciF2 => cases ciF2 <;> rfl

/-- **CB to CD at a K recursor**: the certificate holds at once. -/
theorem restB_K :
    restB fe eager k d c us cv mI rP true args cj usj cvj cnP induct rl margs σ =
      restD fe c us mI rP args cj margs cnP σ := by
  rw [restB_run (okB_nocert noCert_K)]
  rfl

/-- **CB to CD by the stored facts** (case 2): an IND with the never-zero bit and `n` levels. -/
theorem restB_found {cvT : CValH} {caps : IndCapsH}
    (hf : fe.findV σ.store induct = some (.indInfo cvT caps)) (hnz : caps.neverZero = true)
    (hn : cvT.lps.length = recFireLevelCountH rl cvj.lps) :
    restB fe eager k d c us cv mI rP false args cj usj cvj cnP induct rl margs σ =
      restD fe c us mI rP args cj margs cnP σ := by
  have h : iotaNoCertH fe false induct (recFireLevelCountH rl cvj.lps) σ = .ok (true, σ) := by
    rw [noCert_notK, hf]; simp [hnz, hn]
  rw [restB_run (okB_nocert h)]
  rfl

/-- The comparand levels by the fire's kind (the model's `match rl.fire`). -/
noncomputable def cmpM (lps usL : List Handle) (cvjL : List Handle) : RecRuleFireH → RM (List Handle)
  | .nested lvls _ => Red.substLsHF2 lps usL lvls
  | .plain => do Red.substLsHF2 lps usL (← paramLsF2 cvjL)
  | .levels lvls => Red.substLsHF2 lps usL lvls

/-- **CB to case 3**: the certificate by the stored facts fails; the comparand levels, then `afterL`. -/
theorem restB_case3 (hno : iotaNoCertH fe false induct (recFireLevelCountH rl cvj.lps) σ = .ok (false, σ))
    (hus : σ.store.viewLs? us = some usL) :
    restB fe eager k d c us cv mI rP false args cj usj cvj cnP induct rl margs σ =
      (cmpM cv.lps usL cvj.lps rl.fire >>= afterL fe eager k d c us cv mI rP false args cj usj cnP induct rl margs usL)
        σ := by
  unfold restB okB
  rw [bind_assoc, RM.bind_ok hno]
  simp only [Bool.false_eq_true, ite_false]
  rw [bind_assoc, RM.bind_ok (lsView_run hus)]
  unfold afterL cmpM
  cases rl.fire <;> simp only [bind_assoc]

theorem cmp_plain {f : List Handle → RM (Option Handle)} :
    (cmpM cv.lps usL cvj.lps .plain >>= f) =
      (paramLsF2 cvj.lps >>= fun ps => Red.substLsHF2 cv.lps usL ps >>= f) := by
  unfold cmpM; rw [bind_assoc]

theorem lp_start :
    (paramLsF2 cvj.lps >>= fun ps => Red.substLsHF2 cv.lps usL ps >>=
        afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL) =
      lpRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL cvj.lps 0 [] := by
  unfold lpRest subRest
  simp only [List.drop_zero, List.nil_append]

theorem lp_step {L : List Handle} {i : Nat} {ds : List Handle} {h : Handle} (hi : i < L.length)
    (hm : Red.runW (·.mkLParam2 L[i]) σ = .ok (h, σ')) :
    lpRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL L i ds σ =
      lpRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL L (i + 1) (ds ++ [h]) σ' := by
  unfold lpRest
  rw [List.drop_eq_getElem_cons hi, paramLs_cons_run hm]
  simp only [List.append_assoc, List.singleton_append]

theorem lp_end {L : List Handle} {i : Nat} {ds : List Handle} (hi : L.length ≤ i) :
    lpRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL L i ds =
      subRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL ds 0 [] := by
  unfold lpRest
  rw [List.drop_eq_nil_of_le hi]
  show (pure [] >>= fun ps => _) = _
  rw [pure_bind, List.append_nil]

theorem sub_start {lvls : List Handle} :
    (Red.substLsHF2 cv.lps usL lvls >>= afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL) =
      subRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL lvls 0 [] := by
  unfold subRest
  simp only [List.drop_zero, List.nil_append]

theorem sub_step {ps : List Handle} {i : Nat} {ds : List Handle} {v : Handle} (hi : i < ps.length)
    (hm : Red.substLHF2 cv.lps usL ps[i] σ = .ok (v, σ')) :
    subRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL ps i ds σ =
      subRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL ps (i + 1) (ds ++ [v]) σ' := by
  unfold subRest
  rw [List.drop_eq_getElem_cons hi, substLsH_cons_run hm]
  simp only [List.append_assoc, List.singleton_append]

theorem sub_end {ps : List Handle} {i : Nat} {ds : List Handle} (hi : ps.length ≤ i) :
    subRest fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL ps i ds =
      afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL ds := by
  unfold subRest
  rw [List.drop_eq_nil_of_le hi]
  show (Red.runW (fun st => substLsWF2 cv.lps usL st []) >>= fun cl => _) = _
  have e : Red.runW (fun st => substLsWF2 cv.lps usL st []) = (pure [] : RM (List Handle)) := by
    funext σ
    unfold Red.runW
    simp only [substLsWF2, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
      Except.pure, Except.bind, set, MonadStateOf.set, StateT.set]
  rw [e, pure_bind, List.append_nil]

/-- **Case 3 answered `false`**: the certificate holds (CD). -/
theorem afterL_false {cl : List Handle}
    (h : iotaCase3HF2 fe eager k isK induct cl σ = .ok (false, σ')) :
    afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL cl σ =
      restD fe c us mI rP args cj margs cnP σ' := by
  unfold afterL
  rw [bind_assoc, RM.bind_ok h]
  rfl

/-- **Case 3 answered `true`**: the rest of the certificate (CC). -/
theorem afterL_true {cl : List Handle}
    (h : iotaCase3HF2 fe eager k isK induct cl σ = .ok (true, σ')) :
    afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL cl σ =
      restC fe eager k d c us cv mI rP args cj usj cnP rl margs usL cl σ' := by
  unfold afterL
  rw [bind_assoc, RM.bind_ok h]
  rfl

end ModelRuns

section Facts

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-- A store the proof states itself, given to the stepper as an assumption. -/
theorem wpS_wr [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} {M : DataMem → Prop} (hw : MemWr (Satisfies P) a w v M)
    (k : MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hw

/-- A narrow read inside a word: the field `fld`. -/
theorem sw_fld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (ConLecheX86.Prove.Store.fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

theorem fld_lt (v : BitVec 64) (k n : Nat) : fld v k n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

theorem rd_fld {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o j b c : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hc : c = 8 * j + b)
    (hin : b + w.bytes ≤ 8) (hj : o + j < ws.length) :
    MemRd (Satisfies P) (r + BitVec.ofNat 64 c) w (BitVec.ofNat w.bits (fld (ws.getD (o + j) 0#64) (8 * b) w.bits)) := by
  have hm := MemRd.of_words64_word (j := o + j) (o := b) h hin hj
  rw [sw_fld] at hm
  have e : a + BitVec.ofNat 64 (8 * (o + j)) + BitVec.ofNat 64 b = r + BitVec.ofNat 64 c := by
    rw [hr, hc, Nat.mul_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc]
  rwa [e] at hm

theorem rd_fld0 {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length) (hw : w.bytes ≤ 8) :
    MemRd (Satisfies P) r w (BitVec.ofNat w.bits (fld (ws.getD o 0#64) 0 w.bits)) := by
  have hm := rd_fld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by omega) (by omega)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

/-- **The u32 number `m` of a word list from word `p`** (`u32At`), at `a + 8 p + 4 m`. -/
theorem rd_u32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {p m : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hj : p + m / 2 < ws.length) {ea : BitVec 64}
    (he : ea = a + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (4 * m)) :
    MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (u32At ws p m)) := by
  have hm := rd_fld (o := p) (j := m / 2) (b := 4 * (m % 2)) (c := 4 * m) (w := .W32) h rfl (by omega)
    (by simp only [Width.bytes]; omega) hj
  rw [he]
  have e : 8 * (4 * (m % 2)) = 32 * (m % 2) := by omega
  rw [e] at hm
  exact hm

/-- The access check of such a load. -/
theorem rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  omega

theorem rdok_fld0 [XHost] {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := rdok_fld (c := 0) hw hr (by omega) hN
  simpa using this

/-- **Where a CREC lies**: in ENV or in the overlay's record area, one word list `ws` at `base` either way. -/
theorem crec_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)

/-- **The recursor's area** (`RecArea`): one word list at `base`, as `crec_split`. -/
theorem area_split [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hc : ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨hb, hw, hl⟩ | ⟨hb, hw, hl⟩ := hc
  · subst hb hw hl
    refine ⟨hr.et_le, ha.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)
  · subst hb hw hl
    refine ⟨hr.rt_le, ha.2.2.2, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)

/-- The environment's cells inside the knot's cells. -/
theorem kcells_env [XHost] (W : KView) {S B : BitVec 64} {x : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {P F A : SepProp}
    (hP : P ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ∗ F) (hE : EnvCells S x.env ⊢ A ∗ anyHeap) :
    P ⊢ A ∗ anyHeap := by
  have h0 : KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x ⊢ EnvCells S x.env ∗ anyHeap := by
    show StoreCells2 B S x.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S x.tv ∗ EnvCells S x.env ∗ _ ∗ _ ⊢ _
    exact ConLecheX86.Prove.F7.IotaRecB.any_skip (ConLecheX86.Prove.F7.IotaRecB.any_skip ConLecheX86.Prove.F7.IotaRecB.any_here)
  exact ConLecheX86.Prove.F7.IotaRecB.any_chain (ConLecheX86.Prove.F7.IotaRecB.any_chain (SepProp.entails_trans hP ConLecheX86.Prove.F7.IotaRecB.any_here) h0) hE

theorem lsnode {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    h + 2 * (2 + (us.length + 1) / 2) ≤ img.top ∧ img.top ≤ img.us.length ∧ h < 2 ^ 32 ∧ us.length < 2 ^ 32 ∧
      u64At img.us (h + 2) = BitVec.ofNat 64 us.length ∧
      (∀ e : EnvImg, ConLecheX86.F2.Prove.F7.KLoc.Holds img e us.length us (KLoc.arena (h + 4))) ∧
      (∀ u ∈ us, (st.decodeL u).isSome) := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hn
  have hwf := hok.wf2
  have hsp := hwf.span h ent hent
  rw [hnode] at hsp
  have hfit := hwf.fits h ent hent
  rw [hnode] at hfit
  have hfo := (hok.arena.node h ent hent).2
  rw [hnode] at hfo
  have hdec := hwf.decodes h ent hent
  rw [hnode] at hdec
  have htop : img.top = st.top := hok.top
  have hlen : img.us.length = st.cap := hok.arena.len
  have h1 := hwf.top_le
  have h2 := hwf.cap_le
  simp only [Node.fits, decide_eq_true_eq] at hfit
  obtain ⟨hcnt, hcells⟩ := hfo
  have hs2 : h + 2 * (2 + (us.length + 1) / 2) ≤ st.top := hsp.2
  refine ⟨by omega, by omega, by omega, hfit, hcnt, fun _ => ⟨by omega, ?_⟩, ?_⟩
  · intro i hi
    refine (hcells i hi).trans ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · simp only [Store.Decodes, Store.decodeLs, hv] at hdec
    split at hdec
    · obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hdec
      exact ConLecheX86.Prove.F7.IotaRecB.decodeLList_mem us hL
    · simp at hdec

theorem fb_toNat {t : MachineData} (h : 248 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat + 248 = t.regs.rsp.toBitVec.toNat := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega

theorem slot_set_ne {fr : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) :
    slot (fr.set j v) i = slot fr i := by
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, ite_false]

theorem slot_set_eq {fr : List (BitVec 64)} {j : Nat} {v : BitVec 64} (h : j < fr.length) :
    slot (fr.set j v) j = v := by
  simp only [slot, List.getD_eq_getElem?_getD, List.getElem?_set, ite_true, h]
  rfl

theorem hs_take_set {cs : List (BitVec 32)} {i : Nat} {v : BitVec 32} (hi : i < cs.length) :
    hs ((cs.set i v).take (i + 1)) = hs (cs.take i) ++ [v.toNat] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i), List.getElem?_set]
  simp [hs, hi]

theorem hs_drop_set {cs : List (BitVec 32)} {i : Nat} {v : BitVec 32} :
    hs ((cs.set i v).drop (i + 1)) = hs (cs.drop (i + 1)) := by
  rw [List.drop_set_of_lt (Nat.lt_succ_self i)]

end Facts

/-! ## Part 3: the cut table of region B -/

section Cuts

/-- The comparand level count `n` (`r12`). -/
abbrev NL {V : KView} (g : IRG V) : Nat := recFireLevelCountH g.rl g.cvj.lps

theorem FrE_set {a : IRA} {fr : List (BitVec 64)} {j : Nat} {v : BitVec 64}
    (hj : 8 ≤ j) (hj2 : j ≠ 24) (h : FrE a fr) : FrE a (fr.set j v) := by
  unfold FrE at h ⊢
  rw [slot_set_ne (show 0 ≠ j by omega), slot_set_ne (show 1 ≠ j by omega), slot_set_ne (show 2 ≠ j by omega),
    slot_set_ne (show 3 ≠ j by omega), slot_set_ne (show 5 ≠ j by omega), slot_set_ne (show 6 ≠ j by omega),
    slot_set_ne (show 7 ≠ j by omega), slot_set_ne (show 24 ≠ j by omega)]
  exact h

theorem FrB_set {V : KView} {a : IRA} {g : IRG V} {fr' : List (BitVec 64)}
    (hs : ∀ i, 8 ≤ i → i < 17 → slot fr' i = slot g.fr i) (h : FrB a g) : FrB a { g with fr := fr' } := by
  unfold FrB at h ⊢
  rw [hs 8 (by omega) (by omega), hs 9 (by omega) (by omega), hs 10 (by omega) (by omega),
    hs 11 (by omega) (by omega), hs 12 (by omega) (by omega), hs 13 (by omega) (by omega),
    hs 14 (by omega) (by omega), hs 15 (by omega) (by omega), hs 16 (by omega) (by omega)]
  exact h

theorem MB_st [XHost] {V : KView} {a : IRA} {en : EnvImg} {t : MachineData} {g : IRG V} {x' : KImg V}
    {σ' : RState} {φ' : Nat} (h : MB a en t g) (hx : g.σc.store.Ext σ'.store) :
    MB a en t { g with xc := x', σc := σ', φc := φ' } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.trans hx, h12⟩

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- What `EntryT` gives: the stack area, the slack, the limit, the image's access facts, the call's registers. -/
theorem entryT_facts (h : EntryT W K n x t) :
    StackArea x.lo t.regs.rsp.toBitVec ∧ x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧
      x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ ConLecheX86.F2.Prove.F7.IRA.regs x.σ x.a t ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∧
      t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B := by
  obtain ⟨_, _, ⟨⟨h14, h15, hregs, _, _, _, hlo, _⟩, _⟩, ⟨hacc, _, harea⟩, hlim⟩ := h
  exact ⟨harea, hlo, hlim, hregs, hacc, h14, h15⟩

/-- `afterL` at the arguments and the ghosts (`isK = false`: region B's case 3). -/
noncomputable def AL (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cl : List Handle) : RM (Option Handle) :=
  afterL x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP false (argsA x.a) g.cj g.usj g.cnP
    g.induct g.rl g.margs.toArray g.usL cl

/-- `subRest` at the arguments and the ghosts. -/
noncomputable def SR (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ps : List Handle) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  subRest x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP false (argsA x.a) g.cj g.usj g.cnP
    g.induct g.rl g.margs.toArray g.usL ps i ds

/-- `lpRest` at the arguments and the ghosts (the constructor's level names). -/
noncomputable def LR (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) (ds : List Handle) : RM (Option Handle) :=
  lpRest x.fe x.e (K x.fe n x.e) x.a.d x.a.c x.a.us x.a.cv x.a.mI x.a.rP false (argsA x.a) g.cj g.usj g.cnP
    g.induct g.rl g.margs.toArray g.usL g.cvj.lps i ds

def BC0 (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrB x.a g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ x.lim.toNat ≤ g.sp.toNat ∧
    s.regs.r12.toBitVec.toNat = NL g ∧ MN g ∧ x.a.isK = false ∧
    g.σc.store.viewLs? x.a.us = some g.usL ∧ g.usL.length = x.a.cv.lps.length ∧ s.regs.r10.toBitVec = fireOf x.a g

/-- What holds at every cut of region B after the K test: the base's facts, `r12 = n`, R1/R3, `isK = false`,
`usL` = `lsView us`. -/
def BC (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrF x.a x.x.img x.x.env g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ x.lim.toNat ≤ g.sp.toNat ∧
    s.regs.r12.toBitVec.toNat = NL g ∧ MN g ∧ x.a.isK = false ∧
    g.σc.store.viewLs? x.a.us = some g.usL ∧ g.usL.length = x.a.cv.lps.length

def BF (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : Prop :=
  g.sp = g.lb ∧ slot g.fr 18 = g.lb ∧ (slot g.fr 19).toNat = NL g ∧ g.lvs.length = NL g ∧
    g.lb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) = g.mb.toNat

inductive BCut (V : KView) where
  | nocert (g : IRG V)
  | case3 (g : IRG V)
  | lp (g : IRG V) (i : Nat)
  | cp (g : IRG V) (i : Nat)
  | sub (g : IRG V) (ps : List Handle) (i : Nat)

def cutsB : Cuts (BCut (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .nocert _ => "iota_rec__nocert"
    | .case3 _ => "iota_rec__case3"
    | .lp .. => "iota_rec__lp"
    | .cp .. => "iota_rec__cp"
    | .sub .. => "iota_rec__sub"
  pre
    | .nocert g => fun s => InPre W K n x t g s ∧ FrB x.a g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧
        g.sp = g.mb ∧ x.lim.toNat ≤ g.sp.toNat ∧ s.regs.r12.toBitVec.toNat = NL g ∧ s.regs.r10.toBitVec = fireOf x.a g ∧
        theRun W K n x x.σ = RB W K n x g g.σc
    | .case3 g => fun s => BC0 W K n x t g s ∧ g.sp = g.mb ∧
        theRun W K n x x.σ = (cmpM x.a.cv.lps g.usL g.cvj.lps g.rl.fire >>= AL W K n x g) g.σc
    | .lp g i => fun s => BC W K n x t g s ∧ BF W g ∧ g.rl.fire = .plain ∧ i ≤ NL g ∧
        s.regs.rbx.toBitVec.toNat = i ∧ (∀ v ∈ hs (g.lvs.take i), (g.σc.store.viewL? v).isSome) ∧
        theRun W K n x x.σ = LR W K n x g i (hs (g.lvs.take i)) g.σc
    | .cp g i => fun s => BC W K n x t g s ∧ BF W g ∧ g.rl.fire ≠ .plain ∧ s.regs.rax.toBitVec = slot g.fr 17 ∧
        i ≤ NL g ∧ s.regs.rbx.toBitVec.toNat = i ∧ hs (g.lvs.take i) = (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire).take i ∧
        theRun W K n x x.σ = SR W K n x g (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire) 0 [] g.σc
    | .sub g ps i => fun s => BC W K n x t g s ∧ BF W g ∧ i ≤ NL g ∧ s.regs.rbx.toBitVec.toNat = i ∧
        ps.length = NL g ∧ hs (g.lvs.drop i) = ps.drop i ∧ (∀ p ∈ ps, (g.σc.store.decodeL p).isSome) ∧
        (∀ v ∈ hs (g.lvs.take i), (g.σc.store.viewL? v).isSome) ∧
        theRun W K n x x.σ = SR W K n x g ps i (hs (g.lvs.take i)) g.σc
  mem
    | .nocert g => fun _ => SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .case3 g => fun _ => SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .lp g _ => fun _ => SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .cp g _ => fun _ => SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .sub g _ _ => fun _ => SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
  meas
    | .nocert _ => fun _ => 2 ^ 70
    | .case3 _ => fun _ => 2 ^ 69
    | .lp _ i => fun _ => 2 ^ 66 + (2 ^ 64 - i)
    | .cp _ i => fun _ => 2 ^ 66 + (2 ^ 64 - i)
    | .sub _ _ i => fun _ => 2 ^ 64 - i

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_cp {k : Nat} (hk : XInfixAt code k) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.cp g i) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩, hpl, hax, hi,
    hbx, htk, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have hnl : NL g = (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire).length := ConLecheX86.Prove.F7.IotaRecB.nl_fire hpl
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk
  case ht.h =>
    rename_i heq _
    have hiN : i = NL g := by
      have := congrArg BitVec.toNat heq; omega
    have htk' : hs g.lvs = ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at htk; exact htk
    have hfl : ∀ rl ∈ x.a.rules, FireLive x.σ.store rl.fire := hregs.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hrl : g.rl ∈ x.a.rules := List.mem_of_find?_eq_some hMB.2.2.1
    xcut (.sub g (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire) 0)
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩,
        by first | trivial | omega, by first | trivial | rfl, hnl.symm, by first | exact htk' | simp [htk'], ?_, ?_, hrun⟩
      · exact fun p hp => ConLecheX86.Prove.F7.IotaRecB.decodeL_isSome_ext hext (ConLecheX86.Prove.F7.IotaRecB.fireLive_lvls (hfl g.rl hrl) p hp)
      · intro v hv; simp [hs] at hv
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [← hbp]
      xsep hm
    · omega
  case h.hf =>
    rename_i hne
    have hiN : i < NL g := by
      have : i ≠ NL g := by
        intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq; omega
      omega
    have hru : RuleAt g.aws g.alim g.rw g.rl := hMB.2.1
    obtain ⟨-, -, -, -, hfa⟩ := hru
    obtain ⟨hf0, hflim, hfv⟩ := ConLecheX86.Prove.F7.IotaRecB.fire_at hfa hpl
    have hs17 : slot g.fr 17 = x.a.base + BitVec.ofNat 64 (8 * fld (g.aws.getD (g.rw + 1) 0) 32 32) := by
      rw [hFrB.2.1, fireOf, ConLecheX86.Prove.F7.IotaRec.fireAddr, if_neg (by omega)]
    obtain ⟨hRA, -, -⟩ := hra
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    rw [← henv] at hRA
    obtain ⟨hlimA, hwA, hgA, hEA⟩ := area_split hRA hrep.2.2.1.1 (henv ▸ haccx.2.2.1)
    have he : s.regs.rax.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64 =
        x.a.base + BitVec.ofNat 64 (8 * (fld (g.aws.getD (g.rw + 1) 0) 32 32 + 1)) + BitVec.ofNat 64 (4 * i) := by
      rw [hax, hs17]; bv_omega
    have hrd : RdOK (s.regs.rax.toBitVec + s.regs.rbx.toBitVec * 4#64 + 8#64) 4 :=
      ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he (by omega) (by omega)
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _)) (by omega) he)
      (fun hr => ?_)
    have h18' : g.fr.getD 18 0#64 = g.lb := h18
    have hmbf := hMB.2.2.2.2.2.2.2.2.2.2.2
    have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
      rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; omega
    have hk4 : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64 - g.lb).toNat = 4 * i := by
      rw [h18', X86WP.bv_add_sub_cancel_left, hr4]
    have hr16 : 4 * NL g ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have hlo' : x.lo.toNat ≤ g.lb.toNat := hspl ▸ hlo
    have hsf' : g.lb.toNat ≤ (fb t).toNat := hspl ▸ hsf
    have hea : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64).toNat = g.lb.toNat + 4 * i := by
      rw [h18', BitVec.toNat_add, hr4]; have := g.mb.isLt; omega
    have hwb : WrOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      have := x.lo.isLt
      rw [BitVec.toNat_sub, hea]
      omega
    have hu32 := fld_lt (g.aws.getD (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1 + i / 2) 0#64) (32 * (i % 2)) 32
    refine wpS_wr (MemWr.of_words32_in (a := g.lb) (vs := g.lvs)
      (v := BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i)) (by xent) hk4 (by omega)
      (by omega)) (fun hw => ?_)
    xrun hk
    have hmb := g.mb.isLt
    have hlt : u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i < 2 ^ 32 := by
      unfold u32At; exact hu32
    have hvn : (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i)).toNat =
        (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire)[i]'(by omega) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hfv i (by omega)
    have hi4 : 4 * i / 4 = i := by omega
    rw [hi4]
    have hil : i < g.lvs.length := by omega
    have htk2 : hs ((g.lvs.set i (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i))).take
        (i + 1)) = (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire).take (i + 1) := by
      rw [hs_take_set hil, htk, hvn, List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
      rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
    xcut (.cp { g with lvs := (g.lvs.set i
      (BitVec.ofNat 32 (u32At g.aws (fld (g.aws.getD (g.rw + 1) 0#64) 32 32 + 1) i))) } (i + 1))
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hgap, hK, hus, husl⟩,
        ⟨hspl, h18, h19, by simp only [List.length_set]; exact hlvs, hlbm⟩, hpl, hax,
        by (try simp only [hbx']); exact (by omega : i + 1 ≤ NL g), hbx', htk2, hrun⟩
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, List.length_set]
      rw [← hbp]
      xsep hm
    · omega

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_lp {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd ≤ 65536)
    (hml : (mkLParamRK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "st_mk_lparam"))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.lp g i) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩, hpl, hi, hbx,
    hlv, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  have hT0 := hT
  obtain ⟨_, _, ⟨⟨hS, hB, hregs, -, -, hφt, hslack, -⟩, -⟩, ⟨hacc, -, harea⟩, hlimt⟩ := hT0
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have hnl : NL g = g.cvj.lps.length := ConLecheX86.Prove.F7.IotaRecB.nl_plain hpl
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk
  case ht.h =>
    rename_i heq _
    have hiN : i = NL g := by
      have := congrArg BitVec.toNat heq; omega
    have htk' : g.lvs.take i = g.lvs := List.take_of_length_le (by omega)
    have hwf : g.σc.store.WF := hrep.1.wf
    have hr2 : theRun W K n x x.σ = SR W K n x g (hs g.lvs) 0 [] g.σc := by
      rw [hrun]; unfold LR SR; rw [lp_end (by omega), htk']
    xcut (.sub g (hs g.lvs) 0)
    · refine ⟨⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩,
        by first | trivial | omega, by first | trivial | rfl, by simp [hs, hlvs], by first | trivial | rfl,
        ?_, ?_, by first | exact hr2 | simpa using hr2⟩
      · intro p hp
        rw [htk'] at hlv
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlv p hp)
        exact ConLecheX86.Link.decodeL_isSome_of_view hwf hv
      · intro v hv; simp [hs] at hv
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [← hbp]
      xsep hm
    · omega
  case h.hf =>
    rename_i hne
    have hiN : i < NL g := by
      have : i ≠ NL g := by
        intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq; omega
      omega
    have hil : i < g.cvj.lps.length := by omega
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    obtain ⟨ws, lim, o, hCj, hok, hlimw, hwA, hgA, hEA⟩ :=
      crec_split (henv ▸ hMB.1) hrep.2.2.1.1 (henv ▸ hacc.2.2.1)
    obtain ⟨ho6, -, hLA, -, -⟩ := hok
    obtain ⟨hpL, -, hLi⟩ := hLA
    have h9 : g.fr.getD 9 0#64 = g.Cj := hFrB.1.2.1
    have h10 : g.fr.getD 10 0#64 = g.baseJ := hFrB.1.2.2.1
    have he1 : g.fr.getD 9 0#64 + 12#64 = g.baseJ + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (4 * 3) := by
      rw [h9, hCj] <;> bv_omega
    have hrd1 : RdOK (g.fr.getD 9 0#64 + 12#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he1 (by omega) (by omega)
    have hp32 : u32At ws o 3 < 2 ^ 32 := by unfold u32At; exact fld_lt _ _ _
    have hpf : u32At ws o 3 = fld (ws.getD (o + 1) 0) 32 32 := rfl
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _)) (by omega) he1)
      (fun hr1 => ?_)
    generalize hpv : u32At ws o 3 = pv at hr1 hp32 hpf
    have hH := lp_Hide.mk (And.intro hIn0 (And.intro hFrB (And.intro hMB (And.intro hMB2 (And.intro hlim (And.intro h12 (And.intro hmn (And.intro hK (And.intro hus (And.intro husl (And.intro hspl (And.intro h18 (And.intro h19 (And.intro hlvs (And.intro hlbm (And.intro hpl (And.intro hi (And.intro hbx (And.intro hlv (And.intro hrun (And.intro hT (And.intro hbp (And.intro hsp (And.intro h14 (And.intro h15 (And.intro hdf (And.intro hkept (And.intro hal (And.intro hlo (And.intro hsf (And.intro hrep (And.intro hgeo (And.intro hext (And.intro hφ (And.intro hext_pk (And.intro hfr (And.intro hfe (And.intro hra (And.intro hS (And.intro hB (And.intro hregs (And.intro hφt (And.intro hslack (And.intro hacc (And.intro harea (And.intro hlimt (And.intro hfbn (And.intro hnl (And.intro hne (And.intro hiN (And.intro hil (And.intro henv (And.intro hCj (And.intro ho6 (And.intro hpL (And.intro hLi (And.intro hlimw (And.intro hwA (And.intro hgA (And.intro hEA (And.intro h9 (And.intro h10 (And.intro he1 (And.intro hp32 (And.intro hpv hpf)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    clear hpf hpv hp32 he1 h10 h9 hEA hgA hwA hlimw hLi hpL ho6 hCj henv hil hiN hne hnl hfbn hlimt harea hacc hslack hφt hregs hB hS hra hfe hfr hext_pk hφ hext hgeo hrep hsf hlo hal hkept hdf h15 h14 hsp hbp hT hrun hlv hbx hi hpl hlbm hlvs h19 h18 hspl husl hus hK hmn h12 hlim hMB2 hMB hFrB hIn0
    xrun hk
    obtain ⟨hIn0, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl, hspl, h18, h19, hlvs, hlbm, hpl, hi, hbx, hlv, hrun, hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra, hS, hB, hregs, hφt, hslack, hacc, harea, hlimt, hfbn, hnl, hne, hiN, hil, henv, hCj, ho6, hpL, hLi, hlimw, hwA, hgA, hEA, h9, h10, he1, hp32, hpv, hpf⟩ := hH.out
    clear hH
    clear hr1 hrd1
    generalize hq : BitVec.setWidth 64 (BitVec.ofNat 32 pv) = q
    have hqn : q.toNat = pv := by rw [← hq]; exact ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hp32
    have hbs := s.regs.rbx.toBitVec.isLt
    have hpL' : pv + listWords g.cvj.lps.length ≤ lim := by rw [hpf]; exact hpL
    unfold listWords at hpL'
    have he2 : g.fr.getD 10 0#64 + q * 8#64 + s.regs.rbx.toBitVec * 4#64 + 4#64 =
        g.baseJ + BitVec.ofNat 64 (8 * pv) + BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [h10]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hqn, hbx]
      omega
    have hrd2 : RdOK (g.fr.getD 10 0#64 + q * 8#64 + s.regs.rbx.toBitVec * 4#64 + 4#64) 4 :=
      ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he2 (by omega) (by omega)
    have hv2 : u32At ws pv (i + 1) = g.cvj.lps[i] := by rw [hpf]; exact hLi i hil
    have hv32 : g.cvj.lps[i] < 2 ^ 32 := by rw [← hv2]; unfold u32At; exact fld_lt _ _ _
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _)) (by omega) he2)
      (fun hr2 => ?_)
    xrun hk
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) (by unfold cStackSlack at hslack; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
        s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack; omega] at h1
    have hσ1 : g.σ₁.store.Ext g.σc.store := hMB.2.2.2.2.2.2.2.2.2.2.1
    have hmbf := hMB.2.2.2.2.2.2.2.2.2.2.2
    have hmb := g.mb.isLt
    have hlo' : x.lo.toNat ≤ g.lb.toNat := hspl ▸ hlo
    have hsf' : g.lb.toNat ≤ (fb t).toNat := hspl ▸ hsf
    have hr16 : 4 * NL g ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have h18' : g.fr.getD 18 0#64 = g.lb := h18
    have hil' : i < g.lvs.length := by omega
    have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
      rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; omega
    have hk4 : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64 - g.lb).toNat = 4 * i := by
      rw [h18', X86WP.bv_add_sub_cancel_left, hr4]
    have hea : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64).toNat = g.lb.toNat + 4 * i := by
      rw [h18', BitVec.toNat_add, hr4]; omega
    have hwb : WrOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      have := x.lo.isLt
      rw [BitVec.toNat_sub, hea]
      omega
    have hi4 : 4 * i / 4 = i := by omega
    xcallK2 hml with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc (⟨g.cvj.lps[i]⟩ : N1)) (frame := F1)
    case F1 =>
      exact ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
        (((ConLecheX86.Prove.Store.pointsToWords32 g.lb g.lvs ∗
        memRegion (g.lb + BitVec.ofNat 64 (4 * g.lvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length - 4 * g.lvs.length)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗
        memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗
        s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, emp_sepConj]
      rw [hsp]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ConLecheX86.Prove.F7.IotaRec.isName_ext hσ1 (hmn.2.2 _ (List.getElem_mem _))⟩
      show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At ws pv (i + 1)))).toNat = g.cvj.lps[i]
      rw [hv2]; exact ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hv32
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact hacc.of_geom hgeo
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s1 v σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, emp_sepConj]
      have hax : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hvl : (σ2.store.viewL? v).isSome := hres1.2
      have hvw : v < 2 ^ 32 := ConLecheX86.Prove.F7.IotaRecB.lp_viewL_lt32 hrep2.1.wf hvl
      have hvv : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := by
        rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hvw
      refine wpS_wr (MemWr.of_words32_in (a := g.lb) (vs := g.lvs) (v := BitVec.setWidth 32 s1.regs.rax.toBitVec)
        (by xent) hk4 (by omega) (by omega)) (fun hw => ?_)
      xrun hk
      rw [hi4]
      have hst : LR W K n x g i (hs (g.lvs.take i)) g.σc =
          LR W K n x g (i + 1) (hs (g.lvs.take i) ++ [v]) σ2 := by
        unfold LR; exact lp_step hil hm1
      have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
        rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
      have htk2 : hs ((g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec)).take (i + 1)) =
          hs (g.lvs.take i) ++ [v] := by
        rw [hs_take_set hil', hvv]
      xcut (.lp { g with xc := x2, σc := σ2, φc := φ2, lvs := g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec) }
        (i + 1))
      · refine ⟨⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, hfe, hra⟩,
          hFrB, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hlim, h12, hmn, hK, hext2.viewLs? hus, husl⟩,
          ⟨hspl, h18, h19, by simp only [List.length_set]; exact hlvs, hlbm⟩, hpl,
          by (try simp only [hbx']); exact (by omega : i + 1 ≤ NL g), hbx', ?_, ?_⟩
        · rw [htk2]
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ConLecheX86.Prove.F7.IotaRecB.viewL_isSome_ext hext2 (hlv w hw)
          · rw [List.mem_singleton.1 hw]; exact hvl
        · rw [htk2, hrun, hst]; rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, List.length_set]
        rw [← hbp]
        rw [hsp] at hm
        xsep hm
      · omega

omit [XHost] in
theorem sb_nl_lt32 {rl : RecRuleH} {L : List Handle} {ws ws' : List (BitVec 64)} {lim lim' f p : Nat}
    (hfa : FireAt ws lim f rl.fire) (hL : ListAt ws' lim' p L) : recFireLevelCountH rl L < 2 ^ 32 := by
  unfold recFireLevelCountH
  cases h : rl.fire with
  | plain => rw [← hL.2.1]; unfold u32At; exact fld_lt _ _ _
  | levels lvls => rw [h] at hfa; show lvls.length < 2 ^ 32; rw [← hfa.2.2.2.1]; exact fld_lt _ _ _
  | nested lvls pins => rw [h] at hfa; show lvls.length < 2 ^ 32; rw [← hfa.2.2.2.1]; exact fld_lt _ _ _

omit [XHost] in
/-- The comparand buffer given back as free bytes: its cells and its padding are the bytes up to `mb`. -/
theorem sb_buf_region {lb mb : BitVec 64} {cs : List (BitVec 32)} (hm : lb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length = mb.toNat)
    (h4 : 4 * cs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length) :
    (ConLecheX86.Prove.Store.pointsToWords32 lb cs ∗
      memRegion (lb + BitVec.ofNat 64 (4 * cs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length)) ⊢
      memRegion lb (mb.toNat - lb.toNat) := by
  have hmb := mb.isLt
  rw [show mb.toNat - lb.toNat = 4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) by omega,
    memRegion_split lb (4 * cs.length) (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) (by omega)]
  exact sepConj_mono (ConLecheX86.Prove.F7.IotaRecB.sb_words32_region lb cs (by omega)) (SepProp.entails_refl _)

omit [XHost] in
theorem sb_ccOff : ccOff = 190 := by rfl

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_sub {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd ≤ 65536)
    (hls : (lvlSubstK W nd).Meets 0 (Kraken.Labels.label! "lvl_subst"))
    (hica : (ConLecheX86.F2.Prove.F7.IotaB.iotaCaseAtK (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "iota_case_at"))
    (hD : ∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t))
    (hC : ∀ g s, XC W K n x R ra t g s → Runs (ccAddr k) s (Post W K n x R ra t))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ps : List Handle) (i : Nat) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.sub g ps i) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl⟩, ⟨hspl, h18, h19, hlvs, hlbm⟩, hi, hbx, hpsl,
    hdrop, hpsd, htk, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hT0 := hT
  obtain ⟨_, _, ⟨⟨-, -, -, -, hφn, hφt, -, -⟩, -⟩, -, -⟩ := hT0
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have henv : g.xc.env = x.x.env := hgeo.2.2.1
  have hmbf := hMB.2.2.2.2.2.2.2.2.2.2.2
  have hmb := g.mb.isLt
  have hlo' : x.lo.toNat ≤ g.lb.toNat := hspl ▸ hlo
  have hsf' : g.lb.toNat ≤ (fb t).toNat := hspl ▸ hsf
  have hr16 : 4 * NL g ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have h18' : g.fr.getD 18 0#64 = g.lb := h18
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) (by unfold cStackSlack at hslack; omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
      s.regs.rsp.toBitVec - 8#64 by
        rw [hsp]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack; omega] at h1
  obtain ⟨hlsT, hlsT2, hus32, husl32, hlsc, hlsH, hlsD⟩ := lsnode hrep.1 hus
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk
  case h.hf =>
    rename_i hne
    have hiN : i < NL g := by
      have : i ≠ NL g := by
        intro he; apply absurd hne; simp only [beq_iff_eq, Bool.not_eq_false]
        apply BitVec.eq_of_toNat_eq; omega
      omega
    have hpi : i < ps.length := by omega
    have hil : i < g.lvs.length := by omega
    have hr4 : (s.regs.rbx.toBitVec * 4#64).toNat = 4 * i := by
      rw [BitVec.toNat_mul, hbx]; simp only [BitVec.toNat_ofNat]; omega
    have hk4 : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64 - g.lb).toNat = 4 * i := by
      rw [h18', X86WP.bv_add_sub_cancel_left, hr4]
    have hea : (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64).toNat = g.lb.toNat + 4 * i := by
      rw [h18', BitVec.toNat_add, hr4]; omega
    have hwb : WrOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := by
      refine harea.2.2.within ?_
      have := x.lo.isLt
      rw [BitVec.toNat_sub, hea]
      omega
    have hrb : RdOK (g.fr.getD 18 0#64 + s.regs.rbx.toBitVec * 4#64) 4 := RdOK.of_wr hwb
    have hi4 : 4 * i / 4 = i := by omega
    have hli : (g.lvs.getD i 0#32).toNat = ps[i] := ConLecheX86.Prove.F7.IotaRecB.sb_drop_get hdrop hil hpi
    refine wpS_rd (MemRd.of_words32_in (a := g.lb) (vs := g.lvs) (by xent) hk4 (by omega) (by omega))
      (fun hr => ?_)
    xrun hk
    obtain ⟨hs0, hs1, hs2, hs3, hs5, hs6, hs7, hs24⟩ := hfe
    obtain ⟨⟨q, hq25, hqH⟩, hs26⟩ := hFrB.2.2
    have hn' : ILA.n ⟨.env x.a.base q, .arena (x.a.us + 4), x.a.cv.lps, g.usL, ps[i]⟩ = x.a.cv.lps.length := by
      simp only [ILA.n]; rw [husl, Nat.min_self]
    xcallKX2 hls with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc
      (⟨.env x.a.base q, .arena (x.a.us + 4), x.a.cv.lps, g.usL, ps[i]⟩ : ILA)) (frame := F1)
    case F1 =>
      exact ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
        (((ConLecheX86.Prove.Store.pointsToWords32 g.lb g.lvs ∗
        memRegion (g.lb + BitVec.ofNat 64 (4 * g.lvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length - 4 * g.lvs.length)) ∗
        ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗
        memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗
        s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, ILA.xcells, KLoc.cells, emp_sepConj]
      rw [hsp]
      xent
    case h14 => rw [h14]; exact h14t
    case h15 => rw [h15]; exact h15t
    case hregs =>
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hpsd _ (List.getElem_mem _)⟩
      · show g.fr.getD 25 0#64 = x.a.base + BitVec.ofNat 64 (4 * q)
        exact hq25
      · show s.regs.r15.toBitVec + g.fr.getD 2 0#64 * 4#64 + 16#64 =
          s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.a.us + 4))
        have h2 : (g.fr.getD 2 0#64).toNat = x.a.us := hs2
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h2]
        omega
      · show (g.fr.getD 26 0#64).toNat = _
        rw [hn']; exact hs26
      · show (BitVec.setWidth 64 (g.lvs.getD (4 * i / 4) 0#32)).toNat = ps[i]
        rw [hi4, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]
        exact hli
      · intro v hv
        exact hlsD v (List.mem_of_mem_take hv)
    case hxi =>
      refine ⟨?_, ?_⟩
      · show ConLecheX86.F2.Prove.F7.KLoc.Holds g.xc.img g.xc.env (ILA.n _) x.a.cv.lps (KLoc.env x.a.base q)
        rw [hn', henv]; exact hqH
      · show ConLecheX86.F2.Prove.F7.KLoc.Holds g.xc.img g.xc.env (ILA.n _) g.usL (KLoc.arena (x.a.us + 4))
        rw [hn', ← husl]; exact hlsH _
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφt
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact haccx.of_geom hgeo
    case hxacc => exact ⟨trivial, trivial⟩
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s1 v σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, ILA.xcells, KLoc.cells, emp_sepConj]
      have hax : s1.regs.rax.toBitVec.toNat = v := hres1.1
      have hvl : (σ2.store.viewL? v).isSome := hres1.2
      have hv32 : v < 2 ^ 32 := ConLecheX86.Prove.F7.IotaRecB.sb_viewL_lt32 hrep2.1.wf hvl
      have hvv : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = v := by
        rw [BitVec.toNat_setWidth, hax]; exact Nat.mod_eq_of_lt hv32
      refine wpS_wr (MemWr.of_words32_in (a := g.lb) (vs := g.lvs) (v := BitVec.setWidth 32 s1.regs.rax.toBitVec)
        (by xent) hk4 (by omega) (by omega)) (fun hw => ?_)
      xrun hk
      rw [hi4]
      have hst : SR W K n x g ps i (hs (g.lvs.take i)) g.σc =
          SR W K n x g ps (i + 1) (hs (g.lvs.take i) ++ [v]) σ2 := by
        unfold SR; exact sub_step hpi hm1
      have hbx' : (s.regs.rbx.toBitVec + 1#64).toNat = i + 1 := by
        rw [BitVec.toNat_add, hbx]; simp only [BitVec.toNat_ofNat]; omega
      have htk2 : hs ((g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec)).take (i + 1)) =
          hs (g.lvs.take i) ++ [v] := by
        rw [hs_take_set hil, hvv]
      xcut (.sub { g with xc := x2, σc := σ2, φc := φ2, lvs := g.lvs.set i (BitVec.setWidth 32 s1.regs.rax.toBitVec) }
        ps (i + 1))
      · refine ⟨⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, ⟨hs0, hs1, hs2, hs3, hs5, hs6, hs7, hs24⟩, hra⟩,
          hFrB, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hlim, h12, hmn, hK, hext2.viewLs? hus, husl⟩,
          ⟨hspl, h18, h19, by simp only [List.length_set]; exact hlvs, hlbm⟩,
          by (try simp only [hbx']); exact (by omega : i + 1 ≤ NL g), hbx', hpsl,
          by rw [hs_drop_set]; exact ConLecheX86.Prove.F7.IotaRecB.sb_drop_succ hdrop,
          fun p hp => ConLecheX86.Prove.F7.IotaRecB.decodeL_isSome_ext hext2 (hpsd p hp), ?_, ?_⟩
        · rw [htk2]
          intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ConLecheX86.Prove.F7.IotaRecB.viewL_isSome_ext hext2 (htk w hw)
          · rw [List.mem_singleton.1 hw]; exact hvl
        · rw [htk2, hrun, hst]; rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, List.length_set]
        rw [← hbp]
        rw [hsp] at hm
        xsep hm
      · omega
  case ht.h =>
    rename_i heq af
    have hiN : i = NL g := by have := congrArg BitVec.toNat heq; omega
    have hmnI : IsName g.σc.store g.induct := ConLecheX86.Prove.F7.IotaRec.isName_ext hMB.2.2.2.2.2.2.2.2.2.2.1 hmn.2.1
    have hC1 := hMB.1
    rw [← henv] at hC1
    obtain ⟨ws, lim, o, hCj, hok, hlimw, hwA, hgA, hEA⟩ := crec_split hC1 hrep.2.2.1.1 (henv ▸ haccx.2.2.1)
    have hfa := hMB.2.1.2.2.2.2
    have hnl32 : NL g < 2 ^ 32 := sb_nl_lt32 (L := g.cvj.lps) hfa hok.2.2.1
    have hind : u32At ws o 5 = g.induct := hok.2.2.2.2.2.1
    have hind32 : g.induct < 2 ^ 32 := by rw [← hind]; unfold u32At; exact fld_lt _ _ _
    have h9 : g.fr.getD 9 0#64 = g.Cj := hFrB.1.2.1
    have he : g.fr.getD 9 0#64 + 20#64 = g.baseJ + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (4 * 5) := by
      rw [h9, hCj] <;> bv_omega
    have hrd : RdOK (g.fr.getD 9 0#64 + 20#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwA he (by have := hok.1; omega) (by omega)
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEA _))
      (by have := hok.1; omega) he) (fun hr => ?_)
    xrun hk
    have htkA : ∀ v ∈ hs g.lvs, (g.σc.store.viewL? v).isSome := by
      rw [List.take_of_length_le (by omega)] at htk; exact htk
    xcallK2 hica with (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc
      (⟨false, g.induct, g.lb, g.lvs⟩ : IotaB.CaseA)) (frame := F2)
    case F2 =>
      exact ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
        ((memRegion (g.lb + BitVec.ofNat 64 (4 * g.lvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length - 4 * g.lvs.length) ∗
        ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗
        memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length)) (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗
        s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, IotaB.caseSig, BufCells]
      rw [hsp]
      xent
    case h14 => rw [h14]; exact h14t
    case h15 => rw [h15]; exact h15t
    case hregs =>
      refine ⟨rfl, ?_, ?_, ?_, hmnI, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At ws o 5))).toNat = g.induct
        rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 (by rw [hind]; exact hind32), hind]
      · show g.fr.getD 18 0#64 = g.lb
        exact h18'
      · show s.regs.r12.toBitVec.toNat = g.lvs.length
        rw [h12, hlvs]
      · show g.lb.toNat % 4 = 0
        rw [← hspl]; omega
      · show g.lb.toNat + 4 * g.lvs.length < 2 ^ 64
        omega
      · show g.lvs.length < 2 ^ 32
        omega
      · intro v hv
        exact htkA v.toNat (List.mem_map_of_mem hv)
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφn
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact haccx.of_geom hgeo
    case hxacc =>
      show RdOK g.lb (4 * g.lvs.length)
      refine RdOK.of_wr (harea.2.2.within ?_)
      have := x.lo.isLt
      rw [BitVec.toNat_sub]
      omega
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s1 b σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [KAt, IotaB.caseSig, BufCells]
      have hb : s1.regs.rax.toBitVec.toNat = b.toNat := hres1
      have hcase : iotaCase3HF2 x.fe x.e (K x.fe n x.e) false g.induct (hs g.lvs) g.σc = .ok (b, σ2) := hm1
      have hend' : SR W K n x g ps i (hs (g.lvs.take i)) g.σc = AL W K n x g (hs g.lvs) g.σc := by
        rw [List.take_of_length_le (by omega)]; unfold SR AL; rw [sub_end (by omega)]
      have hbr := sb_buf_region (lb := g.lb) (mb := g.mb) (cs := g.lvs) (by rw [hlvs]; exact hlbm)
        (by rw [hlvs]; exact hr16)
      have hcmp : ∀ v ∈ hs g.lvs, (σ2.store.viewL? v).isSome := fun v hv => ConLecheX86.Prove.F7.IotaRecB.viewL_isSome_ext hext2 (htkA v hv)
      xstep
      ·
        rename_i hz
        obtain rfl := ConLecheX86.Prove.F7.IotaRecB.sb_b_false hb hz
        have hrd : theRun W K n x x.σ = RD W x { g with xc := x2, σc := σ2, φc := φ2 } σ2 := by
          rw [hrun, hend']; unfold AL; rw [afterL_false hcase]; rfl
        refine exit_runs (fun m hm => runs_trans (hD { g with xc := x2, σc := σ2, φc := φ2 } _ ?_)
          (fun st h => Runs.done (Or.inl h)))
        refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, hfe, hra⟩, hFrB.1, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hmn,
          by show g.sp.toNat ≤ g.mb.toNat; rw [hspl]; omega, hlim, hrd, ?_⟩
        show m ⊨ InMem W x R ra t { g with xc := x2, σc := σ2, φc := φ2 }
          (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)
        simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
        rw [← hbp, hspl]
        rw [hsp, hspl] at hm
        exact SepProp.Satisfies.mono (ConLecheX86.Prove.F7.IotaRecB.sb_mono_frame (by xent) hbr (by xent)) hm
      ·
        rename_i hz
        obtain rfl := ConLecheX86.Prove.F7.IotaRecB.sb_b_true hb hz
        have hrc : theRun W K n x x.σ = RC W K n x { g with xc := x2, σc := σ2, φc := φ2, cmpLvls := hs g.lvs } σ2 := by
          rw [hrun, hend']; unfold AL; rw [afterL_true hcase]; rfl
        refine wpS_nil (fun m hm => ?_)
        have hcc : ccAddr k = Host.addrOf (k + 190) := by unfold ccAddr; rw [sb_ccOff]
        rw [← hcc]
        refine runs_trans (hC { g with xc := x2, σc := σ2, φc := φ2, cmpLvls := hs g.lvs } _ ?_)
          (fun st h => Runs.done (Or.inl h))
        refine ⟨⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hgeo.trans hgeo2, hext.trans hext2,
          Nat.le_trans hφ2 hφ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk), hfr, hfe, hra⟩, hFrB, MB_st (x' := x2) (φ' := φ2) hMB hext2, hMB2, hmn,
          hspl, hlim, h12, h18, h19, hlvs, rfl, hcmp, hext2.viewLs? hus, husl, by rw [hlvs]; exact hlbm, hrc, ?_⟩
        show m ⊨ InMem W x R ra t { g with xc := x2, σc := σ2, φc := φ2, cmpLvls := hs g.lvs }
          (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)
        simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
        rw [← hbp]
        rw [hsp] at hm
        xsep hm

theorem c3_memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.F7.IotaRecB.c3_bytesW_W32_surj bs hb.1
    refine ⟨v, ?_⟩
    show (a ↦₃₂ v).holds h
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e, hv]; exact hb.2
  · rintro ⟨v, hv⟩
    refine ⟨bytesW .W32 v, ?_⟩
    dsimp only at hv ⊢
    rw [pure_sepConj]
    have e : (a ↦₃₂ v) = (a ↦ₛ bytesW .W32 v) := ptsW_eq .W32 a v
    rw [e] at hv
    exact ⟨bytesW_length .W32 v, hv⟩

theorem c3_region_words32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ cs : List (BitVec 32), ⌜cs.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a cs := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (SepProp.pure_intro rfl)
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega), c3_memRegion_four]
    intro hh hp
    obtain ⟨h1, h2, hd, hu, ⟨v, hv⟩, hr⟩ := hp
    obtain ⟨cs, hcs⟩ := ih (a + BitVec.ofNat 64 4) (by omega) h2 hr
    dsimp only at hcs hv
    rw [pure_sepConj] at hcs
    refine ⟨v :: cs, ?_⟩
    dsimp only
    rw [pure_sepConj]
    refine ⟨by simp [hcs.1], ?_⟩
    rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
    exact ⟨h1, h2, hd, hu, hv, hcs.2⟩

/-- `4 k` bytes are `k` u32 cells, the contents a list of length `k`. -/
theorem c3_region_cells (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ c : {cs : List (BitVec 32) // cs.length = k},
      ConLecheX86.Prove.Store.pointsToWords32 a c.1 :=
  SepProp.entails_trans (c3_region_words32 a k h) (Entails.sepExists_elim fun cs =>
    SepProp.pure_elim fun hcs => Entails.sepExists_right ⟨cs, hcs⟩ (SepProp.entails_refl _))

theorem c3_rnd16_ge (k : Nat) : 4 * k ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 k := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega

theorem c3_room {lo sp : BitVec 64} {k : Nat} (h1 : lo.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 k ≤ sp.toNat) :
    memRegion lo (sp.toNat - lo.toNat) ⊢ ∃∗ c : {cs : List (BitVec 32) // cs.length = k},
      memRegion lo ((sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k)).toNat - lo.toNat) ∗
        (ConLecheX86.Prove.Store.pointsToWords32 (sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k)) c.1 ∗
          memRegion (sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k) + BitVec.ofNat 64 (4 * k)) (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k)) := by
  have hsp := sp.isLt
  have hr := c3_rnd16_ge k
  have e1 : (sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k)).toNat = sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below h1, sepConj_comm, e1,
    show ConLecheX86.Prove.F7.IotaRec.rnd16 k = 4 * k + (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) by omega,
    memRegion_split (sp - BitVec.ofNat 64 (4 * k + (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k))) (4 * k) (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) (by omega),
    show 4 * k + (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) = ConLecheX86.Prove.F7.IotaRec.rnd16 k by omega]
  refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (c3_region_cells _ k (by omega)))) ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right]
  exact SepProp.entails_refl _

theorem c3_fire_len {ws : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH} (h : FireAt ws lim f fi) :
    (ConLecheX86.Prove.F7.IotaRecB.fireLvls fi).length < 2 ^ 32 := by
  cases fi with
  | plain => simp [ConLecheX86.Prove.F7.IotaRecB.fireLvls]
  | levels lvls => show lvls.length < 2 ^ 32; rw [← h.2.2.2.1]; exact fld_lt _ _ _
  | nested lvls pins => show lvls.length < 2 ^ 32; rw [← h.2.2.2.1]; exact fld_lt _ _ _

theorem c3_cmp_fire (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hp : g.rl.fire ≠ .plain) :
    (cmpM x.a.cv.lps g.usL g.cvj.lps g.rl.fire >>= AL W K n x g) = SR W K n x g (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire) 0 [] := by
  unfold AL SR
  cases h : g.rl.fire with
  | plain => exact absurd h hp
  | nested lvls pins => exact sub_start
  | levels lvls => exact sub_start

theorem c3_cmp_plain (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hp : g.rl.fire = .plain) :
    (cmpM x.a.cv.lps g.usL g.cvj.lps g.rl.fire >>= AL W K n x g) = LR W K n x g 0 [] := by
  rw [hp]; unfold AL LR; rw [cmp_plain]; exact lp_start

/-- The arena's words inside the knot's cells. -/
theorem kcells_arena (V : KView) {S B : BitVec 64} {x : KImg V} {P F : SepProp}
    (hP : P ⊢ KCells V S B x ∗ F) : P ⊢ X86WP.Heap.pointsToWords32 B x.img.us ∗ anyHeap := by
  have h0 : KCells V S B x ⊢ X86WP.Heap.pointsToWords32 B x.img.us ∗ anyHeap := by
    show (X86WP.Heap.pointsToWords32 B x.img.us ∗ _) ∗ _ ⊢ _
    rw [sepConj_assoc]
    exact ConLecheX86.Prove.F7.IotaRecB.any_here
  exact ConLecheX86.Prove.F7.IotaRecB.any_chain (SepProp.entails_trans hP ConLecheX86.Prove.F7.IotaRecB.any_here) h0

omit [XHost] in
theorem rd_unit8 {P F : SepProp} {a idx : BitVec 64} {us : List (BitVec 32)} {o : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hi : idx.toNat = o) (hb : o + 2 < us.length) :
    MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 8) .W32 (us.getD (o + 2) 0#32) :=
  MemRd.of_words32_ix (c := 8) rfl rfl (by omega) (by decide) h hb

/-- The memory of a run may be weakened. -/
theorem c3_wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (k : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => k m (Satisfies.mono h hm)

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_case3 {k : Nat} (hk : XInfixAt code k) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.case3 g) := by
  xenter hk
  obtain ⟨⟨hIn, hFrB, hMB, hMB2, hlim, h12, hmn, hK, hus, husl, hr10⟩, hspm, hrun⟩ := hpre
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have hS' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS']; exact haccx.1.1
  have henv : g.xc.env = x.x.env := hgeo.2.2.1
  have hEA : EnvAcc g.xc.env := henv ▸ haccx.2.2.1
  have hRA := hra.1
  have hRA0 := hra.1
  rw [← henv] at hRA
  obtain ⟨hlimA, hwA, hgA, hEw⟩ := area_split hRA hrep.2.2.1.1 hEA
  obtain ⟨-, -, -, -, hfa⟩ := hMB.2.1
  have hC1 := hMB.1
  rw [← henv] at hC1
  have hnl : NL g < 2 ^ 32 := by
    by_cases hp : g.rl.fire = .plain
    · obtain ⟨ws, lim, o, -, hok, -, -, -, -⟩ := crec_split hC1 hrep.2.2.1.1 hEA
      have h5 : u32At ws (fld (ws.getD (o + 1) 0) 32 32) 0 = g.cvj.lps.length := hok.2.2.1.2.1
      have h4 : NL g = g.cvj.lps.length := ConLecheX86.Prove.F7.IotaRecB.nl_plain hp
      rw [h4, ← h5]; unfold u32At; exact fld_lt _ _ _
    · rw [show NL g = (ConLecheX86.Prove.F7.IotaRecB.fireLvls g.rl.fire).length from ConLecheX86.Prove.F7.IotaRecB.nl_fire hp]; exact c3_fire_len hfa
  have hfz : fireOf x.a g = 0#64 ↔ g.rl.fire = .plain := by
    unfold fireOf
    constructor
    · intro h0
      refine Classical.byContradiction fun hp => ?_
      obtain ⟨hf0, hfl, -⟩ := ConLecheX86.Prove.F7.IotaRecB.fire_at hfa hp
      unfold ConLecheX86.Prove.F7.IotaRec.fireAddr at h0
      rw [if_neg (by omega)] at h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    · intro hp
      have hf : fld (g.aws.getD (g.rw + 1) 0) 32 32 = 0 := by rw [hp] at hfa; exact hfa
      unfold ConLecheX86.Prove.F7.IotaRec.fireAddr; rw [if_pos hf]
  have hrcx : (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64).toNat = ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by
    rw [ConLecheX86.Prove.F7.IotaRecB.mask16, BitVec.toNat_add, BitVec.toNat_mul, h12]
    simp only [BitVec.toNat_ofNat]
    unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have hr64 : ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) < 2 ^ 64 := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have hlbe : s.regs.rsp.toBitVec - (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) =
      g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)) := by
    rw [hsp]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]
  obtain ⟨-, hRo, hok, hks⟩ := hra
  have ho6 := hok.1
  obtain ⟨hln1, hln2, hln3, hln4, hln5, -, -⟩ := lsnode hrep.1 hus
  have hB' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hwB : WrOK s.regs.r15.toBitVec (4 * g.xc.img.us.length) := by rw [hB']; exact (haccx.of_geom hgeo).1.2.1
  have hs0 : g.fr.getD 0 0#64 = x.a.R := hfe.1
  have hs1 : g.fr.getD 1 0#64 = x.a.base := hfe.2.1
  have hs2 : (g.fr.getD 2 0#64).toNat = x.a.us := hfe.2.2.1
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk
  have hf1n : ∀ i, i ≠ 17 → slot (g.fr.set 17 s.regs.r10.toBitVec) i = slot g.fr i := fun i h => slot_set_ne h
  have hg0 : (g.fr.set 17 s.regs.r10.toBitVec).getD 0 0#64 = x.a.base + BitVec.ofNat 64 (8 * g.ro) :=
    (hf1n 0 (by omega)).trans (hfe.1.trans hRo)
  have hg1 : (g.fr.set 17 s.regs.r10.toBitVec).getD 1 0#64 = x.a.base := (hf1n 1 (by omega)).trans hfe.2.1
  have hrdR : RdOK ((g.fr.set 17 s.regs.r10.toBitVec).getD 0 0#64 + BitVec.ofNat 64 12) 4 :=
    rdok_fld (c := 12) hwA hg0 (by omega) (by omega)
  refine wpS_rd (rd_fld (o := g.ro) (j := 1) (b := 4) (c := 12) (w := .W32)
    (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hg0 rfl (by decide) (by omega)) (fun hr1 => ?_)
  xrun hk
  generalize hF2 : List.set _ 25 _ = F2
  have hF2n : ∀ i, i ≠ 17 → i ≠ 25 → slot F2 i = slot g.fr i := fun i h1 h2 => by
    rw [← hF2, slot_set_ne h2, slot_set_ne h1]
  have hF2l : F2.length = 27 := by rw [← hF2, List.length_set, List.length_set]; exact hfr
  have hq17 : slot F2 17 = fireOf x.a g := by
    rw [← hF2, slot_set_ne (by omega), slot_set_eq (by omega)]; exact hr10
  have hq25 : slot F2 25 = x.a.base +
      BitVec.ofNat 64 (4 * (2 * fld (g.aws.getD (g.ro + 1) 0#64) 32 32 + 1)) := by
    rw [← hF2, slot_set_eq (by rw [List.length_set]; omega), hg1]
    have h32 := fld_lt (g.aws.getD (g.ro + 1) 0#64) 32 32
    show x.a.base + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (g.aws.getD (g.ro + 1) 0#64) 32 32)) * 8#64 + 4#64 = _
    rw [ConLecheX86.Prove.F7.IotaRecB.nc_zx _ h32]; bv_omega
  have hix : (F2.getD 2 0#64).toNat = x.a.us := (congrArg BitVec.toNat (hF2n 2 (by omega) (by omega))).trans hfe.2.2.1
  have hrdA : RdOK (s.regs.r15.toBitVec + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8) 4 := by
    refine RdOK.within_wr hwB ?_
    have e : s.regs.r15.toBitVec + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8 - s.regs.r15.toBitVec =
        BitVec.ofNat 64 (4 * x.a.us + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hix]
      simp only [BitVec.toNat_ofNat]; omega
    rw [e, BitVec.toNat_ofNat]
    have := Nat.mod_le (4 * x.a.us + 8) (2 ^ 64)
    omega
  have harP := rd_unit8 (kcells_arena (ConLecheX86.F2.Prove.F7.KView.withEnv W) (S := x.S) (B := x.B) (x := g.xc)
    (P := s.regs.rbp.toBitVec ↦₆₄* F2 ∗ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗
      KnotWords x.S x.lim g.φc x.e ∗ ConLecheX86.Prove.Store.pointsToWords32 x.a.buf x.a.vs ∗
      memRegion x.lo (g.sp.toNat - x.lo.toNat) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
        (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ Saved t ra ∗ R)
    (by xent)) hix (by omega)
  have hnus : (BitVec.setWidth 64 (g.xc.img.us.getD (x.a.us + 2) 0#32)).toNat = x.a.cv.lps.length := by
    have e1 : (g.xc.img.us.getD (x.a.us + 2) 0#32).toNat = fld (u64At g.xc.img.us (x.a.us + 2)) 0 32 :=
      (fld_u64At_loU g.xc.img.us (x.a.us + 2)).symm
    rw [BitVec.toNat_setWidth, e1, hln5, ← husl]
    unfold ConLecheX86.Prove.Store.fld
    simp only [BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
    omega
  generalize g.xc.img.us.getD (x.a.us + 2) 0#32 = u26 at harP hnus
  have ea : x.B + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8 =
      s.regs.r15.toBitVec + F2.getD 2 0#64 * 4#64 + BitVec.ofNat 64 8 := by rw [hB']
  rw [ea] at harP
  refine wpS_rd harP (fun hr2 => ?_)
  xstep
  xstep
  generalize hF3 : List.set F2 26 _ = F3
  have hF3n : ∀ i, i ≠ 26 → slot F3 i = slot F2 i := fun i h => by rw [← hF3, slot_set_ne h]
  have hF3l : F3.length = 27 := by rw [← hF3, List.length_set]; exact hF2l
  have hq17' : slot F3 17 = fireOf x.a g := (hF3n 17 (by omega)).trans hq17
  have hq25' := (hF3n 25 (by omega)).trans hq25
  have hq26' : (slot F3 26).toNat = x.a.cv.lps.length := by
    rw [← hF3, slot_set_eq (by omega)]; exact hnus
  have hfe3 : FrE x.a F3 := by
    unfold FrE at hfe ⊢
    rw [hF3n 0 (by omega), hF3n 1 (by omega), hF3n 2 (by omega), hF3n 3 (by omega), hF3n 5 (by omega),
      hF3n 6 (by omega), hF3n 7 (by omega), hF3n 24 (by omega), hF2n 0 (by omega) (by omega),
      hF2n 1 (by omega) (by omega), hF2n 2 (by omega) (by omega), hF2n 3 (by omega) (by omega),
      hF2n 5 (by omega) (by omega), hF2n 6 (by omega) (by omega), hF2n 7 (by omega) (by omega),
      hF2n 24 (by omega) (by omega)]
    exact hfe
  have hra' : RecA x.a x.x.env g := ⟨hRA0, hRo, hok, hks⟩
  clear hr1 hr2 harP
  refine c3_wpS_ent (P' := InMem W x R ra t { g with fr := F3.set 19 s.regs.r12.toBitVec } (ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    (by simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]; rw [← hbp]; xent) ?_
  unfold InMem
  by_cases hroom : x.lim.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) ≤ g.sp.toNat
  · have hlbn : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat = g.sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) := by
      have := g.sp.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hfr' : ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))).length = 27 := by
      simp [hF3l]
    have hFrE' : FrE x.a
        ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) :=
      FrE_set (by omega) (by omega) (FrE_set (by omega) (by omega) hfe3)
    have hFrB' : FrF x.a x.x.img x.x.env
        { g with fr := (F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))) } :=
      ⟨FrB_set (fun i h1 h2 => by
          rw [slot_set_ne (by omega), slot_set_ne (by omega), hF3n i (by omega), hF2n i (by omega) (by omega)]) hFrB,
        by show slot ((F3.set 19 _).set 18 _) 17 = fireOf x.a g
           rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq17',
        ⟨_, by show slot ((F3.set 19 _).set 18 _) 25 = _
               rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq25', hks _⟩,
        by show (slot ((F3.set 19 _).set 18 _) 26).toNat = _
           rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq26'⟩
    have h18' : slot ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) 18 =
        g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)) := slot_set_eq (by simp [hF3l])
    have h19' : (slot ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) 19).toNat =
        NL g := by
      rw [slot_set_ne (by omega), slot_set_eq (by omega)]; exact h12
    have hs17 : slot ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))) 17 =
        fireOf x.a g := by
      rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact hq17'
    have hal' : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat % 16 = 0 := by rw [hlbn]; unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have hlo' : x.lo.toNat ≤ (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat := by
      rw [hlbn]; unfold cStackSlack at hslack; omega
    have hsf' : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat ≤ (fb t).toNat := by rw [hlbn]; omega
    have hlim' : x.lim.toNat ≤ (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat := by rw [hlbn]; omega
    have hlbm' : (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))).toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g) = g.mb.toNat := by
      rw [hlbn, ← hspm]; omega
    refine ConLecheX86.Prove.F7.IotaRecB.c3_wpS_split (c3_room (sp := g.sp) (k := NL g) (by unfold cStackSlack at hslack; omega)) (fun ⟨cs, hcs⟩ => ?_)
    simp only [Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
    xrun hk
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    ·
      rename_i hne
      rw [hlbe] at hne ⊢
      have hpl : g.rl.fire ≠ .plain := by
        intro hp
        apply absurd hne
        have e : ((F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)))).getD 17 0#64
            = 0#64 := (hs17.trans (hfz.mpr hp))
        rw [e]; decide
      xcut (.cp { g with fr := (F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))), sp := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lb := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lvs := cs } 0)
      · refine ⟨⟨⟨hT, hbp, rfl, h14, h15, hdf, hkept, hal', hlo', hsf', hrep, hgeo, hext, hφ, hext_pk, hfr', hFrE', hra'⟩,
          hFrB', hMB, hMB2, hlim', h12, hmn, hK, hus, husl⟩, ⟨rfl, h18', h19', hcs, hlbm'⟩, hpl, rfl, Nat.zero_le _,
          trivial, by first | rfl | simp [hs], ?_⟩
        rw [hrun, c3_cmp_fire W K n x g hpl] <;> rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hcs]
        rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
        xsep hm
    ·
      rename_i hz
      rw [hlbe] at hz ⊢
      have hp : g.rl.fire = .plain := hfz.mp (hs17.symm.trans hz)
      xcut (.lp { g with fr := (F3.set 19 s.regs.r12.toBitVec).set 18 (g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g))), sp := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lb := g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 (NL g)), lvs := cs } 0)
      · refine ⟨⟨⟨hT, hbp, rfl, h14, h15, hdf, hkept, hal', hlo', hsf', hrep, hgeo, hext, hφ, hext_pk, hfr', hFrE', hra'⟩,
          hFrB', hMB, hMB2, hlim', h12, hmn, hK, hus, husl⟩, ⟨rfl, h18', h19', hcs, hlbm'⟩, hp, Nat.zero_le _,
          trivial, fun v hv => by simp [hs] at hv, ?_⟩
        rw [hrun, c3_cmp_plain W K n x g hp] <;> rfl
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, hcs]
        rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
        xsep hm
  · simp only [Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← hbp, show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS']]
    xrun hk
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    · xend
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm (by xent))
    all_goals
      exfalso
      rename_i _ _ hu2 _ _ _
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hu2
      rw [hrcx, BitVec.toNat_sub, hsp] at hu2
      have := g.sp.isLt
      omega

/-- The call arguments of a callee in the knot form at the cut's image, state and fuel. -/
abbrev nc_re {V : KView} {α β : Type} (y : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := y.S, B := y.B, fe := y.fe, x := xi, σ := σ, φ := φ, e := y.e, lo := y.lo, lim := y.lim, a := a }

omit [XHost] in
theorem nc_isK_true {fr : List (BitVec 64)} {b : Bool} (h : (slot fr 24).toNat = b.toNat)
    (hne : (fr.getD 24 0#64 == 0#64) = false) : b = true := by
  cases b with
  | true => rfl
  | false =>
    exfalso
    have h0 : fr.getD 24 0#64 = 0#64 := BitVec.eq_of_toNat_eq (by simpa [slot] using h)
    rw [h0] at hne; simp at hne

omit [XHost] in
theorem nc_isK_false {fr : List (BitVec 64)} {b : Bool} (h : (slot fr 24).toNat = b.toNat)
    (hz : fr.getD 24 0#64 = 0#64) : b = false := by
  cases b with
  | false => rfl
  | true =>
    exfalso
    have : (fr.getD 24 0#64).toNat = 1 := by simpa [slot] using h
    rw [hz] at this; simp at this

/-- **Where a found CREC lies** (`crec_split` with the base above 0). -/
theorem nc_crec {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {R base : BitVec 64}
    (hc : CRecAt e c R base) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    ∃ (ws : List (BitVec 64)) (lim o : Nat), R = base + BitVec.ofNat 64 (8 * o) ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ 0 < base.toNat ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧
      ∀ S, EnvCells S e ⊢ (base ↦₆₄* ws) ∗ anyHeap := by
  obtain ⟨o, ⟨hR, hb, hok⟩ | ⟨hR, hb, hok⟩⟩ := hc
  · subst hb
    refine ⟨e.ews, e.et, o, hR, hok, hr.et_le, ha.1, hr.eb_geom.1, hr.eb_geom.2, fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)
  · subst hb
    refine ⟨e.rws, e.rt, o, hR, hok, hr.rt_le, ha.2.2.2, hr.rb_geom.1, (Nat.le_of_lt hr.rb_geom.2), fun S => ?_⟩
    unfold EnvCells
    repeat (first | exact ConLecheX86.Prove.F7.IotaRecB.any_here | exact ConLecheX86.Prove.F7.IotaRecB.any_last | apply ConLecheX86.Prove.F7.IotaRecB.any_skip)

omit [XHost] in
theorem nc_noCert {fe : EnvV} {induct : Handle} {m : Nat} {σ : RState} {c : CInfoH}
    (hfc : fe.findV σ.store induct = some c) : iotaNoCertH fe false induct m σ = .ok (ConLecheX86.Prove.F7.IotaRecB.nc_val c m, σ) := by
  rw [noCert_notK, hfc]; cases c <;> rfl

omit [XHost] in
/-- `testl $131072` on the low half of a CREC's first word tests bit 17 (the never-zero bit). -/
theorem nc_bit17 (w : BitVec 64) : (BitVec.ofNat 32 (fld w 0 32) &&& 131072#32 = 0#32) ↔ fld w 17 1 = 0 := by
  unfold ConLecheX86.Prove.Store.fld
  have hb : (w.toNat / 2 ^ 0 % 2 ^ 32).testBit 17 = decide (w.toNat / 2 ^ 17 % 2 = 1) := by
    rw [Nat.pow_zero, Nat.div_one, Nat.testBit_mod_two_pow, Nat.testBit_eq_decide_div_mod_eq]; simp
  have key : (BitVec.ofNat 32 (w.toNat / 2 ^ 0 % 2 ^ 32) &&& 131072#32).toNat =
      w.toNat / 2 ^ 0 % 2 ^ 32 &&& 2 ^ 17 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_mod] <;> rfl
  constructor
  · intro h
    have h2 := congrArg BitVec.toNat h
    rw [key] at h2
    have h3 := congrArg (fun z => z.testBit 17) h2
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, BitVec.toNat_ofNat] at h3
    rw [hb] at h3
    simp at h3
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [key]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_testBit]
    by_cases hi : 17 = i
    · subst hi; rw [hb]; simp; omega
    · simp [hi]

omit [XHost] in
/-- The never-zero bit clear: the certificate does not hold by the stored facts. -/
theorem nc_bit_zero {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hok : CRecOK ws lim o c)
    (h : BitVec.ofNat 32 (fld (ws.getD o 0#64) 0 32) &&& 131072#32 = 0#32) (m : Nat) : ConLecheX86.Prove.F7.IotaRecB.nc_val c m = false := by
  have h17 := (nc_bit17 _).1 h
  cases c with
  | indInfo cvT caps =>
    have hb : fld (ws.getD o 0#64) 17 1 = caps.neverZero.toNat := hok.2.2.2.2.2.2.1
    rw [h17] at hb
    have : caps.neverZero = false := by
      cases hz : caps.neverZero with
      | false => rfl
      | true => rw [hz] at hb; exact absurd hb (by decide)
    simp only [ConLecheX86.Prove.F7.IotaRecB.nc_val, this, Bool.false_and]
  | _ => rfl

omit [XHost] in
theorem nc_bit_one {ws : List (BitVec 64)} {lim o : Nat} {cv : CValH} {caps : IndCapsH}
    (hok : CRecOK ws lim o (.indInfo cv caps))
    (h : (BitVec.ofNat 32 (fld (ws.getD o 0#64) 0 32) &&& 131072#32 == 0#32) = false) : caps.neverZero = true := by
  have hne : ¬ (BitVec.ofNat 32 (fld (ws.getD o 0#64) 0 32) &&& 131072#32 = 0#32) := by simpa using h
  rw [nc_bit17] at hne
  have hb : fld (ws.getD o 0#64) 17 1 = caps.neverZero.toNat := hok.2.2.2.2.2.2.1
  cases hz : caps.neverZero
  · rw [hz] at hb; exact absurd hb hne
  · rfl

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_nocert {k : Nat} (hk : XInfixAt code k)
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hD : ∀ g s, XD W K n x R ra t g s → Runs (Kraken.Labels.label! "iota_rec__ok") s (Post W K n x R ra t))
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    (cutsB W K n x R ra t).Region (Post W K n x R ra t) (.nocert g) := by
  xenter hk
  obtain ⟨hIn, hFrB, hMB, hMB2, hMN, hspm, hlim, h12, hr10, hrun⟩ := hpre
  have hIn0 := hIn
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hIn
  obtain ⟨harea, hslack, hlimt, hregs, haccx, h14t, h15t⟩ := entryT_facts W K n x t hT
  have hfbn := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hFw : WrOK s.regs.rbp.toBitVec 256 := by rw [hbp]; exact ConLecheX86.Prove.F7.IotaRecB.frame_wr harea hfbn (by omega)
  have h24 : (slot g.fr 24).toNat = x.a.isK.toNat := hfe.2.2.2.2.2.2.2
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [← hbp]
  xrun hk stops ["iota_rec__ok"]
  case ht =>
    rename_i hne
    have hK := nc_isK_true h24 hne
    refine exit_runs (fun m hm => runs_trans (hD g _ ⟨hIn0, hFrB, hMB, hMB2, hMN, by rw [hspm]; exact Nat.le_refl _, by exact hlim,
      ?_, ?_⟩) (fun st h => Runs.done (Or.inl h)))
    · rw [hrun]; unfold RB RD; rw [hK]; exact restB_K
    · show m ⊨ _
      simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [show g.mb.toNat - g.sp.toNat = 0 by rw [hspm]; simp, memRegion_zero, emp_sepConj, ← hbp]
      xsep hm
  case h.hf.h =>
    rename_i hz
    have hK := nc_isK_false h24 hz
    have henv : g.xc.env = x.x.env := hgeo.2.2.1
    have hER : EnvRep g.σc.store x.fe g.xc.img g.xc.env := hrep.2.2.1.1
    have hEA : EnvAcc g.xc.env := henv ▸ haccx.2.2.1
    have hCR : CRecAt g.xc.env (.ctorInfo g.cvj g.cnP g.nF g.induct) g.Cj g.baseJ := henv ▸ hMB.1
    obtain ⟨wsj, limj, oj, hCj, hokj, hlimj, hwj, hgj, hEj⟩ := crec_split hCR hER hEA
    have h9 : g.fr.getD 9 0#64 = g.Cj := hFrB.2.1
    have hea : g.fr.getD 9 0#64 + 20#64 = g.baseJ + BitVec.ofNat 64 (8 * oj) + BitVec.ofNat 64 (4 * 5) := by
      rw [h9, hCj] <;> bv_omega
    have ho6 := hokj.1
    have hrd : RdOK (g.fr.getD 9 0#64 + 20#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hwj hea (by omega) (by omega)
    refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEj _)) (by omega) hea)
      (fun hr => ?_)
    xrun hk
    obtain ⟨_, _, ⟨⟨-, -, -, -, -, hφt, -, -⟩, -⟩, -, -⟩ := id hT
    have hlsl : x.σ.store.lsLen? x.a.us = some x.a.cv.lps.length := hregs.2.2.2.2.2.2.2.1
    unfold Store.lsLen? at hlsl
    obtain ⟨L, hL, hLl⟩ := Option.map_eq_some_iff.mp hlsl
    have hLc : g.σc.store.viewLs? x.a.us = some L := hext.viewLs? hL
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp]; exact hal
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) (by unfold cStackSlack at hslack; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
        s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack; omega] at h1
    have hφ' : g.φc < 2 ^ 64 := by unfold fuelTop at hφt; omega
    have hσ1 : g.σ₁.store.Ext g.σc.store := hMB.2.2.2.2.2.2.2.2.2.2.1
    have hnm : IsName g.σc.store g.induct := ConLecheX86.Prove.F7.IotaRec.isName_ext hσ1 hMN.2.1
    have hind : fld (wsj.getD (oj + 2) 0) 32 32 = g.induct := hokj.2.2.2.2.2.1
    refine wpS_callEnvFind W (by xtgt) hf (nc_re x g.xc g.σc g.φc ()) g.xc g.σc g.φc (BufCells x.a.buf x.a.vs) g.induct
      (F := (BufCells g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
          (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R)
      ?hmem ?h14 ?h15 ?hrdi hnm hrep hφ' (haccx.of_geom hgeo) harea' ?hlo8 hal0 hdf ?hret ?hend
    case hmem =>
      simp only [KAt, BufCells]
      rw [hsp]
      xent
    case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact h14t
    case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact h15t
    case hrdi =>
      show (BitVec.setWidth 64 (BitVec.ofNat 32 (u32At wsj oj 5))).toNat = g.induct
      rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 (show u32At wsj oj 5 < 2 ^ 32 from fld_lt _ _ _)]
      exact hind
    case hlo8 => show x.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat; rw [hsp]; unfold cStackSlack at hslack; omega
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl ?_)
      unfold ConLecheX86.F2.Prove.F7.IotaRec.Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14 h15 hkept (ConLecheX86.Prove.F7.IotaRecB.end_any hm' (by xent))
    case hret =>
      intro s2 φ2 hφ2 hans _ _ hk10 _
      have hC3 : ∀ (s' : MachineData), s'.regs.rbp = s.regs.rbp → s'.regs.rsp = s.regs.rsp →
          s'.regs.r12 = s.regs.r12 → s'.regs.r10 = s.regs.r10 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 →
          s'.df = false → Kept t s' → iotaNoCertH x.fe false g.induct (NL g) g.σc = .ok (false, g.σc) →
          ExitS (fun a s'' => Runs a s'' ((cutsB W K n x R ra t).Tgt (Post W K n x R ra t) (2 ^ 70)))
            (Kraken.Labels.label! "iota_rec__case3") s'
            (SepProp.Satisfies (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim φ2 x.e ∗
              BufCells x.a.buf x.a.vs ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
              ((BufCells g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
                (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R))) := by
        intro s' e1 e2 e3 e10 e4 e5 e6 e7 hno
        refine exit_cut (C := cutsB W K n x R ra t) (post := Post W K n x R ra t)
          (BCut.case3 { g with φc := φ2, usL := L }) rfl (fun m hm => ⟨⟨⟨⟨hT, ?_, ?_, ?_, ?_, e6, e7, hal,
          hlo, hsf, hrep, hgeo, hext, by show φ2 ≤ x.φ; omega, hext_pk, hfr, hfe, hra⟩, hFrB, hMB, hMB2, hlim, ?_, hMN, hK,
          hLc, hLl, by rw [e10]; exact hr10⟩, hspm, ?_⟩, ?_, ?_⟩)
        · show s'.regs.rbp.toBitVec = fb t; rw [e1]; exact hbp
        · show s'.regs.rsp.toBitVec = g.sp; rw [e2]; exact hsp
        · show s'.regs.r14 = t.regs.r14; rw [e4]; exact h14
        · show s'.regs.r15 = t.regs.r15; rw [e5]; exact h15
        · show s'.regs.r12.toBitVec.toNat = NL g; rw [e3]; exact h12
        · rw [hrun]; unfold RB AL; rw [hK]; exact restB_case3 hno hLc
        · show m ⊨ _
          simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
          simp only [BufCells] at hm
          rw [hsp, hbp] at hm
          xsep hm
        · show 2 ^ 69 < 2 ^ 70; omega
      have hOK : ∀ (s' : MachineData), s'.regs.rbp = s.regs.rbp → s'.regs.rsp = s.regs.rsp →
          s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = false →
          Kept t s' → theRun W K n x x.σ = RD W x g g.σc →
          ExitS (fun a s'' => Runs a s'' ((cutsB W K n x R ra t).Tgt (Post W K n x R ra t) (2 ^ 70)))
            (Kraken.Labels.label! "iota_rec__ok") s'
            (SepProp.Satisfies (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim φ2 x.e ∗
              BufCells x.a.buf x.a.vs ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
              ((BufCells g.mb g.mvs ∗ memRegion (g.mb + BitVec.ofNat 64 (4 * g.mvs.length))
                (ConLecheX86.Prove.F7.IotaRec.rnd16 g.mvs.length - 4 * g.mvs.length)) ∗ s.regs.rbp.toBitVec ↦₆₄* g.fr ∗ Saved t ra ∗ R))) := by
        intro s' e1 e2 e4 e5 e6 e7 hrd
        refine exit_runs (fun m hm => runs_trans (hD { g with φc := φ2 } _ ⟨⟨hT, ?_, ?_, ?_, ?_, e6, e7, hal,
          hlo, hsf, hrep, hgeo, hext, by show φ2 ≤ x.φ; omega, hext_pk, hfr, hfe, hra⟩, hFrB, hMB, hMB2, hMN,
          by rw [hspm]; exact Nat.le_refl _, hlim, hrd, ?_⟩) (fun st h => Runs.done (Or.inl h)))
        · show s'.regs.rbp.toBitVec = fb t; rw [e1]; exact hbp
        · show s'.regs.rsp.toBitVec = g.sp; rw [e2]; exact hsp
        · show s'.regs.r14 = t.regs.r14; rw [e4]; exact h14
        · show s'.regs.r15 = t.regs.r15; rw [e5]; exact h15
        · show m ⊨ _
          simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
          rw [show g.mb.toNat - g.sp.toNat = 0 by rw [hspm]; simp, memRegion_zero, emp_sepConj]
          simp only [BufCells] at hm
          rw [hsp, hbp] at hm
          xsep hm
      simp only [KAt, BufCells]
      cases hfc : x.fe.findV g.σc.store g.induct with
      | none =>
        simp only [FindAns, hfc] at hans
        have hax0 : s2.regs.rax.toBitVec = 0#64 := hans.1
        xrun hk
        exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [noCert_notK, hfc])
      | some c =>
        simp only [FindAns, hfc] at hans
        have hans' : CRecAt g.xc.env c s2.regs.rax.toBitVec s2.regs.rdx.toBitVec := hans
        obtain ⟨ws, lim, o, hRo, hok, hlimw, hww, hb0, hbg, hEw⟩ := nc_crec hans' hER hEA
        have ho6' := hok.1
        have hax0 : s2.regs.rax.toBitVec ≠ 0#64 := by
          rw [hRo]; intro h; have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        xrun hk
        have hrd1 : RdOK s2.regs.rax.toBitVec 1 := rdok_fld0 hww hRo (by omega) (by omega)
        have hrd4 : RdOK s2.regs.rax.toBitVec 4 := rdok_fld0 hww hRo (by omega) (by omega)
        have hrd12 : RdOK (s2.regs.rax.toBitVec + BitVec.ofNat 64 12) 4 := rdok_fld (c := 12) hww hRo (by omega) (by omega)
        refine wpS_rd (rd_fld0 (w := .W8) (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hRo
          (by omega) (by decide)) (fun hr8 => ?_)
        refine wpS_rd (rd_fld0 (w := .W32) (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hRo
          (by omega) (by decide)) (fun hr32 => ?_)
        refine wpS_rd (rd_fld (o := o) (j := 1) (b := 4) (c := 12) (w := .W32)
          (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) hRo rfl (by decide) (by omega))
          (fun hr12 => ?_)
        xrun hk
        · rename_i hkn
          exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [nc_noCert hfc, ConLecheX86.Prove.F7.IotaRecB.nc_kind_ne hok hkn])
        · rename_i hk4 _ hb0'
          exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [nc_noCert hfc, nc_bit_zero hok hb0'])
        · rename_i hk4 _ hb1
          obtain ⟨cvT, caps, rfl⟩ := ConLecheX86.Prove.F7.IotaRecB.nc_kind_eq hok hk4
          have hnz := nc_bit_one hok hb1
          have hlst : ListAt ws lim (fld (ws.getD (o + 1) 0) 32 32) cvT.lps := hok.2.2.1
          have hp32 := fld_lt (ws.getD (o + 1) 0#64) 32 32
          have hlw : fld (ws.getD (o + 1) 0#64) 32 32 + listWords cvT.lps.length ≤ lim := hlst.1
          unfold listWords at hlw
          have hcnt : u32At ws (fld (ws.getD (o + 1) 0#64) 32 32) 0 = cvT.lps.length := hlst.2.1
          have hu32 : u32At ws (fld (ws.getD (o + 1) 0#64) 32 32) 0 < 2 ^ 32 := fld_lt _ _ _
          have he : s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws.getD (o + 1) 0#64) 32 32)) *
              8#64 = s2.regs.rdx.toBitVec + BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0#64) 32 32) +
                BitVec.ofNat 64 (4 * 0) := by
            rw [ConLecheX86.Prove.F7.IotaRecB.nc_zx _ hp32]; bv_omega
          have hrdc : RdOK (s2.regs.rdx.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 (fld (ws.getD (o + 1) 0#64) 32 32)) *
              8#64) 4 := ConLecheX86.Prove.F7.IotaRecB.rdok_u32 hww he (by omega) (by omega)
          refine wpS_rd (rd_u32 (kcells_env W (S := x.S) (B := x.B) (x := g.xc) (by xent) (hEw _)) (by omega) he)
            (fun hrc => ?_)
          xrun hk stops ["iota_rec__ok"]
          · rename_i heq
            have hn : cvT.lps.length = NL g := by
              have := congrArg BitVec.toNat heq
              rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hu32, hcnt] at this
              rw [this]; exact h12
            exact hOK _ rfl rfl rfl rfl rfl hkept (by rw [hrun]; unfold RB RD; rw [hK]; exact restB_found hfc hnz hn)
          · rename_i hne
            have hn : cvT.lps.length ≠ NL g := by
              intro hn
              have : BitVec.setWidth 64 (BitVec.ofNat 32 (u32At ws (fld (ws.getD (o + 1) 0#64) 32 32) 0)) =
                  s.regs.r12.toBitVec := by
                apply BitVec.eq_of_toNat_eq; rw [ConLecheX86.Prove.F7.IotaRecB.zx_ofNat32 hu32, hcnt, hn, h12]
              rw [this] at hne; simp at hne
            exact hC3 _ rfl rfl rfl hk10 rfl rfl rfl hkept (by rw [nc_noCert hfc]; simp [ConLecheX86.Prove.F7.IotaRecB.nc_val, hn])

end Cuts

end ConLecheX86.F2.Prove.F7.IotaRecB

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
    if ← asks (iotaCase3HF2 fe eager k d isK induct cl) then okC fe eager k d cv mI rP args cj usj cnP rl margs usL cl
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
    (h : asks (iotaCase3HF2 fe eager k d isK induct cl) σ = .ok (false, σ')) :
    afterL fe eager k d c us cv mI rP isK args cj usj cnP induct rl margs usL cl σ =
      restD fe c us mI rP args cj margs cnP σ' := by
  unfold afterL
  rw [bind_assoc, RM.bind_ok h]
  rfl

/-- **Case 3 answered `true`**: the rest of the certificate (CC). -/
theorem afterL_true {cl : List Handle}
    (h : asks (iotaCase3HF2 fe eager k d isK induct cl) σ = .ok (true, σ')) :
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
  have hm := rd_fld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by lia) (by lia)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

/-- **The u32 number `m` of a word list from word `p`** (`u32At`), at `a + 8 p + 4 m`. -/
theorem rd_u32 {P F : SepProp} {a : BitVec 64} {ws : List (BitVec 64)} {p m : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hj : p + m / 2 < ws.length) {ea : BitVec 64}
    (he : ea = a + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 (4 * m)) :
    MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (u32At ws p m)) := by
  have hm := rd_fld (o := p) (j := m / 2) (b := 4 * (m % 2)) (c := 4 * m) (w := .W32) h rfl (by lia)
    (by simp only [Width.bytes]; lia) hj
  rw [he]
  have e : 8 * (4 * (m % 2)) = 32 * (m % 2) := by lia
  rw [e] at hm
  exact hm

/-- The access check of such a load. -/
theorem rdok_fld [XHost] {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  lia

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
  refine ⟨by lia, by lia, by lia, hfit, hcnt, fun _ => ⟨by lia, ?_⟩, ?_⟩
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
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; lia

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
  rw [slot_set_ne (show 0 ≠ j by lia), slot_set_ne (show 1 ≠ j by lia), slot_set_ne (show 2 ≠ j by lia),
    slot_set_ne (show 3 ≠ j by lia), slot_set_ne (show 5 ≠ j by lia), slot_set_ne (show 6 ≠ j by lia),
    slot_set_ne (show 7 ≠ j by lia), slot_set_ne (show 24 ≠ j by lia)]
  exact h

theorem FrB_set {V : KView} {a : IRA} {g : IRG V} {fr' : List (BitVec 64)}
    (hs : ∀ i, 8 ≤ i → i < 17 → slot fr' i = slot g.fr i) (h : FrB a g) : FrB a { g with fr := fr' } := by
  unfold FrB at h ⊢
  rw [hs 8 (by lia) (by lia), hs 9 (by lia) (by lia), hs 10 (by lia) (by lia),
    hs 11 (by lia) (by lia), hs 12 (by lia) (by lia), hs 13 (by lia) (by lia),
    hs 14 (by lia) (by lia), hs 15 (by lia) (by lia), hs 16 (by lia) (by lia)]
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

end Cuts

end ConLecheX86.F2.Prove.F7.IotaRecB

import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.Prove.F7.ProjLit
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.Prove.F7.SlcLink
import ConLecheX86.Prove.F5.Spine
import X86WP.Heap.Field
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7.WmIota

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

section Model

variable (fe : EnvV) (eg : Bool) (k : KnotH) (d : Nat) (c : Handle) (isK : Bool) (rules : List RecRuleH)

noncomputable def proofRest (vE : MajorViewH) : RM MajorViewH := do
  if ← majorIsProofHF2 fe eg k d rules vE.expr then pure vE
  else do
    let major₀ ← k.whnf d vE.expr
    let major₁ ← litToCtorIfNatHF2 fe major₀
    majorToCtorHF2 fe eg k d c isK rules major₁

theorem pm_K (m : Handle) :
    prepareMajorHF2 fe eg k d c true rules m = majorToCtorHF2 fe eg k d c true rules m := rfl

/-- The join point after `Nat.succ`'s test. -/
noncomputable def J2 (vE : MajorViewH) (succ : Bool) : RM MajorViewH :=
  if (vE.isCtor && !succ) = true then pure vE else proofRest fe eg k d c false rules vE

/-- The run after the raw major's classification (the join point of the model's `do`). -/
noncomputable def afterV (vE : MajorViewH) : RM MajorViewH :=
  if vE.isCtor = true then (isNatSuccAppHF2 vE.expr >>= J2 fe eg k d c rules vE)
  else (pure false >>= J2 fe eg k d c rules vE)

theorem pm_notK (m : Handle) :
    prepareMajorHF2 fe eg k d c false rules m =
      (majorToCtorHF2 fe eg k d c false rules m >>= afterV fe eg k d c rules) := rfl

/-- The rescue runs on the raw major. -/
theorem pm_m2c {σ σ₁ : RState} {m : Handle} {vE : MajorViewH}
    (h1 : majorToCtorHF2 fe eg k d c false rules m σ = .ok (vE, σ₁)) :
    prepareMajorHF2 fe eg k d c false rules m σ = afterV fe eg k d c rules vE σ₁ := by
  rw [pm_notK, RM.bind_ok h1]

/-- The rescue gave a constructor view that is no `Nat.succ x`: the answer. -/
theorem pm_ctor_out {σ σ₁ : RState} {m : Handle} {vE : MajorViewH}
    (h1 : majorToCtorHF2 fe eg k d c false rules m σ = .ok (vE, σ₁))
    (hc : vE.isCtor = true) (hs : isNatSuccAppHF2 vE.expr σ₁ = .ok (false, σ₁)) :
    prepareMajorHF2 fe eg k d c false rules m σ = .ok (vE, σ₁) := by
  rw [pm_m2c fe eg k d c rules h1]
  unfold afterV
  rw [if_pos hc, RM.bind_ok hs]
  unfold J2
  rw [hc]
  rfl

theorem lsLen_run {σ : RState} {us : Handle} {n : Nat} (h : σ.store.lsLen? us = some n) :
    ConLecheX86.Model.Red.lsLen us σ = .ok (n, σ) := by
  simp [ConLecheX86.Model.Red.lsLen, ConLecheX86.Model.Red.readS, h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind]

theorem nsa_notapp {σ : RState} {e : Handle} {v : NodeE} (hv : σ.store.viewE? e = some v)
    (hn : ∀ f a, v ≠ .app f a) : isNatSuccAppHF2 e σ = .ok (false, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  cases v <;> first | rfl | exact absurd rfl (hn _ _)

theorem nsa_notconst {σ : RState} {e f a : Handle} {w : NodeE} (hv : σ.store.viewE? e = some (.app f a))
    (hw : σ.store.viewE? f = some w) (hn : ∀ c us, w ≠ .const c us) : isNatSuccAppHF2 e σ = .ok (false, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  show (Red.view f >>= fun w => _) σ = _
  rw [RM.bind_ok (ProjLit.view_run hw)]
  cases w <;> first | rfl | exact absurd rfl (hn _ _)

theorem nsa_lvls {σ : RState} {e f a cn us : Handle} {nl : Nat} (hv : σ.store.viewE? e = some (.app f a))
    (hw : σ.store.viewE? f = some (.const cn us)) (hl : σ.store.lsLen? us = some nl) (h0 : nl ≠ 0) :
    isNatSuccAppHF2 e σ = .ok (false, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  show (Red.view f >>= fun w => _) σ = _
  rw [RM.bind_ok (ProjLit.view_run hw)]
  dsimp only
  rw [RM.bind_ok (lsLen_run hl)]
  simp only [h0, if_false]
  rfl

theorem nsa_name {σ : RState} {e f a cn us h : Handle} (hv : σ.store.viewE? e = some (.app f a))
    (hw : σ.store.viewE? f = some (.const cn us)) (hl : σ.store.lsLen? us = some 0)
    (hh : Red.nameHF2 ConLeche.natSuccName σ = .ok (h, σ)) :
    isNatSuccAppHF2 e σ = .ok (cn == h, σ) := by
  unfold isNatSuccAppHF2
  rw [RM.bind_ok (ProjLit.view_run hv)]
  show (Red.view f >>= fun w => _) σ = _
  rw [RM.bind_ok (ProjLit.view_run hw)]
  dsimp only
  rw [RM.bind_ok (lsLen_run hl)]
  simp only [if_true]
  show (Red.nameHF2 ConLeche.natSuccName >>= fun x => pure (cn == x)) σ = _
  rw [RM.bind_ok hh]
  rfl

end Model

/-- Any assertion beside the frame weakens to `anyHeap`. -/
theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- One 8-byte cell off the bottom of a region below `r`. -/
theorem step8 (r : BitVec 64) (c : Nat) (hc : 8 ≤ c) (hc2 : c < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 c) c =
      memRegion (r - BitVec.ofNat 64 c) 8 ∗ memRegion (r - BitVec.ofNat 64 (c - 8)) (c - 8) := by
  have h := memRegion_split (r - BitVec.ofNat 64 c) 8 (c - 8) (by omega)
  rw [show 8 + (c - 8) = c by omega] at h
  rw [h]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The stack area at the frame** of four pushed words and 40 bytes (`[r - 72, r)`, `r` the entry's `rsp`). -/
theorem frame9 {lo r : BitVec 64} (h : lo.toNat + 72 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 72#64) 8 ∗ (memRegion (r - 64#64) 8 ∗
      (memRegion (r - 56#64) 8 ∗ (memRegion (r - 48#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
          (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 72#64).toNat - lo.toNat))))))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 72) h]
  rw [step8 r 72 (by decide) (by decide), step8 r 64 (by decide) (by decide), step8 r 56 (by decide) (by decide),
    step8 r 48 (by decide) (by decide), step8 r 40 (by decide) (by decide), step8 r 32 (by decide) (by decide),
    step8 r 24 (by decide) (by decide), step8 r 16 (by decide) (by decide)]
  have e : r.toNat - 72 - lo.toNat = (r - 72#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e]
  simp only [sepConj_assoc]

theorem t_of_s {s t : BitVec 64} (h : s = t - 72#64) : t = s + 72#64 := by
  rw [h]; bv_omega

theorem sub72_toNat {r : BitVec 64} (h : 72 ≤ r.toNat) : (r - 72#64).toNat = r.toNat - 72 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- The arguments of a callee: the caller's `S`, `B`, `fe`, tower, stack area; a new image, state, fuel, own part. -/
def re {V : KView} {α β : Type} (x : KArgs V α) (xi : KImg V) (σ : RState) (φ : Nat) (a : β) : KArgs V β :=
  { S := x.S, B := x.B, fe := x.fe, x := xi, σ := σ, φ := φ, e := x.e, lo := x.lo, lim := x.lim, a := a }

theorem isName_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hn : IotaB.IsName st h) :
    IotaB.IsName st' h := by
  obtain ⟨v, hv⟩ := hn
  exact ⟨v, hx.node? hv⟩

theorem live_of_decodeE {st : Store} {h : Handle} {e} (hd : st.decodeE h = some e) : LiveE st h := by
  unfold LiveE
  cases hv : st.viewE? h with
  | none => rw [ConLecheX86.Model.Store.decodeE.eq_def, hv] at hd; exact absurd hd (by simp)
  | some _ => rfl

theorem const_ls {st : Store} (hwf : st.WF) {h cn us : Handle} (hv : st.viewE? h = some (.const cn us)) :
    ∃ l, st.viewLs? us = some l := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  have hd := ConLecheX86.Link.decodeE_of_view hwf hv
  dsimp only at hd
  rw [hd] at hs
  cases hl : st.decodeLs us with
  | none => rw [hl] at hs; simp [opt2] at hs
  | some _ =>
    obtain ⟨l, hl', -⟩ := ConLecheX86.Link.decodeLs_inv hl
    exact ⟨l, hl'⟩

/-- The low byte of unit `h` of a live expression node is its tag. -/
theorem tag8u {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) :
    BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e e)) := by
  have ht := (ConLecheX86.Prove.Store.live_facts2 hok hv).1
  have hlt : tagOf (.e e) < 256 := by cases e <;> simp [tagOf]
  apply BitVec.eq_of_toNat_eq
  have h1 := ConLecheX86.Prove.Store.tag32u img.us h
  rw [ht, BitVec.toNat_setWidth] at h1
  have h8 := (BitVec.setWidth 8 (img.us.getD h 0#32)).isLt
  rw [BitVec.toNat_ofNat]
  omega

/-- An application's function: unit `h + 1`. -/
theorem app_unit1 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h f a : Handle}
    (hv : st.viewE? h = some (.app f a)) : img.us.getD (h + 1) 0#32 = BitVec.ofNat 32 f :=
  (ConLecheX86.Prove.Store.live_facts2 hok hv).2.1.1

theorem app_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 5#8) :
    ∃ f a, e = .app f a := by
  rw [tag8u hok hv] at ht
  cases e <;> simp [tagOf] at ht ⊢

theorem not_app_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : (BitVec.setWidth 8 (img.us.getD h 0#32) == 5#8) = false) :
    ∀ f a, e ≠ .app f a := by
  rw [tag8u hok hv] at ht
  intro f a he
  subst he
  simp [tagOf] at ht

theorem const_of_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {e : NodeE}
    (hv : st.viewE? h = some e) (ht : BitVec.setWidth 8 (img.us.getD h 0#32) = 4#8) :
    ∃ c us, e = .const c us := by
  rw [tag8u hok hv] at ht
  cases e <;> simp [tagOf] at ht ⊢

/-- Slot 5 of the H area (`8212(%r14)`) is readable. -/
theorem rd_h5 [XHost] {r : BitVec 64} {L : Nat} (h : RdOK (r + 8192#64) (4 * L)) (hL : L = 4096) :
    RdOK (r + 8212#64) 4 := by
  refine RdOK.within h ?_
  rw [hL, show r + 8212#64 - (r + 8192#64) = 20#64 by bv_omega]
  decide

/-- A unit read zero-extended into a 64-bit register: its number. -/
theorem unit_val' {u : BitVec 32} {a : Nat} (hf : u = BitVec.ofNat 32 a) (ha : a < 2 ^ 32) :
    (BitVec.setWidth 64 u).toNat = a := by
  rw [BitVec.toNat_setWidth, hf, BitVec.toNat_ofNat]
  omega

/-- `cmpl 8212(%r14), %edx` on a constant's name unit: the name handle against H slot 5. -/
theorem name_cmp {cn : Nat} {u h5 : BitVec 32} (hw : u = BitVec.ofNat 32 cn) (hc : cn < 2 ^ 32) :
    u = h5 ↔ cn = h5.toNat := by
  subst hw
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

/-- **The spine's length and its arguments**: where `numArgsS` counts, `appArgsAccS` collects, and the count is
the list's length (both recursions walk the same `app` chain). -/
theorem numArgs_appArgs {st : Store} :
    ∀ {h : Handle} {m n : Nat} {acc : List Handle}, Red.numArgsS st h n = some m →
      ∃ L, Red.appArgsAccS st h acc = some L ∧ L.length + n = m + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m n acc hr
    rw [Red.numArgsS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          obtain ⟨L, hL, hlen⟩ := ih f hf (acc := a :: acc) hr
          refine ⟨L, ?_, ?_⟩
          · rw [Red.appArgsAccS, hv]; simpa only [hf, if_true] using hL
          · simp only [List.length_cons] at hlen; omega
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hm : m = n := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        refine ⟨acc, ?_, by omega⟩
        rw [Red.appArgsAccS, hv]
        cases v <;> first | exact (hna _ _ rfl).elim | rfl

/-- **The spine's length is at most the head's handle**: every step of `numArgsS` goes to a strictly smaller
handle, so the count is bounded by the node (and so by `2 ^ 32`, through `LiveE.lt32`). -/
theorem numArgs_le {st : Store} :
    ∀ {h : Handle} {m n : Nat}, Red.numArgsS st h n = some m → m ≤ h + n := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro m n hr
    rw [Red.numArgsS] at hr
    cases hv : st.viewE? h with
    | none => rw [hv] at hr; cases hr
    | some v =>
      rw [hv] at hr
      by_cases happ : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := happ
        simp only at hr
        split at hr
        · rename_i hf
          have h2 : f + 1 ≤ h := hf
          have h3 : m ≤ f + (n + 1) := ih f hf hr
          refine Nat.le_trans h3 ?_
          rw [Nat.add_comm n 1, ← Nat.add_assoc]
          exact Nat.add_le_add_right h2 n
        · cases hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a h => happ ⟨f, a, h⟩
        have hm : m = n := by
          cases v <;> first | exact (hna _ _ rfl).elim | (simp only [Option.some.injEq] at hr; exact hr.symm)
        rw [hm]
        exact Nat.le_add_left n h

end ConLecheX86.F2.Prove.F7.WmIota

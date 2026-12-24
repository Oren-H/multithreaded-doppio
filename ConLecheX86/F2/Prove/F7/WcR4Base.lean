import ConLecheX86.F2.Prove.F7.WcR4Aux
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Store.GenHit2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

open_if_ns ConLecheX86.F2.Prove.F7

def SameH : Prop :=
  ∀ (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (σ : RState) (cur h : Handle) (hv : NodeE) (args : List Handle),
    σ.store.WF → Red.appFnS σ.store cur = some h → Red.appArgsAccS σ.store cur [] = some args →
    σ.store.viewE? h = some hv → Red.isStuckHeadN hv = false → (∀ ty b, hv ≠ .lam ty b) →
    whnfAppHF2 fe e k d cur h args.toArray 0 σ = .ok (.done cur, σ)

/-- `mkApp` of an application node that is in the store: an intern hit, the node itself, the state unchanged. -/
theorem mkAppF2_hit {σ : RState} {f a x : Handle} (hwf : σ.store.WF) (hx : σ.store.viewE? x = some (.app f a)) :
    Red.mkAppF2 f a σ = .ok (x, σ) := by
  have hi : σ.store.internE2 (.app f a) = some (x, σ.store) :=
    Store.intern2_hit hwf (ConLecheX86.Link.node?_of_viewE hx)
  have := ConLecheX86.Prove.F7.WhnfCore.NL.runW_some (f := (·.internE2 (.app f a))) (σ := σ) hi
  unfold Red.mkAppF2 Red.mkEF2
  rw [this]

/-- A handle whose view is not an application is its own spine head. -/
theorem appFnS_self_of {st : Store} {x : Handle} {v : NodeE} (hv : st.viewE? x = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS st x = some x := by
  unfold Red.appFnS
  rw [hv]
  cases v with
  | app f a => exact absurd rfl (hna f a)
  | _ => rfl

/-- **The rebuild of a spine on its own head** (`h` not stuck, not a λ): from argument 0 the model's `whnfAppHF2`
walks to `x` itself after `x`'s own arguments, the state unchanged. -/
theorem rebuild_gen {ap : Handle} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {σ : RState} (hwf : σ.store.WF) {h : Handle}
    {hv : NodeE} (hhv : σ.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnl : ∀ ty b, hv ≠ .lam ty b) (L : List Handle) :
    ∀ (x : Handle) (acc : List Handle), Red.appArgsAccS σ.store x acc = some L → Red.appFnS σ.store x = some h →
      ∃ pre : List Handle, L = pre ++ acc ∧
        whnfAppHF2 fe e k d ap h L.toArray 0 σ = whnfAppHF2 fe e k d ap x L.toArray pre.length σ := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro acc hL hA
    cases hvx : σ.store.viewE? x with
    | none =>
      unfold Red.appArgsAccS at hL
      rw [hvx] at hL
      cases hL
    | some vx =>
      by_cases hax : ∃ f a, vx = .app f a
      · obtain ⟨f, a, rfl⟩ := hax
        have hL' := hL
        have hA' := hA
        unfold Red.appArgsAccS at hL'
        unfold Red.appFnS at hA'
        rw [hvx] at hL' hA'
        simp only at hL' hA'
        by_cases hlt : f < x
        · rw [if_pos hlt] at hL' hA'
          obtain ⟨pre, hpre, heq⟩ := ih f hlt (a :: acc) hL' hA'
          refine ⟨pre ++ [a], by rw [hpre]; simp, ?_⟩
          rw [heq, List.length_append, List.length_singleton]
          obtain ⟨vf, hvf⟩ : ∃ vf, σ.store.viewE? f = some vf := by
            cases hq : σ.store.viewE? f with
            | none =>
              unfold Red.appFnS at hA'
              rw [hq] at hA'
              cases hA'
            | some vf => exact ⟨vf, rfl⟩
          have hnlf : ∀ ty b, vf ≠ .lam ty b := by
            intro ty b hfl
            subst hfl
            have h1 := appFnS_self_of hvf (fun _ _ h => by cases h)
            rw [hA'] at h1
            cases h1
            rw [hvf] at hhv
            cases hhv
            exact hnl ty b rfl
          have hi : pre.length < L.toArray.size := by rw [hpre]; simp
          have hget : L.toArray[pre.length]'hi = a := by
            simp only [List.getElem_toArray]
            simp only [hpre]
            simp
          have hm : Red.mkAppF2 f (L.toArray[pre.length]'hi) σ = .ok (x, σ) := by
            rw [hget]; exact mkAppF2_hit hwf hvx
          exact NL.app_fail hi hvf hnlf hm hA hhv (fun cn us hc => by subst hc; simp [Red.isStuckHeadN] at hstuck)
        · rw [if_neg hlt] at hL'
          cases hL'
      · have hna : ∀ f a, vx ≠ .app f a := fun f a h => hax ⟨f, a, h⟩
        have hx := appFnS_self_of hvx hna
        rw [hA] at hx
        cases hx
        have hL' := hL
        unfold Red.appArgsAccS at hL'
        rw [hvx] at hL'
        have hacc : acc = L := by
          cases vx with
          | app f a => exact absurd rfl (hna f a)
          | _ => simpa using hL'
        exact ⟨[], by rw [hacc]; rfl, rfl⟩

theorem same_h : SameH := by
  intro fe e k d σ cur h hv args hwf hA hargs hhv hstuck hnl
  obtain ⟨pre, hpre, heq⟩ := rebuild_gen (ap := cur) (fe := fe) (e := e) (k := k) (d := d) hwf hhv hstuck hnl args cur []
    hargs hA
  rw [heq]
  have hlen : pre.length = args.toArray.size := by rw [hpre]; simp
  rw [whnfAppHF2, dite_eq_right (by lia)]
  rfl

/-- The non-λ spine's run when the model's rebuild gives `cur` back with the state unchanged: the finish with
`cur` (the key is not pushed: the answer is `cur`). -/
theorem nlRest_same {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat}
    {P : List Handle} {cur h : Handle} {args : Array Handle} {σ : RState}
    (hw : whnfAppHF2 fe e k d cur h args 0 σ = .ok (.done cur, σ)) :
    nlRest L fe e k d c m P cur h args σ = finH L fe e c (pushKey (!c && !(cur == cur)) cur P) cur σ := by
  unfold nlRest
  rw [RM.bind_ok hw]
  rfl

/-- A live expression node: not handle 0, its first three units inside the arena, below `2^32`. -/
theorem live_small {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  obtain ⟨-, -, h2, -, h32⟩ := live_facts2 hok hv
  exact ⟨by lia, live_units3 hok hv, h32⟩

/-- `cmpl 32(%rbp), %eax` equal: the answer is the head. -/
theorem eq_of_low32 {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (hx : x < 2 ^ 32)
    (hy : y < 2 ^ 32) (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : x = y := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  lia

/-- The argument list of a spine exists wherever its count does (the model reads `cur`'s arguments at
`whnf_core__ns_go`, the text only where it fills buffer A). -/
theorem appArgs_some {st : Store} : ∀ (h : Nat) (acc : List Handle) (n k : Nat),
    Red.numArgsS st h n = some k → ∃ args, Red.appArgsAccS st h acc = some args := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc n k hk
    unfold Red.appArgsAccS
    unfold Red.numArgsS at hk
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      cases v with
      | app f a =>
        simp only at hk ⊢
        by_cases hlt : f < h
        · rw [if_pos hlt] at hk ⊢
          exact ih f hlt (a :: acc) (n + 1) k hk
        · rw [if_neg hlt] at hk; cases hk
      | _ => exact ⟨_, rfl⟩

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

def NsGo : Prop :=
  ∀ {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (nsBody L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur h) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur) (hlh : LiveE σ.store h)
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h)
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false),
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_go") s0
      (SepProp.Satisfies (Fr L.r ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R))

end ConLecheX86.F2.Prove.F7.WhnfCore

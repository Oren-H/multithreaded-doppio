import ConLecheX86.F2.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.WcR5Aux
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.Hand.Prove.F7.WcFill
import ConLecheX86.Hand.Prove.F7.WcNsHit
import ConLecheX86.Hand.Prove.F7.WcKw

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
    whnfAppHF2 fe e k d h args.toArray 0 σ = .ok (.done cur, σ)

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
theorem rebuild_gen {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {σ : RState} (hwf : σ.store.WF) {h : Handle}
    {hv : NodeE} (hhv : σ.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnl : ∀ ty b, hv ≠ .lam ty b) (L : List Handle) :
    ∀ (x : Handle) (acc : List Handle), Red.appArgsAccS σ.store x acc = some L → Red.appFnS σ.store x = some h →
      ∃ pre : List Handle, L = pre ++ acc ∧
        whnfAppHF2 fe e k d h L.toArray 0 σ = whnfAppHF2 fe e k d x L.toArray pre.length σ := by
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
  obtain ⟨pre, hpre, heq⟩ := rebuild_gen (fe := fe) (e := e) (k := k) (d := d) hwf hhv hstuck hnl args cur []
    hargs hA
  rw [heq]
  have hlen : pre.length = args.toArray.size := by rw [hpre]; simp
  rw [whnfAppHF2, dite_eq_right (by omega)]
  rfl

/-- The non-λ spine's run when the model's rebuild gives `cur` back with the state unchanged: the finish with
`cur` (the key is not pushed: the answer is `cur`). -/
theorem nlRest_same {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat}
    {P : List Handle} {cur h : Handle} {args : Array Handle} {σ : RState}
    (hw : whnfAppHF2 fe e k d h args 0 σ = .ok (.done cur, σ)) :
    nlRest L fe e k d c m P cur h args σ = finH L fe e c (pushKey (!c && !(cur == cur)) cur P) cur σ := by
  unfold nlRest
  rw [RM.bind_ok hw]
  rfl

/-- A live expression node: not handle 0, its first three units inside the arena, below `2^32`. -/
theorem live_small {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 ∧ h + 3 ≤ img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  obtain ⟨-, -, h2, -, h32⟩ := live_facts2 hok hv
  exact ⟨by omega, live_units3 hok hv, h32⟩

/-- `cmpl 32(%rbp), %eax` equal: the answer is the head. -/
theorem eq_of_low32 {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (hx : x < 2 ^ 32)
    (hy : y < 2 ^ 32) (h : BitVec.setWidth 32 a = BitVec.setWidth 32 b) : x = y := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  omega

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

/-- Where `c11f` sits in `code`, with `c12` (`whnf_core__peel0`) and `c13` (`whnf_core__peel`) after it: the
fill loop of `whnf_core__ns_call` falls through into `peel0`, and `peel0` into the cut `peel`. -/
theorem c11f_at3 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.code k) :
    ∃ k', XInfixAt (ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillBlk "whnf_core__wm2f3l" ++
        ConLecheX86.Hand.Prove.F7.WcFill.rest11f) k' ∧
      XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.c12 (k' + ConLecheX86.F2.Prove.F7.WhnfCore.c11f.length) ∧
      XInfixAt ConLecheX86.F2.Prove.F7.WhnfCore.c13 (k' + ConLecheX86.F2.Prove.F7.WhnfCore.c11f.length +
        ConLecheX86.F2.Prove.F7.WhnfCore.c12.length) := by
  unfold ConLecheX86.F2.Prove.F7.WhnfCore.code at hk
  iterate 36 replace hk := X86WP.infix_append_left hk
  have h13 := X86WP.Loop.infix_right_at hk rfl
  have hk' := X86WP.infix_append_left hk
  have h12 := X86WP.Loop.infix_right_at hk' rfl
  have h11 := X86WP.Loop.infix_right_at (X86WP.infix_append_left hk') rfl
  rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc] at h13
  rw [List.length_append, ← Nat.add_assoc] at h12
  rw [ConLecheX86.Hand.Prove.F7.WcFill.c11f_eq] at h11
  exact ⟨_, h11, h12, h13⟩

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_cr`, the point after `whnf_core` on the head `h` (entered from the call at
`whnf_core__ns_cc` and from the in-place memo hit at `whnf_core__ns_call`; no buffer yet): the answer `v1` in
`rax`, the model at the non-λ rest over `v1` (`nlRest`). The head itself back: `whnf_core__same_h`, the answer
`cur`; else the room test, buffer A (`whnf_core__buf_nc`), the fill loop on `rcx` (`whnf_core__wm2f3l`: `cur`'s
arguments, the list the model read), then the answer's tag: the β peel (a λ came back) or the non-λ spine. -/
theorem ns_cr {k0 : Nat} (hk : XInfixAt code k0) (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ1 : RState) (x1 : KImg (KView.withEnv W)) (φ1 mf : Nat) (P : List Handle)
    (cur h k v1 : Nat) (n0 : Nat) (hn0 : φ1 * 2 ^ 66 + 2 ^ 65 ≤ n0)
    (s1 : MachineData) (l : Loc) (args : List Handle) (hargs1 : Red.appArgsAccS σ1.store cur [] = some args)
    (hcom : Com W K (f + 1) f y t σ1 x1 φ1 P (pk t P)
      (nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur v1 (hs (args.map (BitVec.ofNat 32)))) s1)
    (hbx : s1.regs.rbx.toBitVec.toNat = cur) (hcur : LiveE σ1.store cur) (hφm : φ1 ≤ mf)
    (hr1' : s1.regs.rax.toBitVec.toNat = v1) (hl1 : LiveE σ1.store v1) (hlh : LiveE σ1.store h)
    (hkk1 : Red.numArgsS σ1.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h) (hh : Red.appFnS σ1.store cur = some h)
    (hv : NodeE) (hhv : σ1.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnlh : ∀ ty b, hv ≠ .lam ty b) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_cr") s1
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x1 ∗
        KnotWords y.S y.lim φ1 y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep1, hgeo, hext, hacc1, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s1.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s1.regs.r15.toBitVec := by rw [h15, hB15]
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 1048576 := rfl
  have hSw : WrOK s1.regs.r14.toBitVec 4096 := hS ▸ hacc1.1.1
  have hwf1 := hrep1.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hwf1
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf1
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  have hv32 : v1 < 2 ^ 32 := hl1.lt32 hwf1
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (show (σ1.store.viewE? v1).isSome = true from hl1)
  obtain ⟨htag, -, -, -, -⟩ := live_facts2 hrep1.1 htv
  have hv13 := live_units3 hrep1.1 htv
  have hdi1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v1 := zx32 hr1' hv32
  have hdil1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat < x1.img.us.length := by
    omega
  have hd21 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat + 2 < x1.img.us.length := by
    omega
  have hB1 : RdOK s1.regs.r15.toBitVec (4 * x1.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc1.1.2.1
  have hk32 : k < 2 ^ 32 := by have := numArgsS_le cur 0 k hkk1; omega
  have hwl : (args.map (BitVec.ofNat 32)).length = k := by
    have := appArgs_len cur [] args 0 k hargs1 hkk1
    simp only [List.length_map, List.length_nil] at this ⊢; omega
  have hal32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha =>
    (appArgs_live hwf1 cur [] args hargs1 (by simp) a ha).lt32 hwf1
  have hwsl1 : ∀ v ∈ args.map (BitVec.ofNat 32), LiveE σ1.store v.toNat := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hal32 a ha)]
    exact appArgs_live hwf1 cur [] args hargs1 (by simp) a ha
  have hbz : l.w16 * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz k) := by
    have := bufSz_bv (k := k) (by omega) h16
    rwa [show BitVec.ofInt 64 (-16) = 18446744073709551600#64 by decide] at this
  xrun hk stops ["whnf_core__wm2f3l"]
  all_goals first
    | (xend
       exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
         (end_any hm (by xent)))
    | skip
  ·
    rename_i heq
    have hvh : v1 = h := eq_of_low32 hr1' (by rw [h32]) hv32 hh32 heq
    have hsame1 := same_h y.fe y.e (K y.fe f y.e) y.a.d σ1 cur h hv args hwf1 hh hargs1 hhv hstuck hnlh
    have hmod1 : nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur v1 (hs (args.map (BitVec.ofNat 32))) σ1 =
        finH L y.fe y.e y.a.f (pushKey (!y.a.f && !(cur == cur)) cur P) cur σ1 := by
      rw [hvh, hs_ofNat hal32]
      exact nlRest_same hsame1
    xcut (.donek σ1 x1 φ1 P cur cur)
    · exact ⟨f, R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
        (Nat.le_refl _) hmod1 hrep1 (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl), hbx, zx32 hbx hc32,
        hcur, hcur⟩
    · refine ⟨l, ?_⟩
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        StoreCells2]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · show φ1 * 2 ^ 66 + (2 ^ 64 + 2) < n0
      omega
  rename_i hne _ hr1 hr2
  simp only [hbz] at hr2 ⊢
  have hB64 : bufSz k < 2 ^ 64 := by have := bufSz_lt k; omega
  have hroom : y.lim.toNat + bufSz k ≤ (pk t P).toNat := by
    rw [← hsp]
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hr1 hr2
    have := s1.regs.rsp.toBitVec.isLt; have := y.lim.isLt
    rw [Nat.mod_eq_of_lt hB64] at hr2
    omega
  have h4 := bufSz_ge k
  have hm16 := bufSz_mod k
  have hbN : (pk t P - BitVec.ofNat 64 (bufSz k)).toNat = (pk t P).toNat - bufSz k :=
    toNat_sub_of_le (by omega)
  rw [hsp]
  rw [ConLecheX86.Hand.Prove.F7.WcFill.alloc_split (lo := y.lo) (r := pk t P) (B := bufSz k) (k := k) (by omega) h4]
  obtain ⟨k11, hb11, hb12, hb13⟩ := c11f_at3 hk
  refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rspC (KView.withEnv W) hb11
    (ConLecheX86.Hand.Prove.F7.WcFill.c11f_len k11) y x1 σ1 φ1 emp ?F2 cur (pk t P - BitVec.ofNat 64 (bufSz k)) k
    ?hmem ?h15 ?hrcx ?hrsi ?hrdx hk1 hkk1 ?hbuf ?hwr hrep1 hacc1 ?hret
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h15 => exact hB.symm
  case hrcx => exact zx32 hbx hc32
  case hrsi => rfl
  case hrdx => exact h16
  case hbuf => omega
  case hwr => exact R4.stack_wr harea (by omega) (by omega)
  case hret =>
    intro s2 args2 hargs2 _
    have hae : args2 = args := (Option.some.inj (hargs2.symm.trans hargs1))
    rw [hae]
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillOut]
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    have hw62 : (args.map (BitVec.ofNat 32)).length < 2 ^ 62 := by omega
    have hsp' : (pk t P - BitVec.ofNat 64 (bufSz k)) =
        pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length) := by rw [hwl]
    have hal' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat % 16 = 0 := by
      rw [hwl, hbN]; omega
    have hlim' : y.lim.toNat ≤
        (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat + 120 := by
      rw [hwl, hbN]; omega
    have hsppk' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat ≤
        (pk t P).toNat := by
      rw [hwl, hbN]; omega
    have h24' : (BitVec.ofNat 64 (bufSz k)).toNat = bufSz (args.map (BitVec.ofNat 32)).length := by
      rw [hwl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB64]
    have h16' : l.w16.toNat = (args.map (BitVec.ofNat 32)).length := by rw [hwl]; exact h16
    xrun hk
    ·
      rename_i h6n
      rw [hdi1] at h6n
      have hnl := notlam_of_tag (tag8u_ne htag (by decide) h6n)
      xcut (.nl σ1 x1 φ1 mf P cur (args.map (BitVec.ofNat 32)) v1)
      · exact ⟨f, R4.com_next W K hC hsp' rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hal' hlim' hsppk'
          (Nat.le_refl _) rfl hrep1 (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl), hbx, hcur, by omega, hdi1,
          hsp',
          by rw [hwl]; exact hk1, hl1, hwsl1, tv, htv, hnl⟩
      · refine ⟨{ l with w32 := BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec), w24 := BitVec.ofNat 64 (bufSz k) }, h16', h24', hdi1, ?_⟩
        simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, hwl]
        rw [← hbp]
        simp only [hS, hB]
        xsep hm
      · show φ1 * 2 ^ 66 + (2 ^ 64 + 4) < n0
        omega
    refine X86WP.Loop.nil_goto_at hb12 rfl ?_
    xrun hk
    rename_i h6
    rw [hdi1] at h6
    have hte := tag8u_eq htag (by decide) h6
    obtain ⟨ty, body, rfl⟩ := lam_of_tag hte
    obtain ⟨hlty, hlb⟩ := lam_kids_live hwf1 htv
    have hbody := lam_body_unit hrep1.1 htv hdi1
    refine X86WP.Loop.nil_exit (l := "whnf_core__peel") (X86WP.Loop.label_head hb13 rfl) ?_
    xcut (.peel σ1 x1 φ1 mf P cur (args.map (BitVec.ofNat 32)) body 1)
    · refine ⟨f, R4.com_next W K hC hsp' rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hal' hlim' hsppk'
        (Nat.le_refl _) (nlRest_lam htv (by rw [hs_size, hwl]; omega)) hrep1 (KGeom.refl _) (Store.Ext.refl _)
        (fun _ _ _ => rfl), hbx, hcur, by omega, hbody, ?_, h16', hsp', ?_, ?_, hlb, hwsl1⟩
      all_goals first | trivial | rfl | omega | (rw [hwl]; omega)
    · refine ⟨{ l with w32 := BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec), w24 := BitVec.ofNat 64 (bufSz k) }, h16', h24', ?_⟩
      simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
        StoreCells2, hwl]
      rw [← hbp]
      simp only [hS, hB]
      xsep hm
    · show φ1 * 2 ^ 66 + (2 ^ 64 + 5 + ((args.map (BitVec.ofNat 32)).length - 1)) < n0
      rw [hwl]; omega

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_cc` (no buffer; the head `h` not a λ, every case but the in-place hit): `whnf_core` on the
head, then `whnf_core__ns_cr` with its answer (`ns_cr`). -/
theorem ns_cc {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc) (args : List Handle) (hargs : Red.appArgsAccS σ.store cur [] = some args)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P)
      (R4.ncRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur h (hs (args.map (BitVec.ofNat 32)))) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hcur : LiveE σ.store cur) (hφm : φ ≤ mf)
    (hdi : s0.regs.rdi.toBitVec.toNat = h) (hlh : LiveE σ.store h)
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h) (hh : Red.appFnS σ.store cur = some h)
    (hv : NodeE) (hhv : σ.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnlh : ∀ ty b, hv ≠ .lam ty b) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_cc") s0
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 1048576 := rfl
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hwf := hrep.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hwf
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xrun hk
  wcallK2 (hbelow f (by omega)).whnfCore with
    (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, ⟨h, y.a.f, y.a.d⟩⟩ : KArgs (KView.withEnv W) HFD) (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs =>
    refine ⟨?_, ?_, ?_, hlh⟩
    all_goals simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · exact hdi
    · simp only [BitVec.toNat_ofNat]; cases y.a.f <;> rfl
    · simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd
  case hrep => exact hrep
  case hn => show φ ≤ f; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + 0 + 8 ≤ s0.regs.rsp.toBitVec.toNat; rw [hsp]; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    show StackArea y.lo (s0.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  case hal => show s0.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hpk16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : (K y.fe f y.e).whnfCore y.a.f y.a.d h σ = .ok (v1, σ1) := hm1
    have hφ1' : φ1 ≤ φ := hφ1
    obtain ⟨hr1, hl1⟩ := hres1
    have hr1' : s1.regs.rax.toBitVec.toNat = v1 := hr1
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    have hn1 : φ1 * 2 ^ 66 + 2 ^ 65 ≤ n0 :=
      Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hφ1') _) hn0
    have hφm1 : φ1 ≤ mf := Nat.le_trans hφ1' hφm
    xrun hk stops ["whnf_core__ns_cr"]
    refine R4.exitS_conseq ?ent (ns_cr W K L hk f y R ra t σ1 x1 φ1 mf P cur h k v1 n0 hn1 _ l args
      (R5Aux.appArgsAccS_ext hext1 _ _ _ hargs)
      (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
        (R4.ncRest_call hm1') hrep1 hgeo1 hext1 hext1_pk)
      hbx (hcur.ext hext1) hφm1 hr1' hl1 (hlh.ext hext1) (R5Aux.numArgsS_ext hext1 _ _ _ hkk) hk1 h16 h32
      (R5Aux.appFnS_ext hext1 _ _ hh) hv (R5Aux.viewE_ext hext1 hhv) hstuck hnlh)
    intro m1 hm1
    refine SepProp.Satisfies.mono ?_ hm1
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB, hsp]
    xent

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_call` (no buffer; the head `h` not a λ): in full mode (`io = 0`) with the plain tower
(`S_EAGER = 0`), a projection head whose plain whnfCore memo unit `h + 5` is nonzero takes that unit in place: the
callee's `S_FUEL` step of 2 and its stack guard at `rsp - 8` (each a give-up as the callee's), the model's answer
by `WcNsHit.ns_hit`, then `whnf_core__ns_cr`. Every other case calls `whnf_core` at `whnf_core__ns_cc`. -/
theorem ns_call {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc) (args : List Handle) (hargs : Red.appArgsAccS σ.store cur [] = some args)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P)
      (R4.ncRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur h (hs (args.map (BitVec.ofNat 32)))) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hcur : LiveE σ.store cur) (hφm : φ ≤ mf)
    (hdi : s0.regs.rdi.toBitVec.toNat = h) (hlh : LiveE σ.store h)
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h) (hh : Red.appFnS σ.store cur = some h)
    (hv : NodeE) (hhv : σ.store.viewE? h = some hv) (hstuck : Red.isStuckHeadN hv = false)
    (hnlh : ∀ ty b, hv ≠ .lam ty b) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_call") s0
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 1048576 := rfl
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hB1 : RdOK s0.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc.1.2.1
  have hwf := hrep.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hwf
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  obtain ⟨htag, -, -, -, -⟩ := live_facts2 hrep.1 hhv
  have hh3 := live_units3 hrep.1 hhv
  have hdil : s0.regs.rdi.toBitVec.toNat < x.img.us.length := by omega
  have hd2 : s0.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := by omega
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xrun hk stops ["whnf_core__ns_cc", "whnf_core__ns_cr"]
  all_goals first
    | (refine R4.exitS_conseq ?_ (ns_cc W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd _ l args hargs
        (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
          (Nat.le_refl _) rfl hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl))
        hbx hcur hφm hdi hlh hkk hk1 h16 h32 hh _ hhv hstuck hnlh)
       intro m1 hm1
       refine SepProp.Satisfies.mono ?_ hm1
       simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
         StoreCells2]
       rw [← hbp]
       simp only [hS, hB]
       xent)
    | skip
  rename_i hio htg heg
  rw [hdi] at htg
  have hte := tag8u_eq htag (by decide) htg
  obtain ⟨sn, i, pe, rfl⟩ := ConLecheX86.Hand.Prove.F7.WcNsHit.proj_of_tag11 hte
  have hf0 : y.a.f = false := R4.cheap_false hio
  have he0 : y.e = false := ConLecheX86.Hand.Prove.F7.WcNsHit.eager_false heg
  have h5 : h + 5 < x.img.us.length := ConLecheX86.Hand.Prove.F7.WcNsHit.proj_h5 H.t2 hrep hacc hhv
  have hd5 : s0.regs.rdi.toBitVec.toNat + 5 < x.img.us.length := by omega
  have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at htop; omega
  xrun hk stops ["whnf_core__ns_cc", "whnf_core__ns_cr"]
  all_goals first
    | (xend
       exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
         (end_any hm (by xent)))
    | (refine R4.exitS_conseq ?_ (ns_cc W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd _ l args hargs
        (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
          (Nat.le_refl _) rfl hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl))
        hbx hcur hφm hdi hlh hkk hk1 h16 h32 hh _ hhv hstuck hnlh)
       intro m1 hm1
       refine SepProp.Satisfies.mono ?_ hm1
       simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
         StoreCells2]
       rw [← hbp]
       simp only [hS, hB]
       xent)
    | skip
  rename_i hu hfb hsg
  have h0 : (x.img.us.getD (h + 5) 0#32).toNat ≠ 0 := by
    rw [hdi] at hu
    intro hz
    have hz' : x.img.us.getD (h + 5) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [hz]; rfl)
    rw [hz'] at hu
    exact absurd hu (by decide)
  have hφ2 : 2 ≤ φ := ConLecheX86.Hand.Prove.F7.WcNsHit.fuel_two hfb hφ64
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  obtain ⟨hm1, hl1⟩ := ConLecheX86.Hand.Prove.F7.WcNsHit.ns_hit H.hKC H.t2 hrep hacc (f := f') (d := y.a.d)
    hhv h0
  have hm1' : (K y.fe (f' + 1) y.e).whnfCore y.a.f y.a.d h σ = .ok ((x.img.us.getD (h + 5) 0#32).toNat, σ) := by
    rw [hf0, he0]; exact hm1
  have hn2 : (φ - 2) * 2 ^ 66 + 2 ^ 65 ≤ n0 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) hn0
  have hφm2 : φ - 2 ≤ mf := Nat.le_trans (Nat.sub_le _ _) hφm
  rw [ConLecheX86.Hand.Prove.F7.WcNsHit.fuel_sub2 hφ2 hφ64]
  refine R4.exitS_conseq ?_ (ns_cr W K L hk (f' + 1) y R ra t σ x (φ - 2) mf P cur h k
    (x.img.us.getD (h + 5) 0#32).toNat n0 hn2 _ l args hargs
    (R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk (Nat.sub_le _ _)
      (R4.ncRest_call hm1') hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl))
    hbx hcur hφm2 ?_ hl1 hlh hkk hk1 h16 h32 hh _ hhv hstuck hnlh)
  · intro m1 hm1
    refine SepProp.Satisfies.mono ?_ hm1
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB]
    xent
  · show (BitVec.setWidth 64 (x.img.us.getD (s0.regs.rdi.toBitVec.toNat + 5) 0#32)).toNat = _
    rw [BitVec.toNat_setWidth, hdi]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))

set_option maxHeartbeats 16000000 in
/-- From `whnf_core__ns_go` (no answer from the lookup): the head's tag first. Not a λ: `whnf_core__ns_call`
with no buffer. A λ: the room test, buffer A, the fill loop on `rcx` (`rdi = h` kept), then `S_FUEL` once (the
inlined `whnf_core`) and the β peel. -/
theorem ns_go {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (nsBody L y.fe y.e (K y.fe f y.e) y.a.d y.a.f mf P cur h) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hφm : φ ≤ mf) (hcur : LiveE σ.store cur) (hlh : LiveE σ.store h)
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h)
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_go") s0
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hwf
  have hh32 : h < 2 ^ 32 := hlh.lt32 hwf
  have hk32 : k < 2 ^ 32 := by have := numArgsS_le cur 0 k hkk; omega
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hsl : cStackSlack = 1048576 := rfl
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hB1 : RdOK s0.regs.r15.toBitVec (4 * x.img.us.length) := by rw [← hB]; exact RdOK.of_wr hacc.1.2.1
  have hh3 := live_units3 hrep.1 hhv
  have hdil : l.w32.toNat < x.img.us.length := by omega
  have hd2 : l.w32.toNat + 2 < x.img.us.length := by omega
  have hbz : l.w16 * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz k) := by
    have := bufSz_bv (k := k) (by omega) h16
    rwa [show BitVec.ofInt 64 (-16) = 18446744073709551600#64 by decide] at this
  obtain ⟨htag, -, -, -, -⟩ := live_facts2 hrep.1 hhv
  have hφ64 : φ < 2 ^ 64 := by unfold fuelTop at htop; omega
  obtain ⟨args, hargs⟩ := appArgs_some cur [] 0 k hkk
  have hwl : (args.map (BitVec.ofNat 32)).length = k := by
    have := appArgs_len cur [] args 0 k hargs hkk
    simp only [List.length_map, List.length_nil] at this ⊢; omega
  have hal32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha =>
    (appArgs_live hwf cur [] args hargs (by simp) a ha).lt32 hwf
  have hwsl : ∀ v ∈ args.map (BitVec.ofNat 32), LiveE σ.store v.toNat := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hal32 a ha)]
    exact appArgs_live hwf cur [] args hargs (by simp) a ha
  have hargsA : Red.appArgsArr cur σ = .ok (hs (args.map (BitVec.ofNat 32)), σ) := by
    rw [hs_ofNat hal32]; exact appArgsArr_run hargs
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xrun hk stops ["whnf_core__ns_call", "whnf_core__wm2f1l"]
  all_goals first
    | (xend
       exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept (end_any hm (by xent)))
    | skip
  ·
    rename_i h6n
    rw [h32] at h6n
    have hnlh := notlam_of_tag (tag8u_ne htag (by decide) h6n)
    refine R4.exitS_conseq ?ent (ns_call W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd _ l args hargs
      ?hcom hbx hcur hφm ?hdi hlh hkk hk1 h16 h32 hh hv hhv hstuck hnlh)
    case hcom =>
      exact R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
        (Nat.le_refl _) (R4.nsBody_args hargsA) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
    case hdi => exact h32
    intro m1 hm1
    refine SepProp.Satisfies.mono ?_ hm1
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB, hsp]
    xent
  rename_i h6 _ hr1 hr2
  rw [h32] at h6
  simp only [hbz] at hr2 ⊢
  have hB64 : bufSz k < 2 ^ 64 := by have := bufSz_lt k; omega
  have hroom : y.lim.toNat + bufSz k ≤ (pk t P).toNat := by
    rw [← hsp]
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat] at hr1 hr2
    have := s0.regs.rsp.toBitVec.isLt; have := y.lim.isLt
    rw [Nat.mod_eq_of_lt hB64] at hr2
    omega
  have h4 := bufSz_ge k
  have hm16 := bufSz_mod k
  have hbN : (pk t P - BitVec.ofNat 64 (bufSz k)).toNat = (pk t P).toNat - bufSz k := toNat_sub_of_le (by omega)
  rw [ConLecheX86.Hand.Prove.F7.WcFill.alloc_split (lo := y.lo) (r := pk t P) (B := bufSz k) (k := k) (by omega) h4]
  obtain ⟨k9, hb9, hb10⟩ := ConLecheX86.Hand.Prove.F7.WcFill.c9f_at hk
  refine ConLecheX86.Hand.Prove.F7.WcFill.fill_exit_rspC (KView.withEnv W) hb9
    (ConLecheX86.Hand.Prove.F7.WcFill.c9f_len k9) y x σ φ emp ?F2 cur (pk t P - BitVec.ofNat 64 (bufSz k)) k
    ?hmem ?h15 ?hrcx ?hrsi h16 hk1 hkk ?hbuf ?hwr hrep hacc ?hret
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h15 => exact hB.symm
  case hrcx => exact zx32 hbx hc32
  case hrsi =>
    show s0.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz k) = _
    rw [hsp]
  case hbuf => omega
  case hwr => exact R4.stack_wr harea (by omega) (by omega)
  case hret =>
    intro s1 args1 hargs1 _
    have hae : args1 = args := (Option.some.inj (hargs1.symm.trans hargs))
    rw [hae]
    simp only [ConLecheX86.Hand.Prove.F5.InlineLoopsC.fillOut]
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    have hsp' : (s0.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz k)) =
        pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length) := by rw [hsp, hwl]
    have hal' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat % 16 = 0 := by
      rw [hwl, hbN]; omega
    have hlim' : y.lim.toNat ≤ (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat + 120 := by
      rw [hwl, hbN]; omega
    have hsppk' : (pk t P - BitVec.ofNat 64 (bufSz (args.map (BitVec.ofNat 32)).length)).toNat ≤ (pk t P).toNat := by
      rw [hwl, hbN]; omega
    have h24' : (BitVec.ofNat 64 (bufSz k)).toNat = bufSz (args.map (BitVec.ofNat 32)).length := by
      rw [hwl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB64]
    have h16' : l.w16.toNat = (args.map (BitVec.ofNat 32)).length := by rw [hwl]; exact h16
    refine X86WP.Loop.nil_goto_at hb10 rfl ?_
    xrun hk
    ·
      xend
      exact rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
        (end_any hm (by xent))
    ·
      rename_i hf
      have hte := tag8u_eq htag (by decide) h6
      obtain ⟨ty, body, rfl⟩ := lam_of_tag hte
      obtain ⟨hlty, hlb⟩ := lam_kids_live hwf hhv
      have hbody := lam_body_unit hrep.1 hhv h32
      have hφ1 : 1 ≤ φ := Whnf.fuel_pos hf hφ64
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [Whnf.fuel_sub1 hφ1 hφ64]
      xcut (.peel σ x (φ - 1) mf P cur (args.map (BitVec.ofNat 32)) body 1)
      · refine ⟨f' + 1, R4.com_next W K hC hsp' rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hal' hlim' hsppk'
          (Nat.sub_le _ _) ((R4.nsBody_args hargsA).trans ((R4.ncRest_call (core_lam H.hKC hhv)).trans
            (nlRest_lam hhv (by rw [hs_size, hwl]; omega)))) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl),
          hbx, hcur, by omega, hbody, ?_, h16', hsp', ?_, ?_, hlb, hwsl⟩
        all_goals first | trivial | rfl | omega | (rw [hwl]; omega)
      · refine ⟨{ l with w24 := BitVec.ofNat 64 (bufSz k) }, h16', h24', ?_⟩
        simp only [Fr, LocCells, Buf, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2, hwl]
        rw [← hbp]
        simp only [hS, hB]
        simp only [hsp] at hm
        xsep hm
      · show (φ - 1) * 2 ^ 66 + (2 ^ 64 + 5 + ((args.map (BitVec.ofNat 32)).length - 1)) < n0
        rw [hwl]; omega

set_option maxHeartbeats 16000000 in
/-- **The call at `whnf_core__ns_kw_call`** (an eager tower, or a plain miss inside a phase): `kr_wcore_get` on
`cur` as before the inline arms; a miss goes on at `whnf_core__ns_go` (`ns_go`), a hit to the finish. -/
theorem ns_kwc {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hdi : s0.regs.rdi.toBitVec.toNat = cur) (hφm : φ ≤ mf)
    (hf : y.a.f = false) (a0 b0 : Handle) (happ : σ.store.viewE? cur = some (.app a0 b0))
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h)
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_kw_call") s0
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hcur : LiveE σ.store cur := by unfold LiveE; rw [happ]; rfl
  have hlh : LiveE σ.store h := by unfold LiveE; rw [hhv]; rfl
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hSw : WrOK s0.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hsl : cStackSlack = 1048576 := rfl
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  try xrun hk
  wcallK2 H.get with (⟨y.S, y.B, y.fe, x, σ, φ, y.e, y.lo, y.lim, cur⟩ : KArgs (KView.withEnv W) Handle)
    (frame := F1)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB, hsp]
    xent
  case h14 => exact hS.symm
  case h15 => exact hB.symm
  case hregs => exact ⟨hdi, hcur⟩
  case hrep => exact hrep
  case hn => show φ ≤ fuelTop; omega
  case htop => show φ ≤ fuelTop; omega
  case hlo => exact hlo
  case hneed =>
    show y.lo.toNat + N.ng + 8 ≤ s0.regs.rsp.toBitVec.toNat; rw [hsp]; have := H.hng; omega
  case hacc => exact hacc
  case hxacc => trivial
  case harea =>
    show StackArea y.lo (s0.regs.rsp.toBitVec - 8#64)
    rw [hsp]
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by omega)] <;> omega
  case hal => show s0.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hpk16
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept (end_any hm' (by xent))))
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    have hm1' : probeU y.fe y.e .whnfCore cur σ = .ok (v1, σ1) := hm1
    have hσ : σ1 = σ := probeU_state hm1'
    have hφ1' : φ1 ≤ φ := hφ1
    have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
        .ok (v1, σ1) := by rw [hf]; exact hm1'
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    simp only [hS, hB]
    xrun hk stops ["whnf_core__ns_go"]
    ·
      rename_i hz
      cases v1 with
      | some r1 =>
        obtain ⟨hr1, hl1⟩ := hres1
        obtain ⟨hr0, -, hr132⟩ := live_small hrep1.1 hl1
        exact absurd (Whnf.low32_eq0 hr1 hr132 hz) hr0
      | none =>
      refine R4.exitS_conseq ?ent2 (ns_go W K L hk H f hbelow y R ra t σ1 x1 φ1 mf P cur h k _ ?hn02 hd _ l
        ?hcom2 ?hbx2 (Nat.le_trans hφ1' hφm) (hcur.ext hext1) (hlh.ext hext1) ?hkk2 hk1 h16 h32 ?hh2 hv ?hhv2 hstuck)
      case hn02 => exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hφ1') _) hn0
      case hcom2 =>
        exact R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
          (hloop.trans (ns_miss hp)) hrep1 hgeo1 hext1 hext1_pk
      case hbx2 => exact hbx
      case hkk2 => rw [hσ]; exact hkk
      case hh2 => rw [hσ]; exact hh
      case hhv2 => rw [hσ]; exact hhv
      intro m1 hm1
      refine SepProp.Satisfies.mono ?_ hm1
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB, hsp]
      xent
    ·
      rename_i hz
      cases v1 with
      | none => exact absurd (Whnf.low32_ne0 hres1 hz) id
      | some r1 =>
      obtain ⟨hr1, hl1⟩ := hres1
      have hr132 : r1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      xcut (.finish σ1 x1 φ1 P r1)
      · exact ⟨f, R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk hφ1'
          (hloop.trans (ns_hit hp)) hrep1 hgeo1 hext1 hext1_pk, zx32 hr1 hr132, hl1⟩
      · refine ⟨l, ?_⟩
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
          StoreCells2]
        rw [← hbp]
        simp only [hS, hB]
        simp only [hsp] at hm
        xsep hm
      · show φ1 * 2 ^ 66 + 2 ^ 64 < n0
        omega

set_option maxHeartbeats 4000000 in
/-- **The hit head `whnf_core__ns_kw_hit`** of the inline arms: `rax` holds the memo's answer `r` of the plain
probe (`probeU` at `cur`, the state unchanged); `r13 = r` and the finish. -/
theorem ns_kwh {k0 : Nat} (hk : XInfixAt code k0) (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp)
    (ra : Int64) (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle)
    (cur h : Nat) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s0)
    (hf : y.a.f = false) (a0 b0 : Handle) (happ : σ.store.viewE? cur = some (.app a0 b0))
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false) (r : Handle) (hr : s0.regs.rax.toBitVec.toNat = r)
    (hpr : probeU y.fe y.e .whnfCore cur σ = .ok (some r, σ)) (hl : LiveE σ.store r) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_kw_hit") s0
      (SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ y.e ∗
        memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R)) := by
  refine exit_runs (fun m0 hm0 => ?_)
  have hC := hcom
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, -, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hcom
  xgoto hk hm0
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
      .ok (some r, σ) := by rw [hf]; exact hpr
  have hr32 : r < 2 ^ 32 := hl.lt32 hrep.1.wf
  simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
  rw [← hbp]
  simp only [hS, hB]
  xrun hk
  xcut (.finish σ x φ P r)
  · exact ⟨f, R4.com_next W K hC hsp rfl rfl rfl rfl (by first | rfl | exact hdf) hkept hsp16 hlimsp hsppk
      (Nat.le_refl _) (hloop.trans (ns_hit hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl),
      zx32 hr hr32, hl⟩
  · refine ⟨l, ?_⟩
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell,
      StoreCells2]
    rw [← hbp]
    simp only [hS, hB]
    xsep hm
  · show φ * 2 ^ 66 + 2 ^ 64 < n0
    omega

/-- The region's memory at the inline arms, as `kr_wcore_get`'s cells of the knot view's ghost and a frame
(`WcT2`'s equation, with the frame's words and the stack area as the rest). -/
theorem kw_mem {S B : BitVec 64} {x : KImg (KView.withEnv W)} {lim : BitVec 64} {φ : Nat} {F M R Fr2 : SepProp}
    {a : ConLecheX86.F2.Prove.Kept.WcoreGet.Args}
    (heq : (KCells (KView.withEnv W) S B x ∗ KnotWords S lim φ false ∗ (F ∗ M ∗ R)) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B a ∗ Fr2)) :
    (F ∗ (KCells (KView.withEnv W) S B x ∗ KnotWords S lim φ false ∗ M) ∗ R) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells S B a ∗ Fr2) := by
  rw [← heq]; ac_rfl

set_option maxHeartbeats 4000000 in
/-- **The miss head `whnf_core__ns_kw_miss`** of the inline arms, over the ghost `a` of `WcT2` (plain read `0`):
outside a phase on to `whnf_core__ns_go` with the model's probe answering `none` (`ns_go`), inside one the call
(`ns_kwc`). -/
theorem ns_kwm {k0 : Nat} (hk : XInfixAt code k0) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur h k : Nat)
    (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 ≤ n0) (hd : y.a.d < 2 ^ 64)
    (s0 : MachineData) (l : Loc)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s0)
    (hbx : s0.regs.rbx.toBitVec.toNat = cur) (hdi : s0.regs.rdi.toBitVec.toNat = cur) (hφm : φ ≤ mf)
    (hf : y.a.f = false) (he : y.e = false) (a0 b0 : Handle) (happ : σ.store.viewE? cur = some (.app a0 b0))
    (hkk : Red.numArgsS σ.store cur 0 = some k) (hk1 : 1 ≤ k)
    (h16 : l.w16.toNat = k) (h32 : l.w32.toNat = h)
    (hh : Red.appFnS σ.store cur = some h) (hv : NodeE) (hhv : σ.store.viewE? h = some hv)
    (hstuck : Red.isStuckHeadN hv = false)
    (a : ConLecheX86.F2.Prove.Kept.WcoreGet.Args) (Fr2 : SepProp)
    (heq : (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ false ∗
      (Fr ra t y.a.d y.a.f l P ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat) ∗ R)) =
      (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells y.S y.B a ∗ Fr2))
    (hn : a.n < 2 ^ 64)
    (hmissW : a.n = 0 → probeU y.fe false .whnfCore cur σ = .ok (none, σ)) :
    ExitS (fun a s' => Runs a s'
      ((cuts W K L (f + 1) y R ra t).Tgt ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__ns_kw_miss") s0
      (SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec a ∗
        Fr2)) := by
  have hC := hcom
  obtain ⟨hS14, hB15, -, -, -, -, -, hsp, -, -, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk, -, -, -, -, -, -, hrep,
    -, -, hacc, -, -⟩ := hC
  have hS : y.S = s0.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s0.regs.r15.toBitVec := by rw [h15, hB15]
  have hSr : RdOK s0.regs.r14.toBitVec 4096 := RdOK.of_wr (hS ▸ hacc.1.1)
  have hback : ∀ m, SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
      KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R) m ↔
      SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s0.regs.r14.toBitVec s0.regs.r15.toBitVec a ∗
        Fr2) m := by
    intro m
    rw [he, kw_mem W heq, hS, hB]
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  refine ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace.miss_ns hk a Fr2 s0 hSr hn ?_ ?_
  · intro fl dm hn0'
    have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
        .ok (none, σ) := by rw [hf, he]; exact hmissW hn0'
    refine R4.exitS_conseq (fun m hm => (hback m).mpr hm)
      (ns_go W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd { s0 with status := fl, dmem := dm } l ?_ hbx
        hφm ?_ ?_ hkk hk1 h16 h32 hh hv hhv hstuck)
    · exact R4.com_next W K hcom hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
        (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
    · unfold LiveE; rw [happ]; rfl
    · unfold LiveE; rw [hhv]; rfl
  · intro fl dm _
    refine R4.exitS_conseq (fun m hm => (hback m).mpr hm)
      (ns_kwc W K L hk H f hbelow y R ra t σ x φ mf P cur h k n0 hn0 hd { s0 with status := fl, dmem := dm } l ?_
        hbx hdi hφm hf a0 b0 happ hkk hk1 h16 h32 hh hv hhv hstuck)
    exact R4.com_next W K hcom hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
      (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)

set_option maxHeartbeats 16000000 in
/-- **The not-stuck spine**: the lookup, buffer A, the fill loop, the head (a λ inline, else `whnf_core`), then
the head itself back (`whnf_core__same_h`, by `same_h`), the peel or the non-λ spine. -/
theorem r_ns {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (k h : Nat)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.ns σ x φ m P cur k h) := by
  revert m; intro mf
  xenterE hk
  obtain ⟨f, hC, hbx, hφm, ⟨a0, b0, happ⟩, hh, hkk, ⟨hv, hhv, hstuck⟩⟩ := hpre
  have hC0 := hC
  obtain ⟨hS14, hB15, hal8, harea, hlo, hlimt, htop, hsp, hbp, h12, h14, h15, hdf, hkept, hsp16, hlimsp, hsppk,
    hP120, rfl, hyφ, hφy, -, hmod, hrep, hgeo, hext, hacc, hlive, hcP⟩ := hC0
  clear hmem
  refine wpS_exists (fun l => ?_)
  refine wpS_pure_and (fun h16 => ?_)
  refine wpS_pure_and (fun h32 => ?_)
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, hS14]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, hB15]
  have hwf := hrep.1.wf
  have hcur : LiveE σ.store cur := by unfold LiveE; rw [happ]; rfl
  have hlh : LiveE σ.store h := by unfold LiveE; rw [hhv]; rfl
  have hc32 : cur < 2 ^ 32 := hcur.lt32 hwf
  have hk1 : 1 ≤ k := R4.numArgs_pos happ hkk
  have hloop := ns_loop (L := L) (fe := y.fe) (e := y.e) (k := K y.fe f y.e) (d := y.a.d) (c := y.a.f) (m := mf)
    (P := P) happ hh hhv hstuck
  have hslack : y.lo.toNat + 120 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; omega
  obtain ⟨hsr, hsw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard hslack
  have hfr : fb t = t.regs.rsp.toBitVec - BitVec.ofNat 64 120 := rfl
  rw [← hfr, ← hbp] at hsr hsw
  have hpkN := pk_toNat t P hP120
  have hSw : WrOK s.regs.r14.toBitVec 4096 := hS ▸ hacc.1.1
  have hpk16 : (pk t P).toNat % 16 = 0 := hsp16
  have hsl : cStackSlack = 1048576 := rfl
  have hdi0 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = cur := zx32 hbx hc32
  have hSr : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hSw
  have hBacc : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := hB ▸ hacc.1.2.1
  have hBrd : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := RdOK.of_wr hBacc
  rcases Bool.eq_false_or_eq_true y.e with he | he
  ·
    simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← hbp]
    simp only [hS, hB, he, Bool.toNat_true]
    xrun hk stops ["whnf_core__ns_go", "whnf_core__ns_kw_call"]
    ·
      show ExitS _ (Kraken.Labels.label! "whnf_core__ns_go") _ _
      have hf : y.a.f = true := R4.cheap_true (by assumption)
      have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
          .ok (none, σ) := by rw [hf]; rfl
      refine R4.exitS_conseq ?_ (ns_go W K L hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_
        hφm hcur hlh hkk hk1 h16 h32 hh hv hhv hstuck)
      · intro m1 hm1
        refine SepProp.Satisfies.mono ?_ hm1
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
        rw [← hbp]
        simp only [hS, hB, he, Bool.toNat_true]
        xent
      · simp only [fuelOf, rank]; omega
      · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
          (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
      · exact hbx
    · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_call") _ _
      have hf : y.a.f = false := R4.cheap_false (by assumption)
      refine R4.exitS_conseq ?_ (ns_kwc W K L hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_ ?_ hφm hf a0 b0
        happ hkk hk1 h16 h32 hh hv hhv hstuck)
      · intro m1 hm1
        refine SepProp.Satisfies.mono ?_ hm1
        simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
        rw [← hbp]
        simp only [hS, hB, he, Bool.toNat_true]
        xent
      · simp only [fuelOf, rank]; omega
      · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
          (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
      · exact hbx
      · exact hdi0
  ·
    obtain ⟨a, Fr2, heq, hah, hae, haus, hl2, hl5, hl32, hsok, han, hRB, hRT, hhit, hmiss⟩ :=
      H.t2 y.S y.B y.lim φ y.fe x σ cur (Fr ra t y.a.d y.a.f l P ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat) ∗ R)
        hrep hcur hacc
    have hback : ∀ m, SepProp.Satisfies (Fr ra t y.a.d y.a.f l P ∗ (KCells (KView.withEnv W) y.S y.B x ∗
        KnotWords y.S y.lim φ y.e ∗ memRegion y.lo ((pk t P).toNat - y.lo.toNat)) ∗ R) m ↔
        SepProp.Satisfies (ConLecheX86.F2.Prove.Kept.WcoreGet.Cells s.regs.r14.toBitVec s.regs.r15.toBitVec a ∗ Fr2) m := by
      intro m
      rw [he, kw_mem W heq, hS, hB]
    have hj0 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat < x.img.us.length := by rw [hdi0, ← haus]; omega
    rcases Bool.eq_false_or_eq_true (ConLecheX86.F2.Prove.Kept.smallU x.img.us cur) with hs0 | hs0
    ·
      have htag : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat 0#32)) - 5#32) = false := by
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi0, hs0]; rfl
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB, he, Bool.toNat_false]
      xrun hk stops ["whnf_core__ns_go", "whnf_core__ns_kw_t2m", "whnf_core__ns_kw_hit", "whnf_core__ns_kw_miss"]
      ·
        show ExitS _ (Kraken.Labels.label! "whnf_core__ns_go") _ _
        have hf : y.a.f = true := R4.cheap_true (by assumption)
        have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
            .ok (none, σ) := by rw [hf]; rfl
        refine R4.exitS_conseq ?_ (ns_go W K L hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_
          hφm hcur hlh hkk hk1 h16 h32 hh hv hhv hstuck)
        · intro m1 hm1
          refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; omega
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
            (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · exact hbx
      · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_t2m") _ _
        have hf : y.a.f = false := R4.cheap_false (by assumption)
        refine R4.exitS_conseq (fun m1 hm1 => (hback m1).mp ?_) (ConLecheX86.F2.Prove.Kept.WcoreGet.InPlace.t2m_ns hk a Fr2 _ ?_
          (by rw [hah]; exact hc32) hsok ?_ hRT (by rw [hah, haus]; exact hs0) ?_ ?_)
        · refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · rw [hah]; exact hdi0
        · exact hSr
        · intro va vc vd fl dm _ hp0
          refine ns_kwm W K L hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_ ?_ hφm hf he a0 b0 happ hkk hk1
            h16 h32 hh hv hhv hstuck a Fr2 heq han (hmiss hp0)
          · simp only [fuelOf, rank]; omega
          · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
              (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
          · exact hbx
          · exact hdi0
        · intro va vc vd fl dm hva hp0
          refine R4.exitS_conseq (fun m1 hm1 => (hback m1).mpr hm1) (ns_kwh W K L hk f y R ra t σ x φ mf P cur h _ ?_ _ l ?_
            hf a0 b0 happ hh hv hhv hstuck _ ?_ ?_ (hhit hp0).2)
          · simp only [fuelOf, rank]; omega
          · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
              (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
          · exact hva
          · rw [he]; exact (hhit hp0).1
      ·
        simp only [htag, Bool.false_eq_true] at *
    ·
      have hj5 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5 < x.img.us.length := by
        rw [hdi0]; have := hl5 (by rw [haus]; exact hs0); rw [haus] at this; omega
      have hp : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = (x.img.us.getD (cur + 5) 0#32).toNat := by
        rw [ConLecheX86.F2.Prove.Kept.WcoreGet.plain_big (x := a) (by rw [haus, hah]; exact hs0), haus, hah]
      simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← hbp]
      simp only [hS, hB, he, Bool.toNat_false]
      xrun hk stops ["whnf_core__ns_go", "whnf_core__ns_kw_t2m", "whnf_core__ns_kw_hit", "whnf_core__ns_kw_miss"]
      ·
        show ExitS _ (Kraken.Labels.label! "whnf_core__ns_go") _ _
        have hf : y.a.f = true := R4.cheap_true (by assumption)
        have hp : (if !y.a.f then probeU y.fe y.e .whnfCore cur else Pure.pure none : RM (Option Handle)) σ =
            .ok (none, σ) := by rw [hf]; rfl
        refine R4.exitS_conseq ?_ (ns_go W K L hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_ hd _ l ?_ ?_
          hφm hcur hlh hkk hk1 h16 h32 hh hv hhv hstuck)
        · intro m1 hm1
          refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; omega
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _)
            (hloop.trans (ns_miss hp)) hrep (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · exact hbx
      ·
        have hu : (2#32).ult (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat 0#32)) - 5#32) = false := by assumption
        rw [ConLecheX86.F2.Prove.Kept.TypeGet.tag_ult, hdi0, hs0] at hu
        exact absurd hu (by decide)
      · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_hit") _ _
        have hf : y.a.f = false := R4.cheap_false (by assumption)
        have hnz : (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32 == 0#32) = false := by assumption
        rw [hdi0] at hnz
        have hne : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a ≠ 0 := by
          rw [hp]; intro h0
          have : x.img.us.getD (cur + 5) 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
          rw [this] at hnz; exact absurd hnz (by decide)
        refine R4.exitS_conseq ?_ (ns_kwh W K L hk f y R ra t σ x φ mf P cur h _ ?_ _ l ?_ hf a0 b0 happ hh hv hhv hstuck
          _ ?_ ?_ (hhit hne).2)
        · intro m1 hm1
          refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; omega
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
            (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · show (BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32)).toNat = _
          rw [hdi0, BitVec.toNat_setWidth, hp]
          have := (x.img.us.getD (cur + 5) 0#32).isLt
          omega
        · rw [he]; exact (hhit hne).1
      · show ExitS _ (Kraken.Labels.label! "whnf_core__ns_kw_miss") _ _
        have hf : y.a.f = false := R4.cheap_false (by assumption)
        have hz : x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat + 5) 0#32 = 0#32 := by assumption
        rw [hdi0] at hz
        have hp0 : ConLecheX86.F2.Prove.Kept.WcoreGet.plain a = 0 := by rw [hp, hz]; rfl
        refine R4.exitS_conseq (fun m1 hm1 => (hback m1).mp ?_) (ns_kwm W K L hk H f hbelow y R ra t σ x φ mf P cur h k _ ?_
          hd _ l ?_ ?_ ?_ hφm hf he a0 b0 happ hkk hk1 h16 h32 hh hv hhv hstuck a Fr2 heq han (hmiss hp0))
        · refine SepProp.Satisfies.mono ?_ hm1
          simp only [Fr, LocCells, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← hbp]
          simp only [hS, hB, he, Bool.toNat_false]
          xent
        · simp only [fuelOf, rank]; omega
        · exact R4.com_next W K hC hsp rfl rfl rfl rfl hdf hkept hsp16 hlimsp hsppk (Nat.le_refl _) rfl hrep
            (KGeom.refl _) (Store.Ext.refl _) (fun _ _ _ => rfl)
        · exact hbx
        · exact hdi0

end ConLecheX86.F2.Prove.F7.WhnfCore

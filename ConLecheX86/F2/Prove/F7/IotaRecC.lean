import ConLecheX86Text.Version14
import ConLecheX86.F2.Prove.F7.IotaRecBase
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.F2.Prove.F7.IotaBCallees
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F7.IotaRecC
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7.IotaB (IsName BufOK BufCells BufAcc hs)

namespace ConLecheX86.F2.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.Prove.F7.IotaRec.RC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

open_if_ns ConLecheX86.F2.Prove.F7

/-! ## The model of region C -/

section Model

variable (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat)

/-- The part of `iotaRecH` after the comparand levels and the defeq of the arguments: the constructor's type, the
telescope's certificates, the index check (the model's text from `let tyCtor`). -/
noncomputable def segTail (cj usj : Handle) (mI rP cnP : Nat) (argsL margsL : List Handle) : RM Bool := do
  let tyCtor ← constTyAtFH fe (constTyComputeF2 fe) (← mkEF2 (.const cj usj))
  if ← iotaCertsFullHF2 fe eager k d tyCtor margsL then
    iotaIndexOkHF2 fe eager k d mI rP cnP tyCtor margsL ((argsL.take mI).drop rP)
  else pure false

/-- The part of `iotaRecH` from the comparand arguments on (given them). -/
noncomputable def segDeq (cj usj : Handle) (mI rP cnP : Nat) (argsL margsL : List Handle) (cmpArgs : List Handle) : RM Bool := do
  if ← defEqListH fe eager k d (margsL.take cnP) cmpArgs then
    segTail fe eager k d cj usj mI rP cnP argsL margsL
  else pure false

/-- The comparand arguments by the fire's kind (the model's `match rl.fire`). -/
noncomputable def cmpArgsM (lps usL : List Handle) (rP cnP : Nat) (argsL : List Handle) : RecRuleFireH → RM (List Handle)
  | .nested _ pins => pinArgsHF2 lps usL (argsL.take rP) (rP - 1) pins
  | .plain => pure (argsL.take cnP)
  | .levels _ => pure (argsL.take cnP)

/-- The part of `iotaRecH` after the level comparison passed. -/
noncomputable def segArgs (cj usj : Handle) (lps usL : List Handle) (mI rP cnP : Nat) (fire : RecRuleFireH)
    (args margs : Array Handle) : RM Bool := do
  let argsL := args.toList.take (mI + 1)
  let margsL := margs.toList
  let cmpArgs ← cmpArgsM lps usL rP cnP argsL fire
  segDeq fe eager k d cj usj mI rP cnP argsL margsL cmpArgs

/-- **Region C's model**: `iotaRecH`'s run after `iotaCase3H` answered `true`, up to the value of `ok`. -/
noncomputable def segC (cj usj : Handle) (lps usL : List Handle) (mI rP cnP : Nat) (fire : RecRuleFireH)
    (args margs : Array Handle) (cmpLvls : List Handle) : RM Bool := do
  let oL ← isEquivListLHF2 (← Red.lsView usj) cmpLvls
  ConLecheX86.Prove.F7.IotaRec.RC.contL (segArgs fe eager k d cj usj lps usL mI rP cnP fire args margs) oL

/-- `segC` is the model's text: the block of `iotaRecH` after `if ← iotaCase3H ... then`, by `rfl`. -/
theorem segC_eq (cj usj : Handle) (cv : CValH) (usL : List Handle) (mI rP cnP : Nat) (rl : RecRuleH)
    (args margs : Array Handle) (cmpLvls : List Handle) :
    segC fe eager k d cj usj cv.lps usL mI rP cnP rl.fire args margs cmpLvls =
      (do
        let oL ← isEquivListLHF2 (← Red.lsView usj) cmpLvls
        if ← Red.fueled oL then do
          let argsL := args.toList.take (mI + 1)
          let margsL := margs.toList
          let cmpArgs : List Handle ←
            match rl.fire with
            | .nested _ pins => pinArgsHF2 cv.lps usL (argsL.take rP) (rP - 1) pins
            | .plain => pure (argsL.take cnP)
            | .levels _ => pure (argsL.take cnP)
          if ← defEqListH fe eager k d (margsL.take cnP) cmpArgs then do
            let tyCtor ← constTyAtFH fe (constTyComputeF2 fe) (← Red.mkEF2 (.const cj usj))
            if ← iotaCertsFullHF2 fe eager k d tyCtor margsL then
              iotaIndexOkHF2 fe eager k d mI rP cnP tyCtor margsL ((argsL.take mI).drop rP)
            else pure false
          else pure false
        else pure false : RM Bool) := by
  unfold segC ConLecheX86.Prove.F7.IotaRec.RC.contL segArgs cmpArgsM segDeq segTail
  cases rl.fire <;> rfl

end Model

/-! ## Runs of the monad -/

section Runs

variable {α β : Type}

/-- A store read that succeeds leaves the state. -/
theorem readS_run {f : Store → Option α} {σ : RState} {a : α} (h : f σ.store = some a) :
    Red.readS f σ = .ok (a, σ) := by
  simp only [Red.readS, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure, StateT.pure,
    Except.pure, Except.bind, h]

theorem lsView_run {σ : RState} {h : Handle} {L : List Handle} (hv : σ.store.viewLs? h = some L) :
    Red.lsView h σ = .ok (L, σ) := readS_run hv

theorem mkE_hit {σ : RState} (hwf : σ.store.WF) {h : Handle} {v : NodeE} (hv : σ.store.viewE? h = some v) :
    Red.mkEF2 v σ = .ok (h, σ) := by
  have hn : σ.store.node? h = some (.e v) := ConLecheX86.Link.node?_of_viewE hv
  have hi : σ.store.index[Node.e v]? = some h := (hwf.index _ _).mpr hn
  have hin : σ.store.internE2 v = some (h, σ.store) := by
    unfold Store.internE2 Store.intern2
    rw [hi]
  simp only [Red.mkEF2, Red.runW, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
    StateT.pure, Except.pure, Except.bind, hin, set, MonadStateOf.set, StateT.set]

end Runs

section Leq

variable {A B : List Handle} {i : Nat} {σ σ' : RState} {after : RM Bool}

/-- The model's walk at the tails `i`: one comparison. -/
theorem isEquivList_drop (hA : i < A.length) (hB : i < B.length) :
    isEquivListLHF2 (A.drop i) (B.drop i) = (do
      match ← isEquivLHF2 A[i] B[i] with
      | none => pure none
      | some false => pure (some false)
      | some true => isEquivListLHF2 (A.drop (i + 1)) (B.drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons hA, List.drop_eq_getElem_cons hB]
  rfl

/-- `lvl_equiv` answered 1: the next pair. -/
theorem leqR_true (hA : i < A.length) (hB : i < B.length) (h : isEquivLHF2 A[i] B[i] σ = .ok (some true, σ')) :
    (isEquivListLHF2 (A.drop i) (B.drop i) >>= ConLecheX86.Prove.F7.IotaRec.RC.contL after) σ =
      (isEquivListLHF2 (A.drop (i + 1)) (B.drop (i + 1)) >>= ConLecheX86.Prove.F7.IotaRec.RC.contL after) σ' := by
  rw [isEquivList_drop hA hB, bind_assoc, RM.bind_ok h]

/-- `lvl_equiv` answered 0: region C answers `false`. -/
theorem leqR_false (hA : i < A.length) (hB : i < B.length) (h : isEquivLHF2 A[i] B[i] σ = .ok (some false, σ')) :
    (isEquivListLHF2 (A.drop i) (B.drop i) >>= ConLecheX86.Prove.F7.IotaRec.RC.contL after) σ = .ok (false, σ') := by
  rw [isEquivList_drop hA hB, bind_assoc, RM.bind_ok h]
  rfl

theorem leqR_end (hA : A.length = i) (hB : B.length = i) :
    (isEquivListLHF2 (A.drop i) (B.drop i) >>= ConLecheX86.Prove.F7.IotaRec.RC.contL after) σ = after σ := by
  rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  rfl

/-- One list done, the other not: region C answers `false`. -/
theorem leqR_ne (hi : i = min A.length B.length) (hne : A.length ≠ B.length) :
    (isEquivListLHF2 (A.drop i) (B.drop i) >>= ConLecheX86.Prove.F7.IotaRec.RC.contL after) σ = .ok (false, σ) := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have e1 : A.drop i = [] := List.drop_eq_nil_of_le (by omega)
    obtain ⟨b, bs, e2⟩ : ∃ b bs, B.drop i = b :: bs :=
      List.exists_cons_of_ne_nil (by intro he; have := List.drop_eq_nil_iff.mp he; omega)
    rw [e1, e2]
    rfl
  · have e1 : B.drop i = [] := List.drop_eq_nil_of_le (by omega)
    obtain ⟨a, as, e2⟩ : ∃ a as, A.drop i = a :: as :=
      List.exists_cons_of_ne_nil (by intro he; have := List.drop_eq_nil_iff.mp he; omega)
    rw [e1, e2]
    rfl

end Leq

section Pin

variable {γ : Type} {lps us A pins : List Handle} {t : Nat} {kont : List Handle → RM γ}

noncomputable def pinRest {γ : Type} (lps us A : List Handle) (t : Nat) (pins : List Handle) (kont : List Handle → RM γ) (j : Nat)
    (rs : List Handle) : RM γ :=
  pinArgsHF2 lps us A t (pins.drop j) >>= fun rs' => kont (rs ++ rs')

theorem pinR_start : (pinArgsHF2 lps us A t pins >>= kont) = pinRest lps us A t pins kont 0 [] := by
  unfold pinRest; rfl

/-- One pin: `inst_lparams`, then `inst_spine`. -/
theorem pinR_step {j : Nat} {rs : List Handle} {σ σ₁ σ₂ : RState} {pi r : Handle} (hj : j < pins.length)
    (h1 : Red.instLPHF2 lps us pins[j] σ = .ok (pi, σ₁)) (h2 : Red.instSpineHF2 A t pi σ₁ = .ok (r, σ₂)) :
    pinRest lps us A t pins kont j rs σ = pinRest lps us A t pins kont (j + 1) (rs ++ [r]) σ₂ := by
  unfold pinRest
  rw [List.drop_eq_getElem_cons hj]
  show ((Red.instLPHF2 lps us pins[j] >>= fun pi => Red.instSpineHF2 A t pi >>= fun r =>
      pinArgsHF2 lps us A t (pins.drop (j + 1)) >>= fun rs' => pure (r :: rs')) >>= fun rs' => kont (rs ++ rs')) σ = _
  rw [bind_assoc, RM.bind_ok h1, bind_assoc, RM.bind_ok h2, bind_assoc]
  simp only [pure_bind, List.append_assoc, List.singleton_append]

/-- The pins done: the comparand arguments are the answers. -/
theorem pinR_end {j : Nat} {rs : List Handle} (hj : pins.length ≤ j) :
    pinRest lps us A t pins kont j rs = kont rs := by
  unfold pinRest
  rw [List.drop_eq_nil_of_le hj]
  show (pure [] >>= fun rs' => kont (rs ++ rs')) = kont rs
  rw [pure_bind, List.append_nil]

end Pin

/-- **The text's form of `defEqListH`**: the first `min |as| |bs|` pairs, then the lengths. -/
theorem defEqListH_split (fe : EnvV) (eager : Bool) (k : KnotH) (d : Nat) :
    ∀ (as bs : List Handle),
      defEqListH fe eager k d as bs =
        (defEqListH fe eager k d (as.take (min as.length bs.length)) (bs.take (min as.length bs.length)) >>=
          fun r => pure (r && as.length == bs.length))
  | [], [] => by
    show (pure true : RM Bool) = (pure true >>= fun r => pure (r && true))
    rw [pure_bind]; rfl
  | [], _ :: _ => by
    show (pure false : RM Bool) = (pure true >>= fun r => pure (r && false))
    rw [pure_bind]; rfl
  | _ :: _, [] => by
    show (pure false : RM Bool) = (pure true >>= fun r => pure (r && false))
    rw [pure_bind]; rfl
  | a :: as, b :: bs => by
    have ih := defEqListH_split fe eager k d as bs
    simp only [List.length_cons, Nat.succ_min_succ, List.take_succ_cons]
    show (k.defeq d a b >>= fun c => if c = true then defEqListH fe eager k d as bs else pure false : RM Bool) =
      ((k.defeq d a b >>= fun c => if c = true then defEqListH fe eager k d (as.take (min as.length bs.length))
          (bs.take (min as.length bs.length)) else pure false) >>=
        fun r => pure (r && (as.length + 1 == bs.length + 1)))
    rw [bind_assoc]
    congr 1
    funext c
    cases c
    · show (pure false : RM Bool) = (pure false >>= fun r => pure (r && _))
      rw [pure_bind]; rfl
    · show defEqListH fe eager k d as bs = (defEqListH fe eager k d _ _ >>= fun r => pure (r && _))
      rw [ih]
      rw [show (as.length + 1 == bs.length + 1) = (as.length == bs.length) by
        cases h : (as.length == bs.length) <;> simp_all]

/-- `defeq_list` answered `r` on the first `m` pairs: the comparison's answer, then the length test. -/
theorem deqR {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {as bs : List Handle} {σ σ' : RState} {r : Bool}
    {kont : RM Bool}
    (h : defEqListH fe eager k d (as.take (min as.length bs.length)) (bs.take (min as.length bs.length)) σ =
      .ok (r, σ')) :
    (do if ← defEqListH fe eager k d as bs then kont else pure false : RM Bool) σ =
      (if (r && as.length == bs.length) = true then kont else pure false) σ' := by
  rw [defEqListH_split, bind_assoc, RM.bind_ok h]
  rfl

/-! ## Part 2: facts of the store and the environment that region C reads (no frame) -/

section Store

/-- A level list node in the image: its span, its count, its cells. -/
theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {L : List Handle}
    (hv : st.viewLs? h = some L) :
    h + 2 * (2 + (L.length + 1) / 2) ≤ img.top ∧ img.top ≤ img.us.length ∧ L.length < 2 ^ 32 ∧ h < 2 ^ 32 ∧
      u64At img.us (h + 2) = BitVec.ofNat 64 L.length ∧
      ∀ i (hi : i < L.length), (img.us.getD (h + 4 + i) 0).toNat = L[i] := by
  obtain ⟨ent, he, hn⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewLs hv)
  have hsp := (hok.wf2.span h ent he).2
  rw [hn] at hsp
  have hfit := hok.wf.fits h ent he
  rw [hn] at hfit
  have hfo := (hok.arena.node h ent he).2
  rw [hn] at hfo
  obtain ⟨h1, h2⟩ := hfo
  have htop := hok.top
  have hle := hok.wf.top_le
  have hcap := hok.wf.cap_le
  have hlen := hok.arena.len
  have hb := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewLs hv)).2
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false, handle_eq] at hsp
  simp only [Node.fits, decide_eq_true_eq] at hfit
  exact ⟨by rw [htop]; omega, by rw [htop, hlen]; exact hle, hfit, hb, h1, h2⟩

/-- The count unit of a level list node. -/
theorem ls_count_unit {us : List (BitVec 32)} {h n : Nat} (hc : u64At us (h + 2) = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 32) : (BitVec.setWidth 64 (us.getD (h + 2) 0#32)).toNat = n := by
  have e1 : (us.getD (h + 2) 0#32).toNat = ConLecheX86.Prove.Store.fld (u64At us (h + 2)) 0 32 :=
    (fld_u64At_loU us (h + 2)).symm
  rw [BitVec.toNat_setWidth, e1, hc]
  unfold ConLecheX86.Prove.Store.fld
  simp only [BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
  omega

theorem ls_holds {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {L : List Handle}
    (hv : st.viewLs? h = some L) (e : EnvImg) {n : Nat} (hn : n ≤ L.length) :
    ConLecheX86.F2.Prove.F7.KLoc.Holds img e n L (KLoc.arena (h + 4)) := by
  obtain ⟨hs, -, -, -, -, hc⟩ := ls_facts hok hv
  refine ⟨by omega, fun i hi => ?_⟩
  rw [hc i (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- The address of a level list's payload: `16(%r15, us, 4)`. -/
theorem ls_addr (B : BitVec 64) {u : BitVec 64} {h : Nat} (hu : u.toNat = h) (_hh : h < 2 ^ 32) :
    KLoc.addr B (.arena (h + 4)) = B + u * 4#64 + 16#64 := by
  show B + BitVec.ofNat 64 (4 * (h + 4)) = _
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hu]
  omega

/-- A const node: its field word is `pack n us`; its level list is a level
list node that decodes, below it. -/
theorem const_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {H n us : Nat}
    (hv : st.viewE? H = some (.const n us)) :
    u64At img.us (H + 2) = pack n us ∧ H + 4 ≤ img.us.length ∧ H < 2 ^ 32 ∧ us < 2 ^ 32 ∧ n < 2 ^ 32 ∧
      ∃ L, st.viewLs? us = some L := by
  obtain ⟨ent, he, hn⟩ := viewE_entry hv
  have hfo := (hok.arena.node H ent he).2
  rw [hn] at hfo
  have hsp := (hok.wf.span H ent he).2
  rw [hn] at hsp
  have htop := hok.top
  have hle := hok.wf.top_le
  have hcap := hok.wf.cap_le
  have hlen := hok.arena.len
  have hb := (handle_bounds hok.wf (ConLecheX86.Link.node?_of_viewE hv)).2
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hok.wf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨nn, lus, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  obtain ⟨hnH, -⟩ := ConLecheX86.Link.below_eq_some.mp hN
  obtain ⟨husH, hL'⟩ := ConLecheX86.Link.below_eq_some.mp hL
  obtain ⟨hs, hvs, -, -⟩ := ConLecheX86.Link.decodeLs_inv hL'
  simp only [Node.words, handle_eq] at hsp hnH husH
  exact ⟨hfo, by omega, hb, by omega, by omega, hs, hvs⟩

end Store

/-! ## A u32 load inside a word list (the text's `movl (%rax,%rbx,4)` over the arena or ENV) -/

section Load

/-- A 32-bit load at u32 index `m` of a word list: the cell `u32W ws m` (either half of word `m / 2`). -/
theorem MemRd.of_words64_u32 {P F : SepProp} {a ea : BitVec 64} {ws : List (BitVec 64)} {m : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hk : ea = a + BitVec.ofNat 64 (4 * m)) (hm : m / 2 < ws.length)
    (h64 : 4 * m < 2 ^ 64) :
    X86WP.MemRd (Satisfies P) ea .W32 (BitVec.ofNat 32 (u32W ws m)) := by
  have hoff : (ea - a).toNat = 4 * m := by
    subst hk
    rw [show a + BitVec.ofNat 64 (4 * m) - a = BitVec.ofNat 64 (4 * m) by bv_omega, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have hr := ConLecheX86.Prove.Store.MemRd.of_words64_in_low (w := .W32) h hoff (by omega) (by omega)
    have e1 : 4 * m / 8 = m / 2 := by omega
    rw [e1] at hr
    have e2 : (ws.getD (m / 2) 0#64).setWidth (Width.W32).bits = BitVec.ofNat 32 (u32W ws m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, u32W, h0, Nat.mul_zero, Nat.pow_zero,
        Nat.div_one, Nat.mod_mod]
    rw [e2] at hr
    exact hr
  · have hr := ConLecheX86.Prove.Store.MemRd.of_words64_in_at (w := .W32) h hoff (by omega) (by simp only [Width.bytes]; omega)
      (by omega)
    have e1 : 4 * m / 8 = m / 2 := by omega
    have e3 : 4 * m % 8 = 4 := by omega
    rw [e1, e3] at hr
    have e2 : ((ws.getD (m / 2) 0#64) >>> (8 * 4)).setWidth (Width.W32).bits = BitVec.ofNat 32 (u32W ws m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u32W, h1,
        Nat.shiftRight_eq_div_pow, Nat.mod_mod]
    rw [e2] at hr
    exact hr

end Load

/-! ## The environment's lists -/

section EnvLists

/-- `u32At` is `u32W` (the walks' reader, from the area's start). -/
theorem u32At_eq (ws : List (BitVec 64)) (p m : Nat) : u32At ws p m = u32W ws (2 * p + m) := by
  unfold u32At u32W ConLecheX86.Prove.Store.fld
  have e1 : p + m / 2 = (2 * p + m) / 2 := by omega
  have e2 : m % 2 = (2 * p + m) % 2 := by omega
  rw [e1, e2]
  rfl

/-- The u32 count of a counted list (`movl (%r13)` at its first word). -/
theorem listAt_count {ws : List (BitVec 64)} {lim p : Nat} {L : List Handle} (hl : ListAt ws lim p L) :
    u32W ws (2 * p) = L.length := by
  have := hl.2.1
  rw [u32At_eq, Nat.add_zero] at this
  exact this

/-- A counted list's element `i` (`movl 4(%r13, i, 4)`). -/
theorem listAt_elem {ws : List (BitVec 64)} {lim p : Nat} {L : List Handle} (hl : ListAt ws lim p L) {i : Nat}
    (hi : i < L.length) : u32W ws (2 * p + 1 + i) = L[i] := by
  have := hl.2.2 i hi
  rw [u32At_eq, show 2 * p + (i + 1) = 2 * p + 1 + i by omega] at this
  exact this

end EnvLists

/-! ## The model at the cuts of region C -/

section ModelC

variable {fe : EnvV} {eager : Bool} {k : KnotH} {d : Nat} {cv : CValH} {mI rP : Nat} {args : Array Handle}
  {cj usj : Handle} {cnP : Nat} {rl : RecRuleH} {margs : Array Handle} {usL cmpLvls : List Handle}

/-- The base's `okC` is `segC` (the same text). -/
theorem okC_eq : okC fe eager k d cv mI rP args cj usj cnP rl margs usL cmpLvls =
    segC fe eager k d cj usj cv.lps usL mI rP cnP rl.fire args margs cmpLvls := by
  rw [segC_eq]; rfl

end ModelC

/-! ## The cuts of region C -/

section CutsC

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat)
  (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)

/-- The comparand levels' count `n` (`r12`, the fire's level count). -/
abbrev nlev {V : KView} (g : IRG V) : Nat := recFireLevelCountH g.rl g.cvj.lps

/-- The model's run after the level comparison passed, at the ghosts. -/
noncomputable def segArgsG (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) : RM Bool :=
  segArgs x.fe x.e (K x.fe n x.e) x.a.d g.cj g.usj x.a.cv.lps g.usL x.a.mI x.a.rP g.cnP g.rl.fire (argsA x.a)
    g.margs.toArray

/-- The continuation after the certificate's value. -/
noncomputable def kontC (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (ok : Bool) : RM (Option Handle) :=
  if ok then RD W x g else pure none

theorem RC_eq (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) :
    RC W K n x g = ((Red.lsView g.usj >>= fun L => isEquivListLHF2 L g.cmpLvls >>= ConLecheX86.Prove.F7.IotaRec.RC.contL (segArgsG W K n x g)) >>=
      kontC W x g) := by
  unfold RC restC
  rw [okC_eq]
  rfl

/-- What every inner cut of region C keeps of CC: the frame and image facts (`InPre`), region B's words and
facts, the comparand levels in their buffer (`lb` at slot 18, `n` at 19, `r12`), `lsView us`. -/
def CPre (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrF x.a x.x.img x.x.env g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧ x.lim.toNat ≤ g.sp.toNat ∧
    slot g.fr 18 = g.lb ∧ (slot g.fr 19).toNat = nlev g ∧ g.lvs.length = nlev g ∧ hs g.lvs = g.cmpLvls ∧
    (∀ v ∈ g.cmpLvls, (g.σc.store.viewL? v).isSome) ∧ g.σc.store.viewLs? x.a.us = some g.usL ∧
    g.usL.length = x.a.cv.lps.length ∧ g.lb.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length = g.mb.toNat ∧
    s.regs.r12.toBitVec.toNat = nlev g

/-- **At `iota_rec__leq`**, level `i`: `rbx = i`, `r13 = usj`, its count at slot 23, the levels of `usj`
(`uL`, in the store), `i` below both counts; the model's run is the comparison from `i` on. -/
def LeqPre (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) (uL : List Handle) (s : MachineData) : Prop :=
  CPre W K n x t g s ∧ g.sp = g.lb ∧ s.regs.rbx.toBitVec.toNat = i ∧ s.regs.r13.toBitVec.toNat = g.usj ∧
    (slot g.fr 23).toNat = uL.length ∧ g.σc.store.viewLs? g.usj = some uL ∧ i ≤ nlev g ∧ i ≤ uL.length ∧
    theRun W K n x x.σ =
      ((isEquivListLHF2 (uL.drop i) (g.cmpLvls.drop i) >>= ConLecheX86.Prove.F7.IotaRec.RC.contL (segArgsG W K n x g)) >>= kontC W x g) g.σc

/-- **At `iota_rec__leqend`**: the pairwise comparison stopped at `min(n, count(usj))`; the model's run is the rest
when the counts are equal, `none` otherwise. -/
def LeqEndPre (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (uL : List Handle) (s : MachineData) : Prop :=
  CPre W K n x t g s ∧ g.sp = g.lb ∧ (slot g.fr 23).toNat = uL.length ∧ g.σc.store.viewLs? g.usj = some uL ∧
    theRun W K n x x.σ = (if nlev g = uL.length then (segArgsG W K n x g >>= kontC W x g) else pure none) g.σc

noncomputable def kontD (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cmp : List Handle) : RM (Option Handle) :=
  segDeq x.fe x.e (K x.fe n x.e) x.a.d g.cj g.usj x.a.mI x.a.rP g.cnP ((hs x.a.vs).take (x.a.mI + 1)) g.margs cmp >>=
    kontC W x g

def pinsOff {V : KView} (g : IRG V) (lvls : List Handle) : Nat :=
  fld (g.aws.getD (g.rw + 1) 0) 32 32 + 1 + (lvls.length + 1) / 2

/-- **At `iota_rec__pin`**, pin `j`: the fire is `.nested lvls pins`; the pins buffer at `rsp` (slot 20, its count at
21) holds the answers of the first `j` pins; `r13` is the pins' list; the model's run is `pinRest` from `j`. -/
def PinPre (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (j : Nat) (ps : List (BitVec 32)) (lvls pins : List Handle)
    (s : MachineData) : Prop :=
  CPre W K n x t g s ∧ g.rl.fire = .nested lvls pins ∧ slot g.fr 20 = g.sp ∧ (slot g.fr 21).toNat = pins.length ∧
    g.sp.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length = g.lb.toNat ∧ ps.length = pins.length ∧ s.regs.rbx.toBitVec.toNat = j ∧
    j ≤ pins.length ∧ s.regs.r13.toBitVec = x.a.base + BitVec.ofNat 64 (8 * pinsOff g lvls) ∧
    ListAt g.aws g.alim (pinsOff g lvls) pins ∧ (∀ v ∈ hs (ps.take j), LiveE g.σc.store v) ∧
    theRun W K n x x.σ = pinRest x.a.cv.lps g.usL (((hs x.a.vs).take (x.a.mI + 1)).take x.a.rP) (x.a.rP - 1) pins
      (kontD W K n x g) j (hs (ps.take j)) g.σc

/-- **At `iota_rec__deq`**: the comparand arguments' cells `cs` at `cb` (slot 20, their count at 21): in the argument
buffer (`Xc = emp`) or in the pins buffer (`Xc` its cells); the model's run is `kontD` on them. -/
def DeqPre (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (cb : BitVec 64) (cs : List (BitVec 32)) (Xc Yc : SepProp)
    (s : MachineData) : Prop :=
  CPre W K n x t g s ∧ slot g.fr 20 = cb ∧ (slot g.fr 21).toNat = cs.length ∧ BufOK LiveE g.σc.store cb cs ∧
    BufAcc cb cs ∧ (BufCells x.a.buf x.a.vs ∗ Xc = BufCells cb cs ∗ Yc) ∧
    (Xc ∗ memRegion g.lb (g.mb.toNat - g.lb.toNat) ⊢ memRegion g.sp (g.mb.toNat - g.sp.toNat)) ∧
    g.sp.toNat ≤ g.lb.toNat ∧ theRun W K n x x.σ = kontD W K n x g (hs cs) g.σc

/-- The cuts of region C. -/
inductive CutC (V : KView) where
  | leq (g : IRG V) (i : Nat) (uL : List Handle)
  | leqend (g : IRG V) (uL : List Handle)
  | pin (g : IRG V) (j : Nat) (ps : List (BitVec 32)) (lvls pins : List Handle)
  | deq (g : IRG V) (cb : BitVec 64) (cs : List (BitVec 32)) (Xc Yc : SepProp)
  | ok (g : IRG V)
  | none (g : IRG V)

/-- `XD` without its memory. -/
def XDp (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ FrB x.a g ∧ MB x.a x.x.env t g ∧ MB2 g ∧ MN g ∧ g.sp.toNat ≤ g.mb.toNat ∧
    x.lim.toNat ≤ g.sp.toNat ∧ theRun W K n x x.σ = RD W x g g.σc

/-- `XN` without its memory. -/
def XNp (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (s : MachineData) : Prop :=
  InPre W K n x t g s ∧ theRun W K n x x.σ = .ok (none, g.σc)

/-- **Region C's cut table.** -/
def cutsC : Cuts (CutC (ConLecheX86.F2.Prove.F7.KView.withEnv W)) where
  lab
    | .leq .. => "iota_rec__leq"
    | .leqend .. => "iota_rec__leqend"
    | .pin .. => "iota_rec__pin"
    | .deq .. => "iota_rec__deq"
    | .ok _ => "iota_rec__ok"
    | .none _ => "iota_rec__none"
  pre
    | .leq g i uL => LeqPre W K n x t g i uL
    | .leqend g uL => LeqEndPre W K n x t g uL
    | .pin g j ps lvls pins => PinPre W K n x t g j ps lvls pins
    | .deq g cb cs Xc Yc => DeqPre W K n x t g cb cs Xc Yc
    | .ok g => XDp W K n x t g
    | .none g => XNp W K n x t g
  mem
    | .leq g .. => fun _ => SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .leqend g .. => fun _ => SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .pin g _ ps .. => fun _ =>
        SepProp.Satisfies (InMem W x R ra t g (ConLecheX86.Prove.F7.IotaRec.Buf g.sp ps ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .deq g _ _ Xc _ => fun _ =>
        SepProp.Satisfies (InMem W x R ra t g (Xc ∗ memRegion g.lb (g.mb.toNat - g.lb.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .ok g => fun _ => SepProp.Satisfies
        (InMem W x R ra t g (memRegion g.sp (g.mb.toNat - g.sp.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs))
    | .none g => fun _ => SepProp.Satisfies (InMem W x R ra t g (memRegion g.sp ((fb t).toNat - g.sp.toNat)))
  meas
    | .leq _ i _ => fun _ => 2 ^ 40 + (2 ^ 33 - i)
    | .leqend .. => fun _ => 2 ^ 39
    | .pin _ j .. => fun _ => 2 ^ 38 + (2 ^ 33 - j)
    | .deq .. => fun _ => 1
    | .ok _ => fun _ => 0
    | .none _ => fun _ => 0

theorem segArgs_plain (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (hp : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins) :
    (segArgsG W K n x g >>= kontC W x g) =
      kontD W K n x g (((hs x.a.vs).take (x.a.mI + 1)).take g.cnP) := by
  unfold segArgsG segArgs kontD
  cases h : g.rl.fire with
  | nested lvls pins => exact absurd h (hp lvls pins)
  | plain => simp only [cmpArgsM, pure_bind]; try rfl
  | levels _ => simp only [cmpArgsM, pure_bind]; try rfl

theorem segArgs_nested (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) {lvls pins : List Handle} (h : g.rl.fire = .nested lvls pins) :
    (segArgsG W K n x g >>= kontC W x g) =
      pinRest x.a.cv.lps g.usL (((hs x.a.vs).take (x.a.mI + 1)).take x.a.rP) (x.a.rP - 1) pins
        (kontD W K n x g) 0 [] := by
  rw [← pinR_start]
  unfold segArgsG segArgs kontD
  rw [h]
  simp only [cmpArgsM, bind_assoc]
  try rfl

end CutsC

/-! ## The access facts at a cut -/

section Acc

variable [XHost]

omit [XHost] in
theorem fb_toNat {t : MachineData} (h : 248 ≤ t.regs.rsp.toBitVec.toNat) :
    (fb t).toNat + 248 = t.regs.rsp.toBitVec.toNat := by
  unfold fb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega

variable (W : KView) (K : EnvV → Nat → Bool → KnotH) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (t : MachineData)

/-- **What `InPre` gives of the machine**: the stack area, the frame writable, `r15 = B`, `r14 = S`, the arena,
the access facts at the cut's image, the argument buffer's access, the registers' facts of the call. -/
theorem inpre_facts {g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {s : MachineData} (hin : InPre W K n x t g s) :
    StackArea x.lo t.regs.rsp.toBitVec ∧ WrOK s.regs.rbp.toBitVec 256 ∧ s.regs.r15.toBitVec = x.B ∧
      s.regs.r14.toBitVec = x.S ∧ WrOK s.regs.r15.toBitVec (4 * g.xc.img.us.length) ∧
      KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∧ BufAcc x.a.buf x.a.vs ∧ ConLecheX86.F2.Prove.F7.IRA.regs x.σ x.a t ∧
      x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
      (fb t).toNat + 248 = t.regs.rsp.toBitVec.toNat := by
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hin
  obtain ⟨_, _, ⟨⟨h14t, h15t, hregs, _, _, _, hslack, _⟩, _⟩, ⟨hacc, hxacc, harea⟩, hlimt⟩ := hT
  have hfb := fb_toNat (t := t) (by unfold cStackSlack at hslack; omega)
  have hacc1 := hacc.of_geom hgeo
  have hB : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  refine ⟨harea, ?_, hB, by rw [h14]; exact h14t, ?_, hacc1, hxacc, hregs, hslack, hlimt, hfb⟩
  · rw [hbp]; exact ConLecheX86.Prove.F7.IotaRec.RC.frame_wr harea hfb (by omega)
  · rw [hB]; exact hacc1.1.2.1

end Acc

/-! ## The memory opened for the reads: the arena and the recursor's area as word lists, the rest opaque -/

section Open

variable [XHost] (W : KView)

theorem kcells_open {S B base : BitVec 64} {xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)} {aws : List (BitVec 64)} {lim : Nat}
    (hra : ConLecheX86.Prove.F7.IotaRec.RecArea xi.env base aws lim) :
    ∃ Rst : SepProp, KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B xi =
      X86WP.Heap.pointsToWords32 B xi.img.us ∗ ((base ↦₆₄* aws) ∗ Rst) := by
  have hE : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells S B xi.env = EnvCells S xi.env := rfl
  unfold KCells StoreCells2
  rw [hE]
  unfold EnvCells
  rcases hra with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · refine ⟨(((S + 72#64) ↦₆₄ BitVec.ofNat 64 xi.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 xi.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (xi.img.limit - 3)) ∗
      HotCellsApp2 S xi.img.tapp ∗
      HotCellsLam2 S xi.img.tlam ∗
      HotCellsPi2 S xi.img.tpi) ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S xi.tv ∗
      (((S + 1248#64) ↦₆₄ xi.env.eb) ∗ ((S + 1256#64) ↦₆₄ (xi.env.eb + BitVec.ofNat 64 (8 * xi.env.et))) ∗
        ((S + 1264#64) ↦₆₄ (xi.env.eb + BitVec.ofNat 64 (8 * xi.env.ews.length))) ∗
        ((S + 536#64) ↦₆₄ BitVec.ofNat 64 xi.env.n) ∗
        ((S + 544#64) ↦₆₄ (xi.env.rb + BitVec.ofNat 64 (8 * xi.env.rt))) ∗
        ((S + 1392#64) ↦₆₄ xi.env.rb) ∗ ((S + 1400#64) ↦₆₄ xi.env.ob) ∗ ((S + 1448#64) ↦₆₄ xi.env.mb) ∗
        (xi.env.ob ↦₆₄* xi.env.ows) ∗ (xi.env.mb ↦₆₄* xi.env.mws) ∗ (xi.env.rb ↦₆₄* xi.env.rws)) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) xi.hs ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B xi.kept, ?_⟩
    ac_rfl
  · refine ⟨(((S + 72#64) ↦₆₄ BitVec.ofNat 64 xi.img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 xi.img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (xi.img.limit - 3)) ∗
      HotCellsApp2 S xi.img.tapp ∗
      HotCellsLam2 S xi.img.tlam ∗
      HotCellsPi2 S xi.img.tpi) ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S xi.tv ∗
      (((S + 1248#64) ↦₆₄ xi.env.eb) ∗ ((S + 1256#64) ↦₆₄ (xi.env.eb + BitVec.ofNat 64 (8 * xi.env.et))) ∗
        ((S + 1264#64) ↦₆₄ (xi.env.eb + BitVec.ofNat 64 (8 * xi.env.ews.length))) ∗
        ((S + 536#64) ↦₆₄ BitVec.ofNat 64 xi.env.n) ∗
        ((S + 544#64) ↦₆₄ (xi.env.rb + BitVec.ofNat 64 (8 * xi.env.rt))) ∗
        ((S + 1392#64) ↦₆₄ xi.env.rb) ∗ ((S + 1400#64) ↦₆₄ xi.env.ob) ∗ ((S + 1448#64) ↦₆₄ xi.env.mb) ∗
        (xi.env.eb ↦₆₄* xi.env.ews) ∗ (xi.env.ob ↦₆₄* xi.env.ows) ∗ (xi.env.mb ↦₆₄* xi.env.mws)) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) xi.hs ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B xi.kept, ?_⟩
    ac_rfl

end Open

/-! ## The frame words after a store (slots of other cuts unchanged) -/

section FrameSet

theorem slot_set_ne {fr : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (h : i ≠ j) :
    slot (fr.set i v) j = slot fr j := by
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem slot_set_eq {fr : List (BitVec 64)} {i : Nat} {v : BitVec 64} (h : i < fr.length) :
    slot (fr.set i v) i = v := by
  unfold slot
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

variable [XHost]

/-- `FrE` after a store into a slot that is not one of its own. -/
theorem FrE.set {a : IRA} {fr : List (BitVec 64)} (h : FrE a fr) {i : Nat}
    (hi : 8 ≤ i) (hi' : i < 24) (v : BitVec 64) : FrE a (fr.set i v) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h24⟩ := h
  have e : ∀ j, (j < 8 ∨ 24 ≤ j) → slot (fr.set i v) j = slot fr j := fun j hj => slot_set_ne (by omega)
  exact ⟨by rw [e 0 (by omega)]; exact h0, by rw [e 1 (by omega)]; exact h1, by rw [e 2 (by omega)]; exact h2,
    by rw [e 3 (by omega)]; exact h3, by rw [e 5 (by omega)]; exact h5, by rw [e 6 (by omega)]; exact h6,
    by rw [e 7 (by omega)]; exact h7, by rw [e 24 (by omega)]; exact h24⟩

/-- `FrB` after a store into a slot above its own. -/
theorem FrB.set {V : KView} {a : IRA} {g : IRG V} (h : FrB a g) {i : Nat} (hi : 16 < i)
    (v : BitVec 64) : FrB a { g with fr := g.fr.set i v } := by
  obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  have e : ∀ j, j < 17 → slot (g.fr.set i v) j = slot g.fr j := fun j hj => slot_set_ne (by omega)
  exact ⟨by rw [e 8 (by omega)]; exact h8, by rw [e 9 (by omega)]; exact h9, by rw [e 10 (by omega)]; exact h10,
    by rw [e 11 (by omega)]; exact h11, by rw [e 12 (by omega)]; exact h12, by rw [e 13 (by omega)]; exact h13,
    by rw [e 14 (by omega)]; exact h14, by rw [e 15 (by omega)]; exact h15, by rw [e 16 (by omega)]; exact h16⟩

/-- `FrF` after a store into a slot between its own. -/
theorem FrF.set {V : KView} {a : IRA} {img : StoreImg2} {en : EnvImg} {g : IRG V} (h : FrF a img en g) {i : Nat}
    (hi : 17 < i) (hi' : i < 25) (v : BitVec 64) : FrF a img en { g with fr := g.fr.set i v } := by
  obtain ⟨hb, h17, ⟨q, h25, hq⟩, h26⟩ := h
  have e : ∀ j, j ≠ i → slot (g.fr.set i v) j = slot g.fr j := fun j hj => slot_set_ne (by omega)
  exact ⟨FrB.set hb (by omega) v, by show slot (g.fr.set i v) 17 = _; rw [e 17 (by omega)]; exact h17,
    ⟨q, by show slot (g.fr.set i v) 25 = _; rw [e 25 (by omega)]; exact h25, hq⟩,
    by show (slot (g.fr.set i v) 26).toNat = _; rw [e 26 (by omega)]; exact h26⟩

end FrameSet

/-! ## The block CC (`b14c`) -/

section CC

variable [XHost]

set_option maxRecDepth 100000 in
theorem ccOff_eq : ccOff = 190 := by rfl

/-- `b14c` sits at `k + 190` of the code at `k`. -/
theorem infix_cc {k : Nat} (hk : XInfixAt code k) : XInfixAt b14c (k + 190) := by
  have hk1 : XInfixAt (b0 ++ b1 ++ ConLecheX86.Prove.F7.IotaRec.b2 ++ ConLecheX86.Prove.F7.IotaRec.b3 ++ b4 ++ b5 ++ b6 ++ ConLecheX86.Prove.F7.IotaRec.b7 ++ b8 ++ ConLecheX86.Prove.F7.IotaRec.b9 ++ ConLecheX86.Prove.F7.IotaRec.b10 ++ ConLecheX86.Prove.F7.IotaRec.b11 ++ ConLecheX86.Prove.F7.IotaRec.b12 ++ b13 ++ ConLecheX86.Prove.F7.IotaRec.b14 ++
      b14c) k := by
    unfold code at hk
    exact infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (hk))))))))))))))))))))
  have h2 : XInfixAt b14c (k + ccOff) := infix_append_right hk1
  rwa [ccOff_eq] at h2

variable (W : KView) (K : EnvV → Nat → Bool → KnotH)

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 4000000 in
theorem r_cc_try {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp)
    (ra : Int64) (t : MachineData)
    (hreg : ∀ i, (cutsC W K n x R ra t).Region (Post W K n x R ra t) i) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (s : MachineData) (hx : XC W K n x R ra t g s) : Runs (ccAddr k) s (Post W K n x R ra t) := by
  obtain ⟨hin, hfrb, hmb, hmb2, hmn, hsplb, hlim, h12, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, hrun, hm⟩ := hx
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hin
  have hk' := infix_cc hk
  obtain ⟨hcrec, hrule, hfind, hkm, hmvs, hhsm, hlive, happ, hvH1, hargs, hext1, hmbf⟩ := id hmb
  obtain ⟨⟨hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16⟩, hs17, -, -⟩ := id hfrb
  simp only [slot] at hs8 hs9 hs10 hs11 hs12 hs13 hs14 hs15 hs16 hs17
  have hvH : g.σc.store.viewE? g.H = some (.const g.cj g.usj) := hext1.viewE? hvH1
  obtain ⟨hw1, hHw, hH32, hus32, hcj32, uL, huL⟩ := const_facts hrep.1 hvH
  obtain ⟨hlsp, htopw, huL32, -, hw1u, hcells⟩ := ls_facts hrep.1 huL
  have hra' : ConLecheX86.Prove.F7.IotaRec.RecArea g.xc.env x.a.base g.aws g.alim := by rw [hgeo.2.2.1]; exact hra.1
  obtain ⟨Rst, hKC⟩ := kcells_open W (S := x.S) (B := x.B) hra'
  have hpk := u64At_pack hw1 hcj32 hus32
  have hu64 : (BitVec.ofNat 64 g.usj).toNat = g.usj := by simp only [BitVec.toNat_ofNat]; omega
  have hr13 : BitVec.setWidth 64 (g.xc.img.us.getD ((g.fr.getD 11 0#64).toNat + 3) 0#32) = BitVec.ofNat 64 g.usj := by
    have hpk2 : g.xc.img.us.getD (g.H + 3) 0#32 = BitVec.ofNat 32 g.usj := hpk.2
    rw [hs11, hpk2]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hcnt : BitVec.setWidth 64 (g.xc.img.us.getD ((BitVec.ofNat 64 g.usj).toNat + 2) 0#32) =
      BitVec.ofNat 64 uL.length := by
    rw [hu64]
    apply BitVec.eq_of_toNat_eq
    rw [ls_count_unit hw1u huL32, BitVec.toNat_ofNat]; omega
  show Runs (Host.addrOf (k + ccOff)) { s with dmem := s.dmem } _
  rw [ccOff_eq]
  refine runs_trans (T := (cutsC W K n x R ra t).Tgt (Post W K n x R ra t) (2 ^ 41)) ?_ ?_
  · refine runs_of_wpS_cont hk' hm ?_
    simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
    rw [hKC, ← hbp, ← hB]
    xstep
    xstep
    simp only [hr13]
    xrun hk
    simp only [hcnt]
    xcut (.leq { g with fr := g.fr.set 23 (BitVec.ofNat 64 uL.length) } 0 uL)
    · refine ⟨⟨⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, ?_,
        FrE.set hfe (by omega) (by omega) _, hra⟩, FrF.set hfrb (by omega) (by omega) _, hmb, hmb2, hmn, hlim, ?_, ?_, hlvs, hhs, hlv,
        hus, husl, hlb, h12⟩, hsplb, rfl, ?_, ?_, huL, Nat.zero_le _, Nat.zero_le _, ?_⟩
      · show (g.fr.set 23 _).length = 27
        rw [List.length_set]; exact hfr
      · show slot (g.fr.set 23 _) 18 = g.lb
        rw [slot_set_ne (by omega)]; exact h18
      · show (slot (g.fr.set 23 _) 19).toNat = _
        rw [slot_set_ne (by omega)]; exact h19
      · show (BitVec.ofNat 64 g.usj).toNat = g.usj
        simp only [BitVec.toNat_ofNat]; omega
      · show (slot (g.fr.set 23 (BitVec.ofNat 64 uL.length)) 23).toNat = uL.length
        rw [slot_set_eq (by omega)]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hrun, RC_eq, bind_assoc, RM.bind_ok (lsView_run huL)]
        simp only [List.drop_zero]
        rfl
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf]
      rw [hKC, ← hbp, ← hB]
      xsep hm
  · rintro st (hp | ⟨j, hpc, hP, -⟩)
    · exact Runs.done hp
    · rw [hpc]; exact (cutsC W K n x R ra t).runs hreg j st.data hP

end CC

section LeqR

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-- A load the proof states itself, given to the stepper as an assumption. -/
theorem wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type} (hr : MemRd (Satisfies P) a w v)
    (k : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

omit [XHost] in
/-- A narrow read inside a word: the field `fld`. -/
theorem sw_fld (v : BitVec 64) (k n : Nat) : (v >>> k).setWidth n = BitVec.ofNat n (fld v k n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, ConLecheX86.Prove.Store.fld,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod]

omit [XHost] in
theorem rdC_unit {P F : SepProp} {a ea : BitVec 64} {us : List (BitVec 32)} {m : Nat}
    (h : P ⊢ X86WP.Heap.pointsToWords32 a us ∗ F) (hk : ea = a + BitVec.ofNat 64 (4 * m)) (hm : m < us.length) :
    MemRd (Satisfies P) ea .W32 (us.getD m 0#32) := by
  subst hk
  rw [WordList.words32_cell a us m hm, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- The access check of such a load. -/
theorem rdokC_unit {a ea : BitVec 64} {N m : Nat} (hw : WrOK a N) (he : ea = a + BitVec.ofNat 64 (4 * m))
    (hb : 4 * m + 4 ≤ N) (hN : N ≤ 2 ^ 64) : RdOK ea 4 := by
  refine RdOK.within_wr hw ?_
  have e : ea - a = BitVec.ofNat 64 (4 * m) := by
    rw [he]; bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

omit [XHost] in
/-- **The level comparison stopped at `min`**: the rest when the counts are equal, `none` otherwise. -/
theorem leq_end_run {A B : List Handle} {i N : Nat} {after : RM Bool} {kc : Bool → RM (Option Handle)}
    {σ : RState} (hB : B.length = N) (hi : i = min A.length B.length) (hk : kc false = pure none) :
    ((isEquivListLHF2 (A.drop i) (B.drop i) >>= ConLecheX86.Prove.F7.IotaRec.RC.contL after) >>= kc) σ =
      (if N = A.length then (after >>= kc) else pure none) σ := by
  by_cases h : N = A.length
  · rw [if_pos h]
    exact ConLecheX86.Prove.F7.IotaRec.RC.bind_congr_run (leqR_end (by omega) (by omega))
  · rw [if_neg h, RM.bind_ok (leqR_ne hi (by omega)), hk]

/-- The memory after a call from a cut of region C: `KAt` (the callee's frame `F` holding the argument buffer,
the buffers, the frame, the pushes, `R`) is `InMem` at the new image and fuel, the buffers weakened by `hAB`. -/
theorem kat_inmem (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData) {β : Type}
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) β) (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) {A B : SepProp}
    (hS : y.S = x.S) (hB : y.B = x.B) (hlim : y.lim = x.lim) (he : y.e = x.e) (hlo : y.lo = x.lo)
    (hAB : A ⊢ B) :
    KAt (ConLecheX86.F2.Prove.F7.KView.withEnv W) y g.xc g.φc emp g.sp (BufCells x.a.buf x.a.vs ∗ (A ∗ Frame t g.fr ∗ Saved t ra ∗ R)) ⊢
      InMem W x R ra t g B := by
  unfold KAt InMem
  rw [hS, hB, hlim, he, hlo]
  refine SepProp.entails_trans (?_ : _ ⊢ KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim g.φc x.e ∗
    BufCells x.a.buf x.a.vs ∗ memRegion x.lo (g.sp.toNat - x.lo.toNat) ∗ (A ∗ Frame t g.fr ∗ Saved t ra ∗ R)) ?_
  · xent
  · exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hAB))))

omit [XHost] in
/-- A buffer with its padding gives its bytes. -/
theorem buf_region (a : BitVec 64) (cs : List (BitVec 32)) (h : ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length ≤ 2 ^ 64) :
    ConLecheX86.Prove.F7.IotaRec.Buf a cs ⊢ memRegion a (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length) := by
  unfold ConLecheX86.Prove.F7.IotaRec.Buf BufCells
  have h4 : 4 * cs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  rw [show ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length = 4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) by omega,
    memRegion_split a (4 * cs.length) _ (by omega)]
  rw [show 4 * cs.length + (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length) - 4 * cs.length = ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length - 4 * cs.length by
    omega]
  exact sepConj_mono (ConLecheX86.Prove.F7.IotaRec.RC.words32_region a cs (by omega)) (SepProp.entails_refl _)

omit [XHost] in
/-- Two adjacent buffers give the bytes from the first to the end of the second. -/
theorem bufs_region {a b : BitVec 64} {cs ds : List (BitVec 32)} {e : Nat} (hab : a.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length = b.toNat)
    (hbe : b.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 ds.length = e) (he : e < 2 ^ 64) :
    ConLecheX86.Prove.F7.IotaRec.Buf a cs ∗ ConLecheX86.Prove.F7.IotaRec.Buf b ds ⊢ memRegion a (e - a.toNat) := by
  have hc : a + BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length) = b := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [show e - a.toNat = ConLecheX86.Prove.F7.IotaRec.rnd16 cs.length + ConLecheX86.Prove.F7.IotaRec.rnd16 ds.length by omega,
    memRegion_split a _ _ (by omega), hc]
  exact sepConj_mono (buf_region a cs (by omega)) (buf_region b ds (by omega))

omit [XHost] in
theorem inmem_mono' {A B : SepProp} (KC KW BC MR F : SepProp) (h : A ⊢ B) :
    KC ∗ KW ∗ BC ∗ MR ∗ (A ∗ F) ⊢ KC ∗ KW ∗ BC ∗ MR ∗ (B ∗ F) :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left h))))

theorem inmem_mono (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) {A B : SepProp} (h : A ⊢ B) : InMem W x R ra t g A ⊢ InMem W x R ra t g B := by
  unfold InMem; exact inmem_mono' _ _ _ _ _ h

/-- The recursor's area: its bound, its access, no wrap. -/
theorem area_split {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {base : BitVec 64}
    {ws : List (BitVec 64)} {lim : Nat} (hc : ConLecheX86.Prove.F7.IotaRec.RecArea e base ws lim) (hr : EnvRep st V img e) (ha : EnvAcc e) :
    lim ≤ ws.length ∧ WrOK base (8 * ws.length) ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨hb, hw, hl⟩ | ⟨hb, hw, hl⟩ := hc
  · subst hb hw hl
    exact ⟨hr.et_le, ha.1, hr.eb_geom.2⟩
  · subst hb hw hl
    exact ⟨hr.rt_le, ha.2.2.2, (Nat.le_of_lt hr.rb_geom.2)⟩

omit [XHost] in
/-- **A load at byte `b` of word `o + j` of a word list at `a`**. -/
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

omit [XHost] in
theorem rd_fld0 {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o : Nat} {w : Width}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length) (hw : w.bytes ≤ 8) :
    MemRd (Satisfies P) r w (BitVec.ofNat w.bits (fld (ws.getD o 0#64) 0 w.bits)) := by
  have hm := rd_fld (j := 0) (b := 0) (c := 0) (w := w) h hr rfl (by omega) (by omega)
  simp only [BitVec.add_zero, Nat.add_zero, Nat.mul_zero] at hm
  exact hm

theorem rdok_fld {a r : BitVec 64} {N o c n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + c + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK (r + BitVec.ofNat 64 c) n := by
  refine RdOK.within_wr hw ?_
  have e : r + BitVec.ofNat 64 c - a = BitVec.ofNat 64 (8 * o + c) := by
    rw [hr, BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * o + c) (2 ^ 64)
  omega

theorem rdok_fld0 {a r : BitVec 64} {N o n : Nat} (hw : WrOK a N) (hr : r = a + BitVec.ofNat 64 (8 * o))
    (hb : 8 * o + n ≤ N) (hN : N ≤ 2 ^ 64) : RdOK r n := by
  have := rdok_fld (c := 0) hw hr (by omega) hN
  simpa using this

omit [XHost] in
theorem fire_zero {base : BitVec 64} {ws : List (BitVec 64)} {lim f : Nat} {fi : RecRuleFireH}
    (hfa : FireAt ws lim f fi) (hw : base.toNat + 8 * ws.length ≤ 2 ^ 64) (hlim : lim ≤ ws.length) :
    ConLecheX86.Prove.F7.IotaRec.fireAddr base f = 0#64 ↔ fi = .plain := by
  constructor
  · intro h0
    cases fi with
    | plain => rfl
    | levels lvls =>
      obtain ⟨hf0, hfl, -⟩ := hfa
      unfold ConLecheX86.Prove.F7.IotaRec.fireAddr at h0; rw [if_neg (by omega)] at h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    | nested lvls pins =>
      obtain ⟨hf0, hfl, -⟩ := hfa
      unfold ConLecheX86.Prove.F7.IotaRec.fireAddr at h0; rw [if_neg (by omega)] at h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
  · intro hp
    rw [hp] at hfa
    have h0 : f = 0 := hfa
    unfold ConLecheX86.Prove.F7.IotaRec.fireAddr; simp only [h0, if_true]

theorem deq_plain_exit (n : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (uL : List Handle) (s st : MachineData) (P : SepProp) (V : BitVec 64)
    (hc : CPre W K n x t g s) (hsplb : g.sp = g.lb) (hnl : nlev g = uL.length)
    (hrun : theRun W K n x x.σ =
      (if nlev g = uL.length then (segArgsG W K n x g >>= kontC W x g) else pure none) g.σc)
    (hnest : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins)
    (hV : V.toNat = min g.cnP (x.a.mI + 1))
    (hbp : st.regs.rbp = s.regs.rbp) (hsp : st.regs.rsp = s.regs.rsp) (h14 : st.regs.r14 = s.regs.r14)
    (h15 : st.regs.r15 = s.regs.r15) (h12 : st.regs.r12 = s.regs.r12) (hdf : st.df = false) (hkept : Kept t st)
    (hP : P ⊢ InMem W x R ra t { g with fr := (g.fr.set 20 (g.fr.getD 3 0#64)).set 21 V }
      (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs)) :
    ExitS (fun a s' => Runs a s' ((cutsC W K n x R ra t).Tgt (Post W K n x R ra t) (2 ^ 39)))
      (Kraken.Labels.label! "iota_rec__deq") st (SepProp.Satisfies P) := by
  obtain ⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12'⟩ := hc
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  obtain ⟨hT, hbp', hsp', h14', h15', hdf', hkept', hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hin
  obtain ⟨_, _, _, _, _, _, hbuf, _, hmI, _⟩ := hregs
  have hmm : min g.cnP (x.a.mI + 1) ≤ x.a.vs.length := by omega
  have hmbf := hmb.2.2.2.2.2.2.2.2.2.2.2
  refine exit_cut (C := cutsC W K n x R ra t)
    (.deq { g with fr := (g.fr.set 20 (g.fr.getD 3 0#64)).set 21 V } x.a.buf (x.a.vs.take (min g.cnP (x.a.mI + 1)))
      emp (BufCells (x.a.buf + BitVec.ofNat 64 (4 * min g.cnP (x.a.mI + 1))) (x.a.vs.drop (min g.cnP (x.a.mI + 1)))))
    rfl (fun m hm => ⟨?_, ?_, by show (1 : Nat) < 2 ^ 39; decide⟩)
  · refine ⟨⟨⟨hT, by rw [← hbp']; exact congrArg _ hbp, by rw [← hsp']; exact congrArg _ hsp, h14.trans h14',
      h15.trans h15', hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, by simp only [List.length_set]; exact hfr,
      FrE.set (FrE.set hfe (by omega) (by omega) _) (by omega) (by omega) _, hra⟩,
      FrF.set (FrF.set hfrb (by omega) (by omega) _) (by omega) (by omega) _, hmb, hmb2, hmn, hlim,
      by rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact h18,
      by rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact h19, hlvs, hhs, hlv, hus, husl, hlb,
      by rw [show ({ st with dmem := m } : MachineData).regs.r12 = s.regs.r12 from h12]; exact h12'⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, Nat.le_of_eq (congrArg BitVec.toNat hsplb), ?_⟩
    · show slot ((g.fr.set 20 (g.fr.getD 3 0#64)).set 21 V) 20 = x.a.buf
      rw [slot_set_ne (by omega), slot_set_eq (by rw [hfr]; omega)]
      exact hfe.2.2.2.1
    · show (slot ((g.fr.set 20 (g.fr.getD 3 0#64)).set 21 V) 21).toNat = _
      rw [slot_set_eq (by simp only [List.length_set]; rw [hfr]; omega), hV, List.length_take]
      omega
    · obtain ⟨b1, ConLecheX86.Prove.F7.IotaRec.b2, ConLecheX86.Prove.F7.IotaRec.b3, ConLecheX86.Prove.F7.IotaRec.b4⟩ := hbuf
      refine ⟨b1, ?_, ?_, fun v hv => (ConLecheX86.Prove.F7.IotaRec.b4 v (List.mem_of_mem_take hv)).ext hext⟩
      · rw [List.length_take]; omega
      · rw [List.length_take]; omega
    · show RdOK x.a.buf (4 * (x.a.vs.take _).length)
      refine RdOK.within hxacc ?_
      rw [BitVec.sub_self, List.length_take]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [sepConj_emp]
      unfold BufCells
      have e := ConLecheX86.Prove.Store.pointsToWords32_append x.a.buf (x.a.vs.take (min g.cnP (x.a.mI + 1)))
        (x.a.vs.drop (min g.cnP (x.a.mI + 1)))
      rw [List.take_append_drop, List.length_take, Nat.min_eq_left hmm] at e
      exact e
    · rw [emp_sepConj]
      show memRegion g.lb _ ⊢ memRegion g.sp _
      rw [hsplb]; exact SepProp.entails_refl _
    · rw [hrun, if_pos hnl, segArgs_plain W K n x g hnest]
      show kontD W K n x g _ g.σc = kontD W K n x g _ g.σc
      simp only [hs, List.map_take, List.take_take]
  · have hAB : ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs ⊢ emp ∗ memRegion g.lb (g.mb.toNat - g.lb.toNat) ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs := by
      rw [emp_sepConj]
      refine sepConj_mono_left ?_
      rw [show g.mb.toNat - g.lb.toNat = ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length by omega]
      exact buf_region _ _ (by have := g.mb.isLt; omega)
    exact SepProp.Satisfies.mono (SepProp.entails_trans hP (inmem_mono W x R ra t _ hAB)) hm

omit [XHost] in
theorem rd_byte0v {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o c : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length)
    (hv : fld (ws.getD o 0) 0 8 = c) : MemRd (Satisfies P) r .W8 (BitVec.ofNat 8 c) := by
  have hm := rd_fld0 (w := .W8) h hr hj (by decide)
  rw [← hv]; exact hm

omit [XHost] in
theorem rd_w32v {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o c : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length)
    (hv : fld (ws.getD o 0) 32 32 = c) : MemRd (Satisfies P) (r + 4#64) .W32 (BitVec.ofNat 32 c) := by
  have hm := rd_fld (j := 0) (b := 4) (c := 4) (w := .W32) h hr rfl (by decide) (by omega)
  rw [← hv]; exact hm

omit [XHost] in
theorem rd_w32v0 {P F : SepProp} {a r : BitVec 64} {ws : List (BitVec 64)} {o c : Nat}
    (h : P ⊢ (a ↦₆₄* ws) ∗ F) (hr : r = a + BitVec.ofNat 64 (8 * o)) (hj : o < ws.length)
    (hv : fld (ws.getD o 0) 0 32 = c) : MemRd (Satisfies P) r .W32 (BitVec.ofNat 32 c) := by
  have hm := rd_fld0 (w := .W32) h hr hj (by decide)
  rw [← hv]; exact hm

omit [XHost] in
theorem memRegion_four (a : BitVec 64) : memRegion a 4 = (∃∗ v : BitVec 32, a ↦₃₂ v) := by
  rw [memRegion_eq_bytes (by decide)]
  ext h
  constructor
  · rintro ⟨bs, hb⟩
    dsimp only at hb
    rw [pure_sepConj] at hb
    obtain ⟨v, hv⟩ := ConLecheX86.Prove.F7.IotaRec.RC.bytesW_W32_surj bs hb.1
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

omit [XHost] in
/-- `4 k` bytes are `k` u32 cells. -/
theorem region_words32 (a : BitVec 64) (k : Nat) (h : 4 * k ≤ 2 ^ 64) :
    memRegion a (4 * k) ⊢ ∃∗ cs : List (BitVec 32), ⌜cs.length = k⌝ ∗ ConLecheX86.Prove.Store.pointsToWords32 a cs := by
  induction k generalizing a with
  | zero =>
    rw [Nat.mul_zero, memRegion_zero]
    exact Entails.sepExists_right [] (SepProp.pure_intro rfl)
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, memRegion_split a 4 (4 * k) (by omega), memRegion_four]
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

omit [XHost] in
theorem ex_cells {P Rest : SepProp} {a : BitVec 64} {k : Nat} {Q : List (BitVec 32) → SepProp}
    (h4 : 4 * k ≤ 2 ^ 64) (hs : P ⊢ memRegion a (4 * k) ∗ Rest)
    (hq : ∀ cur : List (BitVec 32), cur.length = k →
      (ConLecheX86.Prove.Store.pointsToWords32 a cur ∗ Rest) ⊢ Q cur) :
    P ⊢ ∃∗ cur, ⌜cur.length = k⌝ ∗ Q cur := by
  intro h hP
  obtain ⟨h1, h2, hd, hu, hr, hrest⟩ := hs h hP
  obtain ⟨cur, hc⟩ := region_words32 a k h4 h1 hr
  dsimp only at hc
  rw [pure_sepConj] at hc
  refine ⟨cur, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨hc.1, hq cur hc.1 h ⟨h1, h2, hd, hu, hc.2, hrest⟩⟩

/-- **The pin buffer carved below `rsp`**: `rnd16 k` bytes of the free stack become a buffer of `k` cells. -/
theorem inmem_carve (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (A : SepProp) (sp' : BitVec 64) (k : Nat)
    (hk : sp'.toNat + ConLecheX86.Prove.F7.IotaRec.rnd16 k = g.sp.toNat) (hlo : x.lo.toNat ≤ sp'.toNat) :
    InMem W x R ra t g A ⊢ ∃∗ cur, ⌜cur.length = k⌝ ∗ InMem W x R ra t { g with sp := sp' } (ConLecheX86.Prove.F7.IotaRec.Buf sp' cur ∗ A) := by
  have h4 : 4 * k ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 k := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
  have hsp := g.sp.isLt
  have hreg : memRegion x.lo (g.sp.toNat - x.lo.toNat) = memRegion x.lo (sp'.toNat - x.lo.toNat) ∗
      (memRegion sp' (4 * k) ∗ memRegion (sp' + BitVec.ofNat 64 (4 * k)) (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k)) := by
    have hcat := ConLecheX86.Prove.F7.IotaRec.RC.region_cat (a := sp') (c := sp' + BitVec.ofNat 64 (4 * k)) (i := 4 * k) (j := ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) rfl
      (by omega)
    rw [show 4 * k + (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) = ConLecheX86.Prove.F7.IotaRec.rnd16 k by omega] at hcat
    have e1 : g.sp - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 k) = sp' := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ConLecheX86.Prove.F7.IotaRec.rnd16 k < 2 ^ 64)]
      omega
    rw [memRegion_split_below (n := ConLecheX86.Prove.F7.IotaRec.rnd16 k) (by omega), e1, ← hcat,
      show g.sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 k - x.lo.toNat = sp'.toNat - x.lo.toNat by omega]
    exact sepConj_comm _ _
  have heq_ent : ∀ (P Q : SepProp), P = Q → P ⊢ Q := fun P Q h => by subst h; exact SepProp.entails_refl _
  unfold InMem
  rw [hreg]
  refine ex_cells (a := sp') (k := k) (Rest := KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B g.xc ∗ KnotWords x.S x.lim g.φc x.e ∗
    BufCells x.a.buf x.a.vs ∗ memRegion x.lo (sp'.toNat - x.lo.toNat) ∗
    memRegion (sp' + BitVec.ofNat 64 (4 * k)) (ConLecheX86.Prove.F7.IotaRec.rnd16 k - 4 * k) ∗ (A ∗ Frame t g.fr ∗ Saved t ra ∗ R)) (by omega) ?_ ?_
  · apply heq_ent; ac_rfl
  · intro cur hcur
    dsimp only
    simp only [ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]; rw [hcur]
    first
      | xent
      | (apply heq_ent; ac_rfl)

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_leq {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hle : (lvlEquivC (ConLecheX86.F2.Prove.F7.KView.withEnv W) n).Meets 0 (Kraken.Labels.label! "lvl_equiv"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (i : Nat) (uL : List Handle) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leq g i uL) := by
  xenter hk
  obtain ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, hrbx, hr13,
    h23, huL, hiN, hiU, hrun⟩ := hpre
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  have hin0 := hin
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hin0
  obtain ⟨hlsp, htopw, huL32, -, hw1u, hcells⟩ := ls_facts hrep.1 huL
  have hra' : ConLecheX86.Prove.F7.IotaRec.RecArea g.xc.env x.a.base g.aws g.alim := by rw [hgeo.2.2.1]; exact hra.1
  obtain ⟨Rst, hKC⟩ := kcells_open W (S := x.S) (B := x.B) hra'
  have h18' : g.fr.getD 18 0#64 = g.lb := h18
  have hmbf := hmb.2.2.2.2.2.2.2.2.2.2.2
  have hlbw : WrOK g.lb (4 * g.lvs.length) := by
    have e1 : 4 * g.lvs.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 g.lvs.length := by unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
    have e2 : x.lo.toNat ≤ g.lb.toNat := by rw [← hsplb]; exact hlo
    refine ConLecheX86.Prove.F7.IotaRec.RC.stack_wr harea e2 ?_
    omega
  rw [← h18'] at hlbw
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [hKC, ← hbp, ← hB, ← h18']
  have hcl : g.cmpLvls.length = nlev g := by rw [← hhs, ← hlvs]; simp only [hs, List.length_map]
  xrun hk
  ·
    rename_i hbr
    have hiN' : i = nlev g := by rw [← hrbx, ← h12, hbr]
    xcut (.leqend g uL)
    · refine ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, h23, huL, ?_⟩
      rw [hrun]
      exact leq_end_run hcl (by omega) rfl
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xsep hm
    · omega
  ·
    rename_i hb1 hb2
    have hiU' : i = uL.length := by
      have := congrArg BitVec.toNat hb2
      rw [hrbx] at this; rw [this]; exact h23
    xcut (.leqend g uL)
    · refine ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, h23, huL, ?_⟩
      rw [hrun]
      exact leq_end_run hcl (by omega) rfl
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xsep hm
    · omega
  · rename_i hb1 hb2
    have hiN2 : i < nlev g := by
      rcases Nat.lt_or_eq_of_le hiN with h | h
      · exact h
      · exfalso; revert hb1; simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
        intro hne; apply hne; apply BitVec.eq_of_toNat_eq; rw [hrbx, h12, h]
    have hiU2 : i < uL.length := by
      rcases Nat.lt_or_eq_of_le hiU with h | h
      · exact h
      · exfalso; revert hb2; simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
        intro hne; apply hne; apply BitVec.eq_of_toNat_eq; rw [hrbx, h]; exact h23.symm
    generalize hA : s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 16#64 = A
    have he1 : A + s.regs.rbx.toBitVec * 4#64 = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (g.usj + 4 + i)) := by
      rw [← hA]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr13, hrbx]
      omega
    have hwsl : g.xc.img.us.length ≤ 2 ^ 32 := by rw [hrep.1.arena.len]; exact hrep.1.wf.cap_le
    have hrd1 : RdOK (A + s.regs.rbx.toBitVec * 4#64) 4 :=
      rdokC_unit hwB he1 (by omega) (by omega)
    refine wpS_rd (rdC_unit (by xent) he1 (by omega)) (fun hr1 => ?_)
    xrun hk
    have hli : i < g.lvs.length := by omega
    have hcli : i < g.cmpLvls.length := by omega
    have hdi : (BitVec.setWidth 64 (g.xc.img.us.getD (g.usj + 4 + i) 0#32)).toNat = uL[i] := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hcells i hiU2
    have hcmp : g.cmpLvls[i]'hcli = (g.lvs[i]'hli).toNat := by simp only [← hhs, hs, List.getElem_map]
    have hsi : (BitVec.setWidth 64 (g.lvs.getD (BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4) 0#32)).toNat =
        g.cmpLvls[i]'hcli := by
      have e4 : BitVec.toNat (s.regs.rbx.toBitVec * 4#64) / 4 = i := by
        rw [BitVec.toNat_mul, hrbx]; simp only [BitVec.toNat_ofNat]; omega
      rw [e4, BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some, hcmp]
      exact Nat.mod_eq_of_lt (by have := (g.lvs[i]'hli).isLt; omega)
    have hdu : (g.σc.store.decodeL (uL[i]'hiU2)).isSome := ConLecheX86.Prove.F7.IotaRec.RC.ls_decode hrep.1.wf huL _ (List.getElem_mem hiU2)
    have hdv : (g.σc.store.decodeL (g.cmpLvls[i]'hcli)).isSome := by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hlv _ (List.getElem_mem hcli))
      exact ConLecheX86.Link.decodeL_isSome_of_view hrep.1.wf hv
    obtain ⟨_, _, ⟨⟨_, _, _, _, hφn, hφtop, _, _⟩, _⟩, _, _⟩ := id hT
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h1 := harea.below (n := t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8)
        (by unfold cStackSlack at hslack; omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (t.regs.rsp.toBitVec.toNat - g.sp.toNat + 8) =
        s.regs.rsp.toBitVec - 8#64 by
          rw [hsp]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := g.sp.isLt; unfold cStackSlack at hslack
          omega] at h1
    xcallK2 hle with
      (ConLecheX86.F2.Prove.F7.KArgs.next (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.xc g.σc g.φc (⟨uL[i]'hiU2, g.cmpLvls[i]'hcli⟩ : UV)) (frame := F1)
    case F1 => exact BufCells x.a.buf x.a.vs ∗ ((ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs) ∗ Frame t g.fr ∗ Saved t ra ∗ R)
    case hmem =>
      simp only [KAt, ConLecheX86.Prove.F7.IotaRec.Buf, Frame, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18', hsp]
      xent
    case h14 => exact hS
    case h15 => exact hB
    case hregs =>
      refine ⟨hdi, hsi, hdu, hdv, ?_, ?_⟩
      · show uL[i]'hiU2 < 2 ^ 32
        rw [← hdi, BitVec.toNat_setWidth]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
      · show g.cmpLvls[i]'hcli < 2 ^ 32
        rw [hcmp]; exact (g.lvs[i]'hli).isLt
    case hrep => exact hrep
    case hn => exact Nat.le_trans hφ hφn
    case htop => exact Nat.le_trans hφ hφtop
    case hlo => exact hslack
    case hneed =>
      show x.lo.toNat + 48 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; unfold cStackSlack at hslack; omega
    case hacc => exact hacc
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; rw [hsp]; exact hal
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl ?_)
      unfold Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
      exact ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' h14 h15 hkept (any_absorb (any_absorb (any_absorb (any_absorb hm'))))
    case hret =>
      intro s1 v1 σ2 x2 φ2 hm1 hres1 hrep2 hgeo2 hext2 hφ2 hext2_pk
      have hrax : s1.regs.rax.toBitVec.toNat = obCode v1 := hres1
      have hX2 : g.σc.store.Ext σ2.store := hext2
      have hX2_pk := hext2_pk
      have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x2 := hgeo.trans hgeo2
      have hXX : x.σ.store.Ext σ2.store := hext.trans hext2
      have hXX_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext2 hext_pk hext2_pk)
      have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ
      have hin2 : InPre W K n x t { g with xc := x2, σc := σ2, φc := φ2 } (afterCall s s1) :=
        ⟨hT, hbp, hsp, h14, h15, rfl, hkept, hal, hlo, hsf, hrep2, hG2, hXX, hΦ2, hXX_pk, hfr, hfe, hra⟩
      xrun hk
      ·
        xend
        unfold Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
        exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.decline h14 h15 (by first | rfl | exact hdf) hkept
          (ConLecheX86.Prove.F7.IotaRec.RC.end_any hm (by simp only [KAt, Saved]; xent))
      ·
        rename_i hb2 _ hb0
        have hv := ConLecheX86.Prove.F7.IotaRec.RC.ob_false hrax hb0
        subst hv
        xcut (.none { g with xc := x2, σc := σ2, φc := φ2 })
        · refine ⟨hin2, ?_⟩
          rw [hrun, RM.bind_ok (leqR_false hiU2 hcli hm1)]
          rfl
        · rw [hsp] at hm
          have hAB : ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs ⊢ memRegion g.sp ((fb t).toNat - g.sp.toNat) := by
            rw [hsplb]; exact bufs_region hlb hmbf (by have := (fb t).isLt; omega)
          exact SepProp.Satisfies.mono (kat_inmem W x R ra t _ { g with xc := x2, σc := σ2, φc := φ2 }
            rfl rfl rfl rfl rfl hAB) hm
        · omega
      ·
        rename_i hb2 _ hb0
        have hv := ConLecheX86.Prove.F7.IotaRec.RC.ob_true hrax hb2 hb0
        subst hv
        xcut (.leq { g with xc := x2, σc := σ2, φc := φ2 } (i + 1) uL)
        · refine ⟨⟨hin2, hfrb, ?_, hmb2, hmn, hlim, h18, h19, hlvs, hhs, ?_, hX2.viewLs? hus, husl, hlb, h12⟩,
            hsplb, ?_, hr13, h23, hX2.viewLs? huL, hiN2, hiU2, ?_⟩
          · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hmb
            exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11.trans hX2, c12⟩
          · intro v hv
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hlv v hv)
            rw [hX2.viewL? hw]; rfl
          · show (s.regs.rbx.toBitVec + 1#64).toNat = i + 1
            rw [BitVec.toNat_add, hrbx]; simp only [BitVec.toNat_ofNat]; omega
          · rw [hrun]
            exact ConLecheX86.Prove.F7.IotaRec.RC.bind_congr_run (leqR_true hiU2 hcli hm1)
        · rw [hsp] at hm
          exact SepProp.Satisfies.mono (kat_inmem W x R ra t _ { g with xc := x2, σc := σ2, φc := φ2 }
            rfl rfl rfl rfl rfl (SepProp.entails_refl _)) hm
        · omega

set_option x86wp.loop.litIndex true in
set_option maxHeartbeats 8000000 in
theorem r_leqend {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) IRA) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (uL : List Handle) :
    (cutsC W K n x R ra t).Region (Post W K n x R ra t) (.leqend g uL) := by
  xenter hk
  have hc := hpre.1
  obtain ⟨⟨hin, hfrb, hmb, hmb2, hmn, hlim, h18, h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩, hsplb, h23, huL,
    hrun⟩ := hpre
  obtain ⟨harea, hfw, hB, hS, hwB, hacc, hxacc, hregs, hslack, hlimt, hfb⟩ := inpre_facts W K n x t hin
  have hin0 := hin
  obtain ⟨hT, hbp, hsp, h14, h15, hdf, hkept, hal, hlo, hsf, hrep, hgeo, hext, hφ, hext_pk, hfr, hfe, hra⟩ := hin0
  have hra' : ConLecheX86.Prove.F7.IotaRec.RecArea g.xc.env x.a.base g.aws g.alim := by rw [hgeo.2.2.1]; exact hra.1
  obtain ⟨Rst, hKC⟩ := kcells_open W (S := x.S) (B := x.B) hra'
  have h18' : g.fr.getD 18 0#64 = g.lb := h18
  have hmbf := hmb.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hlimA, hwA, hgA⟩ := area_split hra' hrep.2.2.1.1 (hacc.2.2.1 : EnvAcc g.xc.env)
  obtain ⟨-, -, -, -, hfa⟩ := hmb.2.1
  have h17 : g.fr.getD 17 0#64 = ConLecheX86.Prove.F7.IotaRec.fireAddr x.a.base (fld (g.aws.getD (g.rw + 1) 0) 32 32) := hfrb.2.1
  have hfz := fire_zero (base := x.a.base) hfa hgA hlimA
  have hs3 : g.fr.getD 3 0#64 = x.a.buf := hfe.2.2.2.1
  have hs6 : (g.fr.getD 6 0#64).toNat = x.a.mI := hfe.2.2.2.2.2.1
  have hs13 : (g.fr.getD 13 0#64).toNat = g.cnP := hfrb.1.2.2.2.2.2.1
  have hmI : x.a.mI + 1 ≤ x.a.vs.length := hregs.2.2.2.2.2.2.2.2.1
  have hvs32 : x.a.vs.length < 2 ^ 32 := hregs.2.2.2.2.2.2.1.2.2.1
  simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
  rw [hKC, ← hbp, ← hB, ← h18']
  xrun hk
  ·
    rename_i hne
    xcut (.none g)
    · refine ⟨hin, ?_⟩
      rw [hrun, if_neg ?_]
      · rfl
      · intro he
        revert hne; simp only [beq_eq_false_iff_ne, ne_eq]
        intro hne; apply hne; apply BitVec.eq_of_toNat_eq; rw [h12, he]; exact h23.symm
    · have hAB : ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs ⊢ memRegion g.sp ((fb t).toNat - g.sp.toNat) := by
        rw [hsplb]; exact bufs_region hlb hmbf (by have := (fb t).isLt; omega)
      refine SepProp.Satisfies.mono (SepProp.entails_trans ?_ (inmem_mono W x R ra t g hAB)) hm
      simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xent
  · rename_i heq _ hnz
    have hnl : nlev g = uL.length := by
      have := congrArg BitVec.toNat heq; rw [h12] at this; rw [this]; exact h23
    have hf0 : fld (g.aws.getD (g.rw + 1) 0) 32 32 ≠ 0 := by
      intro h0
      rw [h17] at hnz; unfold ConLecheX86.Prove.F7.IotaRec.fireAddr at hnz; rw [if_pos h0] at hnz
      exact absurd hnz (by decide)
    have hR17 : g.fr.getD 17 0#64 = x.a.base + BitVec.ofNat 64 (8 * fld (g.aws.getD (g.rw + 1) 0) 32 32) := by
      rw [h17]; unfold ConLecheX86.Prove.F7.IotaRec.fireAddr; rw [if_neg hf0]
    have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [hS]; exact hacc.1.1
    simp only [KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
    cases hfire : g.rl.fire with
    | plain => rw [hfire] at hfa; exact absurd hfa hf0
    | levels lvls =>
      rw [hfire] at hfa
      obtain ⟨hfp, hfl, hk2, hcnt, -⟩ := hfa
      have hrk : RdOK (g.fr.getD 17 0#64) 1 := rdok_fld0 hwA hR17 (by omega) (by omega)
      refine wpS_rd (rd_byte0v (by xent) hR17 (by omega) hk2) (fun hr0 => ?_)
      have hnest : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins := by
        intro l p hp; rw [hfire] at hp; cases hp
      xrun hk
      · rename_i hbr
        refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64) hc hsplb hnl
          hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
        · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega), hs13]
          rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
            show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, hs6, hs13,
            BitVec.toNat_ofNat] at hbr
          omega
        · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          rw [hKC, ← hbp, ← hB, ← h18', show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
          xent
      · rename_i hbr
        refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 + 1#64) hc hsplb
          hnl hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
        · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega)]
          rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
            show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hs6, hs13, BitVec.toNat_ofNat] at hbr
          simp only [BitVec.toNat_add, hs6, BitVec.toNat_ofNat]
          omega
        · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          rw [hKC, ← hbp, ← hB, ← h18', show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
          xent
    | nested lvls pins =>
      rw [hfire] at hfa
      obtain ⟨hfp, hfl, hk1, hcnt, -, hpl⟩ := hfa
      have hrk : RdOK (g.fr.getD 17 0#64) 1 := rdok_fld0 hwA hR17 (by omega) (by omega)
      have hrc : RdOK (g.fr.getD 17 0#64 + 4#64) 4 := rdok_fld (c := 4) hwA hR17 (by omega) (by omega)
      refine wpS_rd (rd_byte0v (by xent) hR17 (by omega) hk1) (fun hr0 => ?_)
      refine wpS_rd (rd_w32v (by xent) hR17 (by omega) hcnt) (fun hr1 => ?_)
      xrun hk
      have hL32 : lvls.length < 2 ^ 32 := by rw [← hcnt]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
      have hpl1 := hpl.1
      unfold listWords at hpl1
      generalize hM : (BitVec.setWidth 64 (BitVec.ofNat 32 lvls.length) * 4#64 + 7#64 &&& 18446744073709551608#64) = M
      have hMv : M.toNat = 8 * ((lvls.length + 1) / 2) := by
        rw [← hM, ConLecheX86.Prove.F7.IotaRec.RC.mask8]
        have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 lvls.length) * 4#64 + 7#64).toNat = 4 * lvls.length + 7 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        rw [hsw]; omega
      have hpo : g.fr.getD 17 0#64 + M + 8#64 = x.a.base + BitVec.ofNat 64 (8 * pinsOff g lvls) := by
        rw [hR17]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hMv, pinsOff]
        omega
      have hpc : fld (g.aws.getD (pinsOff g lvls) 0) 0 32 = pins.length := hpl.2.1
      have hrp : RdOK (g.fr.getD 17 0#64 + M + 8#64) 4 := by
        rw [hpo]; exact rdok_fld0 hwA rfl (by unfold pinsOff; omega) (by omega)
      refine wpS_rd (rd_w32v0 (by xent) hpo (by unfold pinsOff; omega) hpc) (fun hr2 => ?_)
      xrun hk
      all_goals first
        | (xend
           unfold Post iotaRecC; rw [ConLecheX86.F2.Prove.F7.rmCX.outcome_eq]
           exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept
             (ConLecheX86.Prove.F7.IotaRec.RC.end_any hm (by simp only [KAt, Saved]; xent)))
        | skip
      rename_i _ hb1 hb2 _
      have hP32 : pins.length < 2 ^ 32 := by rw [← hpc]; unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
      have hrnd : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length % 16 = 0 ∧ 4 * pins.length ≤ ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length ∧ ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length < 2 ^ 36 := by
        unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
      have hrcx : (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length) * 4#64 + 15#64 &&& 18446744073709551600#64) =
          BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length) := by
        apply BitVec.eq_of_toNat_eq
        rw [ConLecheX86.Prove.F7.IotaRec.RC.mask16]
        have hsw : (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length) * 4#64 + 15#64).toNat = 4 * pins.length + 15 := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        rw [hsw, BitVec.toNat_ofNat]; unfold ConLecheX86.Prove.F7.IotaRec.rnd16; omega
      rw [hrcx] at hb2 ⊢
      have hls : x.lim.toNat ≤ g.sp.toNat := hlim
      have hg2 : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length ≤ g.sp.toNat - x.lim.toNat := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_sub, BitVec.toNat_ofNat, hsp] at hb2
        have := g.sp.isLt; have := x.lim.isLt
        rw [Nat.mod_eq_of_lt (by omega : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length < 2 ^ 64)] at hb2
        omega
      obtain ⟨sp', hsp'⟩ : ∃ v, v = s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length) := ⟨_, rfl⟩
      have hspN : sp'.toNat = g.sp.toNat - ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length := by
        rw [hsp', hsp, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ConLecheX86.Prove.F7.IotaRec.rnd16 pins.length < 2 ^ 64)]
        have := g.sp.isLt; omega
      rw [← hsp']
      have hloS : x.lo.toNat ≤ sp'.toNat := by unfold cStackSlack at hslack; omega
      refine ConLecheX86.Prove.F7.IotaRec.RC.exitS_exP (SepProp.entails_trans ?_ (inmem_carve W x R ra t
        { g with fr := (g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp' }
        (ConLecheX86.Prove.F7.IotaRec.Buf g.lb g.lvs ∗ ConLecheX86.Prove.F7.IotaRec.Buf g.mb g.mvs) sp' pins.length (by show sp'.toNat + _ = g.sp.toNat; omega) hloS)) ?_
      · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [hKC, ← hbp, ← hB, ← h18', show x.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [hS]]
        xent
      · intro cur hcur
        refine exit_cut (C := cutsC W K n x R ra t)
          (.pin ({ g with
              fr := (g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp', sp := sp' } :
              IRG (ConLecheX86.F2.Prove.F7.KView.withEnv W)) 0 cur lvls pins) rfl (fun m hm => ⟨?_, hm, by show (2 : Nat) ^ 38 + (2 ^ 33 - 0) < 2 ^ 39; decide⟩)
        refine ⟨⟨⟨hT, hbp, rfl, h14, h15, hdf, hkept, by rw [hspN]; omega, hloS, by rw [hspN]; omega, hrep, hgeo, hext,
          hφ, hext_pk, by simp only [List.length_set]; exact hfr,
          FrE.set (FrE.set hfe (by omega) (by omega) _) (by omega) (by omega) _, hra⟩,
          FrF.set (FrF.set hfrb (by omega) (by omega) _) (by omega) (by omega) _, hmb, hmb2, hmn, by rw [hspN]; omega,
          by rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact h18,
          by rw [slot_set_ne (by omega), slot_set_ne (by omega)]; exact h19, hlvs, hhs, hlv, hus, husl, hlb, h12⟩,
          hfire, ?_, ?_, ?_, hcur, rfl, Nat.zero_le _, hpo, hpl, fun v hv => by simp [hs] at hv, ?_⟩
        · show slot ((g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp') 20 = sp'
          exact slot_set_eq (by simp only [List.length_set]; rw [hfr]; omega)
        · show (slot ((g.fr.set 21 (BitVec.setWidth 64 (BitVec.ofNat 32 pins.length))).set 20 sp') 21).toNat = _
          rw [slot_set_ne (by omega), slot_set_eq (by rw [hfr]; omega)]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega
        · show sp'.toNat + _ = g.lb.toNat
          rw [hspN, ← hsplb]; omega
        · rw [hrun, if_pos hnl, segArgs_nested W K n x g hfire]
          rfl
  · rename_i heq _ hz hbr
    have hnl : nlev g = uL.length := by
      have := congrArg BitVec.toNat heq; rw [h12] at this; rw [this]; exact h23
    have hnest : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins := by
      intro lvls pins hp; have := hfz.mp (h17 ▸ hz); rw [this] at hp; cases hp
    refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64) hc hsplb hnl hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
    · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega), hs13]
      rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
        show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_add, hs6, hs13,
        BitVec.toNat_ofNat] at hbr
      omega
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xent
  · rename_i heq _ hz hbr
    have hnl : nlev g = uL.length := by
      have := congrArg BitVec.toNat heq; rw [h12] at this; rw [this]; exact h23
    have hnest : ∀ lvls pins, g.rl.fire ≠ .nested lvls pins := by
      intro lvls pins hp; have := hfz.mp (h17 ▸ hz); rw [this] at hp; cases hp
    refine deq_plain_exit W K n x R ra t g uL s _ _ ((g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 + 1#64) hc hsplb hnl hrun hnest ?_ rfl rfl rfl rfl rfl hdf hkept ?_
    · rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega)]
      rw [show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 6 0#64 = g.fr.getD 6 0#64 from slot_set_ne (by omega),
        show (g.fr.set 20 (g.fr.getD 3 0#64)).getD 13 0#64 = g.fr.getD 13 0#64 from slot_set_ne (by omega)] at hbr
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hs6, hs13, BitVec.toNat_ofNat] at hbr
      simp only [BitVec.toNat_add, hs6, BitVec.toNat_ofNat]
      omega
    · simp only [InMem, Frame, ConLecheX86.Prove.F7.IotaRec.Buf, BufCells]
      rw [hKC, ← hbp, ← hB, ← h18']
      xent

end LeqR

end ConLecheX86.F2.Prove.F7.IotaRec.RC

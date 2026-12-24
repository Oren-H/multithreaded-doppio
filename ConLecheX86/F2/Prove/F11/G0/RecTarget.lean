import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G0.Code2
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.M4b.Proof.Facts.ExprOps
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.Facts2

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Link.Ind.Facts (ExprOpsAux.tagOf_apply ExprOpsAux.tagV ExprOpsAux.viewApp_apply
  ExprOpsAux.viewBind_apply ExprOpsAux.stripPis_run ExprOps.RelBP ExprOps.denoteBP ExprOpsAux.denoteBP_some)

namespace ConLecheX86.F2.Prove.F11.G0.RecTarget
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

/-! ## The model, as pure values -/

/-- The head of an application spine (con-leche `Expr.getAppFn` on handles): down the `app` nodes' functions. -/
def headP (st : Store) (h : Handle) : Handle :=
  match st.viewE? h with
  | some (.app f _) => if hc : f < h then headP st f else h
  | _ => h
termination_by h
decreasing_by exact hc

theorem headP_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    headP st h = headP st f := by
  rw [headP, hv]; simp only [hf, dite_true]

theorem headP_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : headP st h = h := by
  rw [headP, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

/-- The head of a spine of a well-formed store is an expression node. -/
theorem headP_node {st : Store} (hwf : st.WF) : ∀ (h : Handle), (st.viewE? h).isSome →
    (st.viewE? (headP st h)).isSome := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro hh
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    by_cases hav : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hav
      obtain ⟨hf, -, hf3, -⟩ := ConLecheX86.Prove.F11.echild2 hwf hv (Or.inl rfl)
      have hlt : f < h := by simp only [Handle] at hf3 ⊢; lia
      rw [headP_app hv hlt]
      exact ih f hlt hf
    · rw [headP_other hv (fun f a he => hav ⟨f, a, he⟩)]
      exact hh

/-- The answer once the head `hd` of the major's domain is known: the index of its constant among `names`,
`names.length` for none (or for a head that is no constant). -/
def tgtOf (st : Store) (names : List Nat) (hd : Handle) : Nat :=
  match st.viewE? hd with
  | some (.const n _) => (names.findIdx? (· == n)).getD names.length
  | _ => names.length

theorem lt_fuel32 {e : Nat} (h : e < 2 ^ 32) : e < 3 * coreWalkFuel := by
  unfold coreWalkFuel; lia

/-! ## The model's runs -/

section Run

variable {σ : Type} [IndCtx σ]

theorem bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {a : α}
    (hx : x s = .ok (a, s')) : (x >>= f) s = f a s' := by
  show (do let (a, s) ← x s; f a s : Except Exit (β × σ)) = _
  rw [hx]; rfl

theorem tagOf_run {s : σ} {h : Handle} {v : NodeE} (hv : (IndCtx.store s).viewE? h = some v) :
    (tagOf h : AM σ ETag) s = .ok (ExprOpsAux.tagV v, s) := by
  rw [ExprOpsAux.tagOf_apply, hv]

theorem getAppFn_succ (fuel : Nat) (h : Handle) :
    (getAppFn (fuel + 1) h : AM σ Handle) = (tagOf h >>= fun t => if t == ETag.app then
      (viewApp h >>= fun o => match o with
        | none => failDanglingE
        | some (f, _) => getAppFn fuel f) else pure h) := rfl

/-- **`getAppFn` (M4b) answers `headP`** on a well-formed store, from an expression node below `3 · fuel`, the
state unchanged: the fuel is never spent (a child of a node is 3 words or more below it). -/
theorem getAppFn_ok {s : σ} (hwf : (IndCtx.store s).WF) :
    ∀ (fuel : Nat) (h : Handle), ((IndCtx.store s).viewE? h).isSome → h < 3 * fuel →
      (getAppFn fuel h : AM σ Handle) s = .ok (headP (IndCtx.store s) h, s)
  | 0, h, _, hlt => by simp only [Handle] at hlt; lia
  | fuel + 1, h, hh, hlt => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    rw [getAppFn_succ, bind_run (tagOf_run hv)]
    by_cases hav : ∃ f a, v = .app f a
    · obtain ⟨f, a, rfl⟩ := hav
      obtain ⟨hf, -, hf3, -⟩ := ConLecheX86.Prove.F11.echild2 hwf hv (Or.inl rfl)
      have hflt : f < h := by simp only [Handle] at hf3 ⊢; lia
      have hf3' : f < 3 * fuel := by simp only [Handle] at hf3 hlt ⊢; lia
      rw [if_pos (by rfl)]
      have hva : (viewApp h : AM σ (Option (Handle × Handle))) s = .ok (some (f, a), s) := by
        rw [ExprOpsAux.viewApp_apply, hv]
      rw [bind_run hva, headP_app hv hflt]
      exact getAppFn_ok hwf fuel f hf hf3'
    · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
      have ht : (ExprOpsAux.tagV v == ETag.app) = false := by
        cases v <;> first | rfl | exact absurd rfl (hna _ _)
      rw [ht, if_neg (by simp), headP_other hv hna]
      rfl

/-- The body of a strip is an expression node. -/
theorem stripPis_body {s : σ} (hwf : (IndCtx.store s).WF) {k : Nat} {h : Handle}
    (hh : ((IndCtx.store s).viewE? h).isSome) {r : Option (List Handle × Handle)} {s' : σ}
    (hr : (stripPis k h : AM σ _) s = .ok (r, s')) {q : List Handle × Handle} (hq : r = some q) :
    ((IndCtx.store s).viewE? q.2).isSome := by
  obtain ⟨-, hrel⟩ := ExprOpsAux.stripPis_run k hwf hr
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.decodeE_isSome_of_view hwf
    (Option.get_mem hh))
  have hd := hrel E hE
  subst hq
  obtain ⟨xs, y, -, hy, -⟩ := ExprOpsAux.denoteBP_some hd
  exact ConLecheX86.Prove.F11.viewE_of_decodeE (by rw [hy]; rfl)

theorem viewConst_run {s : σ} {h n us : Handle} (hv : (IndCtx.store s).viewE? h = some (.const n us)) :
    (viewConst h : AM σ (Option (Handle × Handle))) s = .ok (some (n, us), s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.const n us) => pure (some (n, us)) | _ => pure none : AM σ _) s = _
  rw [hv]; rfl

theorem viewBind_run_pi {s : σ} {h dom b : Handle} (hv : (IndCtx.store s).viewE? h = some (.forallE dom b)) :
    (viewBind h : AM σ (Option (Handle × Handle))) s = .ok (some (dom, b), s) := by
  rw [ExprOpsAux.viewBind_apply, hv]

theorem recTargetOf_eq (names : List Handle) (mI : Nat) (ty : Handle) :
    (recTargetOf names mI ty : AM σ Nat) = (stripPis mI ty >>= fun r => match r with
      | none => pure names.length
      | some q => tagOf q.2 >>= fun t => if t == ETag.forallE then
          (viewBind q.2 >>= fun o => match o with
            | none => failDanglingE
            | some (dom, _) => getAppFn coreWalkFuel dom >>= fun hd => tagOf hd >>= fun t2 =>
                if t2 == ETag.const then (viewConst hd >>= fun o2 => match o2 with
                  | none => failDanglingE
                  | some (n, _) => match names.findIdx? (· == n) with
                    | some t => pure t
                    | none => pure names.length)
                else pure names.length)
        else pure names.length) := rfl

/-- No strip: none (`names.length`). -/
theorem rt_none {names : List Handle} {mI : Nat} {ty : Handle} {s : σ}
    (hs : (stripPis mI ty : AM σ _) s = .ok (none, s)) :
    (recTargetOf names mI ty : AM σ Nat) s = .ok (names.length, s) := by
  rw [recTargetOf_eq, bind_run hs]; rfl

/-- The body is no `∀`: none. -/
theorem rt_notpi {names : List Handle} {mI : Nat} {ty : Handle} {s : σ} {q : List Handle × Handle}
    {v : NodeE} (hs : (stripPis mI ty : AM σ _) s = .ok (some q, s))
    (hv : (IndCtx.store s).viewE? q.2 = some v) (hnp : ∀ dom b, v ≠ .forallE dom b) :
    (recTargetOf names mI ty : AM σ Nat) s = .ok (names.length, s) := by
  rw [recTargetOf_eq, bind_run hs]
  show (tagOf q.2 >>= _) s = _
  rw [bind_run (tagOf_run hv)]
  have ht : (ExprOpsAux.tagV v == ETag.forallE) = false := by
    cases v <;> first | rfl | exact absurd rfl (hnp _ _)
  rw [ht]; rfl

/-- The body is a `∀` with domain `dom`: the answer at the head of `dom`'s spine. -/
theorem rt_pi {names : List Handle} {mI : Nat} {ty : Handle} {s : σ} {q : List Handle × Handle}
    {dom b : Handle} (hwf : (IndCtx.store s).WF) (hs : (stripPis mI ty : AM σ _) s = .ok (some q, s))
    (hv : (IndCtx.store s).viewE? q.2 = some (.forallE dom b))
    (hd32 : dom < 2 ^ 32) :
    (recTargetOf names mI ty : AM σ Nat) s =
      .ok (tgtOf (IndCtx.store s) names (headP (IndCtx.store s) dom), s) := by
  obtain ⟨hdom, -, -, -⟩ := ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))
  rw [recTargetOf_eq, bind_run hs]
  show (tagOf q.2 >>= _) s = _
  rw [bind_run (tagOf_run hv), if_pos (by rfl), bind_run (viewBind_run_pi hv)]
  have hfuel : dom < 3 * coreWalkFuel := lt_fuel32 hd32
  show (getAppFn coreWalkFuel dom >>= _) s = _
  rw [bind_run (getAppFn_ok hwf _ dom hdom hfuel)]
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (headP_node hwf dom hdom)
  rw [bind_run (tagOf_run hw)]
  by_cases hc : ∃ n us, w = .const n us
  · obtain ⟨n, us, rfl⟩ := hc
    rw [if_pos (by rfl), bind_run (viewConst_run hw)]
    unfold tgtOf
    rw [hw]
    dsimp only
    cases names.findIdx? (· == n) <;> rfl
  · have hnc : ∀ n us, w ≠ .const n us := fun n us he => hc ⟨n, us, he⟩
    have ht : (ExprOpsAux.tagV w == ETag.const) = false := by
      cases w <;> first | rfl | exact absurd rfl (hnc _ _)
    rw [ht]
    unfold tgtOf
    rw [hw]
    cases w <;> first | rfl | exact absurd rfl (hnc _ _)

end Run

/-! ## The machine -/

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of)
open ConLecheX86.F2.Prove.F11.G0.RecTargetCode (code)

inductive Cut | entry | head | scan (n : Nat)

variable [XHost]

/-- What holds at both loop heads: the two pushed words and the alignment word below the return cell, the callee
returned (`rsp` = the entry's `- 24`), `rbx` = the names, `rbp` = `k`. -/
def Mid {σ : Type} [IndCtx σ] (x : TArgs σ) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧ s.regs.rbx.toBitVec = x.p ∧
  s.regs.rbp.toBitVec.toNat = x.vs.length ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  ArenaR (IndCtx.store x.s) x.img ∧ x.vs.length < 2 ^ 32 ∧ x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat ∧
  RdOK s.regs.r15.toBitVec (4 * x.img.us.length) ∧ RdOK s.regs.rbx.toBitVec (4 * x.vs.length) ∧
  X86WP.RdOK (s.regs.rsp.toBitVec - 8#64) 40 ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 40

/-- The memory at both loop heads, at the cut's own `rsp`. -/
def MidMem {σ : Type} (x : TArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) (r : BitVec 64) : SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion r 8 ∗ memRegion (r - 8#64) 8 ∗
    memRegion x.lo ((r - 8#64).toNat - x.lo.toNat) ∗
    ((Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ (x.p ↦₃₂ᵣ* x.vs)) ∗ R)

/-- The model's answer, as `recTargetC`'s `res` names it. -/
abbrev Ans {σ : Type} [IndCtx σ] (x : TArgs σ) (t : MachineData) : Except Exit (Nat × σ) :=
  recTargetOf (x.vs.map BitVec.toNat) t.regs.rdx.toBitVec.toNat (t.regs.rcx.toBitVec.toNat % 2 ^ 32) x.s

def cuts (σ : Type) [IndCtx σ] (x : TArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_rec_target" | .head => "ib_rec_target__head" | .scan _ => "ib_rec_target__scan"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdx = t.regs.rdx ∧ s.regs.rcx = t.regs.rcx ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (recTargetC σ).args x s ∧ (recTargetC σ).acc x s ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .head => fun s => Mid x t s ∧ ((IndCtx.store x.s).viewE? s.regs.rax.toBitVec.toNat).isSome ∧
        s.regs.rax.toBitVec.toNat < 2 ^ 32 ∧
        Ans x t = .ok (tgtOf (IndCtx.store x.s) (x.vs.map BitVec.toNat)
          (headP (IndCtx.store x.s) s.regs.rax.toBitVec.toNat), x.s)
    | .scan n => fun s => Mid x t s ∧ s.regs.rcx.toBitVec.toNat = n ∧ n < 2 ^ 32 ∧
        Ans x t = .ok (((x.vs.map BitVec.toNat).findIdx? (· == n)).getD x.vs.length, x.s) ∧
        s.regs.rax.toBitVec.toNat ≤ x.vs.length ∧
        ∀ j, j < s.regs.rax.toBitVec.toNat → (x.vs.getD j 0#32).toNat ≠ n
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((recTargetC σ).pre x t.noMem ∗ R))
    | .head => fun s => SepProp.Satisfies (MidMem x R ra t s.regs.rsp.toBitVec)
    | .scan _ => fun s => SepProp.Satisfies (MidMem x R ra t s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 70
    | .head => fun s => 2 ^ 65 + s.regs.rax.toBitVec.toNat
    | .scan _ => fun s => x.vs.length - s.regs.rax.toBitVec.toNat

/-- The return (`addq $8, %rsp; popq %rbp; popq %rbx; retq`): the System V return with the stack area whole. -/
theorem rt_ret {σ : Type} [IndCtx σ] {x : TArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData} {r : Nat}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hres : Ans x t = .ok (r, x.s))
    (hrax : st.regs.rax.toBitVec.toNat = r) (hlo : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat) ∗
      ((Arena t.regs.r15.toBitVec x.img ∗ ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ (x.p ↦₃₂ᵣ* x.vs)) ∗ R)) :
    (recTargetC σ).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, ⟨r, hres, hrax⟩⟩
  simp only [recTargetC, TCells, StackMem, MachineData.noMem]
  have hT := t.regs.rsp.toBitVec.isLt
  rw [memRegion_zero, split24 (by lia),
    split8 (r := t.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
    show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  xsep hm

theorem low32_mod (r : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat % 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]; lia

omit [XHost] in
theorem ans_len {σ : Type} [IndCtx σ] {x : TArgs σ} {t : MachineData}
    (h : Ans x t = .ok ((x.vs.map BitVec.toNat).length, x.s)) : Ans x t = .ok (x.vs.length, x.s) := by
  rw [List.length_map] at h; exact h

omit [XHost] in
theorem lt_cap {a q L c : Nat} (ha : a < L) (hq : a = q) (hL : L = c) (hc : c ≤ 2 ^ 32) : q < 2 ^ 32 := by lia

omit [XHost] in
theorem kids32 {d b q : Nat} (hd : d + 3 ≤ q) (hb : b + 3 ≤ q) (hq : q < 2 ^ 32) : d < 2 ^ 32 ∧ b < 2 ^ 32 := by
  lia

omit [XHost] in
theorem tag_is {us : List (BitVec 32)} {i n T : Nat} (ht : (us.getD i 0).toNat % 256 = T)
    (h : BitVec.setWidth 8 (us.getD i 0#32) = BitVec.ofNat 8 n) (hn : n < 256) : T = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  rw [← ht]
  have e : (us.getD i 0) = (us.getD i 0#32) := rfl
  rw [e]; lia

omit [XHost] in
theorem tag_isnt {us : List (BitVec 32)} {i n T : Nat} (ht : (us.getD i 0).toNat % 256 = T)
    (h : (BitVec.setWidth 8 (us.getD i 0#32) == BitVec.ofNat 8 n) = false) (hn : n < 256) : T ≠ n := by
  intro he
  have : BitVec.setWidth 8 (us.getD i 0#32) = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq
    have e : (us.getD i 0) = (us.getD i 0#32) := rfl
    rw [e] at ht
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  rw [this] at h
  simp at h

omit [XHost] in
theorem tag_pi {v : NodeE} (h : Store.tagOf (.e v) = 7) : ∃ dom b, v = .forallE dom b := by
  cases v <;> simp [Store.tagOf] at h ⊢

omit [XHost] in
theorem not_pi {v : NodeE} (h : Store.tagOf (.e v) ≠ 7) : ∀ dom b, v ≠ .forallE dom b := by
  rintro dom b rfl; exact h rfl

omit [XHost] in
theorem tag_app {v : NodeE} (h : Store.tagOf (.e v) = 5) : ∃ f a, v = .app f a := by
  cases v <;> simp [Store.tagOf] at h ⊢

omit [XHost] in
theorem not_app {v : NodeE} (h : Store.tagOf (.e v) ≠ 5) : ∀ f a, v ≠ .app f a := by
  rintro f a rfl; exact h rfl

omit [XHost] in
theorem tag_const {v : NodeE} (h : Store.tagOf (.e v) = 4) : ∃ n us, v = .const n us := by
  cases v <;> simp [Store.tagOf] at h ⊢

omit [XHost] in
theorem not_const {v : NodeE} (h : Store.tagOf (.e v) ≠ 4) : ∀ n us, v ≠ .const n us := by
  rintro n us rfl; exact h rfl

omit [XHost] in
/-- An expression node has 3 units or more (12 bytes: app, lam, pi; every other node twice its words). -/
theorem units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units := by
  have := ConLecheX86.Prove.F11.words_e_ge v
  unfold Node.units; split <;> lia

omit [XHost] in
theorem meas_head {d : Nat} (h : d < 2 ^ 32) : 2 ^ 65 + d < 2 ^ 70 := by lia

omit [XHost] in
theorem span_facts {a w L h : Nat} (hra : a = h) (h1 : 1 ≤ h) (hs : h + w ≤ L) (hw : 3 ≤ w) :
    a < L ∧ a + 3 ≤ L ∧ 1 ≤ a := by lia

set_option maxHeartbeats 4000000 in
theorem r_entry (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hsb : (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (x : TArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts σ x R ra t).Region ((recTargetC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdx, hcx, hal, ⟨har, hty, hdi, hsi, hlen, hlo⟩, ⟨hrA, hrT, hrP, hsa⟩,
    hstk⟩ := hpre
  simp only [recTargetC, TCells, StackMem, MachineData.noMem]
  rw [← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
  have ⟨hr32, hw32⟩ := StackArea.guard (slack := 32) hsa (by lia)
  rw [← hsp, split24 (by lia)]
  rw [split8 (r := s.regs.rsp.toBitVec - 24#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)]
  xrun hk
  xcallHe hsb with (⟨x.s, x.img, x.top⟩ : BArgs σ) (frame := F)
  case hd => decide
  case hmem =>
    simp only [stripPisBodyC, stripBodyC, BCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [stripPisBodyC, stripBodyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨har, ?_⟩
    rw [low32_mod]; exact hty
  case hacc =>
    simp only [stripPisBodyC, stripBodyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrA, hrT⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8#64)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact ⟨hr32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
      hw32.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact hends.elim
  case hret =>
    intro s' hres
    simp only [stripPisBodyC, stripBodyC, afterCall, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64] at hres
    obtain ⟨r, hr, hrax⟩ := hres
    rw [low32_mod, hdx, hcx] at hr
    simp only [stripPisBodyC, stripBodyC, BCells, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    have hty' : ((IndCtx.store x.s).viewE? (t.regs.rcx.toBitVec.toNat % 2 ^ 32)).isSome := hcx ▸ hty
    obtain ⟨hwf, hao⟩ := har
    have hcap := hwf.cap_le
    have hlenA := hao.len
    rcases r with _ | q
    ·
      xrun hk
      ·
        exfalso
        have h0 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrax]; rfl)
        have hne := ‹(s'.regs.rax.toBitVec == 0#64) = false›
        rw [h0] at hne
        exact absurd hne (by decide)
      · xend
        refine rt_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (ans_len (rt_none hr))
          hsi (hsp ▸ hlo) ?_
        rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
        xsep hm
    ·
      have hq := stripPis_body hwf.toWF hty' hr rfl
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hq
      obtain ⟨h1, hspan⟩ := F2.Prove.F11.viewE_span hwf hao hv
      obtain ⟨hj0, hj1, hj2⟩ := span_facts hrax h1 hspan (units_e_ge v)
      have htag := F2.Prove.F11.viewE_tag hao hv
      have hrA' : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hrA
      have hrq : s'.regs.rax.toBitVec.toNat = q.2 := hrax
      have hq32 : q.2 < 2 ^ 32 := lt_cap hj0 hrq hlenA hcap
      xrun hk
      ·
        have h7 := tag_is htag (by rw [← hrq]; exact ‹BitVec.setWidth 8 (x.img.us.getD s'.regs.rax.toBitVec.toNat 0#32) = 7#8›)
          (by decide)
        obtain ⟨dom, b, rfl⟩ := tag_pi h7
        obtain ⟨hdom, -, hd3, hb3⟩ := ConLecheX86.Prove.F11.echild2 hwf.toWF hv (Or.inr (Or.inr rfl))
        obtain ⟨hfl, -⟩ : x.img.us.getD (q.2 + 1) 0 = BitVec.ofNat 32 dom ∧
            x.img.us.getD (q.2 + 2) 0 = BitVec.ofNat 32 b := F2.Prove.F11.viewE_fields hao hv
        obtain ⟨hd32, hb32⟩ := kids32 hd3 hb3 hq32
        have hw1 := unit_val hfl hd32
        xcut .head
        · dsimp only [Mid]
          rw [hrq, hw1]
          refine ⟨⟨?_, hdi, hsi, hsaved.2.2.1, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl, hkept,
            ⟨hwf, hao⟩, hlen, hsp ▸ hlo, hrA, by rw [hdi]; exact hrP, ?_, ?_⟩, hdom, hd32, rt_pi hwf.toWF hr hv hd32⟩
          · rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hr32
          · rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; exact hw32
        · simp only [MidMem]
          rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
          xnormt
          xsep hm
        · rw [hrq, hw1]; exact meas_head hd32
      ·
        exfalso
        have h0 := ‹s'.regs.rax.toBitVec = 0#64›
        have := congrArg BitVec.toNat h0
        rw [hrq] at this
        simp only [BitVec.toNat_ofNat] at this
        lia
      ·
        have h7 := tag_isnt htag (by rw [← hrq]; exact ‹(BitVec.setWidth 8 (x.img.us.getD s'.regs.rax.toBitVec.toNat 0#32) == 7#8) = false›)
          (by decide)
        xend
        refine rt_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
          (ans_len (rt_notpi hr hv (not_pi h7))) hsi (hsp ▸ hlo) ?_
        rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.2.2.1, ← hsaved.2.2.2.2.2]
        xsep hm

omit [XHost] in
theorem const_kids {st : Store} (hwf : st.WF) {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    n < h ∧ us < h :=
  ⟨hwf.kids_lt (ConLecheX86.Prove.F11.node_of_viewE hv) n (by simp [Node.kids]),
   hwf.kids_lt (ConLecheX86.Prove.F11.node_of_viewE hv) us (by simp [Node.kids])⟩

omit [XHost] in
theorem lt32_of {a c : Nat} (ha : a < c) (hc : c < 2 ^ 32) : a < 2 ^ 32 := by lia

omit [XHost] in
theorem lt_of3 {a c : Nat} (ha : a + 3 ≤ c) : a < c := by lia

omit [XHost] in
theorem meas_app {f c : Nat} (h : f + 3 ≤ c) : 2 ^ 65 + f < 2 ^ 65 + c := by lia

omit [XHost] in
theorem tgtOf_nc {st : Store} {names : List Nat} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hnc : ∀ n us, v ≠ .const n us) : tgtOf st names h = names.length := by
  unfold tgtOf; rw [hv]
  cases v <;> first | rfl | exact absurd rfl (hnc _ _)

omit [XHost] in
theorem tgtOf_c {st : Store} {names : List Nat} {h n us : Handle} (hv : st.viewE? h = some (.const n us)) :
    tgtOf st names h = (names.findIdx? (· == n)).getD names.length := by
  unfold tgtOf; rw [hv]

set_option maxHeartbeats 4000000 in
theorem r_head (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k) (x : TArgs σ) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts σ x R ra t).Region ((recTargetC σ).Outcome 0 x R ra t) .head := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, ⟨hwf, hao⟩, hlen, hlo, hrA, hrP, hrS, hwS⟩, hlive,
    h32, hans⟩ := hpre
  simp only [MidMem]
  rw [← h14, ← h15]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨h1, hspan⟩ := F2.Prove.F11.viewE_span hwf hao hv
  obtain ⟨hj0, hj1, hj2⟩ := span_facts rfl h1 hspan (units_e_ge v)
  have htag := F2.Prove.F11.viewE_tag hao hv
  xrun hk
  ·
    have h5 := tag_is htag ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 5#8› (by decide)
    obtain ⟨f, a, rfl⟩ := tag_app h5
    obtain ⟨hf, -, hf3, ha3⟩ := ConLecheX86.Prove.F11.echild2 hwf.toWF hv (Or.inl rfl)
    obtain ⟨hfl, -⟩ : x.img.us.getD (s.regs.rax.toBitVec.toNat + 1) 0 = BitVec.ofNat 32 f ∧
        x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0 = BitVec.ofNat 32 a :=
      F2.Prove.F11.viewE_fields hao hv
    obtain ⟨hf32, ha32⟩ := kids32 hf3 ha3 h32
    have hw1 := unit_val hfl hf32
    xcut .head
    · dsimp only [Mid]
      rw [hw1]
      refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, ⟨hwf, hao⟩, hlen, hlo, hrA, hrP, hrS, hwS⟩, hf, hf32, ?_⟩
      rw [hans, headP_app hv (lt_of3 hf3)]
    · simp only [MidMem]
      rw [← h14, ← h15]
      xsep hm
    · rw [hw1]; exact meas_app hf3
  ·
    have h5 := tag_isnt htag ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 5#8) = false›
      (by decide)
    have h4 := tag_is htag ‹BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) = 4#8› (by decide)
    obtain ⟨n, us, rfl⟩ := tag_const h4
    obtain ⟨hn, hus⟩ := const_kids hwf.toWF hv
    have hfl : u64At x.img.us (s.regs.rax.toBitVec.toNat + 2) = pack n us :=
      F2.Prove.F11.viewE_fields hao hv
    have hn32 := lt32_of hn h32
    have hw1 := unit_val (u64At_pack hfl hn32 (lt32_of hus h32)).1 hn32
    xcut (.scan n)
    · dsimp only [Mid]
      rw [hw1]
      refine ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, ⟨hwf, hao⟩, hlen, hlo, hrA, hrP, hrS, hwS⟩, rfl, hn32,
        ?_, by simp, fun j hj => absurd hj (by simp)⟩
      rw [hans, headP_other hv (not_app h5), tgtOf_c hv, List.length_map]
    · simp only [MidMem]
      rw [← h14, ← h15]
      xsep hm
    · show x.vs.length - (0#64).toNat < 2 ^ 65 + s.regs.rax.toBitVec.toNat
      simp only [BitVec.toNat_zero]; lia
  ·
    have h5 := tag_isnt htag ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 5#8) = false›
      (by decide)
    have h4 := tag_isnt htag ‹(BitVec.setWidth 8 (x.img.us.getD s.regs.rax.toBitVec.toNat 0#32) == 4#8) = false›
      (by decide)
    xend
    rw [headP_other hv (not_app h5), tgtOf_nc hv (not_const h4)] at hans
    refine rt_ret (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept (ans_len hans) hbp hlo ?_
    rw [hsp, ← h14, ← h15, show s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 24#64 - 16#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 24#64 - 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm

omit [XHost] in
theorem getD_lt {vs : List (BitVec 32)} {i : Nat} (hi : i < vs.length) : vs.getD i 0#32 = vs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

omit [XHost] in
theorem fidx_found {vs : List (BitVec 32)} {n i : Nat} (hi : i < vs.length) (he : (vs.getD i 0#32).toNat = n)
    (hb : ∀ j, j < i → (vs.getD j 0#32).toNat ≠ n) :
    ((vs.map BitVec.toNat).findIdx? (· == n)).getD vs.length = i := by
  have : (vs.map BitVec.toNat).findIdx? (· == n) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by simpa using hi, ?_, ?_⟩
    · rw [List.getElem_map, ← getD_lt hi]; simpa using he
    · intro j hj
      have hjl : j < vs.length := by lia
      rw [List.getElem_map, ← getD_lt hjl]; simpa using hb j hj
  rw [this]; rfl

omit [XHost] in
theorem fidx_none {vs : List (BitVec 32)} {n : Nat} (hb : ∀ j, j < vs.length → (vs.getD j 0#32).toNat ≠ n) :
    ((vs.map BitVec.toNat).findIdx? (· == n)).getD vs.length = vs.length := by
  have : (vs.map BitVec.toNat).findIdx? (· == n) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro y hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    have := hb j hj
    rw [getD_lt hj] at this
    simpa using this
  rw [this]; rfl

omit [XHost] in
theorem succ_toNat {r : BitVec 64} {L : Nat} (h : r.toNat < L) (hL : L < 2 ^ 32) : (r + 1#64).toNat = r.toNat + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

omit [XHost] in
theorem bad_succ {vs : List (BitVec 32)} {n i : Nat} (hb : ∀ j, j < i → (vs.getD j 0#32).toNat ≠ n)
    (hne : (vs.getD i 0#32).toNat ≠ n) : ∀ j, j < i + 1 → (vs.getD j 0#32).toNat ≠ n := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
  · exact hb j h
  · exact hne

omit [XHost] in
theorem w32_eq {w : BitVec 32} {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32)
    (h : w = BitVec.setWidth 32 r) : w.toNat = n := by
  rw [h, BitVec.toNat_setWidth, hr]; exact Nat.mod_eq_of_lt hn

omit [XHost] in
theorem w32_ne {w : BitVec 32} {r : BitVec 64} {n : Nat} (hr : r.toNat = n) (hn : n < 2 ^ 32)
    (h : (w == BitVec.setWidth 32 r) = false) : w.toNat ≠ n := by
  intro he
  have e : w = BitVec.setWidth 32 r := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt hn]; exact he)
  rw [e] at h; simp at h

set_option maxHeartbeats 4000000 in
theorem r_scan (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k) (x : TArgs σ) (R : SepProp) (ra : Int64)
    (t : MachineData) (n : Nat) :
    (cuts σ x R ra t).Region ((recTargetC σ).Outcome 0 x R ra t) (.scan n) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, ⟨hwf, hao⟩, hlen, hlo, hrA, hrP, hrS, hwS⟩, hcx, hn32,
    hans, hile, hbad⟩ := hpre
  simp only [MidMem]
  rw [← h14, ← h15, ← hbx]
  xrun hk
  · rename_i hlt
    have hlt' : s.regs.rax.toBitVec.toNat < x.vs.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt; lia
    rw [words32RO_splitB _ s.regs.rax.toBitVec x.vs hlt']
    xrun hk
    ·
      rename_i hne
      have hne' := w32_ne hcx hn32 hne
      have hi1 := succ_toNat hlt' hlen
      xcut (.scan n)
      · dsimp only [Mid]
        rw [hi1]
        exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, ⟨hwf, hao⟩, hlen, hlo, hrA, hrP, hrS, hwS⟩, hcx,
          hn32, hans, by lia, bad_succ hbad hne'⟩
      · simp only [MidMem]
        rw [← h14, ← h15, ← hbx, words32RO_splitB _ s.regs.rax.toBitVec x.vs hlt']
        xsep hm
      · show x.vs.length - (s.regs.rax.toBitVec + 1#64).toNat < x.vs.length - s.regs.rax.toBitVec.toNat
        rw [hi1]; lia
    ·
      rename_i heq
      have he := w32_eq hcx hn32 heq
      xend
      rw [fidx_found hlt' he hbad] at hans
      refine rt_ret (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
        ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept hans rfl hlo ?_
      rw [hsp, ← h14, ← h15, ← hbx, words32RO_splitB _ s.regs.rax.toBitVec x.vs hlt',
        show s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 24#64 - 16#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec + 24#64 - 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xsep hm
  ·
    rename_i hge
    have hge' : x.vs.length ≤ s.regs.rax.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge; lia
    have hi : s.regs.rax.toBitVec.toNat = x.vs.length := by lia
    rw [hi] at hbad
    xend
    rw [fidx_none hbad] at hans
    refine rt_ret (by show s.regs.rsp.toBitVec + 32#64 = _; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf
      ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept hans hbp hlo ?_
    rw [hsp, ← h14, ← h15, ← hbx, show s.regs.rsp.toBitVec + 24#64 - 8#64 = s.regs.rsp.toBitVec + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 24#64 - 16#64 = s.regs.rsp.toBitVec + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 24#64 - 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      show s.regs.rsp.toBitVec + 24#64 - 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm

theorem rt_meets_code (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hsb : (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body")) :
    (recTargetC σ).Meets 0 (Kraken.Labels.label! "ib_rec_target") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts σ x R ra t).runs_label
    (fun | .entry => r_entry σ hk hsb x R ra t | .head => r_head σ hk x R ra t
         | .scan n => r_scan σ hk x R ra t n)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hal, hargs, hacc, hstk⟩
    hmem

end ConLecheX86.F2.Prove.F11.G0.RecTarget

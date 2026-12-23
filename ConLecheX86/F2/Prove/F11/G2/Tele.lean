-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.Nest.PiChainRun
import ConLecheX86Text.F2
import ConLecheX86.Prove.Store.Views
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.Prove.Store.GenLemmas
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1

import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.GenHit2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.Tele
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

def code : Program := ⸨prog|
ib_check_tele:
    pushq %rbx
    pushq %rbp
    subq $8, %rsp
    movq %rdi, %rbx
    movq %rsi, %rbp
    movl 0(%rbp), %edi
    movq 24(%rbp), %rsi
    movl 4(%rbp), %edx
    xorl %ecx, %ecx
    callq check_constant_val
    movl 12(%rbx), %edi
    movl 12(%rbp), %eax
    addq %rax, %rdi
    movl 4(%rbp), %esi
    callq ib_strip_pis_body
    testl %eax, %eax
    je cl_reject
    cmpb $3, (%r15,%rax,4)
    jne cl_reject
    movl 8(%r15,%rax,4), %eax
    addq $8, %rsp
    popq %rbp
    popq %rbx
    retq⸩

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.ib_check_tele := by rfl

/-! ## The model's runs -/

section ModelRuns

variable {σ : Type} [IndCtx σ]

omit [IndCtx σ] in
theorem am_bind_ok {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s' : σ} {b : β}
    (h : (x >>= f) s = .ok (b, s')) : ∃ a s₁, x s = .ok (a, s₁) ∧ f a s₁ = .ok (b, s') := by
  have e : (x >>= f) s = (x s) >>= (fun p => f p.1 p.2) := rfl
  rw [e] at h
  revert h
  cases hx : x s with
  | error e => intro h; exact nomatch h
  | ok p => obtain ⟨a, s₁⟩ := p; intro h; exact ⟨a, s₁, rfl, h⟩

omit [IndCtx σ] in
theorem am_pure_ok {α : Type} {a b : α} {s s' : σ} (h : (Pure.pure a : AM σ α) s = .ok (b, s')) :
    b = a ∧ s' = s := by
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

omit [IndCtx σ] in
theorem am_bind_run {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s₁ : σ} {a : α} (h : x s = .ok (a, s₁)) :
    (x >>= f) s = f a s₁ := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [h]; rfl

def tagV : NodeE → ETag
  | .bvar _ => .bvar | .fvar _ _ => .fvar | .sort _ => .sort | .const _ _ => .const | .app _ _ => .app
  | .lam _ _ => .lam | .forallE _ _ => .forallE | .letE _ _ _ => .letE | .natLit _ => .lit | .strLit _ => .lit
  | .proj _ _ _ => .proj

theorem tagOf_apply (h : Handle) (s : σ) :
    (Ind.tagOf h : AM σ ETag) s = match (IndCtx.store s).viewE? h with
      | some v => .ok (tagV v, s)
      | none => (failDanglingE : AM σ ETag) s := by
  unfold Ind.tagOf
  show (match (IndCtx.store s).viewE? h with
    | some (.bvar _) => pure .bvar
    | some (.fvar _ _) => pure .fvar
    | some (.sort _) => pure .sort
    | some (.const _ _) => pure .const
    | some (.app _ _) => pure .app
    | some (.lam _ _) => pure .lam
    | some (.forallE _ _) => pure .forallE
    | some (.letE _ _ _) => pure .letE
    | some (.natLit _) | some (.strLit _) => pure .lit
    | some (.proj _ _ _) => pure .proj
    | none => failDanglingE : AM σ ETag) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem tagOf_ok {h : Handle} {s s' : σ} {t : ETag} (hr : (Ind.tagOf h : AM σ ETag) s = .ok (t, s')) :
    s' = s ∧ ∃ v, (IndCtx.store s).viewE? h = some v ∧ t = tagV v := by
  rw [tagOf_apply] at hr
  revert hr
  cases hv : (IndCtx.store s).viewE? h with
  | none => intro hr; exact nomatch hr
  | some v => intro hr; cases hr; exact ⟨rfl, v, rfl, rfl⟩

theorem viewBind_apply (h : Handle) (s : σ) :
    (viewBind h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with
        | some (.lam t b) | some (.forallE t b) => some (t, b) | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with
    | some (.lam t b) | some (.forallE t b) => pure (some (t, b)) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

theorem viewSort_apply (h : Handle) (s : σ) :
    (viewSort h : AM σ (Option Handle)) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.sort u) => some u | _ => none, s) := by
  show (match (IndCtx.store s).viewE? h with | some (.sort u) => pure (some u) | _ => pure none : AM σ _) s = _
  generalize (IndCtx.store s).viewE? h = o
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl

/-- **`stripPis` only reads**: a run ends in the state it started from. -/
theorem stripPis_state : ∀ (k : Nat) {s s' : σ} {h : Handle} {r : Option (List Handle × Handle)},
    (stripPis k h : AM σ _) s = .ok (r, s') → s' = s
  | 0, s, s', h, r, hr => by
    simp only [stripPis] at hr
    exact (am_pure_ok hr).2
  | k + 1, s, s', h, r, hr => by
    simp only [stripPis] at hr
    obtain ⟨t, s1, h1, h2⟩ := am_bind_ok hr
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_ok h1
    by_cases ht : tagV v = .forallE
    · obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by
        cases v <;> simp [tagV] at ht; exact ⟨_, _, rfl⟩
      rw [ite_eq_left (by rfl)] at h2
      obtain ⟨o, s2, h3, h4⟩ := am_bind_ok h2
      rw [viewBind_apply, hv] at h3; cases h3
      obtain ⟨o2, s3, h5, h6⟩ := am_bind_ok h4
      have := stripPis_state k h5
      subst this
      cases o2 <;> exact (am_pure_ok h6).2
    · rw [ite_eq_right (by simpa using ht)] at h2
      exact (am_pure_ok h2).2

end ModelRuns

section TeleModel

variable (T : TierI)

theorem tagOf_T {σ1 : RState} {h : Handle} {v : NodeE} (hv : σ1.store.viewE? h = some v) :
    (@Ind.tagOf RState T.I h) σ1 = .ok (tagV v, σ1) := by
  rw [@tagOf_apply RState T.I, T.store_eq, hv]

theorem sumTele_run {n : Nat} {cv : CValH} {σ1 : RState} {doms : List Handle} {body u : Handle}
    (hs : @stripPis RState T.I n cv.type σ1 = .ok (some (doms, body), σ1))
    (hv : σ1.store.viewE? body = some (.sort u)) :
    @checkSumTele RState T.I n cv σ1 = .ok ((cv, u), σ1) := by
  unfold checkSumTele
  rw [am_bind_run hs]
  dsimp only
  rw [am_bind_run (tagOf_T T hv), ite_eq_left (by rfl)]
  have h2 : (@viewSort RState T.I body) σ1 = .ok (some u, σ1) := by
    rw [@viewSort_apply RState T.I, T.store_eq, hv]
  rw [am_bind_run h2]
  rfl

/-- The sort node `body` is in the store: interning its node again hits it, the state as it was. -/
theorem internSort_hit {σ1 : RState} {body u : Handle} (hv : σ1.store.viewE? body = some (.sort u))
    (hwf : σ1.store.WF) : (@internSortEF2 RState T.I u) σ1 = .ok (body, σ1) := by
  have hn : σ1.store.node? body = some (.e (.sort u)) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i v hn; cases hv; exact hn
    · exact nomatch hv
  have hi : σ1.store.intern2 (.e (.sort u)) = some (body, σ1.store) :=
    ConLecheX86.Prove.Store.intern2_hit hwf hn
  have hget : (@getStore RState T.I) σ1 = .ok (σ1.store, σ1) := by
    show Except.ok (T.I.store σ1, σ1) = _
    rw [T.store_eq]
  have hset : (@setStore RState T.I σ1.store) σ1 = .ok ((), σ1) := by
    show Except.ok ((), T.I.setStore σ1 σ1.store) = _
    rw [T.setStore_eq]
  unfold internSortEF2 internEF2 internF2
  rw [am_bind_run hget]
  try dsimp only
  rw [hi]
  try dsimp only
  rw [am_bind_run hset]
  rfl

/-- **The model of `ib_check_tele`**: the constant check, the telescope stripped (state unchanged), its body the
sort node of `u`; the second strip and the intern of the sort hit, so the answer is `(ms.cvT, u)` at the state the
constant check left. -/
theorem tele_model {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat} {ms : MemberShape} {σ0 σ1 : RState}
    {doms : List Handle} {body u : Handle}
    (hc : T.I.checkConstantVal fe ms.cvT false false false σ0 = .ok ((), σ1))
    (hs : @stripPis RState T.I (nP + ms.nIdx) ms.cvT.type σ1 = .ok (some (doms, body), σ1))
    (hv : σ1.store.viewE? body = some (.sort u)) (hwf : σ1.store.WF) :
    @checkBlockTeleF2 RState T.I mode fe nP ms σ0 = .ok ((ms.cvT, u), σ1) := by
  have hc' : (@Ind.checkConstantVal RState T.I mode fe ms.cvT false false false) σ0 = .ok ((), σ1) := hc
  unfold checkBlockTeleF2
  rw [am_bind_run hc', am_bind_run (sumTele_run T hs hv)]
  dsimp only
  rw [am_bind_run hs]
  dsimp only
  rw [am_bind_run (internSort_hit T hv hwf), ite_eq_left (by simp)]
  rfl

/-- A run of `ib_strip_pis_body`'s model: `stripPis` (state unchanged), its body. -/
theorem stripBody_run {n : Nat} {e : Handle} {σ1 σ2 : RState} {v : Option Handle}
    (h : (do let r ← @stripPis RState T.I n e; Pure.pure (r.map (·.2)) : RM (Option Handle)) σ1 = .ok (v, σ2)) :
    σ2 = σ1 ∧ ∃ r, @stripPis RState T.I n e σ1 = .ok (r, σ1) ∧ v = r.map (·.2) := by
  obtain ⟨r, s1, h1, h2⟩ := am_bind_ok h
  have := @stripPis_state RState T.I n _ _ _ _ h1
  subst this
  obtain ⟨rfl, rfl⟩ := am_pure_ok h2
  exact ⟨rfl, r, h1, rfl⟩

/-- The level of a sort node decodes, and lies below the node. -/
theorem sort_level {st : Store} (hwf : st.WF) {body u : Handle} (hv : st.viewE? body = some (.sort u)) :
    (st.decodeL u).isSome ∧ u < body := by
  have hn : st.node? body = some (.e (.sort u)) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i v hn; cases hv; exact hn
    · exact nomatch hv
  obtain ⟨ent, he, hen⟩ : ∃ ent, st.nodes[body]? = some ent ∧ ent.node = .e (.sort u) := by
    unfold Store.node? at hn
    cases h : st.nodes[body]? with
    | none => rw [h] at hn; exact nomatch hn
    | some ent => rw [h] at hn; exact ⟨ent, rfl, by simpa using hn⟩
  have hd := hwf.decodes body ent he
  rw [hen] at hd
  simp only [Store.Decodes] at hd
  rw [Store.decodeE.eq_def, hv] at hd
  simp only [below] at hd
  split at hd
  · rename_i hlt
    exact ⟨by simpa using hd, hlt⟩
  · simp at hd

end TeleModel

/-! ## Small tools -/

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`: every part before `R` dropped into `anyHeap`. -/
local syntax "xdropT " term : tactic
macro_rules
  | `(tactic| xdropT $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

theorem wpS_ent' [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The access fact of a record of the chunks. -/
theorem roAcc_rd [XHost] {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hacc : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by omega)
    · exact ih hacc.2 ⟨c', hc', o, rfl, hl, hr⟩

theorem zx (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = (BitVec.setWidth 32 w).toNat := by
  rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))

/-- A live expression node lies inside the arena, below `2^32`. -/
theorem live_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  have hn : st.node? h = some (.e v) := by
    unfold Store.viewE? at hv
    split at hv
    · rename_i w hn; cases hv; exact hn
    · exact nomatch hv
  obtain ⟨ent, he, hen⟩ : ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
    unfold Store.node? at hn
    cases hh : st.nodes[h]? with
    | none => rw [hh] at hn; exact nomatch hn
    | some ent => rw [hh] at hn; exact ⟨ent, rfl, by simpa using hn⟩
  have hs := hok.wf.span h ent he
  have hs2 : (h : Nat) + ent.node.words ≤ st.top := hs.2
  have h3 : 3 ≤ ent.node.words := by
    rw [hen]; cases v <;> simp only [Node.words] <;> (try split) <;> omega
  have := hok.wf.top_le
  have := hok.wf.cap_le
  rw [hok.arena.len]
  omega

/-- A node whose tag byte is 3 is a sort node; its units `h + 2`, `h + 3` are its level. -/
theorem sort_of_tag {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (ht : BitVec.setWidth 8 (us.getD h 0#32) = 3#8) :
    ∃ u, v = .sort u ∧ u64At us (h + 2) = pack u 0 := by
  have htag := ConLecheX86.F2.Prove.F11.viewE_tag har hv
  have hf := ConLecheX86.F2.Prove.F11.viewE_fields har hv
  have h3 : (us.getD h 0#32).toNat % 2 ^ 8 = 3 := by
    have := congrArg BitVec.toNat ht
    simpa [BitVec.toNat_setWidth] using this
  have ht3 : ConLecheX86.Prove.Store.tagOf (.e v) = 3 := by
    rw [← htag]; simpa using h3
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at ht3
  exact ⟨_, rfl, hf⟩

/-- Two pieces of the room, `[a, b)` and `[b, c)`, are the room `[a, c)`. -/
theorem room_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat) ⊢ memRegion a (c.toNat - a.toNat) := by
  have hc := c.isLt
  rw [show c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) by omega,
    memRegion_split _ _ _ (by omega)]
  have e : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    rw [Nat.mod_eq_of_lt (by omega : b.toNat - a.toNat < 2 ^ 64)]
    omega
  rw [e]
  exact SepProp.entails_refl _

/-! ## The cut -/

section Proof

variable [XHost] (T : TierI)

inductive Cut | entry

def cuts (nd : Nat) (a : IArgs T TeleA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_check_tele"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (teleC T nd).args a s ∧ (teleC T nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          (ROCells a.a.R ∗ a.a.b.cells) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem p_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcv : (ccvIC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (a : IArgs T TeleA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((teleC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp0, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨⟨hdi, -, hlive⟩, hi, ⟨hdr, hIh, hH, hsi⟩, htb⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  obtain ⟨hl9, -, hNP, -, -, -, hMS⟩ := hH
  obtain ⟨e, hIe, hl5, hname, htype, -, hnidx, -, hlps, -⟩ := hMS a.a.i hi
  have hRh := roAcc_rd hRacc hIh
  have hRe := roAcc_rd hRacc hIe
  rw [show ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * a.a.i) =
      ConLecheX86.Prove.F11.G2.MsAddr hdr a.a.i from rfl, ← hsi] at hRe hIe
  rw [← hdi] at hRh hIh
  have hneed' : a.lo.toNat + (32 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  have hT : ROCells a.a.R ⊢ ROCells a.a.R ∗ ((s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr) ∗ (s.regs.rsi.toBitVec ↦₆₄ᵣ* e)) :=
    SepProp.entails_trans (ro_take hIh) (SepProp.entails_trans (sepConj_mono_left (ro_take hIe)) (by xent))
  refine wpS_ent' (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells T.V a.S a.B a.x ∗
    KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ a.a.b.cells ∗
    (s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr) ∗ (s.regs.rsi.toBitVec ↦₆₄ᵣ* e) ∗
    memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion a.lo ((s.regs.rsp.toBitVec - 24#64).toNat - a.lo.toNat)) ∗ R)) ?_ ?_
  · rw [frame3 h24]
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left hT))))))) ?_
    xent
  have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by omega
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xrun hk
  have hms : a.a.p.members.getD a.a.i default = a.a.p.members[a.a.i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hlv := hlive.1 _ (List.getElem_mem hi)
  xcallI hcv with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨a.a.p.members[a.a.i].cvT, a.a.b, e.getD 3 0#64, false, false, false⟩⟩ : IArgs T CcvA) (frame := F1)
  case hmem =>
    delta IAt ccvSig
    dsimp only
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs =>
    refine ⟨?_, rfl, ?_, rfl, hlps, hlv.1.1, htb, hlv.1.2.1, hlv.1.2.2⟩
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 0))).toNat = _
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hname
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact htype
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => exact hbacc
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.G2.ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · xdropT hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    cases v1
    delta IAt ccvSig
    dsimp only
    xrun hk
    have hb1 : (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)).toNat < 2 ^ 32 := BitVec.isLt _
    have hb2 : (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)).toNat < 2 ^ 32 := BitVec.isLt _
    xcallI hsp with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨a.a.p.nP + a.a.p.members[a.a.i].nIdx, a.a.p.members[a.a.i].cvT.type⟩⟩ : IArgs T NE) (frame := F2)
    case hmem =>
      simp only [IAt]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs =>
      refine ⟨?_, ?_, hlv.1.1.2.ext hext1⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32))).toNat = a.a.p.nP + a.a.p.members[a.a.i].nIdx
        have e1 : (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)).toNat = a.a.p.nP := hNP
        have e2 : (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)).toNat = a.a.p.members[a.a.i].nIdx := hnidx
        rw [BitVec.toNat_add, zx, zx, e1, e2, Nat.add_comm]
        exact Nat.mod_eq_of_lt (by omega)
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact htype
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono hrt1 hroom1.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.G2.ibXC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · xdropT hm'
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      obtain ⟨rfl, r, hr, rfl⟩ := stripBody_run T hM2
      simp only [IAt]
      xrun hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F11.G2.ibXC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (by xdropT hm)
      rename_i hnz
      obtain ⟨⟨doms, body⟩, rfl⟩ : ∃ q, r = some q := by
        cases r with
        | none =>
          exfalso
          have h0 : s2.regs.rax.toBitVec.toNat = 0 := hres2
          have : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
          rw [this] at hnz
          simp at hnz
        | some q => exact ⟨q, rfl⟩
      obtain ⟨hrax, hlb⟩ : s2.regs.rax.toBitVec.toNat = body ∧ LiveE σ2.store body := hres2
      obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.1 hlb
      have hok := hrep2.1
      obtain ⟨hb3, hlen⟩ := live_span hok hvb
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15]
      have hBw : WrOK s.regs.r15.toBitVec (4 * x2.img.us.length) := h15 ▸ hka2.1.2.1
      xrun hk
      case ht =>
        xend
        exact ConLecheX86.F2.Prove.F11.G2.ibXC.out_end T GiveUp.reject h14' h15' (by first | rfl | exact hdf) hkept (by xdropT hm)
      rename_i htag
      rw [hrax] at htag
      obtain ⟨u, rfl, hw1⟩ := sort_of_tag hok.arena hvb htag
      obtain ⟨hdec, hub⟩ := sort_level hok.wf hvb
      xend
      have hbnd : 3 * (a.a.p.nP + a.a.p.members[a.a.i].nIdx) < 2 ^ 32 :=
        ConLecheX86.F2.Prove.F11.Nest.PiChainRun.stripPis_run_lt T hok.wf (hlv.1.1.2.ext hext1) hr
      refine ConLecheX86.F2.Prove.F11.G2.ibXC.out_ret T (a.a.p.members[a.a.i].cvT, u) σ2 x2 φ2 rt2 ?_ (by first | rfl | exact hdf)
        ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept ⟨?_, ?_, hrep2, hgeo1.trans T hgeo2, hka2, hext1.trans hext2,
          Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), Nat.le_trans hrt1 hrt2, hroom2⟩ ?_ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp0]
      · show @checkBlockTeleF2 RState T.I a.a.mode a.fe a.a.p.nP (a.a.p.members.getD a.a.i default) a.σ = _
        rw [hms]
        exact tele_model T hM1 hr hvb hok.wf
      · refine ⟨?_, hdec⟩
        have hu32 : u < 2 ^ 32 := by
          exact Nat.lt_of_lt_of_le hub (Nat.le_trans (Nat.le_add_right body 3) (Nat.le_trans hb3 hlen))
        have hfo := (ConLecheX86.Prove.Store.u64At_pack hw1 hu32 (by decide)).1
        rw [hrax]
        exact ConLecheX86.Prove.Store.unit_val hfo hu32
      · show 3 * (a.a.p.nP + (a.a.p.members.getD a.a.i default).nIdx) < 2 ^ 32
        rw [hms]; exact hbnd
      · rw [← hsp0]
        show m ⊨ memRegion s.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B x2 ∗ KnotWords a.S a.lim φ2 false ∗
          IbRoom a.S a.rb rt2 a.rl ∗ (ROCells a.a.R ∗ a.a.b.cells) ∗ memRegion a.rt (rt2.toNat - a.rt.toNat) ∗
          memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
        have hgive : ROCells a.a.R ∗ ((s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr) ∗ (s.regs.rsi.toBitVec ↦₆₄ᵣ* e)) ⊢
            ROCells a.a.R :=
          SepProp.entails_trans (by xent : ROCells a.a.R ∗ ((s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr) ∗
              (s.regs.rsi.toBitVec ↦₆₄ᵣ* e)) ⊢ (ROCells a.a.R ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr)) ∗
              (s.regs.rsi.toBitVec ↦₆₄ᵣ* e))
            (SepProp.entails_trans (sepConj_mono_left (ro_give hIh)) (ro_give hIe))
        have hframe : memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄
            s.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            memRegion a.lo ((s.regs.rsp.toBitVec - 24#64).toNat - a.lo.toNat))) ⊢
            memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) := by
          rw [frame3 h24]
          exact sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
            (sepConj_mono_left (pointsTo64_memRegion _ _)))
        have hroom := room_join (a := a.rt) (b := rt1) (c := rt2) hrt1 hrt2
        refine Satisfies.mono (P := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells T.V a.S a.B x2 ∗
          KnotWords a.S a.lim φ2 false ∗ IbRoom a.S a.rb rt2 a.rl ∗
          ((ROCells a.a.R ∗ ((s.regs.rdi.toBitVec ↦₆₄ᵣ* hdr) ∗ (s.regs.rsi.toBitVec ↦₆₄ᵣ* e))) ∗ a.a.b.cells) ∗
          (memRegion a.rt (rt1.toNat - a.rt.toNat) ∗ memRegion rt1 (rt2.toNat - rt1.toNat)) ∗
          (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄
            s.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            memRegion a.lo ((s.regs.rsp.toBitVec - 24#64).toNat - a.lo.toNat))))) ∗ R)) ?_ ?_
        · exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (sepConj_mono_right
            (sepConj_mono_right (sepConj_mono_right (sepConj_mono (sepConj_mono_left hgive)
              (sepConj_mono hroom hframe))))))
        · simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15]
          xsep hm

/-- **`ib_check_tele` meets its contract** on every host that holds the block, at every placement `k`, whenever
the code at its two callees meets theirs. -/
theorem tele_meets_code {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hcv : (ccvIC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body")) :
    (teleC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tele") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => p_entry T hk nd hcv hsp x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_check_tele` meets its contract (THE RESULT).** The code the reader reads from the pinned text
`ib_check_tele.s`, placed anywhere in any host program, meets `teleC T nd` whenever the code at
`check_constant_val` and `ib_strip_pis_body` meets theirs: for every model state the bytes stand for (`KRep`),
every SHAPE record at `rdi` and member `i` (its MS entry at `rsi`), the call returns with M4b's
`checkBlockTele mode fe nP ms` run from that state (`rax` the level of the former's sort, a level that decodes),
or ends at a give-up. -/
theorem ib_check_tele_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_tele k) (nd : Nat)
    (hcv : (ccvIC T nd).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hsp : (stripPisBodyIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body")) :
    (teleC T nd).Meets 0 (Kraken.Labels.label! "ib_check_tele") :=
  tele_meets_code T (code_eq_text ▸ hk) nd hcv hsp

end Proof

end ConLecheX86.F2.Prove.F11.G2.Tele

import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F7.KSpine
import ConLecheX86.Prove.Store.StoreLemmas
import ConLecheX86.M1.LinkBase

open Kraken.X64

open Lean Meta Elab Tactic

open X86WP.Loop.Tac in
/-- `xenterR3 hk` on `C.Region post i` whose memory entry at `i` is `∃ l, ...`: introduce `s hpre m l hmem` and enter
the block of the cut's label. -/
elab (name := ConLecheX86.Prove.F7.WhnfCore.R3Aux.xenterR3Tac) "xenterR3 " hk:term : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``X86WP.Loop.Cuts.Region 5 do
    throwError "xenterR3: the goal is not `Cuts.Region C post i`{indentExpr t}"
  let C := t.getArg! 2
  let i := t.getArg! 4
  let C' ← unfoldTable C
  let l ← normLabel (← tableEntry C' ``X86WP.Loop.Cuts.lab #[i])
  let bs ← blocksOf hkE
  let some j := bs.byLabel[l]? |
    throwError "xenterR3: no block of the function starts with the label {← labelStr l}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let s := mkIdent `s; let hpre := mkIdent `hpre; let m := mkIdent `m; let hmem := mkIdent `hmem
  let lw := mkIdent `l
  evalTactic (← `(tactic| intro $s $hpre $m $hmem))
  let g ← getMainGoal
  let g ← g.withContext do
    let lctx ← getLCtx
    let some dpre := lctx.findFromUserName? `hpre | return g
    let some dmem := lctx.findFromUserName? `hmem | return g
    reduceGoal C g #[dpre.fvarId, dmem.fvarId]
  replaceMainGoal [g]
  evalTactic (← `(tactic| obtain ⟨$lw, $hmem⟩ := $hmem))
  let g ← getMainGoal
  let g ← g.withContext do
    let some dmem := (← getLCtx).findFromUserName? `hmem | return g
    let ctx ← X86WP.Tac.mkNormCtx
    let (ty', p?) ← X86WP.Tac.normExpr ctx (← instantiateMVars dmem.type)
    match ← applySimpResultToLocalDecl g dmem.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
    | some (_, g') => return g'
    | none => return g
  replaceMainGoal [g]
  let he ← Term.exprToSyntax bl.hend
  evalTactic (← `(tactic|
    refine X86WP.Loop.region_enter_at $hb (X86WP.Loop.label_head $hb rfl) $he $hmem ?_))

/-! ## Store and environment facts -/

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

namespace ConLecheX86.Prove.F7.WhnfCore.R3Aux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore

theorem r3_appFnS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h) :
    Red.appFnS st h = Red.appFnS st f := by
  rw [Red.appFnS, hv]; simp only [hf, ite_true]

theorem r3_appFnS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) : Red.appFnS st h = some h := by
  rw [Red.appFnS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem r3_numArgsS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (n : Nat) : Red.numArgsS st h n = Red.numArgsS st f (n + 1) := by
  rw [Red.numArgsS, hv]; simp only [hf, ite_true]

theorem r3_numArgsS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (n : Nat) : Red.numArgsS st h n = some n := by
  rw [Red.numArgsS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

theorem r3_appArgsAccS_app {st : Store} {h f a : Handle} (hv : st.viewE? h = some (.app f a)) (hf : f < h)
    (acc : List Handle) : Red.appArgsAccS st h acc = Red.appArgsAccS st f (a :: acc) := by
  rw [Red.appArgsAccS, hv]; simp only [hf, ite_true]

theorem r3_appArgsAccS_other {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    (hna : ∀ f a, v ≠ .app f a) (acc : List Handle) : Red.appArgsAccS st h acc = some acc := by
  rw [Red.appArgsAccS, hv]
  cases v <;> first | rfl | exact absurd rfl (hna _ _)

/-- The head of a spine is no application. -/
theorem appFnS_head {st : Store} : ∀ (h r : Handle), Red.appFnS st h = some r →
    ∃ v, st.viewE? r = some v ∧ ∀ f a, v ≠ .app f a := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro r hr
    cases hv : st.viewE? h with
    | none => rw [Red.appFnS, hv] at hr; cases hr
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [r3_appFnS_app hv hf] at hr
          exact ih f hf r hr
        · rw [Red.appFnS, hv] at hr; simp [hf] at hr
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [r3_appFnS_other hv hna] at hr
        cases hr
        exact ⟨v, hv, hna⟩

/-- The children of a live app node: live. -/
theorem r3_app_arg_live {st : Store} (hwf : st.WF) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    (st.viewE? a).isSome := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨F, A, -, hA, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  have ha' : (st.decodeE a).isSome := by rw [hA]; rfl
  rw [Store.decodeE] at ha'
  cases hva : st.viewE? a with
  | none => rw [hva] at ha'; simp at ha'
  | some _ => rfl

/-- **A spine's arguments**: as many as `numArgsS` counts, each live. -/
theorem appArgs_facts {st : Store} (hwf : st.WF) : ∀ (h : Handle) (acc args : List Handle) (n k : Nat),
    Red.appArgsAccS st h acc = some args → Red.numArgsS st h n = some k →
    args.length + n = acc.length + k ∧ ((∀ a ∈ acc, LiveE st a) → ∀ a ∈ args, LiveE st a) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args n k ha hn
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at ha; cases ha
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [r3_appArgsAccS_app hv hf] at ha
          rw [r3_numArgsS_app hv hf] at hn
          obtain ⟨h1, h2⟩ := ih f hf (a :: acc) args (n + 1) k ha hn
          refine ⟨by simp only [List.length_cons] at h1; omega, fun hacc => h2 ?_⟩
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact r3_app_arg_live hwf hv
          · exact hacc b hb
        · rw [Red.appArgsAccS, hv] at ha; simp [hf] at ha
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [r3_appArgsAccS_other hv hna] at ha
        rw [r3_numArgsS_other hv hna] at hn
        cases ha; cases hn
        exact ⟨rfl, fun h => h⟩

/-- The level list of a live constant node is a level-list node. -/
theorem const_us {st : Store} (hwf : st.WF) {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    ∃ L, st.viewLs? us = some L := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨N, U, -, hU, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  unfold Store.decodeLs at hU
  cases hl : st.viewLs? us with
  | none => rw [hl] at hU; cases hU
  | some L => exact ⟨L, rfl⟩

/-- The name of a live constant node is a NAME node. -/
theorem const_name' {st : Store} (hwf : st.WF) {h c us : Handle} (hv : st.viewE? h = some (.const c us)) :
    ∃ v, st.node? c = some (.n v) := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨N, U, hN, -, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  rw [Store.decodeN] at hN
  cases hvn : st.viewN? c with
  | none => rw [hvn] at hN; simp at hN
  | some v =>
    refine ⟨v, ?_⟩
    unfold Store.viewN? at hvn
    split at hvn
    · rename_i w hn; cases hvn; exact hn
    · cases hvn

theorem r3_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

theorem r3_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this; omega

theorem r3_ofNat_ne {a b : Nat} (_ha : a < 2 ^ 64) (_hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false) : a ≠ b := by
  intro he; subst he; simp at h

theorem r3_ult_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false) : b ≤ a := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt] at h; omega

theorem r3_ult_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true) : a < b := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega

/-- The kind byte 6 is a recursor's. -/
theorem kind_rec {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} (hc : CRecOK ws lim o c)
    (hk : fld (ws.getD o 0) 0 8 = 6) : ∃ cv mI rP isK rules, c = .recInfo cv mI rP isK rules := by
  obtain ⟨-, -, -, -, hK⟩ := hc
  cases c with
  | recInfo cv mI rP isK rules => exact ⟨cv, mI, rP, isK, rules, rfl⟩
  | axiomInfo _ => simp only [KindAt] at hK; omega
  | defnInfo _ _ _ => simp only [KindAt] at hK; omega
  | thmInfo _ => simp only [KindAt] at hK; omega
  | indInfo _ _ => simp only [KindAt] at hK; omega
  | ctorInfo _ _ _ _ => simp only [KindAt] at hK; omega

theorem r3_kind_eq {w : BitVec 64} (h : BitVec.setWidth 8 w = 6#8) : fld w 0 8 = 6 := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h'
  simp only [fld, Nat.pow_zero, Nat.div_one]; omega

theorem r3_kind_ne {ws : List (BitVec 64)} {lim o : Nat} {ci : CInfoH} (hc : CRecOK ws lim o ci)
    (hk : (BitVec.setWidth 8 (ws.getD o 0) == 6#8) = false) :
    ∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules := by
  intro cv mI rP isK rules he
  subst he
  obtain ⟨-, -, -, -, hK, -⟩ := hc
  have : BitVec.setWidth 8 (ws.getD o 0) = 6#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [fld, Nat.pow_zero, Nat.div_one] at hK
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [this] at hk; exact absurd hk (by decide)

theorem r3_hi32 (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) = BitVec.ofNat 64 (fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, fld, Nat.shiftRight_eq_div_pow]

theorem r3_lo32' (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, fld, Nat.pow_zero, Nat.div_one]

/-! ## The model of the application arm, composed -/

section Model

variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}

end Model

/-- The eight state words of the environment's cells. -/
def EnvW3 (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-! ## The state with registers given as terms -/

theorem wpS_subst [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} (s' : MachineData) (hs : s = s') (h : wpS rest Q E s' M) :
    wpS rest Q E s M := hs ▸ h

theorem wpS_ent3 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

theorem bv_of_toNat {v : BitVec 64} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
  rw [← h]; simp

/-- A spine's count is below its handle. -/
theorem numArgs_le {st : Store} : ∀ (h n k : Nat), Red.numArgsS st h n = some k → k ≤ n + h := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n k hn
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hn; cases hn
    | some v =>
      by_cases hav : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hav
        by_cases hf : f < h
        · rw [r3_numArgsS_app hv hf] at hn
          have := ih f hf (n + 1) k hn
          have hf' : (f : Nat) < (h : Nat) := hf
          simp only [Handle] at this hf' ⊢
          omega
        · rw [Red.numArgsS, hv] at hn; simp [hf] at hn
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hav ⟨f, a, he⟩
        rw [r3_numArgsS_other hv hna] at hn
        cases hn
        omega

theorem wpS_set_rax_rdx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a d : BitVec 64}
    (ha : s.regs.rax.toBitVec = a) (hd : s.regs.rdx.toBitVec = d)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } M) :
    wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a, rdx := UInt64.ofBitVec d } } = s := by
    rw [← ha, ← hd]
  rw [e] at h; exact h

theorem wpS_set_rax [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rax.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rcx [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rcx.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rcx := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rsi [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rsi.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rsi := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rsi := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

theorem wpS_set_rdi [XHost] {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rdi.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rdi := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rdi := UInt64.ofBitVec a } } = s := by rw [← ha]
  rw [e] at h; exact h

/-! ## Buffer A: carved from the stack region, opened as u32 cells -/

/-- The stack region below `r` as buffer A (`B` bytes at `r - B`: `4k` cells and the pad) and the region below. -/
theorem r3_alloc_split [XHost] {lo r : BitVec 64} {B k : Nat} (hn : lo.toNat + B ≤ r.toNat) (hB : 4 * k ≤ B) :
    memRegion lo (r.toNat - lo.toNat) =
      memRegion (r - BitVec.ofNat 64 B) (4 * k) ∗
        memRegion (r - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * k)) (B - 4 * k) ∗
          memRegion lo ((r - BitVec.ofNat 64 B).toNat - lo.toNat) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := B) hn]
  have e : (r - BitVec.ofNat 64 B).toNat = r.toNat - B := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, ← sepConj_assoc]
  congr 1
  have := memRegion_split (r - BitVec.ofNat 64 B) (4 * k) (B - 4 * k) (by omega)
  rw [show 4 * k + (B - 4 * k) = B by omega] at this
  exact this

/-- Opening `4k` bytes of a region as `k` u32 cells of unknown contents. -/
theorem wpS_words32 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P Y : SepProp} {a : BitVec 64} {k : Nat}
    (hk : a.toNat + 4 * k ≤ 2 ^ 64) (hent : P ⊢ memRegion a (4 * k) ∗ Y)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (Store.pointsToWords32 a old ∗ Y))) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hm' := SepProp.Satisfies.mono (SepProp.entails_trans hent (sepConj_mono_left (region_words32 hk))) hm
  obtain ⟨hh, hp, hkm⟩ := hm'
  rw [sepExists_sepConj_left] at hp
  obtain ⟨old, hold⟩ := hp
  have hold' : ((⌜old.length = k⌝ ∗ Store.pointsToWords32 a old) ∗ Y).holds hh := hold
  rw [sepConj_assoc, pure_sepConj] at hold'
  exact h old hold'.1 m ⟨hh, hold'.2, hkm⟩

/-- Buffer A given back to the stack region. -/
theorem r3_free [XHost] {lo r : BitVec 64} {B : Nat} {cs : List (BitVec 32)} (hn : lo.toNat + B ≤ r.toNat)
    (hB : 4 * cs.length ≤ B) :
    Store.pointsToWords32 (r - BitVec.ofNat 64 B) cs ∗
        memRegion (r - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * cs.length)) (B - 4 * cs.length) ∗
          memRegion lo ((r - BitVec.ofNat 64 B).toNat - lo.toNat) ⊢
      memRegion lo (r.toNat - lo.toNat) := by
  have hr := r.isLt
  rw [r3_alloc_split hn hB]
  exact sepConj_mono_left (words32_region _ _ (by omega))

/-- The spine's handles in buffer A, read back. -/
theorem r3_cs_args {args : List Nat} (h : ∀ a ∈ args, a < 2 ^ 32) :
    (args.map (BitVec.ofNat 32)).map BitVec.toNat = args := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (h a (List.mem_cons_self ..)), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem r3_cs_live {st : Store} {args : List Nat} (hl : ∀ a ∈ args, LiveE st a) (h : ∀ a ∈ args, a < 2 ^ 32) :
    ∀ v ∈ args.map (BitVec.ofNat 32), LiveE st v.toNat := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h a ha)]
  exact hl a ha

/-! ## The tag byte -/

theorem r3_ns_tag {v : NodeE} {N : Nat} (h : tagOf (.e v) = N) (hN : N = 6 ∨ N = 11 ∨ N = 8 ∨ N = 1) :
    Red.isStuckHeadN v = false := by
  subst h; cases v <;> simp_all [tagOf, Red.isStuckHeadN]

theorem r3_stuck_tag {v : NodeE} (hna : ∀ f a, v ≠ .app f a) (h6 : tagOf (.e v) ≠ 6) (h11 : tagOf (.e v) ≠ 11)
    (h8 : tagOf (.e v) ≠ 8) (h1 : tagOf (.e v) ≠ 1) : Red.isStuckHeadN v = true := by
  cases v <;> simp_all [tagOf, Red.isStuckHeadN]

theorem r3_notconst_tag {v : NodeE} (h4 : tagOf (.e v) ≠ 4) : ∀ c us, v ≠ .const c us := by
  intro c us he; subst he; simp [tagOf] at h4

theorem r3_const_tag {v : NodeE} (h4 : tagOf (.e v) = 4) : ∃ c us, v = .const c us := by
  cases v <;> simp_all [tagOf]

/-! ## The common facts at a cut, re-established at an exit -/

section ComRe

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH}

end ComRe

end ConLecheX86.Prove.F7.WhnfCore.R3Aux

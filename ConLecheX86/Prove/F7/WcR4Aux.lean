import ConLecheX86.Prove.F7.WhnfCoreLemmas
import ConLecheX86.Prove.F5.Spine

open Kraken.X64

open Lean Meta Elab Tactic in
open X86WP.Loop.Tac in
/-- `xenter hk`, the memory predicate given explicitly (abstracted over `m`). -/
elab "xenterE " hk:term : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``X86WP.Loop.Cuts.Region 5 do
    throwError "xenterE: the goal is not `Cuts.Region C post i`{indentExpr t}"
  let C := t.getArg! 2
  let i := t.getArg! 4
  let C' ← unfoldTable C
  let l ← normLabel (← tableEntry C' ``X86WP.Loop.Cuts.lab #[i])
  let bs ← blocksOf hkE
  let some j := bs.byLabel[l]? |
    throwError "xenterE: no block of the function starts with the label {← labelStr l}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let s := mkIdent `s; let hpre := mkIdent `hpre; let m := mkIdent `m; let hmem := mkIdent `hmem
  evalTactic (← `(tactic| intro $s $hpre $m $hmem))
  let g ← getMainGoal
  let g ← g.withContext do
    let lctx ← getLCtx
    let some dpre := lctx.findFromUserName? `hpre | return g
    let some dmem := lctx.findFromUserName? `hmem | return g
    let g ← reduceGoal C g #[dpre.fvarId, dmem.fvarId]
    g.withContext do
      let some dmem := (← getLCtx).findFromUserName? `hmem | return g
      let ctx ← X86WP.Tac.mkNormCtx
      let (ty', p?) ← X86WP.Tac.normExpr ctx (← instantiateMVars dmem.type)
      match ← applySimpResultToLocalDecl g dmem.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
      | some (_, g') => return g'
      | none => return g
  replaceMainGoal [g]
  let he ← Term.exprToSyntax bl.hend
  let Ms ← withMainContext do
    let lctx ← getLCtx
    let some dm := lctx.findFromUserName? `m | throwError "xenterE: no m"
    let some dmem := lctx.findFromUserName? `hmem | throwError "xenterE: no hmem"
    let ty ← instantiateMVars dmem.type
    let M ← mkLambdaFVars #[dm.toExpr] ty
    Term.exprToSyntax M
  evalTactic (← `(tactic|
    refine X86WP.Loop.region_enter_at (M := $Ms) $hb (X86WP.Loop.label_head $hb rfl) $he $hmem ?_))

open Lean Meta Elab Tactic in
open X86WP.Loop.Tac in
/-- `xgoto hk hm` on a goal `Runs (label! l) { s with dmem := m } T` (`hm : M m`): enter the block of the function
at the label `l` (`region_enter_at`), the memory predicate `M` from `hm`'s type abstracted over `m`. -/
elab "xgoto " hk:term:max hm:term:max : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``X86WP.Runs 4 do
    throwError "xgoto: the goal is not `Runs a s T`{indentExpr t}"
  let some l ← labelOfAddr? (t.getArg! 1) | throwError "xgoto: the address is not a label"
  let bs ← blocksOf hkE
  let some j := bs.byLabel[l]? |
    throwError "xgoto: no block of the function starts with the label {← labelStr l}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let he ← Term.exprToSyntax bl.hend
  let hmE ← Term.elabTerm hm none
  let hmT ← instantiateMVars (← inferType hmE)
  let mE := hmT.getAppArgs.back!
  unless mE.isFVar do throwError "xgoto: the memory of `hm` is not a variable{indentExpr hmT}"
  let M ← mkLambdaFVars #[mE] hmT
  let Ms ← Term.exprToSyntax M
  evalTactic (← `(tactic|
    refine X86WP.Loop.region_enter_at (M := $Ms) $hb (X86WP.Loop.label_head $hb rfl) $he $hm ?_))

namespace ConLecheX86.Prove.F7.WhnfCore

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.F7

/-! ## Store facts -/

theorem live_of_decode {st : Store} {h : Handle} (hd : (st.decodeE h).isSome) : LiveE st h := by
  rw [Store.decodeE.eq_def] at hd
  unfold LiveE
  cases hvb : st.viewE? h with
  | none => rw [hvb] at hd; simp at hd
  | some _ => rfl

/-- The children of a live λ node are live. -/
theorem lam_kids_live {st : Store} (hwf : st.WF) {h ty b : Nat} (hv : st.viewE? h = some (.lam ty b)) :
    LiveE st ty ∧ LiveE st b := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨et, eb, ht, hb, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  exact ⟨live_of_decode (by rw [ht]; rfl), live_of_decode (by rw [hb]; rfl)⟩

/-- The byte test `cmpb $c` taken: the tag is `c`. -/
theorem tag8_eq {w : BitVec 64} {v : NodeE} (ht : fld w 0 8 = tagOf (.e v)) {c : Nat} (hc : c < 256)
    (h : BitVec.setWidth 8 w = BitVec.ofNat 8 c) : tagOf (.e v) = c := by
  rw [← ht, ← ConLecheX86.Prove.F5.Spine.tag_byte, h, BitVec.toNat_ofNat]; omega

/-- The byte test `cmpb $c` not taken: the tag is not `c`. -/
theorem tag8_ne {w : BitVec 64} {v : NodeE} (ht : fld w 0 8 = tagOf (.e v)) {c : Nat} (hc : c < 256)
    (h : (BitVec.setWidth 8 w == BitVec.ofNat 8 c) = false) : tagOf (.e v) ≠ c := by
  intro he
  have : BitVec.setWidth 8 w = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    rw [ConLecheX86.Prove.F5.Spine.tag_byte, ht, he, BitVec.toNat_ofNat]; omega
  rw [this] at h; simp at h

theorem lam_of_tag {v : NodeE} (h : tagOf (.e v) = 6) : ∃ ty b, v = .lam ty b := by
  cases v <;> simp [tagOf] at h ⊢

theorem notlam_of_tag {v : NodeE} (h : tagOf (.e v) ≠ 6) : ∀ ty b, v ≠ .lam ty b := by
  intro ty b he; subst he; simp [tagOf] at h

theorem decode_of_live {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-! ## Stack and numbers -/

/-- The stack area at a lower top inside it. -/
theorem stack_sub [XHost] {lo r r' : BitVec 64} (h : StackArea lo r) (h1 : lo.toNat ≤ r'.toNat)
    (h2 : r'.toNat ≤ r.toNat) : StackArea lo r' := by
  obtain ⟨h0, hr, hw⟩ := h
  refine ⟨h1, by omega, hw.within ?_⟩
  rw [BitVec.sub_self, BitVec.toNat_zero]; omega

/-- A span inside the stack area is readable. -/
theorem stack_rd [XHost] {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : RdOK a n := by
  obtain ⟨h0, hr, hw⟩ := h
  refine RdOK.within_wr hw ?_
  have := a.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

theorem toNat_sub_of_le {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega

theorem toNat_add_of_lt {a : BitVec 64} {n : Nat} (h : a.toNat + n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; omega

theorem mul4_eq {r : BitVec 64} {i : Nat} (h : r.toNat = i) : r * 4#64 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h]
  omega

theorem pk_toNat (t : MachineData) (P : List Handle) (h : 16 * P.length + 120 ≤ t.regs.rsp.toBitVec.toNat) :
    (pk t P).toNat = t.regs.rsp.toBitVec.toNat - 120 - 16 * P.length := by
  unfold pk fb
  rw [toNat_sub_of_le, toNat_sub_of_le] <;> (try rw [toNat_sub_of_le]) <;> omega

/-! ## The model -/

theorem hs_size (ws : List (BitVec 32)) : (hs ws).size = ws.length := by simp [hs]

theorem bind_run_congr {α β : Type} {m1 m2 : RM α} {f : α → RM β} {σ : RState} (h : m1 σ = m2 σ) :
    (m1 >>= f) σ = (m2 >>= f) σ := by
  show StateT.bind m1 f σ = StateT.bind m2 f σ
  simp only [StateT.bind, h]

section
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}

end

/-! ## Memory -/

/-- The spine buffer split at `i` and its rest, given back as a region. -/
theorem buf_pieces_region {a : BitVec 64} {ws : List (BitVec 32)} {sz i : Nat} (h : 4 * ws.length ≤ sz)
    (h2 : a.toNat + sz ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a (ws.take i) ∗
      (ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * (ws.take i).length)) (ws.drop i) ∗
        memRegion (a + BitVec.ofNat 64 (4 * ws.length)) (sz - 4 * ws.length)) ⊢ memRegion a sz := by
  rw [← sepConj_assoc, ← pointsToWords32_append, List.take_append_drop]
  exact buf_region h h2

theorem end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- `buf_region` with `Buf` unfolded. -/
theorem buf_region' {a : BitVec 64} {ws : List (BitVec 32)} {sz : Nat} (h : 4 * ws.length ≤ sz)
    (h2 : a.toNat + sz ≤ 2 ^ 64) :
    ConLecheX86.Prove.Store.pointsToWords32 a ws ∗ memRegion (a + BitVec.ofNat 64 (4 * ws.length)) (sz - 4 * ws.length)
      ⊢ memRegion a sz :=
  buf_region h h2

theorem sat_swap {m : DataMem} {A X Y Rst : SepProp} (hm : m ⊨ A) (h1 : A ⊢ X ∗ Rst) (h2 : X ⊢ Y) :
    m ⊨ Y ∗ Rst :=
  SepProp.Satisfies.mono (SepProp.entails_trans h1 (sepConj_mono_left h2)) hm

/-- `bufSz` below `2^64` (a local word holds it): the buffer lies below the keys without a wrap. -/
theorem buf_nowrap {p : BitVec 64} {b : Nat} (hb : b < 2 ^ 64) (h : (p - BitVec.ofNat 64 b).toNat ≤ p.toNat) :
    (p - BitVec.ofNat 64 b).toNat + b = p.toNat := by
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h ⊢
  rw [Nat.mod_eq_of_lt hb] at h ⊢
  by_cases hpb : b ≤ p.toNat
  · omega
  · exfalso
    have : (2 ^ 64 - b + p.toNat) % 2 ^ 64 = 2 ^ 64 - b + p.toNat := Nat.mod_eq_of_lt (by omega)
    omega

theorem wpS_pure_and [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A : Prop} {M : DataMem → Prop} (h : A → wpS p Q E s M) :
    wpS p Q E s (fun m => A ∧ M m) :=
  fun m hm => h hm.1 m hm.2

end ConLecheX86.Prove.F7.WhnfCore

namespace ConLecheX86.Prove.F7.WhnfCore

theorem p32_take_drop (a : BitVec 64) (ws : List (BitVec 32)) (i : Nat) :
    ConLecheX86.Prove.Store.pointsToWords32 a ws =
      X86WP.Heap.SepProp.sepConj (ConLecheX86.Prove.Store.pointsToWords32 a (ws.take i))
        (ConLecheX86.Prove.Store.pointsToWords32 (a + BitVec.ofNat 64 (4 * (ws.take i).length)) (ws.drop i)) := by
  rw [← ConLecheX86.Prove.Store.pointsToWords32_append, List.take_append_drop]

end ConLecheX86.Prove.F7.WhnfCore

/-! ## The not-stuck spine (`r_ns`) -/

namespace ConLecheX86.Prove.F7.WhnfCore

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.F7

/-- The children of a live application node are live. -/
theorem app_kids_live {st : Store} (hwf : st.WF) {h f a : Nat} (hv : st.viewE? h = some (.app f a)) :
    LiveE st f ∧ LiveE st a := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨ef, ea, hf, ha, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  exact ⟨live_of_decode (by rw [hf]; rfl), live_of_decode (by rw [ha]; rfl)⟩

theorem numArgsS_le {st : Store} : ∀ (h n k : Nat), Red.numArgsS st h n = some k → k ≤ h + n := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n k hk
    unfold Red.numArgsS at hk
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      cases v with
      | app f a =>
        simp only at hk
        by_cases hlt : f < h
        · rw [if_pos hlt] at hk
          have := ih f hlt (n + 1) k hk
          have hlt' : @LT.lt Nat _ f h := hlt
          omega
        · rw [if_neg hlt] at hk; cases hk
      | _ => simp only at hk; cases hk; omega

theorem appArgs_len {st : Store} : ∀ (h : Nat) (acc args : List Handle) (n k : Nat),
    Red.appArgsAccS st h acc = some args → Red.numArgsS st h n = some k → args.length + n = k + acc.length := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args n k ha hk
    unfold Red.appArgsAccS at ha
    unfold Red.numArgsS at hk
    cases hv : st.viewE? h with
    | none => rw [hv] at ha; cases ha
    | some v =>
      rw [hv] at ha hk
      cases v with
      | app f a =>
        simp only at ha hk
        by_cases hlt : f < h
        · rw [if_pos hlt] at ha hk
          have := ih f hlt (a :: acc) args (n + 1) k ha hk
          simp only [List.length_cons] at this; omega
        · rw [if_neg hlt] at ha; cases ha
      | _ => simp only at ha hk; cases ha; cases hk; omega

theorem appArgs_live {st : Store} (hwf : st.WF) : ∀ (h : Nat) (acc args : List Handle),
    Red.appArgsAccS st h acc = some args → (∀ a ∈ acc, LiveE st a) → ∀ a ∈ args, LiveE st a := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc args ha hacc
    unfold Red.appArgsAccS at ha
    cases hv : st.viewE? h with
    | none => rw [hv] at ha; cases ha
    | some v =>
      rw [hv] at ha
      cases v with
      | app f a =>
        simp only at ha
        by_cases hlt : f < h
        · rw [if_pos hlt] at ha
          refine ih f hlt (a :: acc) args ha ?_
          intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact (app_kids_live hwf hv).2
          · exact hacc b hb
        · rw [if_neg hlt] at ha; cases ha
      | _ => simp only at ha; cases ha; exact hacc

theorem hs_ofNat {args : List Handle} (h : ∀ a ∈ args, a < 2 ^ 32) : hs (args.map (BitVec.ofNat 32)) = args.toArray := by
  unfold hs
  congr 1
  rw [List.map_map]
  conv => rhs; rw [← List.map_id args]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp, BitVec.toNat_ofNat, id]
  exact Nat.mod_eq_of_lt (h a ha)

theorem probeU_state {fe : EnvV} {e : Bool} {sl : Slot} {k : Handle} {v : Option Handle} {σ σ1 : RState}
    (h : probeU fe e sl k σ = .ok (v, σ1)) : σ1 = σ := by
  cases hq : ((σ.memos e).get sl).get? k with
  | some r =>
    simp only [probeU, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      Except.pure, Except.bind, hq] at h
    first
      | exact h.2.symm
      | exact (congrArg Prod.snd (Except.ok.inj h)).symm
  | none =>
    simp only [probeU, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Pure.pure,
      Except.pure, Except.bind, hq] at h
    split at h <;>
      first
        | exact h.2.symm
        | exact (congrArg Prod.snd (Except.ok.inj h)).symm

section
variable (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (c : Bool) (m : Nat) (P : List Handle) (cur : Handle)

end

section
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}

end

end ConLecheX86.Prove.F7.WhnfCore

namespace ConLecheX86.Prove.F7.WhnfCore.R4

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F7.WhnfCore

theorem numArgsS_ge {st : Store} : ∀ (h n k : Nat), Red.numArgsS st h n = some k → n ≤ k := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n k hk
    unfold Red.numArgsS at hk
    cases hv : st.viewE? h with
    | none => rw [hv] at hk; cases hk
    | some v =>
      rw [hv] at hk
      cases v with
      | app f a =>
        simp only at hk
        by_cases hlt : f < h
        · rw [if_pos hlt] at hk
          have := ih f hlt (n + 1) k hk
          omega
        · rw [if_neg hlt] at hk; cases hk
      | _ => simp only at hk; cases hk; omega

/-- An application has at least one argument. -/
theorem numArgs_pos {st : Store} {h f a k : Nat} (hv : st.viewE? h = some (.app f a))
    (hk : Red.numArgsS st h 0 = some k) : 1 ≤ k := by
  unfold Red.numArgsS at hk
  rw [hv] at hk
  simp only at hk
  by_cases hlt : f < h
  · rw [if_pos hlt] at hk; exact numArgsS_ge f 1 k hk
  · rw [if_neg hlt] at hk; cases hk

/-- A span inside the stack area is writable. -/
theorem stack_wr [XHost] {lo r a : BitVec 64} {n : Nat} (h : StackArea lo r) (h1 : lo.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ r.toNat + 8) : WrOK a n := by
  obtain ⟨h0, hr, hw⟩ := h
  refine hw.within ?_
  have := a.isLt; have := lo.isLt
  simp only [BitVec.toNat_sub]; omega

/-- **Buffer A taken from the stack area**: the top `B` bytes below `pp`, the first `4k` as `k` u32 cells of some
old contents. -/
theorem wpS_buf [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {lo pp : BitVec 64} {k B : Nat} {A F : SepProp} (hB : 4 * k ≤ B) (hlo : lo.toNat + B ≤ pp.toNat)
    (hent : A ⊢ memRegion lo (pp.toNat - lo.toNat) ∗ F)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (ConLecheX86.Prove.Store.pointsToWords32 (pp - BitVec.ofNat 64 B) old ∗
        memRegion (pp - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * k)) (B - 4 * k) ∗
        memRegion lo ((pp - BitVec.ofNat 64 B).toNat - lo.toNat) ∗ F))) :
    wpS p Q E s (SepProp.Satisfies A) := by
  intro m hm
  have hpl := pp.isLt
  have hsub : (pp - BitVec.ofNat 64 B).toNat = pp.toNat - B := toNat_sub_of_le (by omega)
  rw [memRegion_split_below (n := B) hlo] at hent
  have hsplit : memRegion (pp - BitVec.ofNat 64 B) B =
      memRegion (pp - BitVec.ofNat 64 B) (4 * k) ∗
        memRegion (pp - BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * k)) (B - 4 * k) := by
    rw [← memRegion_split _ _ _ (by omega), show 4 * k + (B - 4 * k) = B by omega]
  rw [hsplit] at hent
  have hm1 := SepProp.Satisfies.mono hent hm
  simp only [sepConj_assoc] at hm1
  have hm2 := SepProp.Satisfies.mono (sepConj_mono_left
    (region_words32 (a := pp - BitVec.ofNat 64 B) (k := k) (by omega))) hm1
  rw [sepExists_sepConj] at hm2
  obtain ⟨hh, ⟨old, hx⟩, hkm⟩ := hm2
  simp only [sepConj_assoc] at hx
  rw [pure_sepConj] at hx
  refine h old hx.1 m ⟨hh, ?_, hkm⟩
  rw [hsub]
  exact hx.2

section
variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

end

section
variable (fe : EnvV) (e : Bool) (k : KnotH) (d : Nat) (c : Bool) (m : Nat) (P : List Handle) (cur : Handle)

end

section
variable {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle} {cur : Handle}

end

theorem cheap_false {c : Bool} (h : BitVec.setWidth 32 (BitVec.ofNat 64 c.toNat) = 0#32) : c = false := by
  cases c <;> simp_all

theorem cheap_true {c : Bool} (h : (BitVec.setWidth 32 (BitVec.ofNat 64 c.toNat) == 0#32) = false) : c = true := by
  cases c <;> simp_all

/-- An exit with a weaker memory assertion. -/
theorem exitS_conseq [XHost] {T : MachineState → Prop} {a : Int64} {s : MachineData} {M M' : DataMem → Prop}
    (hM : ∀ m, M m → M' m) (h : ExitS (fun a s' => Runs a s' T) a s M') : ExitS (fun a s' => Runs a s' T) a s M :=
  fun m hm => h m (hM m hm)

end ConLecheX86.Prove.F7.WhnfCore.R4

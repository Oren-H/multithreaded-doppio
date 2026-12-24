import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Prove.F7.FormerSortLoop
import ConLecheX86.F2.Prove.F7.RecEtaTeleM
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F1.ListBuf
import ConLecheX86.M3a.SharedLink
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.CtxK
import ConLecheX86.F2.Prove.F7.CtxU

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt ListAt BitIs kindOf ckOf
  TableAt tableAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC)

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct
open_if_ns ConLecheX86.Prove

/-! ## Spines in the model -/

section Spines

variable {st : Store}

theorem spine_args (hwf : st.WF) : ∀ (h n : Nat) (acc : List Handle) (k : Nat),
    Red.numArgsS st h n = some k → (∀ a ∈ acc, LiveE st a) →
    ∃ args, Red.appArgsAccS st h acc = some args ∧ args.length + n = k + acc.length ∧ ∀ a ∈ args, LiveE st a := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n acc k hk hacc
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        obtain ⟨hf, ha, -, hla⟩ := ConLecheX86.Prove.F5.Spine.app_kids hwf hv
        rw [ConLecheX86.Prove.F5.Spine.numArgsS_app hv hf] at hk
        obtain ⟨args, h1, h2, h3⟩ := ih f hf (n + 1) (a :: acc) k hk (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hla
          · exact hacc x hx)
        refine ⟨args, by rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hv hf]; exact h1, ?_, h3⟩
        simp only [List.length_cons] at h2; lia
      · have hna : ∀ f a, v ≠ .app f a := fun f a he => hap ⟨f, a, he⟩
        rw [ConLecheX86.Prove.F5.Spine.numArgsS_other hv hna] at hk
        cases hk
        exact ⟨acc, ConLecheX86.Prove.F5.Spine.appArgsAccS_other hv hna acc, by lia, hacc⟩

theorem appArgs_of_num (hwf : st.WF) {h k : Nat} (hk : Red.numArgsS st h 0 = some k) :
    ∃ args, Red.appArgsAccS st h [] = some args ∧ args.length = k ∧ ∀ a ∈ args, LiveE st a := by
  obtain ⟨args, h1, h2, h3⟩ := spine_args hwf h 0 [] k hk (by simp)
  exact ⟨args, h1, by simpa using h2, h3⟩

variable {st' : Store}

theorem numArgsS_ext (hx : st.Ext st') : ∀ (h n : Nat) {k : Nat},
    Red.numArgsS st h n = some k → Red.numArgsS st' h n = some k := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n k hk
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      have hv' := hx.viewE? hv
      rw [Red.numArgsS, hv] at hk
      rw [Red.numArgsS, hv']
      cases v <;> try exact hk
      rename_i f a
      simp only at hk ⊢
      split at hk
      · rename_i hf; simp only [hf, ite_true]; exact ih f hf (n + 1) hk
      · cases hk

theorem appArgsAccS_ext (hx : st.Ext st') : ∀ (h : Nat) (acc : List Handle) {r : List Handle},
    Red.appArgsAccS st h acc = some r → Red.appArgsAccS st' h acc = some r := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro acc r hk
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hk; cases hk
    | some v =>
      have hv' := hx.viewE? hv
      rw [Red.appArgsAccS, hv] at hk
      rw [Red.appArgsAccS, hv']
      cases v <;> try exact hk
      rename_i f a
      simp only at hk ⊢
      split at hk
      · rename_i hf; simp only [hf, ite_true]; exact ih f hf (a :: acc) hk
      · cases hk

end Spines

/-! ## The constant at the head -/

section Const

variable {st : Store}

/-- A node the name decodes from is a NAME node. -/
theorem name_of_decodeN {h : Handle} {N : ConLeche.Name} (hd : st.decodeN h = some N) :
    ∃ v, st.node? h = some (.n v) := by
  rw [Store.decodeN] at hd
  cases hv : st.viewN? h with
  | none => rw [hv] at hd; simp at hd
  | some v =>
    refine ⟨v, ?_⟩
    unfold Store.viewN? at hv
    split at hv
    · rename_i w hn; cases hv; exact hn
    · cases hv

/-- A live `const S us` node: `S` a name node, `us` a level list whose levels decode, both below `2^32`, `us`'s
units below the top. -/
theorem const_facts (hwf : st.WF) (hwf2 : st.WF2) {h S us : Handle} (hv : st.viewE? h = some (.const S us)) :
    IsNameN st S ∧ S < 2 ^ 32 ∧ us < 2 ^ 32 ∧ ∃ usL, st.viewLs? us = some usL ∧
      (∀ v ∈ usL, (st.decodeL v).isSome) ∧ us + (Node.ls usL).units ≤ st.top := by
  have hs := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 hs
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hE
  obtain ⟨N, Ls, hN, hLs, -⟩ := ConLecheX86.Link.opt2_eq_some.1 hE
  obtain ⟨nv, hnv⟩ := name_of_decodeN hN
  obtain ⟨usL, hvl, -, hdl⟩ := ConLecheX86.Link.decodeLs_inv hLs
  have hn' := ConLecheX86.Link.node?_of_viewLs hvl
  obtain ⟨ent, hent, hen⟩ := node?_eq_some hn'
  have hspan := hwf2.span us ent hent
  rw [hen] at hspan
  have hall := ConLecheX86.Link.decodeLList_isSome st usL
  rw [hdl] at hall
  refine ⟨⟨nv, hnv⟩, (handle_bounds hwf hnv).2, (handle_bounds hwf hn').2, usL, hvl, ?_, hspan.2⟩
  intro v hv'
  have := List.all_eq_true.mp hall.symm v hv'
  simpa using this

end Const

/-! ## The model's run: the shape (`unitLikeShapeH`), every outcome the text tells apart -/

section Shape

variable {fe : EnvV} {σ : RState} {w h S us : Handle}

theorem shape_notconst {v : NodeE} (ha : Red.appFnS σ.store w = some h) (hv : σ.store.viewE? h = some v)
    (hnc : ∀ S us, v ≠ .const S us) : unitLikeShapeHF2 fe w σ = .ok (none, σ) := by
  unfold unitLikeShapeHF2
  cases v <;> first | exact absurd rfl (hnc _ _) | rm_simp [Red.appFn, Red.readS, ha, Red.view, hv]

theorem shape_notable {usL : List Handle} (ha : Red.appFnS σ.store w = some h)
    (hv : σ.store.viewE? h = some (.const S us)) (hls : σ.store.viewLs? us = some usL)
    (ht : fe.findTableV σ.store S = none) : unitLikeShapeHF2 fe w σ = .ok (none, σ) := by
  unfold unitLikeShapeHF2
  cases hf : fe.findV σ.store S with
  | none => rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf]
  | some c =>
    cases c with
    | indInfo cvS caps =>
      rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls,
        Red.findTable, ht]
      split <;> rm_simp [ht]
    | _ => rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf]

theorem shape_noeta {usL : List Handle} {cvS : CValH} {caps : IndCapsH} (ha : Red.appFnS σ.store w = some h)
    (hv : σ.store.viewE? h = some (.const S us)) (hls : σ.store.viewLs? us = some usL)
    (hf : fe.findV σ.store S = some (.indInfo cvS caps)) (he : caps.eta = false) :
    unitLikeShapeHF2 fe w σ = .ok (none, σ) := by
  unfold unitLikeShapeHF2
  rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls, he]

theorem shape_nolps {usL : List Handle} {cvS : CValH} {caps : IndCapsH} (ha : Red.appFnS σ.store w = some h)
    (hv : σ.store.viewE? h = some (.const S us)) (hls : σ.store.viewLs? us = some usL)
    (hf : fe.findV σ.store S = some (.indInfo cvS caps)) (hl : usL.length ≠ cvS.lps.length) :
    unitLikeShapeHF2 fe w σ = .ok (none, σ) := by
  unfold unitLikeShapeHF2
  rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls, hl]

theorem shape_noparams {usL args : List Handle} {cvS : CValH} {caps : IndCapsH} {tbl : ProjTableH}
    (ha : Red.appFnS σ.store w = some h)
    (hv : σ.store.viewE? h = some (.const S us)) (hls : σ.store.viewLs? us = some usL)
    (hf : fe.findV σ.store S = some (.indInfo cvS caps)) (he : caps.eta = true) (hl : usL.length = cvS.lps.length)
    (ht : fe.findTableV σ.store S = some tbl) (hargs : Red.appArgsAccS σ.store w [] = some args)
    (hn : args.length ≠ tbl.numParams) : unitLikeShapeHF2 fe w σ = .ok (none, σ) := by
  unfold unitLikeShapeHF2
  rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls, he, hl,
    Red.findTable, ht, Red.appArgs, hargs, hn]

theorem shape_noctor {usL args : List Handle} {cvS : CValH} {caps : IndCapsH} {tbl : ProjTableH}
    (ha : Red.appFnS σ.store w = some h)
    (hv : σ.store.viewE? h = some (.const S us)) (hls : σ.store.viewLs? us = some usL)
    (hf : fe.findV σ.store S = some (.indInfo cvS caps)) (he : caps.eta = true) (hl : usL.length = cvS.lps.length)
    (ht : fe.findTableV σ.store S = some tbl) (hargs : Red.appArgsAccS σ.store w [] = some args)
    (hn : args.length = tbl.numParams)
    (hc : ∀ cvC a b c, fe.findV σ.store tbl.ctor ≠ some (.ctorInfo cvC a b c)) :
    unitLikeShapeHF2 fe w σ = .ok (none, σ) := by
  unfold unitLikeShapeHF2
  cases hfc : fe.findV σ.store tbl.ctor with
  | none =>
    rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls, he, hl,
      Red.findTable, ht, Red.appArgs, hargs, hn, hfc]
  | some c =>
    cases c with
    | ctorInfo cvC a b c => exact absurd hfc (hc cvC a b c)
    | _ =>
      rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls, he, hl,
        Red.findTable, ht, Red.appArgs, hargs, hn, hfc]

/-- The shape's outcomes after the level instantiation (the peel's two ends). -/
def PeelK (fe : EnvV) (w : Handle) (σ : RState) (ty : Handle) (σ1 : RState) (args : List Handle) (nP nF : Nat) :
    Prop :=
  (Red.peelPisS σ1.store nP ty = none → unitLikeShapeHF2 fe w σ = .ok (none, σ1)) ∧
  (∀ body tele σ2, Red.peelPisS σ1.store nP ty = some body → Red.instRevF2 body args.toArray 0 σ1 = .ok (tele, σ2) →
    unitLikeShapeHF2 fe w σ = .ok (some (tele, nF), σ2))

theorem shape_ctor {usL args : List Handle} {cvS : CValH} {caps : IndCapsH} {tbl : ProjTableH}
    {cvC : CValH} {a b c ty : Nat} {σ1 : RState}
    (ha : Red.appFnS σ.store w = some h)
    (hv : σ.store.viewE? h = some (.const S us)) (hls : σ.store.viewLs? us = some usL)
    (hf : fe.findV σ.store S = some (.indInfo cvS caps)) (he : caps.eta = true) (hl : usL.length = cvS.lps.length)
    (ht : fe.findTableV σ.store S = some tbl) (hargs : Red.appArgsAccS σ.store w [] = some args)
    (hn : args.length = tbl.numParams)
    (hc : fe.findV σ.store tbl.ctor = some (.ctorInfo cvC a b c))
    (hi : Red.instLPHF2 cvC.lps usL cvC.type σ = .ok (ty, σ1)) :
    PeelK fe w σ ty σ1 args tbl.numParams tbl.numFields := by
  constructor
  · intro hp
    unfold unitLikeShapeHF2
    rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls, he, hl,
      Red.findTable, ht, Red.appArgs, hargs, hn, hc, Red.lsView, hi, hp]
  · intro body tele σ2 hp hr
    unfold unitLikeShapeHF2
    rm_simp [Red.appFn, Red.readS, ha, Red.view, hv, Red.findC, hf, Red.lsLen, Store.lsLen?, hls, he, hl,
      Red.findTable, ht, Red.appArgs, hargs, hn, hc, Red.lsView, hi, hp, hr]

end Shape

/-! ## The model's run: the struct test and the field loop -/

section Fields

variable {fe : EnvV} {eg : Bool} {k : KnotH} {ul : Nat → Handle → RM Bool} {σ σ' : RState}

theorem struct_none {d w : Nat} (h : unitLikeShapeHF2 fe w σ = .ok (none, σ')) :
    unitLikeStructHF2 fe eg k ul d w σ = .ok (false, σ') := by
  unfold unitLikeStructHF2
  rw [RM.bind_ok h]; rfl

theorem struct_some {d w tele n : Nat} (h : unitLikeShapeHF2 fe w σ = .ok (some (tele, n), σ')) :
    unitLikeStructHF2 fe eg k ul d w σ = unitLikeFieldsHF2 fe eg k ul n d tele σ' := by
  unfold unitLikeStructHF2
  rw [RM.bind_ok h]

theorem fields_zero {d t : Nat} : unitLikeFieldsHF2 fe eg k ul 0 d t σ = .ok (true, σ) := by
  rw [unitLikeFieldsHF2]; rfl

theorem fields_notpi {m d t : Nat} {v : NodeE} (hv : σ.store.viewE? t = some v)
    (hne : ∀ a b, v ≠ .forallE a b) : unitLikeFieldsHF2 fe eg k ul (m + 1) d t σ = .ok (false, σ) := by
  rw [unitLikeFieldsHF2]
  cases v with
  | forallE a b => exact absurd rfl (hne a b)
  | _ => rm_simp [Red.view, Red.readS, hv]

/-- One field's work behind its opening. -/
noncomputable def step (fe : EnvV) (eg : Bool) (k : KnotH) (ul : Nat → Handle → RM Bool) (m d body fv : Nat) : RM Bool := do
  let body' ← Red.inst1F2 body fv
  unitLikeFieldsHF2 fe eg k ul m (d + 1) body'

theorem fields_prop {m d t dom body : Nat} {σ1 : RState}
    (hv : σ.store.viewE? t = some (.forallE dom body)) (h1 : isPropTypeHF2 fe eg k d dom σ = .ok (true, σ1)) :
    unitLikeFieldsHF2 fe eg k ul (m + 1) d t σ = withOpenG opF2 d dom (step fe eg k ul m d body) true σ1 := by
  rw [unitLikeFieldsHF2]
  rm_simp [Red.view, Red.readS, hv, h1]
  rfl

theorem fields_ul {m d t dom body : Nat} {σ1 σ2 : RState}
    (hv : σ.store.viewE? t = some (.forallE dom body)) (h1 : isPropTypeHF2 fe eg k d dom σ = .ok (false, σ1))
    (hu : ul d dom σ1 = .ok (true, σ2)) :
    unitLikeFieldsHF2 fe eg k ul (m + 1) d t σ = withOpenG opF2 d dom (step fe eg k ul m d body) true σ2 := by
  rw [unitLikeFieldsHF2]
  rm_simp [Red.view, Red.readS, hv, h1, hu]
  rfl

theorem fields_step {m d body fv b' : Nat} {σ2 σ3 : RState} (h3 : Red.inst1F2 body fv 0 σ2 = .ok (b', σ3)) :
    step fe eg k ul m d body fv σ2 = unitLikeFieldsHF2 fe eg k ul m (d + 1) b' σ3 := by
  show (Red.inst1F2 body fv 0 >>= _) σ2 = _
  rw [ConLecheX86.Prove.F11.OpenRun.bind_run h3]

theorem fields_no {m d t dom body : Nat} {σ1 σ2 : RState}
    (hv : σ.store.viewE? t = some (.forallE dom body)) (h1 : isPropTypeHF2 fe eg k d dom σ = .ok (false, σ1))
    (hu : ul d dom σ1 = .ok (false, σ2)) :
    unitLikeFieldsHF2 fe eg k ul (m + 1) d t σ = .ok (false, σ2) := by
  rw [unitLikeFieldsHF2]
  rm_simp [Red.view, Red.readS, hv, h1, hu]

end Fields

/-! ## `instantiateRev` is the range walk over the whole spine -/

theorem map_toNat_ofNat32 : ∀ (args : List Handle), (∀ a ∈ args, a < 2 ^ 32) →
    (args.map (BitVec.ofNat 32)).map BitVec.toNat = args
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.map_cons, BitVec.toNat_ofNat, List.cons.injEq]
    exact ⟨Nat.mod_eq_of_lt (h a (List.mem_cons_self ..)),
      map_toNat_ofNat32 as (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem instRev_eq_range {body : Handle} {args : List Handle} (h32 : ∀ a ∈ args, a < 2 ^ 32) :
    Red.instRevF2 body args.toArray 0 =
      Red.instRevRangeF2 body (((args.map (BitVec.ofNat 32)).map BitVec.toNat).toArray) 0
        (args.map (BitVec.ofNat 32)).length 0 := by
  rw [map_toNat_ofNat32 args h32, List.length_map]
  rfl

/-! ## A region of `4k` bytes holds `k` u32 cells (the argument buffer handed to `spine_fill`) -/

theorem region_words32 : ∀ (k : Nat) (a : BitVec 64) (F : SepProp), 4 * k ≤ 2 ^ 64 →
    memRegion a (4 * k) ∗ F ⊢
      ∃∗ old : List (BitVec 32), ⌜old.length = k⌝ ∗ (ConLecheX86.Prove.Store.pointsToWords32 a old ∗ F)
  | 0, a, F, _ => by
    rw [Nat.mul_zero, memRegion_zero, emp_sepConj]
    refine Entails.trans ?_ (sepExists_intro ([] : List (BitVec 32)))
    rw [ConLecheX86.Prove.Store.pointsToWords32_nil, emp_sepConj]
    exact pure_intro rfl
  | k + 1, a, F, hk => by
    rw [show 4 * (k + 1) = 4 + 4 * k by lia, memRegion_split a 4 (4 * k) (by lia),
      memRegion_eq_exists_bytes a 4 (by decide), sepConj_assoc, sepExists_sepConj]
    refine sepExists_elim (fun bs => ?_)
    rw [sepConj_assoc]
    refine pure_elim (fun hbs => ?_)
    match bs, hbs with
    | [b0, b1, b2, b3], _ =>
      rw [pointsToBytes4_eq_pointsTo32]
      refine Entails.trans (sepConj_mono_right (region_words32 k (a + BitVec.ofNat 64 4) F (by lia))) ?_
      rw [sepConj_sepExists]
      refine sepExists_elim (fun old => ?_)
      refine Entails.trans ?_ (sepExists_intro ((b3 ++ b2 ++ b1 ++ b0) :: old))
      rw [ConLecheX86.Prove.Store.pointsToWords32_cons]
      refine Entails.trans (Entails.of_eq (by ac_rfl : _ = ⌜old.length = k⌝ ∗
        (((a ↦₃₂ (b3 ++ b2 ++ b1 ++ b0)) ∗ ConLecheX86.Prove.Store.pointsToWords32 (a + 4#64) old) ∗ F))) ?_
      refine pure_elim (fun hl => ?_)
      exact pure_intro (by simp only [List.length_cons, hl])

theorem wpS_region32 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {a : BitVec 64} {k : Nat} {F : SepProp} (hk : 4 * k ≤ 2 ^ 64)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (ConLecheX86.Prove.Store.pointsToWords32 a old ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (memRegion a (4 * k) ∗ F)) := by
  intro m hm
  obtain ⟨hh, ⟨old, hx⟩, hc⟩ := Satisfies.mono (region_words32 k a F hk) hm
  dsimp only at hx
  rw [pure_sepConj] at hx
  exact h old hx.1 m ⟨hh, hx.2, hc⟩

section Frame

/-- The stack area at the frame of four pushed words and the slot (`[r - 40, r)`, `r` the entry's `rsp`). -/
theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 8#64) 8 ∗
        memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h, show (40 : Nat) = 8 + 32 from rfl, memRegion_split _ 8 32 (by decide),
    show (32 : Nat) = 8 + 24 from rfl, memRegion_split _ 8 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide),
    show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  have e1 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e2 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, e2, e3, e4, e5, e6]
  simp only [sepConj_assoc]

/-- The frame relative to the stack pointer `b` below it (`b = t.rsp - 40`): the return cell, the four saved words,
the slot `0(%rsp)` as a region. -/
def FrameS (ra : Int64) (t : MachineData) (b : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion b 8

/-- The same with the slot holding `sl` (the table's field count, from the table read to the field loop). -/
def FrameSP (ra : Int64) (t : MachineData) (b sl : BitVec 64) : SepProp :=
  ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (b ↦₆₄ sl)

/-- The memory at the return (`b` the frame's stack pointer): the return cell, the four saved words and the slot
given back to the stack area. -/
theorem ret_mem_b {m : DataMem} {b lo ra v1 v2 v3 v4 : BitVec 64} {A B C R : SepProp}
    (h40 : lo.toNat + 40 ≤ (b + 40#64).toNat)
    (hm : m ⊨ ((b + 40#64) ↦₆₄ ra) ∗ ((b + 32#64) ↦₆₄ v1) ∗ ((b + 24#64) ↦₆₄ v2) ∗ ((b + 16#64) ↦₆₄ v3) ∗
      ((b + 8#64) ↦₆₄ v4) ∗ memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat) ∗ A ∗ B ∗ C ∗ R) :
    m ⊨ memRegion (b + 40#64) 8 ∗ ((A ∗ B ∗ C ∗ memRegion lo ((b + 40#64).toNat - lo.toNat)) ∗ R) := by
  rw [frame5 h40]
  have e1 : b + 40#64 - 8#64 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 40#64 - 16#64 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 40#64 - 24#64 = b + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 - 32#64 = b + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 40#64 - 40#64 = b := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, e5]
  refine SepProp.Satisfies.mono ?_ hm
  refine SepProp.entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) ?_
  xent

theorem t_of_s {s t : BitVec 64} (h : s = t - 40#64) : t = s + 40#64 := by
  rw [h]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem sub40_toNat {r : BitVec 64} (h : 40 ≤ r.toNat) : (r - 40#64).toNat = r.toNat - 40 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

end Frame

/-! ## The cut table -/

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

inductive Cut where
  | entry
  | peel (c cur : Nat) (σ1 : RState) (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (ty : Handle) (args : List Handle)
      (sl : BitVec 64)
  | fields (m dc cur : Nat) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat)
  | opn (m dc cur dom body : Nat) (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat)

/-- The field test at the pass's fuel `f`. -/
noncomputable abbrev ulM (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) : Nat → Handle → RM Bool :=
  unitLikeLoopHF2 x.fe x.e (K x.fe n x.e) f

/-- The function's model at the call. -/
noncomputable abbrev structM (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) : RM Bool :=
  unitLikeStructHF2 x.fe x.e (K x.fe n x.e) (ulM W K n f x) x.a.d x.a.i

/-- The field loop's model. -/
noncomputable abbrev fieldsM (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (m dc cur : Nat) : RM Bool :=
  unitLikeFieldsHF2 x.fe x.e (K x.fe n x.e) (ulM W K n f x) m dc cur

/-- What every cut after the entry knows of the frame and the call. -/
def Geo (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 40#64 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧
  t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
  x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
  x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ x.φ ≤ min n f ∧ x.φ ≤ fuelTop

def PeelPre (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) (c cur : Nat) (σ1 : RState)
    (x1 : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ1 : Nat) (ty : Handle) (args : List Handle) (sl : BitVec 64)
    (s : MachineData) : Prop :=
  Geo W n f x t s ∧
  s.regs.rbx.toBitVec.toNat = x.a.i ∧ s.regs.rbp.toBitVec.toNat = x.a.d ∧
  s.regs.r12.toBitVec.toNat = args.length ∧ s.regs.rax.toBitVec.toNat = cur ∧ s.regs.rcx.toBitVec.toNat = c ∧
  PeelK x.fe x.a.i x.σ ty σ1 args args.length sl.toNat ∧
  Red.peelPisS σ1.store args.length ty = Red.peelPisS σ1.store c cur ∧
  Red.numArgsS σ1.store x.a.i 0 = some args.length ∧ Red.appArgsAccS σ1.store x.a.i [] = some args ∧
  (∀ a ∈ args, LiveE σ1.store a) ∧ LiveE σ1.store cur ∧ LiveE σ1.store x.a.i ∧ args.length < 2 ^ 32 ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x1 σ1 ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x1 ∧ x.σ.store.Ext σ1.store ∧ φ1 ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ1.store x.x.img x1.img ∧
  KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1

def FieldsPre (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) (m dc cur : Nat) (σc : RState)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (s : MachineData) : Prop :=
  Geo W n f x t s ∧
  s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rbp.toBitVec.toNat = dc ∧ s.regs.r12.toBitVec.toNat = m ∧
  RunsTo x.σ.store.ctx (structM W K n f x x.σ) (fieldsM W K n f x m dc cur) σc ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc ∧ ExtC x.σ.store σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧
  LiveE σc.store cur ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc

def OpenPre (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (t : MachineData) (m dc cur dom body : Nat) (σc : RState)
    (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc : Nat) (s : MachineData) : Prop :=
  Geo W n f x t s ∧
  s.regs.rbx.toBitVec.toNat = cur ∧ s.regs.rbp.toBitVec.toNat = dc ∧ s.regs.r12.toBitVec.toNat = m ∧
  s.regs.r13.toBitVec.toNat = dom ∧ 0 < m ∧ σc.store.viewE? cur = some (.forallE dom body) ∧
  RunsTo x.σ.store.ctx (structM W K n f x x.σ)
    (withOpenG opF2 dc dom (step x.fe x.e (K x.fe n x.e) (ulM W K n f x) (m - 1) dc body) true) σc ∧
  KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe xc σc ∧ KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x xc ∧ ExtC x.σ.store σc.store ∧ φc ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σc.store x.x.img xc.img ∧
  LiveE σc.store dom ∧ KAcc (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc

def cuts (n f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut W) where
  lab
    | .entry => "unit_like_struct"
    | .peel .. => "unit_like_struct__peel"
    | .fields .. => "unit_like_struct__fields"
    | .opn .. => "unit_like_struct__open"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (unitLikeStructC W K n f).args x s ∧ (unitLikeStructC W K n f).acc x s
    | .peel c cur σ1 x1 φ1 ty args sl => PeelPre W n f x t c cur σ1 x1 φ1 ty args sl
    | .fields m dc cur σc xc φc => FieldsPre W K n f x t m dc cur σc xc φc
    | .opn m dc cur dom body σc xc φc => OpenPre W K n f x t m dc cur dom body σc xc φc
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗
          KnotWords x.S x.lim x.φ x.e ∗ emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .peel _ _ _ x1 φ1 _ _ sl => fun _ => SepProp.Satisfies (FrameSP ra t (t.regs.rsp.toBitVec - 40#64) sl ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x1 ∗ KnotWords x.S x.lim φ1 x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .fields _ _ _ _ xc φc => fun _ => SepProp.Satisfies (FrameS ra t (t.regs.rsp.toBitVec - 40#64) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
    | .opn _ _ _ _ _ _ xc φc => fun _ => SepProp.Satisfies (FrameS ra t (t.regs.rsp.toBitVec - 40#64) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B xc ∗ KnotWords x.S x.lim φc x.e ∗
          memRegion x.lo ((t.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 68
    | .peel c .. => fun _ => 2 ^ 66 + c
    | .fields m .. => fun _ => 2 * m
    | .opn m .. => fun _ => 2 * m - 1

theorem ret_out {n f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD} {R : SepProp} {ra : Int64} {t st : MachineData}
    {b : BitVec 64} {SL : SepProp} (hSL : SL ⊢ memRegion b 8) (v : Bool) (σ' : RState) (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (φ' : Nat)
    (hb : t.regs.rsp.toBitVec = b + 40#64) (hlim : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat)
    (hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat)
    (hrsp : st.regs.rsp.toBitVec = b + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : structM W K n f x x.σ = .ok (v, σ') ∧ resB v σ' st.noMem ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧
      KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ ((b + 40#64) ↦₆₄ ra.toBitVec) ∗ ((b + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((b + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((b + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((b + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ SL ∗ memRegion x.lo (b.toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (unitLikeStructC W K n f).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v σ' x' φ' (by rw [hrsp, hb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres ?_
  have hm' := SepProp.Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hSL))))))) hm
  rw [hb]
  exact ret_mem_b (by rw [← hb]; unfold cStackSlack at hlo; lia) hm'

omit [XHost] in
theorem pos_of_ne {r : BitVec 64} {j : Nat} (hr : r.toNat = j) (h : (r == 0#64) = false) : ∃ j', j = j' + 1 := by
  refine ⟨j - 1, ?_⟩
  have : j ≠ 0 := by
    intro h0
    have e : r = 0#64 := BitVec.eq_of_toNat_eq (by rw [hr, h0]; rfl)
    rw [e] at h; exact absurd h (by decide)
  lia

omit [XHost] in
theorem peel_step {st : Store} {c cur dom body : Nat} (hv : st.viewE? cur = some (.forallE dom body)) :
    Red.peelPisS st (c + 1) cur = Red.peelPisS st c body := by
  rw [Red.peelPisS, hv]

omit [XHost] in
theorem peel_none {st : Store} {c cur : Nat} {v : NodeE} (hv : st.viewE? cur = some v)
    (hne : ∀ a b, v ≠ .forallE a b) : Red.peelPisS st (c + 1) cur = none := by
  rw [Red.peelPisS, hv]
  cases v with
  | forallE a b => exact absurd rfl (hne a b)
  | _ => rfl

/-- The buffer's size: `k` u32 rounded up to 16 bytes (the text's `(4k + 15) & -16`). -/
def bufOf (k : Nat) : Nat := (4 * k + 15) / 16 * 16

omit [XHost] in
/-- The mask `-16` clears the low four bits. -/
theorem and_m16_toNat (y : BitVec 64) : (y &&& 18446744073709551600#64).toNat = 16 * (y.toNat / 16) := by
  rw [BitVec.toNat_and]
  have hm : (18446744073709551600#64).toNat = (2 ^ 60 - 1) <<< 4 := by decide
  rw [hm, ConLecheX86.Prove.Store.and_mask]
  have := y.isLt
  lia

omit [XHost] in
theorem need_eq {r : BitVec 64} {k : Nat} (hr : r.toNat = k) (hk : k < 2 ^ 32) :
    (r * 4#64 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (bufOf k) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_m16_toNat]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, bufOf, hr]
  lia

omit [XHost] in
theorem bufOf_ge (k : Nat) : 4 * k ≤ bufOf k := by unfold bufOf; lia

omit [XHost] in
theorem bufOf_mod (k : Nat) : bufOf k % 16 = 0 := by unfold bufOf; lia

omit [XHost] in
theorem bufOf_lt (k : Nat) (hk : k < 2 ^ 32) : bufOf k < 2 ^ 35 := by unfold bufOf; lia

omit [XHost] in
/-- The stack area below the frame, split at the buffer of `N` bytes below `b`: the `4k` bytes of the arguments,
the rest of the buffer, the area below. -/
theorem area_buf {lo b : BitVec 64} {N k : Nat} (h4 : 4 * k ≤ N) (hN : lo.toNat + N ≤ b.toNat) :
    memRegion lo (b.toNat - lo.toNat) = memRegion (b - BitVec.ofNat 64 N) (4 * k) ∗
      (memRegion (b - BitVec.ofNat 64 N + BitVec.ofNat 64 (4 * k)) (N - 4 * k) ∗
        memRegion lo ((b - BitVec.ofNat 64 N).toNat - lo.toNat)) := by
  have hb := b.isLt
  have e1 : (b - BitVec.ofNat 64 N).toNat = b.toNat - N := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs := memRegion_split (b - BitVec.ofNat 64 N) (4 * k) (N - 4 * k) (by lia)
  rw [show 4 * k + (N - 4 * k) = N by lia] at hs
  rw [memRegion_split_below (n := N) hN, hs, sepConj_assoc, e1]

/-- `wpS_region32` with the region anywhere in the assertion. -/
theorem wpS_region32' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {a : BitVec 64} {k : Nat} {F : SepProp} (hk : 4 * k ≤ 2 ^ 64)
    (hP : P ⊢ memRegion a (4 * k) ∗ F)
    (h : ∀ old : List (BitVec 32), old.length = k →
      wpS p Q E s (SepProp.Satisfies (ConLecheX86.Prove.Store.pointsToWords32 a old ∗ F))) :
    wpS p Q E s (SepProp.Satisfies P) :=
  FormerSortLoop.wpS_ent hP (wpS_region32 hk h)

/-! ## The region at the entry: the shape's reads, the two lookups, the level instantiation -/

omit [XHost] in
/-- The machine's eta test `testl $65536, 0(%rdx)` on the IND CREC's first word: zero iff `eta` is false. -/
theorem eta_bit (w : BitVec 64) (b : Bool) (h : ConLecheX86.Prove.Store.fld w 16 1 = b.toNat) :
    ((BitVec.setWidth 32 w &&& 65536#32) == 0#32) = !b := by
  have hb : w.toNat.testBit 16 = b := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold ConLecheX86.Prove.Store.fld at h
    cases b <;> simp at h ⊢ <;> lia
  have key : (BitVec.setWidth 32 w &&& 65536#32) = if b then 65536#32 else 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow, show (65536#32).toNat = 2 ^ 16 from rfl, Nat.testBit_two_pow]
    by_cases hi : i = 16
    · subst hi
      cases b
      · simp [hb]
      · simp only [hb, ite_true, show (65536#32).toNat = 2 ^ 16 from rfl, Nat.testBit_two_pow]; decide
    · have h1 : decide (16 = i) = false := by simp; lia
      rw [h1, Bool.and_false]
      cases b
      · simp
      · simp only [ite_true, show (65536#32).toNat = 2 ^ 16 from rfl, Nat.testBit_two_pow, h1]
  cases b <;> rw [key] <;> decide

omit [XHost] in
/-- The zero-extended low half of a word. -/
theorem fld_lo (w : BitVec 64) : (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = ConLecheX86.Prove.Store.fld w 0 32 := by
  unfold ConLecheX86.Prove.Store.fld
  simp only [BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  lia

omit [XHost] in
/-- The zero-extended high half of a word. -/
theorem fld_hi (w : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32))).toNat = ConLecheX86.Prove.Store.fld w 32 32 := by
  unfold ConLecheX86.Prove.Store.fld
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
/-- The zero-extended u32 cell 0 of a counted list at word `p` (its count). -/
theorem u32_lo (ws : List (BitVec 64)) (p : Nat) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD p 0#64))).toNat = u32At ws p 0 := by
  unfold u32At ConLecheX86.Prove.Store.fld
  show _ = (ws.getD (p + 0 / 2) 0#64).toNat / 2 ^ (32 * (0 % 2)) % 2 ^ 32
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    BitVec.toNat_setWidth]
  lia

omit [XHost] in
theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle} {usL : List Handle}
    (hls : st.viewLs? us = some usL) :
    u64At img.us (us + 2) = BitVec.ofNat 64 usL.length ∧
      (∀ i (hi : i < usL.length), (img.us.getD (us + 4 + i) 0).toNat = usL[i]) ∧
      st.top ≤ img.us.length := by
  have hn := ConLecheX86.Link.node?_of_viewLs hls
  obtain ⟨ent, hent, hen⟩ := node?_eq_some hn
  have hF := (hok.arena.node us ent hent).2
  rw [hen] at hF
  have h3 := hok.wf2.top_le
  have h4 := hok.arena.len
  exact ⟨hF.1, hF.2, by lia⟩

theorem ent_ret {n f : Nat} {x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {SL : SepProp} (hSL : SL ⊢ memRegion (s.regs.rsp.toBitVec - 40#64) 8) (v : Bool) (σ' : RState)
    (x' : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φ' : Nat)
    (hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat) (hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsv : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : structM W K n f x x.σ = .ok (v, σ') ∧ resB v σ' st.noMem ∧ KRep (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.fe x' σ' ∧
      KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.x x' ∧ x.σ.store.Ext σ'.store ∧ φ' ≤ x.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img)
    {P : SepProp} (hm : st.dmem ⊨ P)
    (hP : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ SL ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 40#64).toNat - x.lo.toNat) ∗
      KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x' ∗ KnotWords x.S x.lim φ' x.e ∗ emp ∗ R) :
    (unitLikeStructC W K n f).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ret_out W K hSL v σ' x' φ' (b := s.regs.rsp.toBitVec - 40#64) (by rw [← hsp']; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
    (by rw [← hsp']; exact hlim) hlo (by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsv hkept hres hm ?_
  have e40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40, e32, e24, e16, e8, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
  exact hP

end Cuts

end ConLecheX86.F2.Prove.F7.UnitLikeStruct

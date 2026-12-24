import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import ConLecheX86.F2.Prove.F7.FindStable
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Link2
import ConLecheX86.Prove.F7.WcR5Aux

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore.R5Aux

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7.WhnfCore.R5Aux hiding NT

/-! ## The store facts of interning one application at a time -/

section Store

/-- **`mkAppRange` from `i` to `j`**: the store only grows, keeps its declarations and stays `WF2`; the
result has the head of `v` and `j - i` more arguments, and is an application when `i < j`. -/
theorem mar_spec {args : Array Handle} {j : Nat} :
    ∀ n i (σ σ' : RState) (v r : Handle), j - i = n → j ≤ args.size → σ.store.WF2 →
      (∀ a ∈ args.toList, (σ.store.viewE? a).isSome = true) → (σ.store.viewE? v).isSome = true →
      Red.mkAppRangeF2 v args i j σ = .ok (r, σ') →
      σ'.store.WF2 ∧ Store.Ext σ.store σ'.store ∧ σ'.store.decl = σ.store.decl ∧
        (∀ H, Red.appFnS σ.store v = some H → Red.appFnS σ'.store r = some H) ∧
        (∀ c, Red.numArgsS σ.store v 0 = some c → Red.numArgsS σ'.store r 0 = some (c + (j - i))) ∧
        (σ'.store.viewE? r).isSome = true ∧ (i < j → ∃ a b, σ'.store.viewE? r = some (.app a b)) := by
  intro n
  induction n with
  | zero =>
    intro i σ σ' v r hn _ hwf _ hv hm
    rw [Red.mkAppRangeF2, dite_eq_right (by lia)] at hm
    cases hm
    refine ⟨hwf, Store.Ext.refl _, rfl, fun H h => h, fun c h => by rw [h]; congr 1; lia, hv,
      fun h => by lia⟩
  | succ n ih =>
    intro i σ σ' v r hn hj hwf hlive hv hm
    have hi : i < j ∧ i < args.size := ⟨by lia, by lia⟩
    rw [Red.mkAppRangeF2, dite_eq_left hi] at hm
    cases h1 : Red.mkAppF2 v args[i] σ with
    | error e => rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_err h1] at hm; cases hm
    | ok p =>
      obtain ⟨fa, σ1⟩ := p
      rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok h1] at hm
      have hda : DE σ.store args[i] := DE_of_live hwf.toWF (hlive _ (by simp))
      obtain ⟨hwf1, hX, hdecl, hvfa, hlt⟩ :=
        ConLecheX86.F2.Prove.F7.WhnfCore.NL.mkApp_ok hwf (DE_of_live hwf.toWF hv) hda h1
      have hlive1 : ∀ a ∈ args.toList, (σ1.store.viewE? a).isSome = true := by
        intro a ha
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hlive a ha)
        rw [viewE_ext hX hw]; rfl
      obtain ⟨hwf2, hX2, hd2, hA2, hN2, hv2, -⟩ :=
        ih (i + 1) σ1 σ' fa r (by lia) hj hwf1 hlive1 (by rw [hvfa]; rfl) hm
      refine ⟨hwf2, hX.trans hX2, hd2.trans hdecl, ?_, ?_, hv2, ?_⟩
      · intro H hH
        apply hA2
        rw [appFnS_app hvfa hlt]
        exact appFnS_ext hX _ _ hH
      · intro c hc
        rw [hN2 (c + 1) (by rw [numArgsS_app hvfa hlt, numArgsS_ext hX _ _ _ hc]; rfl)]
        congr 1; lia
      · intro _
        by_cases hk : i + 1 < j
        · exact (ih (i + 1) σ1 σ' fa r (by lia) hj hwf1 hlive1 (by rw [hvfa]; rfl) hm).2.2.2.2.2.2 hk
        · have hz : j - (i + 1) = 0 := by lia
          rw [Red.mkAppRangeF2, dite_eq_right (by lia)] at hm
          cases hm
          exact ⟨_, _, hvfa⟩

theorem ls_word {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Handle} {L : List Handle}
    (hl : st.viewLs? us = some L) :
    u64At img.us (us + 2) = BitVec.ofNat 64 L.length ∧ us + 4 ≤ img.us.length ∧ us < 2 ^ 32 := by
  have hn := ConLecheX86.Link.node?_of_viewLs hl
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  obtain ⟨-, hF⟩ := hok.arena.node us ent hent
  have h1 := hok.wf2.span us ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  rw [hev] at hF h1
  have hu : 4 ≤ (Node.ls L).units := by
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false]
    lia
  refine ⟨hF.1, ?_, ?_⟩ <;> simp only [Handle] at h1 ⊢ <;> lia

end Store

/-- **The constant `env_find` found is the one of that name** (the layer's `EnvRep`). -/
theorem findV_name {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e) {n : Handle}
    {c : CInfoH} (hf : fe.findV st n = some c) : c.cv.name = n := by
  unfold EnvV.findV at hf
  split at hf
  · rename_i c' hc'
    cases hf
    have := List.find?_some hc'
    simpa using this
  · unfold EnvT.findH at hf
    split at hf
    · rename_i i hi
      have hd : st.declOf n ≠ 0 := by rw [hi]; lia
      obtain ⟨v, hv⟩ := hr.decl_name n hd
      exact hr.name n v i c hv hi hf
    · cases hf

theorem crec_split3 [XHost] {st : Store} {fe : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg}
    {c : CInfoH} {rax rdx : BitVec 64} (S : BitVec 64) (hr : ConLecheX86.F2.Prove.Env.EnvRep st fe img e)
    (ha : ConLecheX86.Prove.Env.EnvAcc e) (h : ConLecheX86.Prove.Env.CRecAt e c rax rdx) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (ob : BitVec 64) (Rest : SepProp),
      rax = base + ob * 8#64 ∧ ob.toNat = o ∧ rdx = base ∧ ConLecheX86.Prove.Env.CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ base.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK base (8 * ws.length) ∧
      ConLecheX86.Prove.Env.EnvCells S e = (base ↦₆₄* ws) ∗ Rest := by
  have hob : ∀ o : Nat, o < 2 ^ 61 → (BitVec.ofNat 64 o).toNat = o ∧
      BitVec.ofNat 64 (8 * o) = BitVec.ofNat 64 o * 8#64 := by
    intro o ho
    refine ⟨by simp only [BitVec.toNat_ofNat]; lia, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
    lia
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · have hl := hc.1
    have := hr.et_le
    have := hr.ews_cap
    have := hr.eb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by lia)
    refine ⟨e.eb, e.ews, e.et, o, BitVec.ofNat 64 o,
      EnvW3 S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws),
      by rw [h1, ho2], ho1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, EnvW3, sepConj_assoc]
    ac_rfl
  · have hl := hc.1
    have := hr.rt_le
    have := hr.rb_geom
    obtain ⟨ho1, ho2⟩ := hob o (by
      have h64 := hr.rb_geom.2
      lia)
    refine ⟨e.rb, e.rws, e.rt, o, BitVec.ofNat 64 o,
      EnvW3 S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws),
      by rw [h1, ho2], ho1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2), RdOK.of_wr ha.2.2.2, ?_⟩
    simp only [ConLecheX86.Prove.Env.EnvCells, EnvW3, sepConj_assoc]
    ac_rfl

/-- The tag byte at unit `j` read by `cmpb $c, (%r15,%rdx,4)`, equal: the node's tag is `c`. -/
theorem tag8u_eq {us : List (BitVec 32)} {j : Nat} {v : NodeE} (ht : fld (hdrAt us j) 0 8 = tagOf (.e v))
    {c : Nat} (hc : c < 256) (h : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c) : tagOf (.e v) = c := by
  have h4 := tag32u us j
  rw [ht, h] at h4
  rw [← h4]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- The tag byte at unit `j` read by `cmpb $c, (%r15,%rdx,4)`, not equal: the node's tag is not `c`. -/
theorem tag8u_ne {us : List (BitVec 32)} {j : Nat} {v : NodeE} (ht : fld (hdrAt us j) 0 8 = tagOf (.e v))
    {c : Nat} (_hc : c < 256) (h : (BitVec.setWidth 8 (us.getD j 0#32) == BitVec.ofNat 8 c) = false) :
    tagOf (.e v) ≠ c := by
  intro he
  have h4 := tag32u us j
  rw [ht, he] at h4
  have : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h4 ⊢
    lia
  rw [this] at h
  simp at h

/-- The block `whnf_core__nl` (`c16`) inside the function. -/
theorem nl_infix [XHost] {k : Nat} (hk : XInfixAt code k) :
    XInfixAt c16 (k + List.length c0 + List.length c0a + List.length c0b + List.length c0d + List.length c0c +
      List.length c0n + List.length c0nw + List.length c0nwl + List.length c0nh +
      List.length c0e + List.length c0g + List.length c0gw + List.length c0gwl + List.length c0gh + List.length c0gt + List.length c0h +
      List.length c0f + List.length c0fa + List.length c0fk + List.length c0s + List.length c1 + List.length c2 + List.length c2t + List.length c3 +
      List.length c3a + List.length c3k + List.length c3c + List.length c3e + List.length c4 + List.length c4f +
      List.length c5 + List.length c6 + List.length c7 + List.length c7m + List.length c7c + List.length c7h +
      List.length c7t + List.length c7p + List.length c7th + List.length c7tm + List.length c8 + List.length c9 +
      List.length c9f + List.length c10 + List.length c11 + List.length c11c + List.length c11r + List.length c11b +
      List.length c11f + List.length c12 + List.length c13 + List.length c13l + List.length c14 + List.length c14p + List.length c15 + List.length c15o) := by
  have hk' : XInfixAt (c0 ++ c0a ++ c0b ++ c0d ++ c0c ++ c0n ++ c0nw ++ c0nwl ++ c0nh ++
    c0e ++ c0g ++ c0gw ++ c0gwl ++ c0gh ++ c0gt ++ c0h ++ c0f ++ c0fa ++ c0fk ++ c0s ++
    c1 ++ c2 ++ c2t ++ c3 ++ c3a ++ c3k ++ c3c ++ c3e ++ c4 ++ c4f ++ c5 ++ c6 ++ c7 ++ c7m ++ c7c ++ c7h ++ c7t ++
    c7p ++ c7th ++ c7tm ++ c8 ++ c9 ++ c9f ++ c10 ++ c11 ++ c11c ++ c11r ++ c11b ++ c11f ++ c12 ++ c13 ++ c13l ++ c14 ++ c14p ++
    c15 ++ c15o ++ c16 ++ c16e ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c26c ++ c27 ++ c27m ++
    c27c ++ c27h ++ c27t ++ c27p ++ c27th ++ c27tm ++ c28 ++ c29 ++ c29w ++ c29h ++ c29t ++ c30 ++ c31 ++ c32 ++
    c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38) k := hk
  exact infix_right_at (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left hk'))))))))))))))))))))))))))))))))))
    (by simp only [List.length_append, Nat.add_assoc])

/-- The block `whnf_core__acc` inside the function. -/
theorem acc_infix [XHost] {k : Nat} (hk : XInfixAt code k) :
    XInfixAt c20 (k + List.length c0 + List.length c0a + List.length c0b + List.length c0d + List.length c0c +
      List.length c0n + List.length c0nw + List.length c0nwl + List.length c0nh +
      List.length c0e + List.length c0g + List.length c0gw + List.length c0gwl + List.length c0gh + List.length c0gt + List.length c0h +
      List.length c0f + List.length c0fa + List.length c0fk + List.length c0s + List.length c1 + List.length c2 + List.length c2t + List.length c3 +
      List.length c3a + List.length c3k + List.length c3c + List.length c3e + List.length c4 + List.length c4f +
      List.length c5 + List.length c6 + List.length c7 + List.length c7m + List.length c7c + List.length c7h +
      List.length c7t + List.length c7p + List.length c7th + List.length c7tm + List.length c8 + List.length c9 +
      List.length c9f + List.length c10 + List.length c11 + List.length c11c + List.length c11r + List.length c11b +
      List.length c11f + List.length c12 + List.length c13 + List.length c13l + List.length c14 + List.length c14p + List.length c15 + List.length c15o + List.length c16 +
      List.length c16e + List.length c17 + List.length c18 + List.length c19) := by
  have hk' : XInfixAt (c0 ++ c0a ++ c0b ++ c0d ++ c0c ++ c0n ++ c0nw ++ c0nwl ++ c0nh ++
    c0e ++ c0g ++ c0gw ++ c0gwl ++ c0gh ++ c0gt ++ c0h ++ c0f ++ c0fa ++ c0fk ++ c0s ++
    c1 ++ c2 ++ c2t ++ c3 ++ c3a ++ c3k ++ c3c ++ c3e ++ c4 ++ c4f ++ c5 ++ c6 ++ c7 ++ c7m ++ c7c ++ c7h ++ c7t ++
    c7p ++ c7th ++ c7tm ++ c8 ++ c9 ++ c9f ++ c10 ++ c11 ++ c11c ++ c11r ++ c11b ++ c11f ++ c12 ++ c13 ++ c13l ++ c14 ++ c14p ++
    c15 ++ c15o ++ c16 ++ c16e ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c26c ++ c27 ++ c27m ++
    c27c ++ c27h ++ c27t ++ c27p ++ c27th ++ c27tm ++ c28 ++ c29 ++ c29w ++ c29h ++ c29t ++ c30 ++ c31 ++ c32 ++
    c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38) k := hk
  exact infix_right_at (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left (infix_append_left (infix_append_left
    (infix_append_left (infix_append_left (infix_append_left hk')))))))))))))))))))))))))))))
    (by simp only [List.length_append, Nat.add_assoc])

/-! ## The model of the three ends of `whnf_core__nl` -/

section Model

variable {L : WcL} {fe : EnvV} {e : Bool} {k : KnotH} {d : Nat} {c : Bool} {m : Nat} {P : List Handle}
  {cur : Handle}

/-- No ι test holds: the spine applied, done. -/
theorem nl_acc_run {v r : Handle} {args : Array Handle} {σ σ1 : RState}
    (hacc : whnfAppHF2 fe e k d cur v args 0 σ =
      (do let r ← Red.mkAppRangeF2 v args 0 args.size; pure (WhnfStepH.done r)) σ)
    (hm : Red.mkAppRangeF2 v args 0 args.size σ = .ok (r, σ1)) :
    ConLecheX86.F2.Prove.F7.WhnfCore.nlRest L fe e k d c m P cur v args σ =
      ConLecheX86.F2.Prove.F7.WhnfCore.finH L fe e c (pushKey (!c && !(r == cur)) cur P) r σ1 := by
  unfold ConLecheX86.F2.Prove.F7.WhnfCore.nlRest
  rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_congr_run hacc, bind_assoc,
    ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok hm]
  rfl

/-- The ι test holds at step `j = mI - nv` and ι answers `e''`: the rest of the spine on `e''`, the loop. -/
theorem nl_some_run {v cn us fa e'' r : Handle} {cv : CValH} {mI rP nv : Nat} {isK : Bool}
    {rules : List RecRuleH} {args : Array Handle} {Ls : List Handle} {σ σ1 σ2 σ3 : RState}
    (hpre : whnfAppHF2 fe e k d cur v args 0 σ =
      (do
        let fa ← Red.mkAppRangeF2 v args 0 (mI - nv + 1)
        let fargs ← Red.appArgsArr fa
        match ← iotaRecHF2 fe e k d cn us cv mI rP isK rules fargs with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRangeF2 e'' args (mI - nv + 1) args.size))
        | none => whnfAppHF2 fe e k d cur fa args (mI - nv + 1)) σ)
    (h1 : Red.mkAppRangeF2 v args 0 (mI - nv + 1) σ = .ok (fa, σ1))
    (h2 : Red.appArgsAccS σ1.store fa [] = some Ls)
    (h3 : iotaRecHF2 fe e k d cn us cv mI rP isK rules Ls.toArray σ1 = .ok (some e'', σ2))
    (h4 : Red.mkAppRangeF2 e'' args (mI - nv + 1) args.size σ2 = .ok (r, σ3)) :
    ConLecheX86.F2.Prove.F7.WhnfCore.nlRest L fe e k d c m P cur v args σ =
      nextL L fe e k d c m (pushKey (!c) cur P) r σ3 := by
  unfold ConLecheX86.F2.Prove.F7.WhnfCore.nlRest
  rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_congr_run hpre]
  simp only [bind_assoc]
  rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok h1,
    ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok (ConLecheX86.Prove.F7.WhnfCore.R5Aux.appArgsArr_run h2),
    ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok h3]
  simp only [bind_assoc]
  rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok h4]
  rfl

/-- The ι test holds at step `j` and ι answers none: the rest of the spine on `fa`, done. -/
theorem nl_none_run {v cn us fa r : Handle} {cv : CValH} {mI rP nv : Nat} {isK : Bool}
    {rules : List RecRuleH} {args : Array Handle} {Ls : List Handle} {σ σ1 σ2 σ3 : RState}
    (hpre : whnfAppHF2 fe e k d cur v args 0 σ =
      (do
        let fa ← Red.mkAppRangeF2 v args 0 (mI - nv + 1)
        let fargs ← Red.appArgsArr fa
        match ← iotaRecHF2 fe e k d cn us cv mI rP isK rules fargs with
        | some e'' => pure (WhnfStepH.cont (← Red.mkAppRangeF2 e'' args (mI - nv + 1) args.size))
        | none => whnfAppHF2 fe e k d cur fa args (mI - nv + 1)) σ)
    (h1 : Red.mkAppRangeF2 v args 0 (mI - nv + 1) σ = .ok (fa, σ1))
    (h2 : Red.appArgsAccS σ1.store fa [] = some Ls)
    (h3 : iotaRecHF2 fe e k d cn us cv mI rP isK rules Ls.toArray σ1 = .ok (none, σ2))
    (hpost : whnfAppHF2 fe e k d cur fa args (mI - nv + 1) σ2 =
      (do let r ← Red.mkAppRangeF2 fa args (mI - nv + 1) args.size; pure (WhnfStepH.done r)) σ2)
    (h4 : Red.mkAppRangeF2 fa args (mI - nv + 1) args.size σ2 = .ok (r, σ3)) :
    ConLecheX86.F2.Prove.F7.WhnfCore.nlRest L fe e k d c m P cur v args σ =
      ConLecheX86.F2.Prove.F7.WhnfCore.finH L fe e c (pushKey (!c && !(r == cur)) cur P) r σ3 := by
  unfold ConLecheX86.F2.Prove.F7.WhnfCore.nlRest
  rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_congr_run hpre]
  simp only [bind_assoc]
  rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok h1,
    ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok (ConLecheX86.Prove.F7.WhnfCore.R5Aux.appArgsArr_run h2),
    ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok h3]
  show (whnfAppHF2 fe e k d cur fa args (mI - nv + 1) >>= _) σ2 = _
  rw [ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_congr_run hpost, bind_assoc,
    ConLecheX86.Prove.F7.WhnfCore.R5Aux.bind_ok h4]
  rfl

end Model

section Region

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

theorem com_next {n f : Nat} {y : KArgs (KView.withEnv W) HFD} {t : MachineData} {σ : RState}
    {x : KImg (KView.withEnv W)} {φ : Nat} {P : List Handle} {sp : BitVec 64} {rest : RM Handle} {s : MachineData}
    (hC : ConLecheX86.F2.Prove.F7.WhnfCore.Com W K n f y t σ x φ P sp rest s) {σ' : RState}
    {x' : KImg (KView.withEnv W)} {φ' : Nat}
    {P' : List Handle} {sp' : BitVec 64} {rest' : RM Handle} {s' : MachineData}
    (hsp : s'.regs.rsp.toBitVec = sp') (hbp : s'.regs.rbp = s.regs.rbp)
    (h12 : s'.regs.r12.toBitVec.toNat = P'.length) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = false) (hkept : Kept t s')
    (hal : sp'.toNat % 16 = 0) (hlim : y.lim.toNat ≤ sp'.toNat + 120) (hsppk : sp'.toNat ≤ (pk t P').toNat)
    (hP : 16 * P'.length + 120 ≤ t.regs.rsp.toBitVec.toNat) (hφ : φ' ≤ φ) (hmod : rest σ = rest' σ')
    (hrep : KRep (KView.withEnv W) y.fe x' σ') (hgeo : KGeom (KView.withEnv W) x x') (hext : σ.store.Ext σ'.store)
    (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept σ.store σ'.store x.img x'.img)
    (hlive : ∀ p ∈ P', ConLecheX86.F2.Prove.F7.KeyE σ'.store p) (hcheap : y.a.f = true → P' = []) :
    ConLecheX86.F2.Prove.F7.WhnfCore.Com W K n f y t σ' x' φ' P' sp' rest' s' := by
  obtain ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, -, hbp0, -, h140, h150, -, -, -, -, -, -, hn, hyn, hφy, hpk0,
    hmod0, -, hgeo0, hext0, hacc0, -, -⟩ := hC
  exact ⟨h14t, h15t, hal8, harea, hslack, hlimt, hφtop, hsp, by rw [hbp]; exact hbp0, h12, by rw [h14, h140],
    by rw [h15, h150], hdf, hkept, hal, hlim, hsppk, hP, hn, hyn, by lia,
    ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext hpk0 hext_pk, hmod0.trans hmod, hrep, hgeo0.trans hgeo,
    hext0.trans hext, hacc0.of_geom hgeo, hlive, hcheap⟩

/-- The target of the region `whnf_core__nl` entered at `s` (the layer's cut table at the limits `L`). -/
abbrev NT (f : Nat) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (s : MachineData) : MachineState → Prop :=
  (ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).Tgt
    ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t)
    ((ConLecheX86.F2.Prove.F7.WhnfCore.cuts W K L (f + 1) y R ra t).meas (.nl σ x φ m P cur ws v) s)

set_option maxHeartbeats 4000000 in
/-- **`whnf_core__acc`**: no ι test holds; `mk_app_n(v, A, 0, k)`, buffer A given back, `done_key`. -/
theorem acc_tail {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N)
    (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (f : Nat) (s : MachineData)
    (hC : ConLecheX86.F2.Prove.F7.WhnfCore.Com W K (f + 1) f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
      (ConLecheX86.F2.Prove.F7.WhnfCore.nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur v (hs ws)) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hlcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur)
    (h13 : s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length))
    (hlv : LiveE σ.store v) (hlws : ∀ w ∈ ws, LiveE σ.store w.toNat)
    (hmod : whnfAppHF2 y.fe y.e (K y.fe f y.e) y.a.d cur v (hs ws) 0 σ =
      (do let r ← Red.mkAppRangeF2 v (hs ws) 0 (hs ws).size; pure (WhnfStepH.done r)) σ)
    (φ2 : Nat) (hφ2 : φ2 ≤ φ) (l : Loc) (h16 : l.w16.toNat = ws.length) (h24 : l.w24.toNat = bufSz ws.length)
    (h32 : l.w32.toNat = v)
    (s2 : MachineData) (hbp2 : s2.regs.rbp = s.regs.rbp) (hsp2 : s2.regs.rsp = s.regs.rsp)
    (h132 : s2.regs.r13 = s.regs.r13) (h142 : s2.regs.r14 = s.regs.r14) (h152 : s2.regs.r15 = s.regs.r15)
    (hbx2 : s2.regs.rbx = s.regs.rbx) (h122 : s2.regs.r12 = s.regs.r12) (hdf2 : s2.df = false)
    (hkept2 : Kept t s2) (mm : DataMem)
    (hm : mm ⊨ Fr L.r ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ2 y.e ∗
        memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R) :
    Runs (Kraken.Labels.label! "whnf_core__acc") { s2 with dmem := mm } (NT W K L f y R ra t σ x φ m P cur ws v s) := by
  have hC0 := hC
  unfold NT
  obtain ⟨hS, hB, hal8, harea, hslack, hlimt, hφtop, hsp, hbp, h12, h14, h15, hdf, hkept, hal, hlim, hspk, hP120,
    -, hφn, hφ1, -, hmod0, hrep, hgeo, hext, hacc, hPl, hcP⟩ := hC
  have hb := acc_infix hk
  refine X86WP.Loop.region_enter_at hb (X86WP.Loop.label_head hb rfl) (X86WP.Loop.fall_key c20 _) hm ?_
  refine wpS_subst
    { s2 with regs := { s2.regs with rbp := s.regs.rbp, rsp := s.regs.rsp, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15, rbx := s.regs.rbx, r12 := s.regs.r12 } }
    (by rw [← hbp2, ← hsp2, ← h132, ← h142, ← h152, ← hbx2, ← h122]) ?_
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hslk : cStackSlack = 331776 := rfl
  have hbsz : bufSz ws.length < 2 ^ 64 := h24 ▸ l.w24.isLt
  have hpkN := pk_toNat hP120
  have h4 := bufSz_ge ws.length
  have hA : s.regs.rsp.toBitVec.toNat + bufSz ws.length = (pk t P).toNat := by
    have key : (pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat =
        (2 ^ 64 - bufSz ws.length + (pk t P).toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsz]
    have := (pk t P).isLt
    rw [hsp, key]; rw [key] at hspk; lia
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15']; exact hacc.1.2.1
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14']; exact hacc.1.1
  obtain ⟨hfr, hfw⟩ : StackAt 120 t.regs.rsp.toBitVec := harea.guard (by lia)
  have hfw' : WrOK s.regs.rbp.toBitVec 128 := by rw [hbp]; exact hfw
  have hfr' : RdOK s.regs.rbp.toBitVec 128 := by rw [hbp]; exact hfr
  clear hfw hfr
  have hv32 : v < 2 ^ 32 := hlv.lt32 hrep.1.wf
  have h13' : s.regs.r13.toBitVec = s.regs.rsp.toBitVec := by rw [h13, hsp]
  rw [← hsp] at hal hlim hspk
  rw [← hsp]
  simp only [Fr, LocCells, Buf]
  rw [← hbp]
  xrun hk
  wcallK2 H.mkn with (⟨y.S, y.B, y.fe, x, σ, φ2, y.e, y.lo, y.lim, ⟨v, s.regs.rsp.toBitVec, ws, 0, ws.length⟩⟩ :
    KArgs (KView.withEnv W) MA) (frame := F1)
  case hmem =>
    simp only [KAt, MA.xcells]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs =>
    refine ⟨Whnf.zext32 h32 hv32, h13', rfl, h16, Nat.zero_le _, Nat.le_refl _, ?_, hlv, hlws⟩
    show s.regs.rsp.toBitVec.toNat + 4 * ws.length < 2 ^ 64
    have := (pk t P).isLt
    lia
  case hrep => exact hrep
  case hn => show φ2 ≤ fuelTop; lia
  case htop => show φ2 ≤ fuelTop; lia
  case hlo => exact hslack
  case hneed => show y.lo.toNat + N.nm + 8 ≤ s.regs.rsp.toBitVec.toNat; have := H.hnm; lia
  case hacc => exact hacc
  case hxacc => show RdOK s.regs.rsp.toBitVec (4 * ws.length); exact stack_rd harea (by lia) (by lia)
  case harea =>
    show StackArea y.lo (s.regs.rsp.toBitVec - 8#64)
    refine stack_sub harea ?_ ?_ <;> rw [toNat_sub_of_le (by lia)] <;> lia
  case hal => exact hal
  case hdf => exact hdf2
  case hend =>
    intro ra' a' s' hg' hm'
    exact Runs.done (Or.inl (rmC.out_end_of _ hg' h14 h15 hkept2 (end_any hm' (by xent))))
  case hret =>
    intro s3 r σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
    obtain ⟨hr3, hl3⟩ := hres3
    have hr3' : s3.regs.rax.toBitVec.toNat = r := hr3
    have hφ3' : φ3 ≤ φ := Nat.le_trans hφ3 hφ2
    have hm3' : Red.mkAppRangeF2 v (hs ws) 0 (hs ws).size σ = .ok (r, σ3) := by rw [hs_size]; exact hm3
    have hmodel := nl_acc_run (L := L) (c := y.a.f) (m := m) (P := P) (cur := cur) hmod hm3'
    have hrsp' : l.w24 + s.regs.rsp.toBitVec = pk t P := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, h24]; have := (pk t P).isLt; lia
    simp only [KAt, MA.xcells]
    xrun hk
    xcut (.donek σ3 x3 φ3 P cur r)
    · refine ⟨f, com_next W K hC0 hrsp' rfl h12 rfl rfl rfl hkept2 (by lia) (by lia) (Nat.le_refl _) hP120 hφ3'
        hmodel hrep3 hgeo3 hext3 hext3_pk (fun p hp => (hPl p hp).ext hext3) hcP, hbx, hr3', hlcur.ext hext3, hl3⟩
    · refine ⟨l, ?_⟩
      have hbuf : (ConLecheX86.Prove.Store.pointsToWords32 s.regs.rsp.toBitVec ws ∗ memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * ws.length))
          (bufSz ws.length - 4 * ws.length)) ⊢ memRegion s.regs.rsp.toBitVec (bufSz ws.length) :=
        buf_region h4 (by have := (pk t P).isLt; lia)
      have hm2 := sat_swap hm (by xent) hbuf
      rw [memRegion_split_below (n := bufSz ws.length) (by lia), ← hsp,
        show (pk t P).toNat - bufSz ws.length - y.lo.toNat = s.regs.rsp.toBitVec.toNat - y.lo.toNat by lia]
      simp only [Fr, LocCells]
      rw [← hbp]
      xsep hm2
    · show φ3 * 2 ^ 66 + (2 ^ 64 + 2) < φ * 2 ^ 66 + (2 ^ 64 + 4)
      lia

/-- `acc_tail` as an exit to `whnf_core__acc` (the state `s2` named by the exit). -/
theorem acc_exit {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : ConLecheX86.F2.Prove.F7.WhnfCore.Hyp W K L N)
    (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (σ : RState)
    (x : KImg (KView.withEnv W)) (φ m : Nat) (P : List Handle) (cur : Handle) (ws : List (BitVec 32)) (v : Nat)
    (f : Nat) (s : MachineData)
    (hC : ConLecheX86.F2.Prove.F7.WhnfCore.Com W K (f + 1) f y t σ x φ P (pk t P - BitVec.ofNat 64 (bufSz ws.length))
      (ConLecheX86.F2.Prove.F7.WhnfCore.nlRest L y.fe y.e (K y.fe f y.e) y.a.d y.a.f m P cur v (hs ws)) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur) (hlcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur)
    (h13 : s.regs.r13.toBitVec = pk t P - BitVec.ofNat 64 (bufSz ws.length))
    (hlv : LiveE σ.store v) (hlws : ∀ w ∈ ws, LiveE σ.store w.toNat)
    (hmod : whnfAppHF2 y.fe y.e (K y.fe f y.e) y.a.d cur v (hs ws) 0 σ =
      (do let r ← Red.mkAppRangeF2 v (hs ws) 0 (hs ws).size; pure (WhnfStepH.done r)) σ)
    (φ2 : Nat) (hφ2 : φ2 ≤ φ) (l : Loc) (h16 : l.w16.toNat = ws.length) (h24 : l.w24.toNat = bufSz ws.length)
    (h32 : l.w32.toNat = v)
    (s2 : MachineData) (hbp2 : s2.regs.rbp = s.regs.rbp) (hsp2 : s2.regs.rsp = s.regs.rsp)
    (h132 : s2.regs.r13 = s.regs.r13) (h142 : s2.regs.r14 = s.regs.r14) (h152 : s2.regs.r15 = s.regs.r15)
    (hbx2 : s2.regs.rbx = s.regs.rbx) (h122 : s2.regs.r12 = s.regs.r12) (hdf2 : s2.df = false)
    (hkept2 : Kept t s2) (M : DataMem → Prop)
    (hM : ∀ mm, M mm → mm ⊨ Fr L.r ra t y.a.d y.a.f l P ∗ Buf (pk t P - BitVec.ofNat 64 (bufSz ws.length)) ws (bufSz ws.length) ∗
      (KCells (KView.withEnv W) y.S y.B x ∗ KnotWords y.S y.lim φ2 y.e ∗
        memRegion y.lo ((pk t P - BitVec.ofNat 64 (bufSz ws.length)).toNat - y.lo.toNat)) ∗ R) :
    ExitS (fun a s' => Runs a s' (NT W K L f y R ra t σ x φ m P cur ws v s)) (Kraken.Labels.label! "whnf_core__acc") s2
      M :=
  fun mm hmm => acc_tail W K L hk H y R ra t σ x φ m P cur ws v f s hC hbx hlcur h13 hlv hlws hmod φ2 hφ2 l h16 h24
    h32 s2 hbp2 hsp2 h132 h142 h152 hbx2 h122 hdf2 hkept2 mm (hM mm hmm)

end Region

end ConLecheX86.F2.Prove.F7.WhnfCore.R5Aux

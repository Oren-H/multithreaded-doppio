import ConLecheX86.Prove.F11.Iota.PartsAtForms
import ConLecheX86.Compose.Bridge.B17
import ConLecheX86.Prove.F11.G0.StripModel
import ConLecheX86.Prove.F11.G0.Strip
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Prove.F11.G0.StripText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Compose.Bridge.B64K
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Bridge

/-! ## The model: the domains of a strip are live nodes, and there are `n` of them -/

open ConLecheX86.Prove.F11.G0.StripModel (stripP bindT stripP_ne stripP_bind bindT_some stripP_body_view)

/-- **The domains of a strip**: on a well-formed store, a strip of `k` binders from a live node that answers
`some (tys, b)` has `|tys| = k`, and every domain in `tys` is a live node. -/
theorem stripP_doms {st : Store} (hwf : st.WF) {tg : Nat} :
    ∀ (k : Nat) {h : Handle}, (st.viewE? h).isSome = true → ∀ {tys : List Handle} {b : Handle},
      stripP st tg k h = some (tys, b) → tys.length = k ∧ ∀ d ∈ tys, (st.viewE? d).isSome = true
  | 0, h, _, tys, b, hp => by
    simp only [stripP, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    exact ⟨rfl, by simp⟩
  | k + 1, h, hh, tys, b, hp => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hh
    cases hb : bindT tg v with
    | none => rw [stripP_ne hv hb] at hp; cases hp
    | some tb =>
      obtain ⟨t, b'⟩ := tb
      rw [stripP_bind hv hb] at hp
      have hk : (st.viewE? t).isSome = true ∧ (st.viewE? b').isSome = true := by
        rcases bindT_some hb with rfl | rfl
        · have e := ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inl rfl))
          exact ⟨e.1, e.2.1⟩
        · have e := ConLecheX86.Prove.F11.echild2 hwf hv (Or.inr (Or.inr rfl))
          exact ⟨e.1, e.2.1⟩
      cases hq : stripP st tg k b' with
      | none => rw [hq] at hp; cases hp
      | some q =>
        obtain ⟨tys', b''⟩ := q
        rw [hq] at hp
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, -⟩ := hp
        obtain ⟨hlen, hds⟩ := stripP_doms hwf k hk.2 hq
        refine ⟨by simp [hlen], ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hk.1
        · exact hds d hd'

/-- **The frame** of the call to `stripPisC`: the store's cells besides the arena units, the knot image's other
cells, and the knot's words. -/
def frameL (V : ConLecheX86.F2.Prove.F7.KView) (S B : BitVec 64) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) : SepProp :=
  (ConLecheX86.F2.Prove.F11.StreamClosedK.storeRest S x.img ∗ ConLecheX86.F2.Prove.F11.StreamClosedK.kRest V S B x) ∗
    ConLecheX86.Prove.F7.KnotWords S lim φ false

theorem ac_pre (A R M SR KR KW : SepProp) :
    ((A ∗ R) ∗ M) ∗ ((SR ∗ KR) ∗ KW) = ((A ∗ SR) ∗ KR) ∗ KW ∗ R ∗ (emp ∗ emp) ∗ M := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

/-- The `ibKW` pre is the G0 cells (the arena and the room) and the stack area beside the frame. -/
theorem pre_split {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B)
    (x : ConLecheX86.F2.Prove.F7.KImg V) (lim : BitVec 64) (φ : Nat) (rb rt rl : BitVec 64) (M : SepProp) :
    ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ false ∗
        ConLecheX86.Prove.F11.IbRoom S rb rt rl ∗ (emp ∗ emp) ∗ M ⊢
      ((X86WP.Heap.pointsToWords32 r15 x.img.us ∗ ConLecheX86.Prove.F11.IbRoom r14 rb rt rl) ∗ M) ∗
        frameL V S B x lim φ := by
  subst h14 h15
  rw [frameL, ac_pre]
  exact entails_refl _

theorem ac_none (A R M SR KR KW : SepProp) :
    (A ∗ R) ∗ (M ∗ ((SR ∗ KR) ∗ KW)) = ((A ∗ SR) ∗ KR) ∗ KW ∗ R ∗ emp ∗ M := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

theorem ac_some (A R L P M SR KR KW : SepProp) :
    (A ∗ (R ∗ L ∗ P)) ∗ (M ∗ ((SR ∗ KR) ∗ KW)) = ((A ∗ SR) ∗ KR) ∗ KW ∗ R ∗ emp ∗ (L ∗ P) ∗ M := by
  simp only [emp_sepConj, sepConj_assoc]
  simp only [sepConj_comm, sepConj_left_comm]

/-- `IbOut`'s pure part (`IbRoomGrow`) brought to the head, so that `pure_elim` reaches it. -/
theorem pull_grow (A G X M FR : SepProp) :
    (A ∗ (G ∗ X)) ∗ (M ∗ FR) = G ∗ ((A ∗ X) ∗ (M ∗ FR)) := by
  simp only [sepConj_assoc]
  simp only [sepConj_left_comm]

theorem ins_pure_some {p : Prop} (hp : p) (X1 X2 X3 Z M : SepProp) :
    X1 ∗ X2 ∗ X3 ∗ emp ∗ Z ∗ M ⊢ X1 ∗ X2 ∗ X3 ∗ emp ∗ (⌜p⌝ ∗ Z) ∗ M :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (SepProp.pure_intro hp)))))

theorem ins_pure_none {p : Prop} (hp : p) (X1 X2 X3 M : SepProp) :
    X1 ∗ X2 ∗ X3 ∗ emp ∗ M ⊢ X1 ∗ X2 ∗ X3 ∗ emp ∗ ⌜p⌝ ∗ M :=
  sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (SepProp.pure_intro hp))))

/-- **The return on `none`**: the arena and the room as it was, the stack area and the frame, are the post's
memory with the `out` of `none` (the fact `rt' = rt`). -/
theorem post_join_none {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S)
    (h15 : r15 = B) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (rb rt rl : BitVec 64) (M : SepProp) {p : Prop} (hp : p) :
    (X86WP.Heap.pointsToWords32 r15 x.img.us ∗ ConLecheX86.Prove.F11.IbRoom r14 rb rt rl) ∗ (M ∗ frameL V S B x lim φ) ⊢
      ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ false ∗
        ConLecheX86.Prove.F11.IbRoom S rb rt rl ∗ emp ∗ ⌜p⌝ ∗ M := by
  subst h14 h15
  rw [frameL, ac_none]
  exact ins_pure_none hp _ _ _ _

/-- **The return on `some`**: the arena, the room at the NEW top, the list `L` and its pad `P`, the stack area
and the frame, are the post's memory with the `out` of `some`. -/
theorem post_join_some {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S)
    (h15 : r15 = B) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (rb rt' rl : BitVec 64) (L P M : SepProp) {p : Prop} (hp : p) :
    (X86WP.Heap.pointsToWords32 r15 x.img.us ∗ (ConLecheX86.Prove.F11.IbRoom r14 rb rt' rl ∗ L ∗ P)) ∗
        (M ∗ frameL V S B x lim φ) ⊢
      ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ false ∗
        ConLecheX86.Prove.F11.IbRoom S rb rt' rl ∗ emp ∗ (⌜p⌝ ∗ (L ∗ P)) ∗ M := by
  subst h14 h15
  rw [frameL, ac_some]
  exact ins_pure_some hp _ _ _ _ _

/-! ## The bridge -/

variable [XHost]

theorem stripPisKW_of_stripPisC {T : ConLecheX86.F2.Prove.F11.TierI} {d nd : Nat} (hnd : d ≤ nd) {e : Int64}
    (h : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets d e) :
    (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd).Meets 0 e := by
  refine ConLecheX86.F2.Prove.F11.StreamClosedK.meets_refine_res (meets_area h) ?_
  intro y t m R hargs hacc _
  obtain ⟨⟨h14, h15, ⟨hrdi, hrsi, hlive⟩, hrep, -, -, hneed, hroom⟩, -⟩ := hargs
  have hneed' : y.lo.toNat + nd ≤ t.noMem.regs.rsp.toBitVec.toNat := hneed
  obtain ⟨hka, hra, -, harea⟩ := hacc
  have hst : T.I.store y.σ = y.σ.store := T.store_eq y.σ
  refine ⟨(⟨y.σ, y.x.img, y.rb, y.rt, y.rl⟩, y.lo), frameL T.V y.S y.B y.x y.lim y.φ,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    exact pre_split h14 h15 y.x y.lim y.φ y.rb y.rt y.rl _
  ·
    refine ⟨⟨?_, ?_, hroom⟩, ?_⟩
    · show ConLecheX86.F2.Prove.F11.G0.ArenaR (T.I.store y.σ) y.x.img
      rw [hst]; exact ⟨hrep.1.wf2, hrep.1.arena⟩
    · show ((T.I.store y.σ).viewE? t.noMem.regs.rsi.toBitVec.toNat).isSome
      rw [hst, hrsi]; exact hlive
    · show y.lo.toNat + d ≤ t.noMem.regs.rsp.toBitVec.toNat
      omega
  ·
    refine ⟨⟨?_, ?_⟩, harea⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * y.x.img.us.length)
      rw [h15]; exact hka.1.2.1
    · show ConLecheX86.Prove.F11.IbRoomAcc t.noMem.regs.r14.toBitVec y.rt y.rl
      rw [h14]; exact hra
  ·
    intro s hr
    obtain ⟨r, hrun, hax, hdx⟩ := hr
    have hrun' : (@stripPis RState T.I y.a.n y.a.e) y.σ = .ok (r, y.σ) := by
      rw [← hrdi, ← hrsi]; exact hrun
    have hwf : (T.I.store y.σ).WF := by rw [hst]; exact hrep.1.wf
    have hl : ((T.I.store y.σ).viewE? y.a.e).isSome = true := by rw [hst]; exact hlive
    have hr0 : r = stripP (T.I.store y.σ) 7 y.a.n y.a.e := by
      have e := (@ConLecheX86.Prove.F11.G0.StripModel.stripPis_ok RState T.I y.σ hwf y.a.n y.a.e hl).symm.trans hrun'
      simp only [Except.ok.injEq, Prod.mk.injEq] at e
      exact e.1.symm
    simp only [withArea, ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC,
      ConLecheX86.F2.Prove.F11.G0.LCells]
    rw [sepExists_sepConj, sepExists_sepConj]
    refine sepExists_elim fun r' => ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine pure_elim fun hr' => ?_
    have hrr : r' = r := by
      have e := hr'.symm.trans hrun
      simp only [Except.ok.injEq, Prod.mk.injEq] at e
      exact e.1
    subst hrr
    cases r' with
    | none =>
      simp only [ConLecheX86.Prove.F11.G0.StripOut]
      exact entails_trans
        (post_join_none h14 h15 y.x y.lim y.φ y.rb y.rt y.rl _ (p := y.rt = y.rt) rfl)
        (Entails.sepExists_right none (Entails.sepExists_right y.σ
          (Entails.sepExists_right y.x (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt
            (SepProp.pure_intro ⟨⟨hrun', ⟨hax, trivial⟩, hrep,
              ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F11.StreamClosedK.kgeom_refl T.V y.x),
              hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, rfl⟩))))))
    | some p =>
      obtain ⟨tys, b⟩ := p
      have hbl : ConLecheX86.Prove.F7.LiveE y.σ.store b := by
        have := stripP_body_view hwf y.a.n hl hr0.symm
        rw [hst] at this; exact this
      obtain ⟨hlen, hds⟩ := stripP_doms hwf y.a.n hl hr0.symm
      rw [hst] at hds
      simp only [ConLecheX86.Prove.F11.G0.StripOut, ConLecheX86.Prove.F11.G0.IbOut]
      rw [pull_grow]
      refine pure_elim fun hgrow => ?_
      have hnw : (y.rt + BitVec.ofNat 64 (ConLecheX86.Prove.F11.round8 (4 * tys.length))).toNat
          = y.rt.toNat + ConLecheX86.Prove.F11.round8 (4 * tys.length) := by
        have h1 := hgrow.nowrap
        have h2 : y.rl.toNat < 2 ^ 64 := y.rl.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact entails_trans
        (post_join_some h14 h15 y.x y.lim y.φ y.rb
          (y.rt + BitVec.ofNat 64 (ConLecheX86.Prove.F11.round8 (4 * tys.length))) y.rl _ _ _
          (p := tys.length = y.a.n ∧ s.regs.rdx.toBitVec = y.rt ∧
            (y.rt + BitVec.ofNat 64 (ConLecheX86.Prove.F11.round8 (4 * tys.length))).toNat
              = y.rt.toNat + ConLecheX86.Prove.F11.round8 (4 * tys.length))
          ⟨hlen, hdx rfl, hnw⟩)
        (Entails.sepExists_right (some (tys, b)) (Entails.sepExists_right y.σ
          (Entails.sepExists_right y.x (Entails.sepExists_right y.φ
            (Entails.sepExists_right (y.rt + BitVec.ofNat 64 (ConLecheX86.Prove.F11.round8 (4 * tys.length)))
              (SepProp.pure_intro ⟨⟨hrun', ⟨hax, hbl, hds⟩, hrep,
                ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T
                  (ConLecheX86.F2.Prove.F11.StreamClosedK.kgeom_refl T.V y.x), hka, Store.Ext.refl _,
                Nat.le_refl _, fun _ _ _ => rfl, by omega, hgrow.toIbRoomOK⟩, rfl⟩))))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he

/-- **`ib_strip_pis` meets `PA.stripPisKW T nd`** at its text's placement, for every
tier and every stack need. -/
theorem stripPisKW_meets (T : ConLecheX86.F2.Prove.F11.TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) (nd : Nat) :
    (ConLecheX86.F2.Prove.F11.Iota.PA.stripPisKW T nd).Meets 0 (Kraken.Labels.label! "ib_strip_pis") :=
  stripPisKW_of_stripPisC (Nat.zero_le nd) (@ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_pis_meets _ RState T.I _ hk)

end ConLecheX86.F2.Compose.Bridge.B64K

/-! Axiom guards: every theorem of this file on the three standard axioms. -/

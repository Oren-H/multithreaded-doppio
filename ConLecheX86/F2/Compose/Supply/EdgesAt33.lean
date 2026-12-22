import ConLecheX86.F2.Compose.Bridge.StripPisI
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.StreamClosedK
import ConLecheX86.Prove.F11.Iota.RecOfMinors
import ConLecheX86.F2.Prove.F11.G0.Strip
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamClosedCode
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.Entry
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
import ConLecheX86.F2.Prove.Kept.FreshMeets
import ConLecheX86.F2.Prove.Kept.FreshStep
import ConLecheX86.F2.Prove.Kept.FreshUse
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.PmPut
import ConLecheX86.F2.Prove.Kept.PmPutWrite
import ConLecheX86.F2.Prove.Kept.PutLemmas
import ConLecheX86.F2.Prove.Kept.PutView
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.F2.Prove.Kept.ResWalkMeets
import ConLecheX86.F2.Prove.Kept.TypeGet
import ConLecheX86.F2.Prove.Kept.TypePutC
import ConLecheX86.F2.Prove.Kept.TypePutCJ
import ConLecheX86.F2.Prove.Kept.WcoreGet
import ConLecheX86.F2.Prove.Kept.WcorePut
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Kept.XPut
import ConLecheX86.F2.Prove.Kept.XPutC
import ConLecheX86.F2.Prove.Kept.XPutFind
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Compose.Bridge
open_if_ns ConLecheX86.F2.Compose.Bridge
open ConLecheX86.F2.Compose.Bridge.B64 (frameL pre_split b64_ac_none b64_ac_some b64_pull_grow)

namespace ConLecheX86.F2.Compose.Supply.EdgesAt33
open_if_ns ConLecheX86.Compose ConLecheX86.Compose.Supply

/-! ## The model: the domains and the body of `stripLams` are live, and there are `n` domains -/

/-- **`stripLams`'s answer** on a well-formed store from a live node: on `some (ds, b)` the body and every domain
are live nodes and there are `n` domains. -/
theorem stripLams_facts {T : ConLecheX86.F2.Prove.F11.TierI} {σ σ' : RState} (hwf : (T.I.store σ).WF) {n : Nat} {e : Handle}
    (hl : LiveE (T.I.store σ) e) {r : Option (List Handle × Handle)}
    (hrun : (@stripLams RState T.I n e) σ = .ok (r, σ')) :
    ∀ ds b, r = some (ds, b) →
      LiveE (T.I.store σ) b ∧ (∀ d ∈ ds, LiveE (T.I.store σ) d) ∧ ds.length = n := by
  intro ds b hr
  rw [@G0.StripModel.stripLams_ok RState T.I σ hwf n e hl] at hrun
  have hq : G0.StripModel.stripP (T.I.store σ) 6 n e = some (ds, b) := by
    have e1 := hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at e1
    rw [e1.1, hr]
  obtain ⟨hlen, hds⟩ := Iota.RecOfMinors.stripP_facts hwf 6 n hq
  exact ⟨G0.StripModel.stripP_body_view hwf n hl hq, hds, hlen⟩

/-! ## The returns -/

/-- **The return on `none`**: the arena and the room as it was, the stack area and the frame, are the ibC post's
memory with the `out` of `none` (the region `[rt, rt)`, empty). -/
theorem post_join_noneL {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (rb rt rl : BitVec 64) (M : SepProp) :
    (X86WP.Heap.pointsToWords32 r15 x.img.us ∗ IbRoom r14 rb rt rl) ∗ (M ∗ frameL V S B x lim φ) ⊢
      ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ false ∗ IbRoom S rb rt rl ∗ emp ∗
        memRegion rt (rt.toNat - rt.toNat) ∗ M := by
  rw [Nat.sub_self, memRegion_zero, emp_sepConj]
  subst h14 h15
  rw [frameL, b64_ac_none]
  exact entails_refl _

/-- **The return on `some`**: the arena, the room at the NEW top, the list `L` and its pad `P`, the stack area
and the frame, are the ibC post's memory with any `out` `Q` that `L ∗ P` entails. -/
theorem post_join_someQ {V : ConLecheX86.F2.Prove.F7.KView} {S B r14 r15 : BitVec 64} (h14 : r14 = S) (h15 : r15 = B) (x : ConLecheX86.F2.Prove.F7.KImg V)
    (lim : BitVec 64) (φ : Nat) (rb rt' rl : BitVec 64) (L P Q M : SepProp) (hq : L ∗ P ⊢ Q) :
    (X86WP.Heap.pointsToWords32 r15 x.img.us ∗ (IbRoom r14 rb rt' rl ∗ L ∗ P)) ∗ (M ∗ frameL V S B x lim φ) ⊢
      ConLecheX86.F2.Prove.F7.KCells V S B x ∗ ConLecheX86.Prove.F7.KnotWords S lim φ false ∗ IbRoom S rb rt' rl ∗ emp ∗ Q ∗ M := by
  subst h14 h15
  rw [frameL, b64_ac_some]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left hq))))

/-- **The `out` of `some`**: the list at the old top `rt` and its pad are `RoomWith` over `[rt, rt')` with the
list at `rdx = rt`, when `rt' = rt + round8 (4 |ds|)` as a number. -/
theorem out_some {rt rt' r : BitVec 64} {ds : List Handle} {n : Nat} (hr : r = rt) (hlen : ds.length = n)
    (hnw : rt'.toNat = rt.toNat + round8 (4 * ds.length)) :
    IbList rt (G0.cells32 ds) ∗
        memRegion (rt + BitVec.ofNat 64 (4 * ds.length)) (round8 (4 * ds.length) - 4 * ds.length) ⊢
      ⌜ds.length = n⌝ ∗ RoomWith rt rt' r (4 * ds.length) (IbList r (ds.map (BitVec.ofNat 32))) := by
  subst hr
  have h8 : 4 * ds.length ≤ round8 (4 * ds.length) := by unfold round8; omega
  refine entails_trans ?_ (SepProp.pure_intro hlen)
  unfold RoomWith
  refine entails_trans ?_ (SepProp.pure_intro ⟨Nat.le_refl _, by omega⟩)
  rw [Nat.sub_self, memRegion_zero, emp_sepConj,
    show rt'.toNat - (r.toNat + 4 * ds.length) = round8 (4 * ds.length) - 4 * ds.length by omega]
  exact entails_refl _

/-! ## The bridge -/

variable [XHost]

theorem stripLamsIC_of_stripLamsC {T : ConLecheX86.F2.Prove.F11.TierI} {d nd : Nat} (hnd : d ≤ nd) {e : Int64}
    (h : (@ConLecheX86.F2.Prove.F11.G0.stripLamsC _ RState T.I).Meets d e) :
    (ConLecheX86.F2.Prove.F11.G4.stripLamsIC T nd).Meets 0 e := by
  refine ConLecheX86.F2.Prove.F11.StreamClosedK.meets_refine_res (meets_area h) ?_
  intro y t m R hargs hacc _
  obtain ⟨h14, h15, ⟨hrdi, hrsi, hlive⟩, hrep, -, -, hneed, hroom⟩ := hargs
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
      rw [h15]; exact RdOK.of_wr hka.1.2.1
    · show IbRoomAcc t.noMem.regs.r14.toBitVec y.rt y.rl
      rw [h14]; exact hra
  ·
    intro s hr
    obtain ⟨r, hrun, hax, hdx⟩ := hr
    have hrun' : (@stripLams RState T.I y.a.n y.a.e) y.σ = .ok (r, y.σ) := by
      rw [← hrdi, ← hrsi]; exact hrun
    have hwf : (T.I.store y.σ).WF := by rw [hst]; exact hrep.1.wf
    have hl : LiveE (T.I.store y.σ) y.a.e := by rw [hst]; exact hlive
    simp only [withArea, ConLecheX86.F2.Prove.F11.G0.stripLamsC, ConLecheX86.F2.Prove.F11.G0.stripListC, ConLecheX86.F2.Prove.F11.G0.LCells]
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
      simp only [G0.StripOut]
      exact entails_trans
        (post_join_noneL h14 h15 y.x y.lim y.φ y.rb y.rt y.rl _)
        (Entails.sepExists_right none (Entails.sepExists_right y.σ
          (Entails.sepExists_right y.x (Entails.sepExists_right y.φ (Entails.sepExists_right y.rt
            (SepProp.pure_intro ⟨hrun', hax, hrep,
              ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F11.StreamClosedK.kgeom_refl T.V y.x), hka, Store.Ext.refl _,
              Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩))))))
    | some p =>
      obtain ⟨tys, b⟩ := p
      obtain ⟨hbl, hds, hlen⟩ := stripLams_facts (T := T) hwf hl hrun' tys b rfl
      rw [hst] at hbl hds
      simp only [G0.StripOut, G0.IbOut]
      rw [b64_pull_grow]
      refine pure_elim fun hgrow => ?_
      have hnw : (y.rt + BitVec.ofNat 64 (round8 (4 * tys.length))).toNat
          = y.rt.toNat + round8 (4 * tys.length) := by
        have h1 := hgrow.nowrap
        have h2 : y.rl.toNat < 2 ^ 64 := y.rl.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact entails_trans
        (post_join_someQ h14 h15 y.x y.lim y.φ y.rb
          (y.rt + BitVec.ofNat 64 (round8 (4 * tys.length))) y.rl _ _ _ _
          (out_some (hdx rfl) hlen hnw))
        (Entails.sepExists_right (some (tys, b)) (Entails.sepExists_right y.σ
          (Entails.sepExists_right y.x (Entails.sepExists_right y.φ
            (Entails.sepExists_right (y.rt + BitVec.ofNat 64 (round8 (4 * tys.length)))
              (SepProp.pure_intro ⟨hrun', ⟨hax, hbl, hds⟩, hrep,
                ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F11.StreamClosedK.kgeom_refl T.V y.x), hka, Store.Ext.refl _,
                Nat.le_refl _, fun _ _ _ => rfl, by omega, hgrow.toIbRoomOK⟩))))))
  ·
    intro _ _; trivial
  ·
    intro _ _ he; exact he

/-- **The edge `ib_class_rule_check` → `ib_strip_lams`**: the callee's own theorem at the tier's context, through
B115. The callee's placement is the plain infix premise; `ib_strip_lams` is an entry of the one strip file, whose
placement is `fn.ib_strip_pis`'s (as `G0.Strip.ib_strip_lams_meets` takes it). -/
theorem stripLamsIC_meets {T : ConLecheX86.F2.Prove.F11.TierI} {k : Nat} (nd : Nat)
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_strip_pis k) :
    (ConLecheX86.F2.Prove.F11.G4.stripLamsIC T nd).Meets 0 (Kraken.Labels.label! "ib_strip_lams") :=
  letI : IndCtx RState := T.I
  stripLamsIC_of_stripLamsC (Nat.zero_le nd) (ConLecheX86.F2.Prove.F11.G0.Strip.ib_strip_lams_meets RState hk)

end ConLecheX86.F2.Compose.Supply.EdgesAt33

-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.G4.Part144.CbcEntryModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.SlotLive259
open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open_if_ns ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.SlotLive259
open_if_ns ConLecheX86.Prove.F11.SlotLive259

set_option autoImplicit false

/-! ## The minors' names, at any state with a law -/

section Generic

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- **One prefix binder read**: if it read a MINOR, that minor's constructor name decodes at the state the read
ended in. (The store facts of the same read are `classReadSlot_ok_w90`'s; only the minor claim is new.) -/
theorem classReadSlot_minor (p : Ind.BlockShape) (fe : EnvV) (np : Nat) (motPos : List Nat) (d : Nat)
    (dom : Handle) (domP : Expr) (hm : ∀ m ∈ motPos, np + m < 2 ^ 29) {s₀ s' : σ} {r : Option Ind.ClassSlot} (hok : StateOK s₀)
    (hd : Store.decodeE (IndCtx.store s₀) dom = some domP)
    (hrun : Ind.classReadSlotF2 p fe np motPos d dom s₀ = .ok (r, s')) :
    ∀ c cn ihs, r = some (.minor c cn ihs) → (Store.decodeN (IndCtx.store s') cn).isSome := by
  simp only [Ind.classReadSlotF2] at hrun
  obtain ⟨rr, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, hrr⟩ := piResult_run_cr' hok hd h1
  obtain ⟨t, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h3
  by_cases htg : (tagE_cr' v == ETag.sort) = true
  ·
    rw [ite_eq_left htg] at h4
    obtain ⟨⟨bs, e⟩, s₃, h5, h6⟩ := AM.bind_ok h4
    obtain ⟨rfl, hbs, -⟩ := piBinders_run_cr' _ hok hd h5
    obtain ⟨-, hl2⟩ := denoteEList_getLast?_cr' hbs
    dsimp only at h6
    cases hl : bs.getLast? with
    | none =>
      rw [hl] at h6
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h6
      intro c cn ihs hk; exact nomatch hk
    | some mdom =>
    rw [hl] at h6
    obtain ⟨mdomP, -, hmd⟩ := hl2 mdom hl
    dsimp only at h6
    obtain ⟨hdh, s₄, h7, h8⟩ := AM.bind_ok h6
    obtain ⟨rfl, hhd⟩ := getAppFn_run_cr' hok hmd h7
    obtain ⟨t2, s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨rfl, v2, hv2, rfl⟩ := tagOf_run_cr' h9
    by_cases htc : (tagE_cr' v2 == ETag.const) = true
    · rw [ite_eq_left htc] at h10
      obtain ⟨cn0, us, rfl⟩ : ∃ a b, v2 = .const a b := by cases v2 <;> simp_all [tagE_cr']
      obtain ⟨o, s₆, h11, h12⟩ := AM.bind_ok h10
      obtain ⟨rfl, ho⟩ := viewConst_run_cr' h11
      rw [ho cn0 us hv2] at h12
      dsimp only at h12
      obtain ⟨args, s₇, h13, h14⟩ := AM.bind_ok h12
      obtain ⟨rfl, hargs⟩ := getAppArgs_run_cr' hok hmd h13
      obtain ⟨k, s₈, h15, h16⟩ := AM.bind_ok h14
      obtain rfl := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.classNPcOf_st_w90 h15
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h16
      intro c cn ihs hk
      simp at hk
    · rw [ite_eq_right htc] at h10
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h10
      intro c cn ihs hk; exact nomatch hk
  ·
    rw [ite_eq_right htg] at h4
    obtain ⟨-, hro⟩ := classReadMinor_aux_cr'F2 np motPos d dom domP hm hok hd h4
    intro c cn ihs hk
    subst hk
    obtain ⟨b, -, hb⟩ := hro
    simp only [dSlot, Option.map_eq_some_iff] at hb
    obtain ⟨n, hn, -⟩ := hb
    rw [hn]; rfl

/-- **The prefix binders read**: every minor of the list read has a constructor name that decodes at the state the
read ended in. -/
theorem classReadSlots_minor (p : Ind.BlockShape) (fe : EnvV) (np : Nat) :
    ∀ (n : Nat) (motPos : List Nat) (d : Nat) (e : Handle) (eP : Expr) (s₀ s' : σ)
      (r : Option (List Ind.ClassSlot)), (∀ m ∈ motPos, np + m < 2 ^ 29) → np ≤ d → StateOK s₀ → Store.decodeE (IndCtx.store s₀) e = some eP →
      Ind.classReadSlotsF2 p fe np n motPos d e s₀ = .ok (r, s') →
      ∀ slots, r = some slots → MinorsOK (IndCtx.store s') slots := by
  intro n
  induction n with
  | zero =>
    intro motPos d e eP s₀ s' r _ _ hok _ hrun
    simp only [Ind.classReadSlotsF2] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    intro slots hs
    simp only [Option.some.injEq] at hs
    subst hs
    intro c cn ihs hm; exact absurd hm (List.not_mem_nil)
  | succ n ih =>
    intro motPos d e eP s₀ s' r hmp hnd hok hd hrun
    simp only [Ind.classReadSlotsF2] at hrun
    obtain ⟨t, s₁, h0, h1⟩ := AM.bind_ok hrun
    obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_cr' h0
    by_cases htg : (tagE_cr' v == ETag.forallE) = true
    · rw [ite_eq_left htg] at h1
      obtain ⟨dom, body, rfl⟩ : ∃ a b, v = .forallE a b := by cases v <;> simp_all [tagE_cr']
      obtain ⟨o, s₂, h2, h3⟩ := AM.bind_ok h1
      obtain ⟨rfl, ho⟩ := viewBind_run_cr' h2
      rw [ho dom body hv] at h3
      obtain ⟨domP, bodyP, rfl, hdd, hbd⟩ := denote_forallE_inv_cr' hok.wf hv hd
      dsimp only at h3
      obtain ⟨os, s₃, h4, h5⟩ := AM.bind_ok h3
      obtain ⟨p4, -⟩ :=
        ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.classReadSlot_ok_w90 p fe np motPos d dom domP hmp hok hdd h4
      have hos := ConLecheX86.F2.Prove.F11.SlotLive259.classReadSlot_minor p fe np motPos d dom domP hmp hok hdd h4
      cases os with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h5
        intro slots hs; exact nomatch hs
      | some slot =>
      dsimp only at h5
      obtain ⟨fv, s₄, h6, h7⟩ := AM.bind_ok h5
      have hd29 := (internFVarE_invF2 h6).1
      obtain ⟨p6, hfv⟩ := internFVarE_run_cr'F2 p4.p.ok (decodeE_ext p4.p.ext hdd) h6
      obtain ⟨b2, s₅, h8, h9⟩ := AM.bind_ok h7
      have hb3 : Store.decodeE (IndCtx.store s₄) body = some bodyP :=
        decodeE_ext (p4.p.ext.trans p6.p.ext) hbd
      obtain ⟨p8, hb2⟩ := instantiate1Fast_run_cr'F2 p6.p.ok hb3 hfv h8
      obtain ⟨o2, s₆, h10, h11⟩ := AM.bind_ok h9
      have ho2 := ih _ (d + 1) b2 _ _ _ _ (by
        cases slot with
        | motive k => exact ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.motPos_low_w90 hmp hnd hd29
        | minor c n ihs => exact hmp) (by omega) p8.p.ok hb2 h10
      obtain ⟨p10, -⟩ := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.classReadSlots_ok_w90 p fe np n _ (d + 1) b2
        _ _ _ _ (by
        cases slot with
        | motive k => exact ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.motPos_low_w90 hmp hnd hd29
        | minor c n ihs => exact hmp) (by omega) p8.p.ok hb2 h10
      cases o2 with
      | none =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
        intro slots hs; exact nomatch hs
      | some rest =>
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h11
      intro slots hs
      simp only [Option.some.injEq] at hs
      subst hs
      have hrest := ho2 rest rfl
      intro c cn ihs hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact decodeN_isSome_ext (p6.p.ext.trans (p8.p.ext.trans p10.p.ext))
          (hos c cn ihs (by rw [hm]))
      · exact hrest c cn ihs hm
    · rw [ite_eq_right htg] at h1
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h1
      intro slots hs; exact nomatch hs

theorem classRead_minor (p : Ind.BlockShape) (fe : EnvV) (nP : Nat) (recs : List Ind.RecShape)
    {s₀ s' : σ} {rd : Ind.ClassRead} (hok : StateOK s₀)
    (hty : ∀ rc ∈ recs, (Store.decodeE (IndCtx.store s₀) rc.cvR.type).isSome)
    (hrun : Ind.classReadF2 p fe nP recs s₀ = .ok (some rd, s')) :
    MinorsOK (IndCtx.store s') rd.slots := by
  simp only [Ind.classReadF2] at hrun
  cases recs with
  | nil =>
    obtain ⟨h, -⟩ := AM.pure_ok hrun
    exact nomatch h
  | cons rc0 rest =>
  obtain ⟨ty0, hty0⟩ := Option.isSome_iff_exists.mp (hty rc0 List.mem_cons_self)
  dsimp only at hrun
  obtain ⟨o, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨p1, ho⟩ := openPisAtFvarsF_run_cr'F2 hok hty0 h1
  cases o with
  | none =>
    obtain ⟨h, -⟩ := AM.pure_ok h2
    exact nomatch h
  | some q =>
  obtain ⟨fvs, body⟩ := q
  obtain ⟨fvsP, bodyP, -, -, hbody⟩ := denoteOpen_some_inv_cr' ho
  dsimp only at h2
  obtain ⟨os, s₂, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨p3, -⟩ := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.classReadSlots_ok_w90 p fe nP (rc0.rP - nP) [] nP
    body bodyP _ _ _ (fun _ h => nomatch h) (Nat.le_refl _) p1.p.ok hbody h3
  have hos := ConLecheX86.F2.Prove.F11.SlotLive259.classReadSlots_minor p fe nP (rc0.rP - nP) [] nP body bodyP
    _ _ _ (fun _ h => nomatch h) (Nat.le_refl _) p1.p.ok hbody h3
  cases os with
  | none =>
    obtain ⟨h, -⟩ := AM.pure_ok h4
    exact nomatch h
  | some slots =>
  dsimp only at h4
  obtain ⟨o2, s₃, h5, h6⟩ := AM.bind_ok h4
  have hty' : ∀ rc ∈ rc0 :: rest, (Store.decodeE (IndCtx.store s₂) rc.cvR.type).isSome := by
    intro rc hrc
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hty rc hrc)
    rw [decodeE_ext (p1.p.ext.trans p3.p.ext) hy]; rfl
  have p5 := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.classReadRecCls_step_w90 nP _ (rc0 :: rest) _ _ _
    p3.p.ok hty' h5
  cases o2 with
  | none =>
    obtain ⟨h, -⟩ := AM.pure_ok h6
    exact nomatch h
  | some cs =>
    obtain ⟨h, rfl⟩ := AM.pure_ok h6
    simp only [Option.some.injEq] at h
    subst h
    exact MinorsOK.ext p5.p.ext (hos slots rfl)

end Generic

/-! ## At a tier: every slot is `SlotLive` -/

/-- **Every slot the pre-pass reads is `SlotLive` at the state it ends in**: the motives' arm is `classRead_keyLive_w90`, the minors' arm is `classRead_minor` above.
The two hypotheses are the ones the pass has at its exit: the store is well formed, and every recursor's type is a
live node (the first conjunct of `RcLive`, which `Drv.TailStore` carries). -/
theorem classRead_slotLive_part259 (T : TierI) {p : Ind.BlockShape} {fe : EnvV} {nP : Nat}
    {recs : List Ind.RecShape} {σ σa : RState} {rd : Ind.ClassRead}
    (hwf : σ.store.WF) (hctx : σ.store.ctx = []) (hty : ∀ rc ∈ recs, LiveE σ.store rc.cvR.type)
    (hrun : @Ind.classReadF2 RState T.I p fe nP recs σ = .ok (some rd, σa)) :
    ∀ sl ∈ rd.slots, Dgen.SlotLive σa.store sl := by
  letI : IndCtx RState := T.I
  letI : IndLaw RState := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.emptyLaw_w90 T
  have hok : StateOK σ := ⟨by rw [T.store_eq]; exact hwf, by rw [T.store_eq]; exact hctx⟩
  have hty' : ∀ rc ∈ recs, (Store.decodeE (IndCtx.store σ) rc.cvR.type).isSome := by
    intro rc hrc
    rw [T.store_eq]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
      (show (σ.store.viewE? rc.cvR.type).isSome = true from hty rc hrc)
    exact ConLecheX86.Link.decodeE_isSome_of_view hwf hw
  have hmin := ConLecheX86.F2.Prove.F11.SlotLive259.classRead_minor p fe nP recs hok hty' hrun
  rw [T.store_eq] at hmin
  have hkey := ConLecheX86.F2.Prove.F11.G4.Part144.EntryModel.classRead_keyLive_w90 T hwf hctx hty hrun
  intro sl hsl
  cases sl with
  | motive k =>
    have hk : k ∈ Ind.ClassRead.classes rd.slots := by
      unfold Ind.ClassRead.classes
      exact List.mem_filterMap.mpr ⟨.motive k, hsl, rfl⟩
    exact hkey k hk
  | minor c cn ihs => exact hmin c cn ihs hsl

end ConLecheX86.F2.Prove.F11.SlotLive259

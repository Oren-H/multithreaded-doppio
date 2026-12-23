import ConLecheX86.F2.Prove.F11.Blk.ReadBlockTailDefs2
import ConLecheX86.F2.Prove.F11.Blk.ReadBlockModel2
import ConLecheX86.Prove.F11.DgenMajors
import ConLecheX86.Prove.F11.Drv.PassRec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack LiveE)
open ConLecheX86.Link.Ind.Facts
open ConLecheX86.Prove.F11 (TierI IArgs)

namespace ConLecheX86.F2.Prove.F11.Blk.RbTail
open_if_ns ConLecheX86.Prove.F11.Blk.RbTail ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11 ConLecheX86.Prove

set_option linter.unusedSectionVars false

open ConLecheX86.F2.Prove.F11.Blk.RbCut (cvTs recs names CountsOK)

/-! ## The loop's steps read only -/

section Keep

variable {σ : Type} [IndCtx σ]

/-- A run that succeeds keeps the state. -/
def NxKeeps {α : Type} (x : AM σ α) : Prop := ∀ s a s', x s = .ok (a, s') → s' = s

omit [IndCtx σ] in
theorem nxk_pure {α : Type} (a : α) : NxKeeps (pure a : AM σ α) :=
  fun _ _ _ hr => (RbCut.RbmAux.pure_ok hr).2

theorem nxk_fail {α : Type} (e : Ind.CheckError) : NxKeeps (fail e : AM σ α) :=
  fun _ _ _ hr => (ExprOpsAux.fail_ok hr).elim

omit [IndCtx σ] in
theorem nxk_bind {α β : Type} {x : AM σ α} {f : α → AM σ β} (hx : NxKeeps x) (hf : ∀ a, NxKeeps (f a)) :
    NxKeeps (x >>= f) := by
  intro s b s' hr
  obtain ⟨a, s₁, h1, h2⟩ := RbCut.RbmAux.bind_ok hr
  exact (hf a s₁ b s' h2).trans (hx s a s₁ h1)

theorem nxk_tagOf (h : Handle) : NxKeeps (Ind.tagOf h : AM σ ETag) :=
  fun _ _ _ hr => (ExprOpsAux.tagOf_ok hr).1

theorem nxk_view (h : Handle) : NxKeeps (Ind.view h : AM σ NodeE) :=
  fun _ _ _ hr => (ExprOpsAux.view_ok hr).1

theorem nxk_viewBind (h : Handle) : NxKeeps (viewBind h : AM σ (Option (Handle × Handle))) := by
  intro s b s' hr
  rw [ExprOpsAux.viewBind_apply] at hr
  cases hr
  rfl

theorem nxk_viewApp (h : Handle) : NxKeeps (viewApp h : AM σ (Option (Handle × Handle))) := by
  intro s b s' hr
  rw [ExprOpsAux.viewApp_apply] at hr
  cases hr
  rfl

theorem nxk_viewConst (h : Handle) : NxKeeps (viewConst h : AM σ (Option (Handle × Handle))) := by
  intro s b s' hr
  have e : (viewConst h : AM σ (Option (Handle × Handle))) s =
      .ok (match (IndCtx.store s).viewE? h with | some (.const n us) => some (n, us) | _ => none, s) := by
    show (match (IndCtx.store s).viewE? h with
      | some (.const n us) => pure (some (n, us)) | _ => pure none : AM σ _) s = _
    generalize (IndCtx.store s).viewE? h = o
    rcases o with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
  rw [e] at hr
  cases hr
  rfl

theorem nxk_addWord (a b : Nat) : NxKeeps (Ind.addWord a b : AM σ Nat) := by
  unfold Ind.addWord
  split
  · exact nxk_fail _
  · exact nxk_pure _

theorem nxk_getAppFn : ∀ (fuel : Nat) (h : Handle), NxKeeps (getAppFn fuel h : AM σ Handle)
  | 0, _ => nxk_fail _
  | fuel + 1, h => by
    rw [RbCut.RbmAux.getAppFn_succ']
    refine nxk_bind (nxk_tagOf h) (fun t => ?_)
    split
    · refine nxk_bind (nxk_viewApp h) (fun o => ?_)
      split
      · exact nxk_fail _
      · exact nxk_getAppFn fuel _
    · exact nxk_pure _

theorem nxk_stripPis : ∀ (k : Nat) (h : Handle), NxKeeps (stripPis k h : AM σ (Option (List Handle × Handle)))
  | 0, _ => nxk_pure _
  | k + 1, h => by
    rw [RbCut.RbmAux.stripPis_succ']
    refine nxk_bind (nxk_tagOf h) (fun t => ?_)
    split
    · refine nxk_bind (nxk_viewBind h) (fun o => ?_)
      split
      · exact nxk_fail _
      · refine nxk_bind (nxk_stripPis k _) (fun r => ?_)
        split
        · exact nxk_pure _
        · exact nxk_pure _
    · exact nxk_pure _

theorem nxk_piBinders : ∀ (fuel : Nat) (h : Handle), NxKeeps (piBinders fuel h : AM σ (List Handle × Handle))
  | 0, _ => by
    simp only [piBinders]
    exact nxk_fail _
  | fuel + 1, h => by
    simp only [piBinders]
    refine nxk_bind (nxk_tagOf h) (fun t => ?_)
    split
    · refine nxk_bind (nxk_viewBind h) (fun o => ?_)
      split
      · exact nxk_fail _
      · refine nxk_bind (nxk_piBinders fuel _) (fun r => ?_)
        obtain ⟨bs, e⟩ := r
        exact nxk_pure _
    · exact nxk_pure _

theorem nxk_findM {α : Type} {p : α → AM σ Bool} (hp : ∀ a, NxKeeps (p a)) :
    ∀ l : List α, NxKeeps (l.findM? p)
  | [] => nxk_pure _
  | a :: as => by
    simp only [List.findM?]
    refine nxk_bind (hp a) (fun b => ?_)
    cases b
    · exact nxk_findM hp as
    · exact nxk_pure _

omit [IndCtx σ] in
/-- `findM?`'s hit is an element of the list whose test answered `true`, at the state the search started. -/
theorem nx_findM_found {α : Type} {p : α → AM σ Bool} (hp : ∀ a, NxKeeps (p a)) :
    ∀ (l : List α) {s s' : σ} {x : α}, (l.findM? p) s = .ok (some x, s') → x ∈ l ∧ (p x) s = .ok (true, s)
  | [], s, s', x, hr => by
    have e : (([] : List α).findM? p) s = .ok (none, s) := rfl
    rw [e] at hr
    cases hr
  | a :: as, s, s', x, hr => by
    simp only [List.findM?] at hr
    obtain ⟨b, s₁, h1, h2⟩ := RbCut.RbmAux.bind_ok hr
    have hs : s₁ = s := hp a s b s₁ h1
    rw [hs] at h1 h2
    cases b
    · obtain ⟨hm, hpx⟩ := nx_findM_found hp as h2
      exact ⟨List.mem_cons_of_mem _ hm, hpx⟩
    · obtain ⟨he, -⟩ := RbCut.RbmAux.pure_ok h2
      cases he
      exact ⟨List.mem_cons_self, h1⟩

theorem nxk_recTargetOf (names : List Handle) (mI : Nat) (ty : Handle) :
    NxKeeps (recTargetOf names mI ty : AM σ Nat) := by
  rw [RbCut.RbmAux.recTargetOf_eq']
  refine nxk_bind (nxk_stripPis mI ty) (fun r => ?_)
  split
  · exact nxk_pure _
  · refine nxk_bind (nxk_tagOf _) (fun t => ?_)
    split
    · refine nxk_bind (nxk_viewBind _) (fun o => ?_)
      split
      · exact nxk_fail _
      · refine nxk_bind (nxk_getAppFn _ _) (fun hd => ?_)
        refine nxk_bind (nxk_tagOf _) (fun t2 => ?_)
        split
        · refine nxk_bind (nxk_viewConst _) (fun o2 => ?_)
          split
          · exact nxk_fail _
          · split
            · exact nxk_pure _
            · exact nxk_pure _
        · exact nxk_pure _
    · exact nxk_pure _

/-- `recTargetOf` answers `names.length` when `stripPis mI` fails: any other answer means the strip succeeded. -/
theorem nx_rto_strip {names : List Handle} {mI : Nat} {ty : Handle} {s s' : σ} {r : Nat}
    (h : (recTargetOf names mI ty : AM σ Nat) s = .ok (r, s')) (hne : r ≠ names.length) :
    ∃ q, (stripPis mI ty : AM σ (Option (List Handle × Handle))) s = .ok (some q, s) := by
  rw [RbCut.RbmAux.recTargetOf_eq'] at h
  obtain ⟨r₀, s₁, h1, h2⟩ := RbCut.RbmAux.bind_ok h
  have hs : s₁ = s := nxk_stripPis mI ty s r₀ s₁ h1
  rw [hs] at h1 h2
  rcases r₀ with _ | q
  · exact absurd (RbCut.RbmAux.pure_ok h2).1 hne
  · exact ⟨q, h1⟩

theorem nxk_blockCounts (nPd k nC nR : Nat) (cvT : CValH) (r : Option (Nat × Nat)) :
    NxKeeps (blockCounts nPd k nC nR cvT r : AM σ (Except Ind.CheckError (Nat × Nat))) := by
  unfold blockCounts
  refine nxk_bind (nxk_piBinders _ _) (fun bsr => ?_)
  obtain ⟨bs, res⟩ := bsr
  refine nxk_bind (nxk_view _) (fun v => ?_)
  split
  · try dsimp only
    split
    · exact nxk_pure _
    · exact nxk_pure _
  · split
    · exact nxk_pure _
    · refine nxk_bind (nxk_addWord _ _) (fun ck => ?_)
      split
      · exact nxk_pure _
      · split
        · exact nxk_pure _
        · split
          · refine nxk_bind (nxk_addWord _ _) (fun _ => nxk_bind (nxk_addWord _ _) (fun _ => ?_))
            split
            · exact nxk_pure _
            · exact nxk_pure _
          · exact nxk_pure _

end Keep

/-! ## The loop: every count has room -/

section Loop

variable {σ : Type} [IndCtx σ]

/-- **Every count of `blockMemberCounts` has room** (`∃ D, n ≤ D ∧ 3 D < 2^32`), at a well-formed state where
every recursor's type is live, for the members `m, m+1, ...` below `names.length`. -/
theorem bmc_room {nPd k nC : Nat} {names : List Handle} {rs : List (CValH × Nat × Nat × Bool × List RecRuleH)}
    {s : σ} (hwf : (IndCtx.store s).WF) (hrl : ∀ q ∈ rs, LiveE (IndCtx.store s) q.1.type) :
    ∀ (ts : List CValH) (m : Nat), m + ts.length ≤ names.length → ∀ (ns : List Nat) (s' : σ),
      (blockMemberCounts nPd k nC names rs m ts : AM σ (Except Ind.CheckError (List Nat))) s = .ok (.ok ns, s') →
      ∀ n ∈ ns, ∃ D, n ≤ D ∧ 3 * D < 2 ^ 32
  | [], m, _, ns, s', h => by
    simp only [blockMemberCounts] at h
    obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
    cases h1
    intro n hn
    cases hn
  | cvT :: ts, m, hm, ns, s', h => by
    have hkp : ∀ x : (CValH × Nat × Nat × Bool × List RecRuleH),
        NxKeeps ((recTargetOf names x.2.1 x.1.type : AM σ Nat) >>= fun t => (pure (t == m) : AM σ Bool)) :=
      fun x => nxk_bind (nxk_recTargetOf _ _ _) (fun _ => nxk_pure _)
    simp only [blockMemberCounts] at h
    obtain ⟨q, s1, hq, h⟩ := RbCut.RbmAux.bind_ok h
    have hs1 : s1 = s := nxk_findM hkp rs s q s1 hq
    rw [hs1] at h hq
    obtain ⟨rc, s2, hrc, h⟩ := RbCut.RbmAux.bind_ok h
    have hs2 : s2 = s := nxk_blockCounts _ _ _ _ _ _ s rc s2 hrc
    rw [hs2] at h
    cases rc with
    | error e =>
      obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
      cases h1
    | ok c =>
      obtain ⟨c1, c2⟩ := c
      obtain ⟨rr, s3, hrec, h⟩ := RbCut.RbmAux.bind_ok h
      cases rr with
      | error e =>
        obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
        cases h1
      | ok ns' =>
        obtain ⟨h1, -⟩ := RbCut.RbmAux.pure_ok h
        cases h1
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hn'
        · refine Dgen.blockCounts_room hwf ?_ hrc
          intro mI rP hr
          cases q with
          | none => cases hr
          | some x =>
            cases hr
            obtain ⟨hx, hpx⟩ := nx_findM_found hkp rs hq
            obtain ⟨t, s4, ht, hk⟩ := RbCut.RbmAux.bind_ok hpx
            obtain ⟨hb, -⟩ := RbCut.RbmAux.pure_ok hk
            have htm : t = m := by simpa using hb.symm
            have hlt : t ≠ names.length := by
              simp only [List.length_cons] at hm
              omega
            obtain ⟨q', hsp⟩ := nx_rto_strip ht hlt
            exact Dgen.nIdx_room_of_stripPis hwf (hrl x hx) hsp
        · exact bmc_room hwf hrl ts (m + 1) (by simp only [List.length_cons] at hm; omega) ns' s3 hrec n hn'

end Loop

/-! ## At `ib_read_block`: the counts `CountsOK` names, and the shape's members -/

section Shape

variable [XHost]

omit [XHost] in
/-- **The counts `ib_member_counts` answered have room**, from the entry's facts: the store well formed (the
entry's `KRep`), the block decoded (`BlockAt`) and its handles live (`RbLive`). -/
theorem counts_room {T : TierI} {a : IArgs T RbA} {ns : List Nat} (hwf : a.σ.store.WF)
    (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block) (hlive : RbLive a.σ.store a.a)
    (hc : CountsOK T a ns) : ∀ n ∈ ns, ∃ D, n ≤ D ∧ 3 * D < 2 ^ 32 := by
  letI : IndCtx RState := T.I
  have hwfI : (@IndCtx.store RState T.I a.σ).WF := by rw [T.store_eq]; exact hwf
  have hrl : ∀ q ∈ recs a, LiveE (@IndCtx.store RState T.I a.σ) q.1.type := by
    intro q hq
    obtain ⟨d, hd, hcv, -⟩ := RbCut.mem_rec hblk hq
    rw [T.store_eq]
    exact hcv ▸ (hlive.cv d hd).1.2
  have hlen : 0 + (cvTs a).length ≤ (names a).length := by simp [RbCut.names]
  exact bmc_room hwfI hrl (cvTs a) 0 hlen ns a.σ hc

/-- **`ShNIdxRoom` of the shape `ib_read_block` answers**, whose members are `membersOf T a ns groups` (the
model's `readBlockShape` builds them from the counts `ns` and the groups). -/
theorem shNIdxRoom_of_counts {T : TierI} {a : IArgs T RbA} {ns : List Nat} {groups : List (List (CValH × Nat))}
    {p : BlockShape} (hwf : a.σ.store.WF) (hblk : F1.Decl.BlockAt a.a.b.bw a.a.b.top a.a.o a.a.block)
    (hlive : RbLive a.σ.store a.a) (hc : CountsOK T a ns) (hp : p.members = membersOf T a ns groups) :
    Drv.ShNIdxRoom p := by
  intro ms hms
  rw [hp] at hms
  obtain ⟨⟨⟨cv, n⟩, gr⟩, hq, rfl⟩ := List.mem_map.mp hms
  exact counts_room hwf hblk hlive hc n (List.of_mem_zip (List.of_mem_zip hq).1).2

/-- **`ShNIdxRoom` at a tail cut**: the cut's `TFx` carries the counts (`cnt`), the entry's `KRep` (`rep`) and the
entry's argument facts (`ent`: `BlockAt`, `RbLive`). At `zShapeAt T a groups recsL e sv large ip g.ns` the
members equation is `rfl`. -/
theorem shNIdxRoom_of_tfx {T : TierI} {nd : Nat} {a : IArgs T RbA} {t s : MachineData} {g : G T}
    {groups : List (List (CValH × Nat))} {p : BlockShape} (hfx : TFx T nd a t s g)
    (hp : p.members = membersOf T a g.ns groups) : Drv.ShNIdxRoom p := by
  have hargs := hfx.ent.1.2.2.1.1
  exact shNIdxRoom_of_counts hfx.rep.1.wf hargs.2.2.2.2.1 hargs.2.2.2.2.2.2.2 hfx.cnt hp

end Shape

end ConLecheX86.F2.Prove.F11.Blk.RbTail

import ConLecheX86.Prove.F11.Blk.InstallIBStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7

namespace ConLecheX86.Prove.F11.Blk.IIns

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.Blk
open ConLecheX86.Prove.F11.Leaf

set_option linter.unusedSectionVars false

variable [XHost] {W : KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (KView.withEnv W) S B x)}

/-- **`blockCapsAt`'s `all` is the block's member names**, in every arm. -/
theorem capsAtP_all (p : BlockShape) (mi : Nat) (isRec nz : Bool) :
    (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz).all = p.memberNames := by
  unfold ConLecheX86.Link.Ind.blockCapsAtP
  split
  · split <;> rfl
  · rfl

/-- **`blockCapsAt`'s `ctors` are the names of member `mi`'s constructors.** At a member with one
constructor the model writes the singleton `[c.1.name]`, which is that list too. -/
theorem capsAtP_ctors (p : BlockShape) (mi : Nat) (isRec nz : Bool) {ms : MemberShape}
    (hms : p.members[mi]? = some ms) :
    (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz).ctors = ms.ctors.map (·.1.name) := by
  cases hc : ms.ctors with
  | nil => simp [ConLecheX86.Link.Ind.blockCapsAtP, hms, hc]
  | cons c cs =>
    cases cs with
    | nil => simp [ConLecheX86.Link.Ind.blockCapsAtP, hms, hc]
    | cons d ds => simp [ConLecheX86.Link.Ind.blockCapsAtP, hms, hc]

/-- **Every name of the capability record is live**, from `ShapeLive`. -/
theorem capsAtP_live {st : Store} {p : BlockShape} {mi : Nat} {isRec nz : Bool} {ms : MemberShape}
    (hSL : G2.ShapeLive st p) (hms : p.members[mi]? = some ms) :
    (∀ n ∈ (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz).all, Leaf.LiveNm st n) ∧
      ∀ n ∈ (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz).ctors, Leaf.LiveNm st n := by
  have hmem : ms ∈ p.members := List.mem_of_getElem? hms
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [capsAtP_all, BlockShape.memberNames, List.mem_map] at hn
    obtain ⟨ms', hms', rfl⟩ := hn
    exact (hSL.1 ms' hms').1.2.1
  · rw [capsAtP_ctors p mi isRec nz hms, List.mem_map] at hn
    obtain ⟨c, hc, rfl⟩ := hn
    exact ((hSL.1 ms hmem).2.2 c hc).2.1

/-- **The IND record `ib_caps_at` made is live**, given the common data's own liveness. -/
theorem cInfoLive_capsAt {st : Store} {p : BlockShape} {mi : Nat} {isRec nz : Bool} {cv : CValH}
    {ms : MemberShape} (hSL : G2.ShapeLive st p) (hms : p.members[mi]? = some ms)
    (hcv : G2.CVLiveN st cv) :
    G2.CInfoLive st (.indInfo cv (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz)) :=
  ⟨hcv, (capsAtP_live hSL hms).1, (capsAtP_live hSL hms).2⟩

theorem pushOK_capsAt {st : Store} {p : BlockShape} {mi : Nat} {isRec nz : Bool} {cv : CValH}
    {ms : MemberShape} (hwf : st.WF) (hSL : G2.ShapeLive st p) (hms : p.members[mi]? = some ms)
    (hcv : G2.CVLiveN st cv) :
    G2.PushOK st (.indInfo cv (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz)) :=
  pushOK_ind_of_live hwf (cInfoLive_capsAt hSL hms hcv)

/-- **The declared former's handles are live**, from `ShapeLive` and `DeclAgree`. -/
theorem cvLiveN_declared {st : Store} {p : BlockShape} {ms : MemberShape}
    (hSL : G2.ShapeLive st p) (hDA : Drv.DeclAgree p) (hmem : ms ∈ p.members) :
    G2.CVLiveN st ms.declared := by
  obtain ⟨hcvT, hdty, -⟩ := hSL.1 ms hmem
  obtain ⟨hn, hl⟩ := hDA ms hmem
  obtain ⟨⟨hN, -⟩, hNm, hlps⟩ := id hcvT
  have hlps' : ms.declared.lps = ms.cvT.lps := by simpa [CValH.levelParams] using hl
  refine ⟨⟨by rw [hn]; exact hN, hdty⟩, by rw [hn]; exact hNm, fun n hmn => hlps n ?_⟩
  rwa [hlps'] at hmn

/-- **`ovl_push`'s `PushOK` at the `ovl_push` call of block `b1`**: the IND record of member `mi`, as the
formers' loop pushes it. The region owes nothing about the eight descriptor words it has just written. -/
theorem pushOK_former {st : Store} {p : BlockShape} {mi : Nat} {isRec nz : Bool} {ms : MemberShape}
    (hwf : st.WF) (hSL : G2.ShapeLive st p) (hDA : Drv.DeclAgree p)
    (hms : p.members[mi]? = some ms) :
    G2.PushOK st (.indInfo ms.declared (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz)) :=
  pushOK_capsAt hwf hSL hms (cvLiveN_declared hSL hDA (List.mem_of_getElem? hms))

theorem capsLive_N {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) :
    ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

/-- **THE WHOLE SECOND AND THIRD COMPONENT OF `hregs` AT THE `ovl_push` CALL OF BLOCK `b1`.**
`ovlPushICN`'s `regs` is `rdi = x.r ∧ (∃ v, σ.store.node? x.c.cv.name = some (.n v)) ∧ PushOK σ.store x.c`. The first component is the instruction's own `rfl`
(`movq %rax, %rdi` before the call); these are the other two, from `ShapeLive`, `DeclAgree` and the store's
well-formedness — every one of them a fact the `.ind` cut already carries. -/
theorem ovlPush_regs_former {st : Store} {p : BlockShape} {mi : Nat} {isRec nz : Bool}
    {ms : MemberShape} (hwf : st.WF) (hSL : G2.ShapeLive st p) (hDA : Drv.DeclAgree p)
    (hms : p.members[mi]? = some ms) :
    (∃ v, st.node? (CInfoH.indInfo ms.declared
        (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz)).cv.name = some (.n v)) ∧
      G2.PushOK st (.indInfo ms.declared (ConLecheX86.Link.Ind.blockCapsAtP p mi isRec nz)) :=
  ⟨capsLive_N (cvLiveN_declared hSL hDA (List.mem_of_getElem? hms)).2.1,
    pushOK_former hwf hSL hDA hms⟩

end ConLecheX86.Prove.F11.Blk.IIns

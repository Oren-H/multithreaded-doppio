import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.Prove.F11.Drv.CheckBlockModel

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove.F11.Drv.CheckBlock
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv ConLecheX86.Prove.F11.Drv.CheckBlock

/-! ## The overlay grown by pushes -/

/-! ## The model's runs -/

section ModelRuns

variable {σ : Type}

end ModelRuns

/-! ## Postconditions of successful runs -/

section Post

variable {σ : Type}

end Post

/-! ## The pushes, counted -/

section
variable {σ : Type} [IndCtx σ]

theorem checkBlockInds_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost (checkBlockIndsF2 mode fe p isRec : AM σ _) (fun r => ConLecheX86.Prove.F11.Drv.CheckBlock.OvlX fe r.1) := by
  unfold checkBlockIndsF2
  split
  · exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_fail _ _
  · dsimp only
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) ?_
    rintro ⟨cvTa₀, s₀⟩ -
    dsimp only
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun cvs _ => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun _ _ => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun p₁ _ => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.consBlockInds_post _ _ _ _ _) fun fe₁ h => ?_
    exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure h

theorem checkBlockPass_post (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost (checkBlockPassOnceF2 mode fe p isRec : AM σ BlockPass) (fun q => ConLecheX86.Prove.F11.Drv.CheckBlock.OvlX fe q.env1) := by
  unfold checkBlockPassOnceF2
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (checkBlockInds_post mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ h
  dsimp only at h ⊢
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun _ _ => ?_
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun _ _ => ?_
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) ?_
  rintro ⟨ctx, holes⟩ -
  dsimp only
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) ?_
  rintro ⟨rd, ms⟩ -
  dsimp only
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) ?_
  rintro ⟨outs, pos⟩ -
  dsimp only
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun seeds _ => ?_
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun nsF2 _ => ?_
  exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure h

/-! ## The members' formers reduced: only the type of each `cvT` changes -/

theorem reducedFormer_post (mode : ConLeche.CheckMode) (fe : EnvV) (cv : CValH) (n : Nat) :
    ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost (reducedFormerF2 mode fe cv n : AM σ CValH) (fun cvR => ∃ ty, cvR = { cv with type := ty }) := by
  unfold reducedFormerF2
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) ?_
  rintro ⟨bs, s⟩ -
  dsimp only
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun srt _ => ?_
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun ty _ => ?_
  exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure ⟨ty, rfl⟩

theorem reduceMember_post (mode : ConLeche.CheckMode) (fe : EnvV) (ms : MemberShape) (nP : Nat) :
    ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost (reduceMemberF2 mode fe ms nP : AM σ MemberShape)
      (fun m' => ∃ ty, m' = { ms with cvT := { ms.cvT with type := ty } }) := by
  unfold reduceMemberF2
  refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun hd _ => ?_
  split
  · refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun ds _ => ?_
    split
    · exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_fail _ _
    · refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun _ _ => ?_
      refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (reducedFormer_post mode fe ms.cvT _) ?_
      rintro cvR ⟨ty, rfl⟩
      refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun b _ => ?_
      dsimp only
      split
      · exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure ⟨ty, rfl⟩
      · exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_fail_bind _ _ _
  · exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure ⟨ms.cvT.type, rfl⟩

theorem reduceMembers_post (mode : ConLeche.CheckMode) (fe : EnvV) (nP : Nat) :
    ∀ ms : List MemberShape, ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost (reduceMembersF2 mode fe nP ms : AM σ (List MemberShape))
      (fun ms' => ConLecheX86.Prove.F11.Drv.CheckBlock.cbForall₂ (fun m m' => ∃ ty, m' = { m with cvT := { m.cvT with type := ty } }) ms ms')
  | [] => by
    rw [reduceMembersF2]
    exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure cbForall₂.nil
  | m :: rest => by
    rw [reduceMembersF2]
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_any _) fun _ _ => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (reduceMember_post mode fe m nP) fun m' hm => ?_
    refine ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_bind (reduceMembers_post mode fe nP rest) fun rest' hr => ?_
    exact ConLecheX86.Prove.F11.Drv.CheckBlock.cbPost_pure (cbForall₂.cons hm hr)

theorem reduceMembers_shape {mode : ConLeche.CheckMode} {fe : EnvV} {nP : Nat} {ms ms' : List MemberShape}
    {s s' : σ} (h : reduceMembersF2 mode fe nP ms s = .ok (ms', s')) :
    ConLecheX86.Prove.F11.Drv.CheckBlock.cbForall₂ (fun m m' => ∃ ty, m' = { m with cvT := { m.cvT with type := ty } }) ms ms' :=
  reduceMembers_post mode fe nP ms s ms' s' h

/-! ## `checkBlockQ`'s run -/

theorem checkBlockQ_run {mode : ConLeche.CheckMode} {fe : EnvV} {block : List CInfoH} {p : BlockShape}
    {s0 s1 s2 s3 s4 s5 s6 : σ} {bt bf : Handle} {ms : List MemberShape} {isRec : Bool} {q : BlockPass}
    {Q : List ProjTableH} {fe₃ : EnvV}
    (hc : nameNodup (p.allCtors.map (·.1.name)) = true) (hm : nameNodup p.memberNames = true)
    (hbt : (pinBoolTrueF2 : AM σ Handle) s0 = .ok (bt, s0)) (hbf : (pinBoolFalseF2 : AM σ Handle) s0 = .ok (bf, s0))
    (hnt : p.memberNames.contains bt = false) (hnf : p.memberNames.contains bf = false)
    (hr : reduceMembersF2 mode fe p.nP p.members s0 = .ok (ms, s1))
    (hi : blockIsRec p s1 = .ok (isRec, s2))
    (hp : checkBlockPassOnceF2 mode fe { p with members := ms } isRec s2 = .ok (q, s3))
    (ht : blockTablesF2 p p.projMembers s3 = .ok (some Q, s4))
    (hl : checkBlockTailF2 mode block q Q s4 = .ok (fe₃, s5))
    (hb : (bumpLGenN (if fe.ovl.length < fe₃.ovl.length then 1 else 0) : AM σ Unit) s5
      = .ok ((), s6)) :
    checkBlockQ mode fe block p s0 = .ok (Q, s6) := by
  unfold checkBlockQ
  try dsimp only
  rw [hc, hm, ite_eq_right (by decide)]
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run hbt]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run hbf]
  try dsimp only
  rw [hnt, hnf, ite_eq_right (by decide)]
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run hr]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run (x := flushCaches) rfl]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run hi]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run hp]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run ht]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run (x := unwrapOr (some Q) _) rfl]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run hl]
  try dsimp only
  rw [ConLecheX86.Prove.F11.Drv.CheckBlock.cb_am_bind_run hb]
  rfl

end

/-! ## Liveness kept when the store grows -/

end ConLecheX86.F2.Prove.F11.Drv.CheckBlock

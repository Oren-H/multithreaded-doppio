import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.ClassLive259

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Link ConLecheX86.Link.Ind
open ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Blk.IndInstPremises (ViewEntry)
open ConLecheX86.Prove.F11.Blk.IndRuleCtorSrc (CSrc MSrc)
open ConLecheX86.Prove.F11.Blk.DecDLive (rbl_decCV_live)
open ConLecheX86.Prove.F11.G4.Part144.EntryModel (live_of_decode_w90 live_of_denoteEList_w90)

namespace ConLecheX86.F2.Prove.F11.ClassLive259
open_if_ns ConLecheX86.Prove.F11.ClassLive259

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 3. The fields of the major: which handles they are -/

section Fields

variable {σ : Type} [IndCtx σ] [IndLaw σ]

end Fields

/-! ## 4. The row's fact -/

section Live

variable {σ : Type} [IndCtx σ] [IndLaw σ]

end Live

/-! ## 5. The SHALLOW route: the same fields with no well-formedness in the middle -/

section Shallow

variable {σ : Type} [IndCtx σ] [IndLaw σ]

/-- **The fields of the major, with no well-formedness**: section 3's statement, proved from the spine's nodes
alone. -/
theorem targetMajorOf_fields_shallow_w259 {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape}
    {pfvs fvs ds : List Handle} {c0 mty ind lvls : Handle} {s : σ}
    (hc0v : (IndCtx.store s).viewE? c0 = some (.const ind lvls))
    (hsp : SpineRev (IndCtx.store s) c0 ds.reverse mty) :
    lPost s (Ind.targetMajorOfF2 mode fe p pfvs fvs mty : AM σ Ind.TargetMajor)
      (fun (M : Ind.TargetMajor) => M.ind = ind ∧ M.lvls = lvls ∧ M.pfvs = pfvs ∧ M.nfs = [] ∧
        (M.ds = fvs.take p.nP ∨ ∃ k, M.ds = ds.take k)) := by
  unfold Ind.targetMajorOfF2
  refine lPost_bind fun args s1 k1 => ?_
  obtain ⟨rfl, hargs⟩ := getAppArgs_spine_w259 hc0v hsp k1
  rw [List.reverse_reverse] at hargs
  subst hargs
  refine lPost_bind fun hdr s2 k2 => ?_
  obtain ⟨rfl, rfl⟩ := getAppFn_spine_w259 hc0v hsp k2
  refine lPost_bind fun t s3 k3 => ?_
  obtain ⟨rfl, v, hv, rfl⟩ := tagOf_run_gr' k3
  rw [hc0v] at hv
  cases hv
  refine lPost_bind fun o s4 k4 => ?_
  obtain ⟨rfl, ho⟩ := viewConst_run_cr' k4
  have hoo := ho ind lvls hc0v
  subst hoo
  dsimp only
  split
  · refine lPost_bind' fun _ _ => lPost_bind' fun _ _ => ?_
    split
    · exact lPost_pure ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · exact lPost_fail _ _
  · repeat' (first
      | exact lPost_fail _ _
      | exact lPost_fail_bind _ _ _
      | exact lPost_pure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨_, rfl⟩⟩
      | refine lPost_bind' fun _ _ => ?_
      | split
      | (dsimp only; done)
      | dsimp only)

/-- **A class of the block's check is `TmLiveG`, at the store the CALLER has the facts at**. The resolution runs from a state whose store need not be well formed;
what is asked is the spine's two nodes there, and the handles' own facts at `st`, the store the answer is
wanted at. Every one of those is kept by `Store.Ext`, so `st` may be the call's EXIT store, where `ibC`'s post
carries well-formedness, and nothing is asked in between. -/
theorem targetMajorOf_tmLiveG_shallow_w259 {mode : ConLeche.CheckMode} {fe : EnvV} {p : Ind.BlockShape}
    {pfvs fvs ds : List Handle} {c0 mty ind lvls : Handle} {s s' : σ} {st : Store}
    {M : Ind.TargetMajor}
    (hc0v : (IndCtx.store s).viewE? c0 = some (.const ind lvls))
    (hsp : SpineRev (IndCtx.store s) c0 ds.reverse mty)
    (hsh : G2.ShapeLive st p) (hov : OvlDec st fe) (hbd : EnvDec st fe)
    (hpf : ∀ h ∈ pfvs, LiveE st h) (hfv : ∀ h ∈ fvs, LiveE st h)
    (hds : ∀ d ∈ ds, LiveE st d)
    (hn : (st.decodeN ind).isSome = true) (hus : (st.decodeLs lvls).isSome = true)
    (hrun : (Ind.targetMajorOfF2 mode fe p pfvs fvs mty : AM σ Ind.TargetMajor) s = .ok (M, s')) :
    Dgen.TmLiveG st M := by
  obtain ⟨hind, hlvls, hpfvs, hnfs, hdsE⟩ :=
    ConLecheX86.F2.Prove.F11.ClassLive259.targetMajorOf_fields_shallow_w259 hc0v hsp M s' hrun
  have hM : MSrc (CSrc fe p) M := ConLecheX86.F2.Prove.F11.Blk.IndRuleCtorSrc.targetMajorOf_post mode fe p pfvs fvs mty s M s' hrun
  have hnm : (Store.decodeN st M.ind).isSome = true := by rw [hind]; exact hn
  have hls : (Store.decodeLs st M.lvls).isSome = true := by rw [hlvls]; exact hus
  refine ⟨hnm, hls, fun _ => ⟨nameNode_of_decodeN hnm, lsNode_of_decodeLs hls⟩, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rcases hdsE with he | ⟨k, he⟩
    · exact hfv d (List.mem_of_mem_take (he ▸ hd))
    · exact hds d (List.mem_of_mem_take (he ▸ hd))
  · rw [hpfvs]; exact hpf
  · exact fun c hc => cvLiveN_of_csrc hsh hov hbd (hM c hc)
  · rw [hnfs]; exact fun e he => absurd he List.not_mem_nil

end Shallow

/-! ## 6. The anchors, produced: what the class loop hands `targetMajorOfF2` -/

section Anchors

variable {σ : Type} [IndCtx σ] [IndLaw σ]

end Anchors

end ConLecheX86.F2.Prove.F11.ClassLive259

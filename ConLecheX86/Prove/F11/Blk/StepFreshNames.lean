-- Holds text of con-ron (https://github.com/leanprover/con-ron, commit 27711c4d1d27; Apache License 2.0: LICENSES/con-ron-LICENSE), changed.
import ConLecheX86.M4b.Install
import ConLecheX86.Prove.F11.Drv.CheckBlockTailR2L
import ConLecheX86.Prove.F11.Drv.IndGlueFresh202
open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlockTail.R2L (bind_ok pure_ok)

namespace ConLecheX86.Prove.F11.Blk.StepFreshNames

variable {σ : Type} [IndCtx σ]

/-! ## The formers -/

/-- The `mapM` of `blockFormers`, from any start index: the answer's constant values are the list it ran over. -/
theorem blockFormers_go_cvs {p : BlockShape} {isRec : Bool} :
    ∀ (ds : List CValH) (k : Nat) {s s' : σ} {L : List CInfoH},
      ((ds.zipIdx k).mapM (fun (cv, i) => do
          pure (CInfoH.indInfo cv (← blockCapsAt p i isRec))) : AM σ (List CInfoH))
        s = .ok (L, s') →
      L.map (·.cv) = ds
  | [], k, s, s', L, hrun => by
    simp only [List.zipIdx_nil, List.mapM_nil] at hrun
    obtain ⟨rfl, -⟩ := pure_ok hrun
    rfl
  | d :: ds, k, s, s', L, hrun => by
    simp only [List.zipIdx_cons, List.mapM_cons] at hrun
    obtain ⟨ci, s1, k1, z1⟩ := bind_ok hrun
    obtain ⟨caps, s2, -, z2⟩ := bind_ok k1
    obtain ⟨rfl, rfl⟩ := pure_ok z2
    obtain ⟨cis, s3, k3, z3⟩ := bind_ok z1
    obtain ⟨rfl, rfl⟩ := pure_ok z3
    show (CInfoH.indInfo d caps).cv :: cis.map (·.cv) = d :: ds
    rw [blockFormers_go_cvs ds (k + 1) k3]
    rfl

/-- **The formers' constant values are the members' declared ones, in order.** -/
theorem blockFormers_cvs {p : BlockShape} {isRec : Bool} {s s' : σ} {L : List CInfoH}
    (hrun : (blockFormers p isRec : AM σ (List CInfoH)) s = .ok (L, s')) :
    L.map (·.cv) = p.members.map (·.declared) := by
  simp only [blockFormers] at hrun
  exact blockFormers_go_cvs _ 0 hrun

/-- **The formers' names are the members' names**, under `hdn` (the declared former and the checked one have
the same name). -/
theorem blockFormers_names {p : BlockShape} {isRec : Bool} {s s' : σ} {L : List CInfoH}
    (hrun : (blockFormers p isRec : AM σ (List CInfoH)) s = .ok (L, s'))
    (hdn : ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name) :
    L.map (·.cv.name) = p.memberNames := by
  have e : L.map (·.cv.name) = (L.map (·.cv)).map (·.name) := by rw [List.map_map]; rfl
  rw [e, blockFormers_cvs hrun, List.map_map]
  exact List.map_congr_left (fun ms hms => hdn ms hms)

/-- **`hF` from the guarded list.** -/
theorem formers_nodup {p : BlockShape} {isRec : Bool} {s s' : σ} {L : List CInfoH}
    (hrun : (blockFormers p isRec : AM σ (List CInfoH)) s = .ok (L, s'))
    (hdn : ∀ ms ∈ p.members, ms.declared.name = ms.cvT.name)
    (hn : p.memberNames.Nodup) :
    (L.map (·.cv.name)).Nodup := by
  rw [blockFormers_names hrun hdn]
  exact hn

/-! ## The constructors -/

/-- The constructor records of a list of members, under any parameter count, name for name. -/
theorem ctors_names_go (nP : Nat) : ∀ (ms : List MemberShape),
    (((ms.map fun m => (m.cvT.name, m.ctors)).flatMap fun g =>
        g.2.map fun c => CInfoH.ctorInfo c.1 nP c.2 g.1).map (·.cv.name)) =
      ((ms.map (·.ctors)).flatten).map (·.1.name)
  | [] => rfl
  | m :: ms => by
    simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, List.map_append, List.map_map,
      ctors_names_go nP ms] <;> rfl

/-- **The installed constructors' names are the guarded list.** -/
theorem blockCtors_names (p : BlockShape) :
    (blockCtors p).map (·.cv.name) = p.allCtors.map (·.1.name) :=
  ctors_names_go p.nP p.members

/-- **`hC` from the guarded list.** -/
theorem ctors_nodup (p : BlockShape) (hn : (p.allCtors.map (·.1.name)).Nodup) :
    ((blockCtors p).map (·.cv.name)).Nodup := by
  rw [blockCtors_names]
  exact hn

/-! ## From the block check's run -/

end ConLecheX86.Prove.F11.Blk.StepFreshNames

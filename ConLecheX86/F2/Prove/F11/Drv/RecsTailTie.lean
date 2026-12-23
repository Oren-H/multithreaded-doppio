import ConLecheX86.F2.Prove.F11.Drv.FreshCtors33
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockModel
import ConLecheX86.Prove.F11.Drv.RecsTailTie

open Kraken.X64

set_option autoImplicit false

open ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.CheckBlock (cbPost cbPost_bind cbPost_any cbPost_pure)

namespace ConLecheX86.F2.Prove.F11.Drv.RecsTailTie

section Posts

variable {σ : Type} [IndCtx σ]

theorem checkBlockPass_members (mode : ConLeche.CheckMode) (fe : EnvV) (p : BlockShape) (isRec : Bool) :
    cbPost (checkBlockPassOnceF2 mode fe p isRec : AM σ BlockPass) (fun q => q.p.members = p.members) := by
  unfold checkBlockPassOnceF2
  refine cbPost_bind
    (ConLecheX86.Prove.F11.Drv.FreshCtors33.checkBlockInds_post_membersF2 mode fe p isRec) ?_
  rintro ⟨fe₁, p₁⟩ h
  dsimp only at h ⊢
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) fun _ _ => ?_
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨ctx, holes⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨rd, ms⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) ?_
  rintro ⟨outs, pos⟩ -
  dsimp only
  refine cbPost_bind (cbPost_any _) fun seeds _ => ?_
  refine cbPost_bind (cbPost_any _) fun ns _ => ?_
  exact cbPost_pure h.2

theorem pass_allCtors {mode : ConLeche.CheckMode} {fe : EnvV} {p : BlockShape} {ms : List MemberShape}
    {isRec : Bool} {q : BlockPass} {s0 s0' s1 s2 : σ}
    (hrm : reduceMembersF2 mode fe p.nP p.members s0 = .ok (ms, s0'))
    (hpass : checkBlockPassOnceF2 mode fe { p with members := ms } isRec s1 = .ok (q, s2)) :
    q.p.allCtors = p.allCtors := by
  have hm : q.p.members = ms := checkBlockPass_members mode fe { p with members := ms } isRec s1 q s2 hpass
  have hrel : ConLecheX86.Prove.F11.Drv.CheckBlock.RMRel p.members ms :=
    ConLecheX86.F2.Prove.F11.Drv.CheckBlock.reduceMembers_post mode fe p.nP p.members s0 ms s0' hrm
  unfold BlockShape.allCtors
  rw [hm]
  exact congrArg List.flatten (ConLecheX86.Prove.F11.Drv.FreshCtors33.rmrel_ctors hrel)

end Posts

end ConLecheX86.F2.Prove.F11.Drv.RecsTailTie

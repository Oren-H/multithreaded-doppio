module

public import ConLecheX86.F2.Models.Head.MaskLink
public import ConLecheX86.F2.Models.Head.LinkBodies
public import ConLecheX86.F2.Models.Head.DefeqWLink
public import ConLecheX86.F2.Models.Bodies

@[expose] public section

namespace ConLecheX86.Link.Head

open ConLeche ConLecheX86.Model ConLecheX86.Link

/-- **What the link of the knot asks for**: of the routines `C` of the head machine and of the walk `lr`, at every environment with a state in which the invariant holds. -/
def KnotLinkIn (C : EnvV → Bool → KnotH → WmFns) (lr : EnvV → Handle → Handle → Array Handle → RM Handle) (F : RawFns) : Prop :=
  (∀ {P env : Env} {fe : EnvV} {σ : RState}, EnvWF env → KOKL P env fe σ → ∀ eager k, KnotSpec P env fe eager k → ∀ d, FnsLink P env (wmPm C fe eager k d)) ∧
  (∀ {P env : Env} {fe : EnvV} {σ : RState}, EnvWF env → KOKL P env fe σ → ∀ eager k, KnotSpec P env fe eager k → CoreOK P env fe eager k C) ∧
  (∀ {P env : Env} {fe : EnvV} {σ : RState}, EnvWF env → KOKL P env fe σ → LrRuns P env fe (lr fe)) ∧
  (∀ {P env : Env} {fe : EnvV} (eager : Bool) (k : KnotH), AskOK P env fe (C fe eager k).askRaw) ∧
  (∀ {P env : Env} {fe : EnvV} {σ : RState} {n : Handle} {c : CInfoH}, KOKL P env fe σ → fe.base.findH σ.store n = some c → fe.findV σ.store n = some c) ∧
  (∀ {P env : Env} {fe : EnvV} {σ : RState}, EnvWF env → KOKL P env fe σ → RawOK P env fe F)

variable {C : EnvV → Bool → KnotH → WmFns} {lr : EnvV → Handle → Handle → Array Handle → RM Handle} {F : RawFns}

/-- **The bodies of the checker's knot are con-leche's functions.** -/
theorem headBodies_armsOK (h : KnotLinkIn C lr F) : ArmsOK (fun fe => headBodies C fe F (defeqBodyW C lr fe)) := fun {P env fe} henv =>
  { whnfCore := fun eager k hk c s₀ d i e hs => whnfCoreBodyW_spec henv hk (h.1 henv hs eager k hk) c s₀ d i e hs
    whnf := fun eager k hk s₀ d i e hs => whnfBodyW_spec henv hk (h.1 henv hs eager k hk) s₀ d i e hs
    infer := fun eager k hk s₀ d i e hs => inferBodyRH_link (h.2.2.2.2.2 henv hs) henv eager k hk s₀ d i e hs
    inferIO := (m3BodiesU5_ok henv).inferIO
    defeq := fun eager k hk s₀ d i j a b hs => Moved.movedBody_spec henv
      (defeqBodyW_spec henv ⟨hs.tabC.tab, ConLecheX86.Link.M3c.walkOK⟩ (fun e k hk => h.2.1 henv hs e k hk) (h.2.2.1 henv hs) (fun e k _ => h.2.2.2.1 e k) h.2.2.2.2.1 eager k hk) s₀ d i j a b hs
    inferW := (m3BodiesU5_ok henv).inferW }

end ConLecheX86.Link.Head

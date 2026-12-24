import ConLecheX86.F2.Prove.Head.RProjOpenVar
import ConLecheX86.F2.Prove.Head.RProjOpenAsk
import ConLecheX86.F2.Prove.Head.RProjOpenHead
import ConLecheX86.F2.Prove.Head.RProjOpenType
import ConLecheX86.F2.Prove.Head.RProjOpenEnds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)}

/-- **R11, the open projection.** -/
theorem open_runs {k0 : Nat} (hk : XInfixAt WmCode.code_wm_run k0) {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
    (hc : POpen.Callees11 K C wm lr n y) {post : MachineState → Prop} (hkp : StepKeeps L (runP K C n y)) (hf : StepFalls L (runP K C n y))
    (hpost : EndsAt t R post) : OpenRuns L hs K C wm n y R ra t b M post := by
  intro S i x g n₀ q h hv hlb hmd hm m hmem
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  obtain ⟨T, T', V, X, hd, hsat, hlv, hgd, henv, -⟩ := h.safe.at'
  have hT := (relOK_safe y.fe).zero hlv
  subst hT
  have hpost' : EndsAt t R ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) := fun a s hg hm' => Or.inl (hpost a s hg hm')
  have hw := h.fway ⟨by simp, by simp⟩
  refine (POpen.ocuts L K C wm n y R ra t b S i x g).runs_label (fun
      | .po g' => POpen.r_po hk S i x h g'
      | .pv g' z e hi => POpen.r_pv hk hc hpost' S i x h g' z e hi
      | .pq g' a => POpen.r_pq hk hc hkp hf hpost S i x h hm g' a
      | .pe g' z e => POpen.r_pe hk S i x h g' z e
      | .pw g' z e cur acc => POpen.r_pw hk S i x h g' z e cur acc
      | .ph g' z e cur acc => POpen.r_ph hk S i x h g' z e cur acc
      | .pt g' z e acc j r k ty => POpen.r_pt hk hkp hf S i x h hm g' z e acc j r k ty
      | .pa g' e f cur r acc => POpen.r_pa hk hkp hf S i x h hm g' e f cur r acc
      | .pn g' => POpen.r_pn hk hc hkp hf hpost S i x h hm g') (.po g) rfl ?_ hmem
  exact
    (And.intro
    { fway := (hw.next (q' := { q with dmem := m }) (s' := g.s) (w' := g.w) (run' := POpen.openFrom (runP K C n y) g.s S i x x g.s.e)
        (by rw [step_proj hv, ite_eq_right hmd, ite_eq_right hlb, POpen.rProjOpen_eq]) ⟨rfl, rfl, h.df, rfl, rfl⟩)
      rbx := hbx, r13 := h13, r12 := h12, view := ⟨x, hv⟩, hw := h.hw, wf := h.safe.wf, c := h.safe.c, env := ⟨_, _, V, hd, hsat, hgd, henv⟩, note := h.note } hv)

end ConLecheX86.F2.Prove.Head

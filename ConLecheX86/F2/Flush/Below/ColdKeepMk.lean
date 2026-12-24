import ConLecheX86.Compose.Supply.PartColdKeep
import ConLecheX86.F2.Models.AliasPins
import ConLecheX86.F2.Flush.Below.IndRouteMk

open Kraken.X64

set_option autoImplicit false

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Model.Store
open ConLecheX86.Prove.F11.EnvKeepRead
open ConLecheX86.Prove.F9.ColdKeep

namespace ConLecheX86.Prove.F9.ColdKeepMk

theorem internMk_flags {st st' : Store} {v : Node} {h : Handle} (hi : st.internMk v = some (h, st')) :
    DeclFlags st st' :=
  intern_flags hi

theorem internSMk_flags {st st' : Store} {x : String} {h : Handle} (hi : st.internSMk x = some (h, st')) :
    DeclFlags st st' := internMk_flags hi

theorem internLsMk_flags {st st' : Store} {us : List Handle} {h : Handle}
    (hi : st.internLsMk us = some (h, st')) : DeclFlags st st' := internMk_flags hi

/-- **The name encoder through the alias keeps them**. -/
theorem encodeNMk_flags : ∀ (N : Name) {st st' : Store} {h : Handle},
    st.encodeNMk N = some (h, st') → DeclFlags st st'
  | .anonymous, _, _, _, hi => by
    simp only [Store.encodeNMk] at hi
    exact internN_flags hi
  | .str p _, _, _, _, hi => by
    simp only [Store.encodeNMk, Option.bind_eq_bind] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_ok hi
    obtain ⟨hp, st1⟩ := q1
    obtain ⟨q2, h2, hi⟩ := opt_bind_ok hi
    obtain ⟨hx, st2⟩ := q2
    exact (encodeNMk_flags p h1).trans' ((internSMk_flags h2).trans' (internN_flags hi))
  | .num p _, _, _, _, hi => by
    simp only [Store.encodeNMk, Option.bind_eq_bind] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_ok hi
    obtain ⟨hp, st1⟩ := q1
    exact (encodeNMk_flags p h1).trans' (internN_flags hi)

/-- **One written entry interned, through the alias**. -/
theorem entHMk_skeeps (anonH lzH : Handle) (tab : Array Pins.HVal) (en : Pins.PEnt) :
    SKeeps (Pins.entHMk anonH lzH tab en) := by
  have hN : ∀ v : NodeN, SKeeps (Pins.lift (fun st => st.internN v)) :=
    fun _ => skeeps_lift internN_flags
  have hL : ∀ v : NodeL, SKeeps (Pins.lift (fun st => st.internL v)) :=
    fun _ => skeeps_lift internL_flags
  have hE : ∀ v : NodeE, SKeeps (Pins.lift (fun st => st.internE v)) :=
    fun _ => skeeps_lift internE_flags
  have hS : ∀ x : String, SKeeps (Pins.lift (fun st => st.internSMk x)) :=
    fun _ => skeeps_lift internSMk_flags
  have hLs : ∀ us : List Handle, SKeeps (Pins.lift (fun st => st.internLsMk us)) :=
    fun _ => skeeps_lift internLsMk_flags
  cases en with
  | ns _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hS _) (fun _ =>
      skeeps_bind (hN _) (fun _ => skeeps_pure _)))
  | nn _ _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hN _) (fun _ => skeeps_pure _))
  | ls _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hL _) (fun _ => skeeps_pure _))
  | lM _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hL _) (fun _ => skeeps_pure _)))
  | lI _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hL _) (fun _ => skeeps_pure _)))
  | lp _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hL _) (fun _ => skeeps_pure _))
  | b _ => exact skeeps_bind (hE _) (fun _ => skeeps_pure _)
  | f _ _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_lift mkFVar_flags) (fun _ => skeeps_pure _))
  | s _ => exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))
  | c _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hLs _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))))
  | a _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))
  | lam _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))
  | fa _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))
  | le _ _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))))
  | ln _ => exact skeeps_bind (hE _) (fun _ => skeeps_pure _)
  | lstr _ => exact skeeps_bind (hS _) (fun _ => skeeps_bind (hE _) (fun _ => skeeps_pure _))
  | p _ _ _ =>
    exact skeeps_bind (skeeps_need _) (fun _ => skeeps_bind (skeeps_need _) (fun _ =>
      skeeps_bind (hE _) (fun _ => skeeps_pure _)))

/-- **A type pin's name interned, through the alias**. -/
theorem nameHMk_skeeps (n : Name) : SKeeps (Pins.nameHMk n) := skeeps_lift (encodeNMk_flags n)

/-- **One operation object interned, through the alias**. -/
theorem opHMk_skeeps (anonH lzH : Handle) (o : Pins.POp) : SKeeps (Pins.opHMk anonH lzH o) := by
  simp only [Pins.opHMk]
  refine skeeps_bind (skeeps_need _) (fun _ => ?_)
  refine skeeps_bind (blobH_skeeps anonH lzH o.pin) (fun _ => ?_)
  refine skeeps_bind (skeeps_mapM (fun b => blobH_skeeps anonH lzH b) o.proofs) (fun _ => ?_)
  refine skeeps_bind (skeeps_mapM (fun p => ?_) o.typePins) (fun _ => skeeps_pure _)
  exact skeeps_bind (skeeps_need _) (fun n =>
    skeeps_bind (nameHMk_skeeps n) (fun _ =>
      skeeps_bind (blobH_skeeps anonH lzH p.2) (fun _ => skeeps_pure _)))

/-- **One variant interned, through the alias**. -/
theorem setHMk_skeeps (anonH lzH : Handle) (d : Pins.PDump) : SKeeps (Pins.setHMk anonH lzH d) := by
  simp only [Pins.setHMk]
  refine skeeps_bind (skeeps_lift internSMk_flags) (fun _ => ?_)
  refine skeeps_bind (skeeps_mapM (fun o => opHMk_skeeps anonH lzH o) d.ops) (fun _ => ?_)
  exact skeeps_bind (skeeps_need _) (fun _ => skeeps_pure _)

end ConLecheX86.Prove.F9.ColdKeepMk

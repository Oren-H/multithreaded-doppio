import ConLecheX86.F2.Model2.U5
import ConLecheX86.Prove.F11.BelowKeep.NatPins.Walk
import ConLecheX86.F2.Flush.Below.Intern2Below

open Kraken.X64

set_option autoImplicit false

open ConLeche
open ConLecheX86.Model
open ConLecheX86.Prove.F11.BelowKeep
open ConLecheX86.Prove.F11.BelowKeep.NatPinsX (SExt sext_pure sext_bind sext_lift sext_need sext_mapM opt_bind_okX)

namespace ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX

/-! ## The leaves: find-first `intern2` and pad-first `internC2` -/

theorem internE2_extTop {st st' : Store} {v : NodeE} {h : Handle} (hi : st.internE2 v = some (h, st')) :
    ExtTop st st' := ConLecheX86.F2.Prove.F11.BelowKeep.intern2_extTop hi

theorem internL2_extTop {st st' : Store} {v : NodeL} {h : Handle} (hi : st.internL2 v = some (h, st')) :
    ExtTop st st' := ConLecheX86.F2.Prove.F11.BelowKeep.intern2_extTop hi

theorem internN2_extTop {st st' : Store} {v : NodeN} {h : Handle} (hi : st.internN2 v = some (h, st')) :
    ExtTop st st' := ConLecheX86.F2.Prove.F11.BelowKeep.intern2_extTop hi

/-- A string's pad-first intern (`st_intern_str`) extends the store. -/
theorem internSC2_extTop {st st' : Store} {x : String} {h : Handle} (hi : st.internSC2 x = some (h, st')) :
    ExtTop st st' := ConLecheX86.F2.Prove.F11.BelowKeep.internC2_extTop hi

/-- A level list's pad-first intern (`st_mk_llist`) extends the store. -/
theorem internLsC2_extTop {st st' : Store} {us : List Handle} {h : Handle}
    (hi : st.internLsC2 us = some (h, st')) : ExtTop st st' :=
  ConLecheX86.F2.Prove.F11.BelowKeep.internC2_extTop hi

/-! ## The builders of the pin parse -/

/-- **One written entry interned**. -/
theorem entHMk_sext2 (anonH lzH : Handle) (tab : Array Pins.HVal) (en : Pins.PEnt) :
    SExt (Pins.entHMkF2 anonH lzH tab en) := by
  have hN : ∀ v : NodeN, SExt (Pins.lift (fun st => st.internN2 v)) :=
    fun _ => sext_lift internN2_extTop
  have hL : ∀ v : NodeL, SExt (Pins.lift (fun st => st.internL2 v)) :=
    fun _ => sext_lift internL2_extTop
  have hE : ∀ v : NodeE, SExt (Pins.lift (fun st => st.internE2 v)) :=
    fun _ => sext_lift internE2_extTop
  have hS : ∀ x : String, SExt (Pins.lift (fun st => st.internSC2 x)) :=
    fun _ => sext_lift internSC2_extTop
  have hLs : ∀ us : List Handle, SExt (Pins.lift (fun st => st.internLsC2 us)) :=
    fun _ => sext_lift internLsC2_extTop
  cases en with
  | ns _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (hS _) (fun _ =>
      sext_bind (hN _) (fun _ => sext_pure _)))
  | nn _ _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hN _) (fun _ => sext_pure _))
  | ls _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hL _) (fun _ => sext_pure _))
  | lM _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hL _) (fun _ => sext_pure _)))
  | lI _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hL _) (fun _ => sext_pure _)))
  | lp _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hL _) (fun _ => sext_pure _))
  | b _ => exact sext_bind (hE _) (fun _ => sext_pure _)
  | f _ _ => exact sext_bind (sext_need _) (fun _ => sext_bind (sext_lift fun hi => internE2_extTop (ConLecheX86.Link.mkFVar2_ok hi).2) (fun _ => sext_pure _))
  | s _ => exact sext_bind (sext_need _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))
  | c _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hLs _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))))
  | a _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))
  | lam _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))
  | fa _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))
  | le _ _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (sext_need _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))))
  | ln _ => exact sext_bind (hE _) (fun _ => sext_pure _)
  | lstr _ => exact sext_bind (hS _) (fun _ => sext_bind (hE _) (fun _ => sext_pure _))
  | p _ _ _ =>
    exact sext_bind (sext_need _) (fun _ => sext_bind (sext_need _) (fun _ =>
      sext_bind (hE _) (fun _ => sext_pure _)))

/-- **The table of a blob's handles**. -/
theorem tabH_sext2 (anonH lzH : Handle) : ∀ (tab : Array Pins.HVal) (es : List Pins.PEnt),
    SExt (Pins.tabHF2 anonH lzH tab es)
  | tab, [] => by
    have e : Pins.tabHF2 anonH lzH tab [] = (pure tab : Pins.SB (Array Pins.HVal)) := rfl
    rw [e]; exact sext_pure _
  | tab, en :: es => by
    have e : Pins.tabHF2 anonH lzH tab (en :: es) =
        (Pins.entHMkF2 anonH lzH tab en >>= fun v => Pins.tabHF2 anonH lzH (tab.push v) es) := rfl
    rw [e]
    exact sext_bind (entHMk_sext2 anonH lzH tab en) (fun v => tabH_sext2 anonH lzH _ es)

/-- **A blob interned**. -/
theorem blobH_sext2 (anonH lzH : Handle) (bl : Pins.PBlob) : SExt (Pins.blobHF2 anonH lzH bl) :=
  sext_bind (tabH_sext2 anonH lzH _ bl.ents) (fun _ => sext_need _)

/-- **The name encoder of the pins' type-pin names extends the store**. -/
theorem encodeNMk_extTop2 : ∀ (N : Name) {st st' : Store} {h : Handle},
    st.encodeNMkF2 N = some (h, st') → ExtTop st st'
  | .anonymous, st, _, _, hi => by
    have e : st.encodeNMkF2 .anonymous = st.mkNAnon2 := rfl
    rw [e] at hi
    exact internN2_extTop hi
  | .str p x, st, _, _, hi => by
    have e : st.encodeNMkF2 (.str p x) =
        (st.encodeNMkF2 p >>= fun q => (q.2.encodeSMkF2 x >>= fun r => r.2.mkNStr2 q.1 r.1)) := rfl
    rw [e] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_okX hi
    obtain ⟨q2, h2, hi⟩ := opt_bind_okX hi
    exact (encodeNMk_extTop2 p h1).trans' ((internSC2_extTop h2).trans' (internN2_extTop hi))
  | .num p k, st, _, _, hi => by
    have e : st.encodeNMkF2 (.num p k) = (st.encodeNMkF2 p >>= fun q => q.2.mkNNum2 q.1 k) := rfl
    rw [e] at hi
    obtain ⟨q1, h1, hi⟩ := opt_bind_okX hi
    exact (encodeNMk_extTop2 p h1).trans' (internN2_extTop hi)

/-- A type pin's name interned (`nameHMkF2`). -/
theorem nameHMk_sext2 (n : Name) : SExt (Pins.nameHMkF2 n) := sext_lift (encodeNMk_extTop2 n)

/-- **One operation object interned**. -/
theorem opHMk_sext2 (anonH lzH : Handle) (o : Pins.POp) : SExt (Pins.opHMkF2 anonH lzH o) := by
  unfold Pins.opHMkF2
  refine sext_bind (sext_need _) (fun _ => ?_)
  refine sext_bind (blobH_sext2 anonH lzH o.pin) (fun _ => ?_)
  refine sext_bind (sext_mapM (fun b => blobH_sext2 anonH lzH b) o.proofs) (fun _ => ?_)
  refine sext_bind (sext_mapM (fun p => ?_) o.typePins) (fun _ => sext_pure _)
  exact sext_bind (sext_need _) (fun n =>
    sext_bind (nameHMk_sext2 n) (fun _ =>
      sext_bind (blobH_sext2 anonH lzH p.2) (fun _ => sext_pure _)))

/-- **One variant interned**. -/
theorem setHMk_sext2 (anonH lzH : Handle) (d : Pins.PDump) : SExt (Pins.setHMkF2 anonH lzH d) := by
  unfold Pins.setHMkF2
  refine sext_bind (sext_lift internSC2_extTop) (fun _ => ?_)
  refine sext_bind (sext_mapM (fun o => opHMk_sext2 anonH lzH o) d.ops) (fun _ => ?_)
  exact sext_bind (sext_need _) (fun _ => sext_pure _)

end ConLecheX86.F2.Prove.F11.BelowKeep.NatPinsX

import ConLecheX86.Prove.F9.PinsC.SubstAllLetProjBase
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Model2.Repair1
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-! ## The walk -/

theorem lp_scaM_dec {n r : Nat} {st st' : Store} {e e' : Nat} (hwf : st.WF) (hn : (st.decodeN n).isSome)
    (hr : (st.decodeE r).isSome) (he : (st.decodeE e).isSome) (h : scaM n r st e = some (e', st')) :
    st'.WF ∧ st.Ext st' ∧ (st'.decodeE e').isSome := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp he
  have h' : scaM' n r st e = some (e', st') := h
  rw [scaM'_eq_F hwf hN hR] at h'
  obtain ⟨g, d⟩ := substAllF_spec hwf hN hR hE h'
  obtain ⟨w', x'⟩ := g.wf_ext hwf
  exact ⟨w', x', by rw [d]; rfl⟩

/-- The walk at a `letE` node, from the walks of its three children. -/
theorem lp_scaM_let {n r : Nat} {st st1 st2 st3 : Store} {e ty v b r1 r2 r3 : Nat} (hwf : st.WF)
    (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome) (hv : st.viewE? e = some (.letE ty v b))
    (h1 : scaM n r st ty = some (r1, st1)) (h2 : scaM n r st1 v = some (r2, st2))
    (h3 : scaM n r st2 b = some (r3, st3)) :
    scaM n r st e = if r1 == ty && r2 == v && r3 == b then some (e, st3) else st3.mkLetE2 r1 r2 r3 := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  have h1' : scaM' n r st ty = some (r1, st1) := h1
  have h2' : scaM' n r st1 v = some (r2, st2) := h2
  have h3' : scaM' n r st2 b = some (r3, st3) := h3
  show scaM' n r st e = _
  rw [scaM_letE hwf hN hR hv, h1']
  dsimp only
  rw [h2']
  dsimp only
  rw [h3']

/-- The walk at a `proj` node, from the walk of its expression. -/
theorem lp_scaM_proj {n r : Nat} {st st1 : Store} {e sn i y r1 : Nat} (hwf : st.WF)
    (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome) (hv : st.viewE? e = some (.proj sn i y))
    (h1 : scaM n r st y = some (r1, st1)) :
    scaM n r st e = if r1 == y then some (e, st1) else st1.mkProj2 sn i r1 := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  have h1' : scaM' n r st y = some (r1, st1) := h1
  show scaM' n r st e = _
  rw [scaM_proj hwf hN hR hv, h1']

/-! ## The memo invariant at a grown store -/

/-- `ScaP` stays when the store grows (`ScaP_ext` with the decode conjunct). -/
theorem lp_ScaP_ext {n r : Nat} {st st' : Store} (hwf : st.WF) (hwf' : st'.WF) (hx : st.Ext st')
    (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome) {k : BitVec 64} {v : BitVec 32}
    (h : ScaP n r st k v) : ScaP n r st' k v := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hn
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hr
  exact ⟨isSome_decodeE_ext hx h.1, ScaP_ext hwf hwf' hx hN hR h.1 h.2⟩

theorem lp_memo_ext {n r : Nat} {st st' : Store} {gen : BitVec 32} {ws : List (BitVec 64)} (hwf : st.WF)
    (hwf' : st'.WF) (hx : st.Ext st') (hn : (st.decodeN n).isSome) (hr : (st.decodeE r).isSome)
    (hm : MemoOK (ScaP n r st) kSall gen ws) : MemoOK (ScaP n r st') kSall gen ws :=
  hm.mono (fun _ _ h => lp_ScaP_ext hwf hwf' hx hn hr h)

/-! ## Steps of the ghost state -/

variable [XHost]

/-- The access facts after a store step (the other tables' given by the callee's post). -/
theorem lp_qacc {T : Tables2} {x x' : QX T} (hs : MakeStep x x') (hacc : T.acc x'.S x'.tv) (h : QAcc x) :
    QAcc x' := by
  obtain ⟨hS, hB, ⟨-, hg, -⟩, -, -, he, hhs, -, -, hwb, -⟩ := hs
  obtain ⟨a1, -, a3, a4, a5, a6⟩ := h
  refine ⟨?_, hacc, ?_, ?_, ?_, by rw [hS]; exact a6⟩
  · rw [hS, hB]; exact StoreAcc2.of_grow a1 hg
  · rw [he]; exact a3
  · rw [hS, hhs]; exact a4
  · rw [hwb]; exact a5

theorem lp_mk_step {T : Tables2} {dm : Nat} (hH : Hyps T dm) {x : QX T} {nd : NodeE}
    (hnc : rKids nd = true) {st' : Store} {img' : StoreImg2} {tv' : T.Img} {h : Handle}
    (hq : QRep x) (hi : x.st.internE2 nd = some (h, st')) (hok : StoreImgOK2 st' img') (htok : T.ok st' img' tv')
    (hg : Grow2 x.img img') (hf : ∀ w ∈ cacheWordsQ2 (.e nd), Fresh02 x.img img' h w) (hacc : T.acc x.S tv')
    (hpad : ConLecheX86.Model.Store.PadsOK2 x.st x.img.us → ConLecheX86.Model.Store.PadsOK2 st' img'.us) :
    MakeStep x { x with st := st', img := img', tv := tv' } ∧ QRep { x with st := st', img := img', tv := tv' } := by
  obtain ⟨hq', hss⟩ := hH.qstep x nd st' img' tv' h hnc hq hi hok htok hg hf hpad
  exact ⟨⟨rfl, rfl, hss, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl, fun _ => hacc, rfl⟩, hq'⟩

end ConLecheX86.F2.Prove.F9.PinsC.SCA

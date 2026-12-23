import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.G7aText
import ConLecheX86.F2.Prove.F7.KZero
import ConLecheX86.Prove.F7.FormerSortLoop
import X86WP.Heap.Store
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aCode
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.FnzBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.FnzBase
open_if_ns ConLecheX86.Prove.F7.FnzBase
open_if_ns ConLecheX86.Prove

open ConLecheX86.Prove.F7.FormerSortLoop (zext32 wpS_ent end_any)

/-! ## A found CREC as four cells -/

/-- **Where the found CREC lies, uniformly**: in ENV (`eb`, `ews`, `et`) or in the overlay record area (`rb`,
`rws`, `rt`); the environment's cells are that word list and the rest. -/
theorem crec_where {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    [XHost] (hr : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Rest : SepProp),
      rax = base + BitVec.ofNat 64 (8 * o) ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest ∧ WrOK base (8 * ws.length) ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨o, ⟨hax, hdx, hc⟩ | ⟨hax, hdx, hc⟩⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o, EnvState S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), hax,
      hdx, hc, hr.et_le, ?_, hacc.1, (by have := hr.eb_geom.2; omega)⟩
    unfold EnvCells EnvState; ac_rfl
  · refine ⟨e.rb, e.rws, e.rt, o, EnvState S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), hax,
      hdx, hc, hr.rt_le, ?_, hacc.2.2.2, (by have := hr.rb_geom.2; omega)⟩
    unfold EnvCells EnvState; ac_rfl

/-! ## An L_LIST node of the store -/

theorem lsnode {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {us : List Handle}
    (hv : st.viewLs? h = some us) :
    h + 2 * (2 + (us.length + 1) / 2) ≤ img.top ∧ img.top ≤ img.us.length ∧ h < 2 ^ 32 ∧ us.length < 2 ^ 32 ∧
      u64At img.us (h + 2) = BitVec.ofNat 64 us.length ∧
      (∀ e : EnvImg, ConLecheX86.F2.Prove.F7.KLoc.Holds img e us.length us (KLoc.arena (h + 4))) ∧
      (∀ u ∈ us, (st.decodeL u).isSome) := by
  have hn := ConLecheX86.Link.node?_of_viewLs hv
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hn
  have hwf := hok.wf2
  have hsp := hwf.span h ent hent
  rw [hnode] at hsp
  have hfit := hwf.fits h ent hent
  rw [hnode] at hfit
  have hfo := (hok.arena.node h ent hent).2
  rw [hnode] at hfo
  have hdec := hwf.decodes h ent hent
  rw [hnode] at hdec
  have htop : img.top = st.top := hok.top
  have hlen : img.us.length = st.cap := hok.arena.len
  have h1 := hwf.top_le
  have h2 := hwf.cap_le
  have hu : (Node.ls us).units = 2 * (2 + (us.length + 1) / 2) := by
    simp only [Node.units, Node.small, Node.words]; rfl
  rw [hu] at hsp
  have hs2 : h + 2 * (2 + (us.length + 1) / 2) ≤ st.top := hsp.2
  simp only [Node.fits, decide_eq_true_eq] at hfit
  obtain ⟨hcnt, hcells⟩ := hfo
  refine ⟨by omega, by omega, by omega, hfit, hcnt, fun _ => ⟨by omega, ?_⟩, ?_⟩
  · intro i hi
    rw [hcells i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · simp only [Store.Decodes, Store.decodeLs, hv] at hdec
    split at hdec
    · obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hdec
      exact decodeLList_mem us hL
    · simp at hdec

macro_rules
  | `(tactic| xcallKX $h with $y (frame := $f)) =>
    `(tactic| refine ConLecheX86.F2.Prove.F7.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxi ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

end ConLecheX86.F2.Prove.F7.FnzBase

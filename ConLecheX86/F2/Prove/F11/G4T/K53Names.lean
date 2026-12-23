import ConLecheX86.F2.Prove.F11.G4T.K53
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.G4T.K53
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.K53

section Names

variable (T : TierI) [XHost]

/-! ## Read-only records may be held twice; the facts the class match asks of the store -/

theorem nm_ro_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (roPlain_words32RO _ _)

theorem nm_ro_cs (C : BitVec 64) (cs : List (CValH × Nat)) : ROPlain (CsRO C cs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

theorem nm_ro_nfs (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (nm_ro_hs _ _))

theorem nm_ro_nfsCells : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => ROPlain.emp
  | _ :: _, [] => ROPlain.emp
  | a :: as, e :: es => (nm_ro_nfs a e).sepConj (nm_ro_nfsCells as es)

theorem nm_ro_nfsTbl (T : BitVec 64) (es : List NestCtorNf) : ROPlain (NfsTblRO T es) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    (nm_ro_nfsCells _ _))

omit [XHost] in
theorem nm_node_ext {st st' : Store} (hx : st.Ext st') {h : Handle} {n : Node} (hn : st.node? h = some n) :
    st'.node? h = some n := by
  unfold Store.node? at hn ⊢
  cases e : st.nodes[h]? with
  | none => rw [e] at hn; cases hn
  | some ent => rw [e] at hn; rw [hx.nodes h ent e]; exact hn

omit [XHost] in
theorem nm_plv_ext {st st' : Store} (hx : st.Ext st') {lps : List Handle} {lv : Handle}
    (h : ConLecheX86.Prove.F11.G4T.ParamLvlsAt st lps lv) : ConLecheX86.Prove.F11.G4T.ParamLvlsAt st' lps lv := by
  obtain ⟨us, hl, hq, hv⟩ := h
  exact ⟨us, hl, fun q hq' => nm_node_ext hx (hq q hq'), nm_node_ext hx hv⟩

omit [XHost] in
theorem nm_dec_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hl : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hl
  rw [ConLecheX86.Link.decodeLs_ext hx hn]; rfl

omit [XHost] in
/-- A constant's level list decodes (the store's `WF`). -/
theorem nm_const_lvls {st : Store} (hwf : st.WF2) {h n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    (st.decodeLs us).isSome := by
  have hn := F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨N, L, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  first
  | (rw [hL]; rfl)
  | (simp only [ConLecheX86.Model.below] at hL
     split at hL <;> first | (rw [hL]; rfl) | cases hL)

omit [XHost] in
/-- A constant's kids are below it (the store's `WF`; `IbTargetMajorOf.const_kids`'s proof). -/
theorem nm_const_kids {st : Store} (hwf : st.WF2) {h n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    n < h ∧ us < h := by
  have hn := F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨N, L, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  simp only [ConLecheX86.Model.below] at hN hL
  split at hN
  · split at hL
    · exact ⟨‹_›, ‹_›⟩
    · cases hL
  · cases hN

omit [XHost] in
theorem nm_names_eq {ns : List (BitVec 32)} {names : List Nat} {k : Nat} (hl : ns.length = k)
    (hn : names.length = k) (h : ∀ j, j < k → (ns.getD j 0#32).toNat = names.getD j 0) :
    IbList.hs ns = names := by
  unfold IbList.hs
  apply List.ext_getElem (by simp [hl, hn])
  intro j h1 h2
  simp only [List.getElem_map]
  have hj : j < k := by simp at h1; omega
  have := h j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < ns.length by omega),
    List.getElem?_eq_getElem (show j < names.length by omega), Option.getD_some] at this
  exact this

/-- The used room in the names loop, with the names list, is bytes from the entry's top. -/
theorem nm_join (x : IArgs T Args) (la : List Handle) (tA tj : BitVec 64) (ns : List (BitVec 32))
    (h1 : x.rt.toNat ≤ tA.toNat) (h2 : tA.toNat + round8 (4 * la.length) ≤ tj.toNat)
    (h3 : tj.toNat + round8 (4 * ns.length) < 2 ^ 64) :
    JApp T x la tA tj ∗ Lst tj ns ⊢ memRegion x.rt ((nx tj ns.length).toNat - x.rt.toNat) := by
  unfold JApp
  have hl : (G0.cells32 la).length = la.length := by simp [G0.cells32]
  have hr8 := ConLecheX86.F2.Prove.F11.G4T.K53Erase.le_round8 (4 * la.length)
  have e1 := nx_toNat (a := tA) (n := la.length) (by have := tj.isLt; omega)
  have j1 := lst_join x.rt tA (G0.cells32 la) h1 (by rw [hl]; have := tj.isLt; omega)
  rw [hl] at j1
  have j2 := region_join x.rt (nx tA la.length) tj (by rw [e1]; omega) (by rw [e1]; omega)
  have j3 := lst_join x.rt tj ns (by omega) h3
  rw [← sepConj_assoc]
  exact SepProp.entails_trans (sepConj_mono_left (SepProp.entails_trans (sepConj_mono_left j1) j2)) j3

theorem nm_emem (x : IArgs T Args) (t : MachineData) (ra : Int64) (R : SepProp) (r : BitVec 64) (xc : KImg T.V)
    (φc : Nat) (la : List Handle) (tA tj : BitVec 64) (ns : List (BitVec 32)) (w : FrW)
    (h1 : x.rt.toNat ≤ tA.toNat) (h2 : tA.toNat + round8 (4 * la.length) ≤ tj.toNat)
    (h3 : tj.toNat + round8 (4 * ns.length) < 2 ^ 64) :
    MemC T x t ra R r xc φc (nx tj ns.length) (JApp T x la tA tj ∗ Lst tj ns) w ⊢
      EMem T x t ra R r xc φc (nx tj ns.length) w := by
  unfold EMem MemC
  exact sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (nm_join T x la tA tj ns h1 h2 h3)))))

end Names

end ConLecheX86.F2.Prove.F11.G4T.K53

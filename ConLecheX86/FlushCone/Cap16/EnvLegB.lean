import ConLecheX86.FlushCone.Cap16.PartZavEnv
import ConLecheX86.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.FlushCone.Cap16.PromoLawsCM
import ConLecheX86.Prove.F11.Blk.InstallFlagsX
import ConLecheX86.Prove.F7.EnvKView
import ConLecheX86.FlushCone.Cap16.PromoteEnvD5
import ConLecheX86.FlushCone.Cap16.PromoteMach
import ConLecheX86.FlushCone.Prove.Cap16.RehashInv
import ConLecheX86.Prove.Env.Push

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP X86WP.Heap SepProp
open X86WP (XHost)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws fvW)
open ConLecheX86.Prove.F0.LayoutMap (LMap)
open ConLecheX86.Compose.OuterCap (theOuterCM)
open ConLecheX86.Cap16.BvarSweep (BvarView)
open ConLecheX86.Prove.Cap16 (RehashView)

namespace ConLecheX86.Prove.Cap16.EnvLegB

open ConLecheX86.Prove.Cap16.PartZero (M3W M3Pure)
open ConLecheX86.Prove.F9.FlushInst (theFlushCM)
open ConLecheX86.Prove.Cap16.PartStep (ICM)
open ConLecheX86.Prove.Cap16.DataCM (dataCM)
open ConLecheX86.Prove.Cap16.PartZavEnv (EnvAtPromoted)

section
variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)
  (W : BvarView (ICM M F11 Front Lw L))
  {RV : RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) W}
  {promote : St → DG (theOuterCM F11 Front M Lw) → St → DG (theOuterCM F11 Front M Lw) → Prop}

end

section Live

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env

variable {st : Store} {fe : EnvV} {img : StoreImg} {ei : EnvImg}

/-- A handle the store shows a node at has an entry. -/
theorem entry_of_node {h : Handle} {v : Node} (hn : st.node? h = some v) : st.nodes[h]? ≠ none := by
  intro hz
  simp [Store.node?, hz] at hn

/-- A handle whose term decodes has an entry. -/
theorem entry_of_decodeE {h : Handle} (hd : (st.decodeE h).isSome = true) : st.nodes[h]? ≠ none := by
  intro hz
  have hv : st.viewE? h = none := by simp [Store.viewE?, Store.node?, hz]
  rw [Store.decodeE.eq_def, hv] at hd
  simp at hd

/-- A handle whose level decodes has an entry. -/
theorem entry_of_decodeL {h : Handle} (hd : (st.decodeL h).isSome = true) : st.nodes[h]? ≠ none := by
  intro hz
  have hv : st.viewL? h = none := by simp [Store.viewL?, Store.node?, hz]
  rw [Store.decodeL.eq_def, hv] at hd
  simp at hd

/-- A name node's handle has an entry. -/
theorem entry_of_isNameN {h : Handle} (hn : IsNameN st h) : st.nodes[h]? ≠ none := by
  obtain ⟨v, hv⟩ := hn
  exact entry_of_node hv

/-- A handle whose name decodes is a name node. -/
theorem isNameN_of_decodeN {h : Handle} (hd : (st.decodeN h).isSome = true) : IsNameN st h := by
  cases hv : st.viewN? h with
  | none =>
    rw [Store.decodeN.eq_def, hv] at hd
    simp at hd
  | some w =>
    refine ⟨w, ?_⟩
    unfold Store.viewN? at hv
    split at hv
    · rename_i v hn
      cases hv
      exact hn
    · cases hv

end Live

/-! ## Part 1's transport: the promotion's rename at a live root -/

section Ren

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Link.Kept (RenAt DecKept)

variable {st st2 : Store} {rho : Handle → Handle}

/-- **The promotion carries a live root's decodes to `rho r`.** This is `d5Env`'s own argument with one premise traded: where that theorem takes
`∀ r, roots r → r < Z → r < P` as a hypothesis, this one derives it from `TiledW`'s
field `z_empty` - no node sits between the promotion top and the scratch base - and the root's own liveness,
which `const_root_live` above gives from four of part 1's fields at the entry state. -/
theorem renAt_of_root {sb P : Nat} {roots : Handle → Prop}
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho roots)
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, roots r → st.nodes[r]? ≠ none)
    {r : Handle} (hr : roots r) : RenAt st st2 rho r := by
  by_cases hZ : sb ≤ r
  · have ag := ((hden r hr).1 hZ).2
    exact ⟨fun y hy => ag.1.trans hy, fun y hy => ag.2.2.2.1.trans hy, fun y hy => ag.2.1.trans hy⟩
  · have hrs : r < sb := Nat.lt_of_not_le hZ
    have hrP : r < P := by
      rcases Nat.lt_or_ge r P with h | h
      · exact h
      · exact absurd (hzemp r h hrs) (hlive r hr)
    exact ConLecheX86.Link.Kept.RenAt.of_kept hkept (by simpa using hrP) ((hden r hr).2 hrs)

theorem low_of_zempty {sb P : Nat} {roots : Handle → Prop}
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, roots r → st.nodes[r]? ≠ none) :
    ∀ r, roots r → r < sb → r < P := by
  intro r hr hrs
  rcases Nat.lt_or_ge r P with h | h
  · exact h
  · exact absurd (hzemp r h hrs) (hlive r hr)

theorem isNameN_ren (hwf : st.WF) {x : Handle} (hren : RenAt st st2 rho x) (hn : IsNameN st x) :
    IsNameN st2 (rho x) := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp (decodeN_of_node hwf hv)
  exact isNameN_of_decodeN (by rw [hren.n N hN]; rfl)

theorem decodeE_ren {x : Handle} (hren : RenAt st st2 rho x) (hd : (st.decodeE x).isSome = true) :
    (st2.decodeE (rho x)).isSome = true := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [hren.e e he]
  rfl

theorem decodeL_ren {x : Handle} (hren : RenAt st st2 rho x) (hd : (st.decodeL x).isSome = true) :
    (st2.decodeL (rho x)).isSome = true := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hd
  rw [hren.l u hu]
  rfl

theorem findV_inv {E : EnvT} {wk : Wk} {n : Handle} {c' : CInfoH}
    (hf : (EnvV.ofT (E.mapH rho) wk).findV st2 n = some c') :
    ∃ (k : Nat) (c : CInfoH), st2.declOf n = k + 1 ∧ E.consts[k]? = some c ∧ c' = c.mapH rho := by
  simp only [EnvV.findV, EnvV.ofT, List.find?_nil, EnvT.findH, EnvT.mapH] at hf
  cases hd : st2.declOf n with
  | zero => rw [hd] at hf; exact absurd hf (by simp)
  | succ i =>
    rw [hd] at hf
    simp only [Array.getElem?_map] at hf
    cases hc : E.consts[i]? with
    | none => rw [hc] at hf; exact absurd hf (by simp)
    | some c =>
      rw [hc] at hf
      exact ⟨i, c, rfl, hc, by simpa using hf.symm⟩

theorem cv_mapH (c : CInfoH) : (c.mapH rho).cv = c.cv.mapH rho := by cases c <;> rfl

/-- A constant of the table is one of its records. -/
theorem const_mem {E : EnvT} {k : Nat} {c : CInfoH} (hc : E.consts[k]? = some c) :
    c ∈ E.consts.toList := by
  obtain ⟨hk, hck⟩ := Array.getElem?_eq_some_iff.mp hc
  exact hck ▸ Array.getElem_mem_toList hk

/-- **The rename carries every handle of a constant of the table**: each is a root of the promotion, each is
live at the entry state, so `renAt_of_root` applies to it. -/
theorem ren_of_const {E : EnvT} {sb P : Nat}
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    {k : Nat} {c : CInfoH} (hc : E.consts[k]? = some c) :
    ∀ x ∈ CInfoH.hs c, RenAt st st2 rho x := by
  intro x hx
  exact renAt_of_root hden hkept hzemp hlive (Or.inl ⟨c, const_mem hc, hx⟩)

theorem cv_hs_mem {c : CInfoH} {x : Handle} (hx : x ∈ CValH.hs c.cv) : x ∈ CInfoH.hs c := by
  cases c with
  | axiomInfo v => exact hx
  | thmInfo v => exact hx
  | defnInfo v y hint => exact List.mem_cons_of_mem _ hx
  | ctorInfo v nP nF T => exact List.mem_cons_of_mem _ hx
  | indInfo v caps => exact List.mem_append_left _ hx
  | recInfo v mI rP isK rules => exact List.mem_append_left _ hx

theorem decodeN_ren {x : Handle} (hren : RenAt st st2 rho x) (hd : (st.decodeN x).isSome = true) :
    (st2.decodeN (rho x)).isSome = true := by
  obtain ⟨N, hN⟩ := Option.isSome_iff_exists.mp hd
  rw [hren.n N hN]
  rfl

end Ren

section Fields

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Link.Kept (RenAt DecKept)

variable {st st2 : Store} {rho : Handle → Handle} {E : EnvT} {wk : Wk} {sb P : Nat}
  {img : StoreImg} {ei : EnvImg}

/-! ### The table side: a table of the view is one of its constants' -/

/-- A found table is one of the view's tables. -/
theorem findTableV_mem {V : EnvV} {T : Handle} {tb : ProjTableH}
    (hf : V.findTableV st T = some tb) : tb ∈ V.base.tables.toList := by
  simp only [EnvV.findTableV] at hf
  split at hf
  · exact List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
  · exact absurd hf (by simp)

/-- **The rename carries every handle of a table of the view.** -/
theorem ren_of_table
    (hden : ConLecheX86.Cap16.capPromote_denote st st2 sb st2.top rho
      (ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList))
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hzemp : ∀ h : Handle, P ≤ h → h < sb → st.nodes[h]? = none)
    (hlive : ∀ r, ConLecheX86.Model.Cap16.promoteRoots E.consts.toList E.tables.toList r →
      st.nodes[r]? ≠ none)
    {t : ProjTableH} (htm : t ∈ E.tables.toList) :
    ∀ x ∈ ProjTableH.hs t, RenAt st st2 rho x :=
  fun _ hx => renAt_of_root hden hkept hzemp hlive (Or.inr ⟨t, htm, hx⟩)

end Fields

section Pins

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Kept (DecKept)

variable {st st2 : Store} {hs : List (BitVec 32)} {P : Nat}

/-- A handle whose node the two stores agree on decodes to the same STRING: `decodeS` is `viewS?`, which reads
the node at the handle and nothing else. -/
theorem decodeS_keep {h : Handle} (hnode : st2.node? h = st.node? h) :
    st2.decodeS h = st.decodeS h := by
  simp only [Store.decodeS, Store.viewS?, hnode]

theorem pinsOK_promoted
    (hkept : DecKept st st2 (fun h => decide (h < P)))
    (hnode : ∀ h, h < P → st2.node? h = st.node? h)
    (hbi : ConLecheX86.Prove.F9.PinsLow hs P)
    (h : ConLecheX86.Prove.F9.Pin.PinsOK st hs) :
    ConLecheX86.Prove.F9.Pin.PinsOK st2 hs := by
  refine ⟨h.1, ?_⟩
  intro i v hv
  have hd := h.2 i v hv
  cases v with
  | r x => exact hd
  | s x =>
    have hlt := hbi i _ hv (by nofun)
    show st2.decodeS _ = some x
    rw [decodeS_keep (hnode _ hlt)]
    exact hd
  | n x => exact hkept.n _ _ (decide_eq_true (hbi i _ hv (by nofun))) hd
  | l x => exact hkept.l _ _ (decide_eq_true (hbi i _ hv (by nofun))) hd
  | ls x => exact hkept.ls _ _ (decide_eq_true (hbi i _ hv (by nofun))) hd
  | e x => exact hkept.e _ _ (decide_eq_true (hbi i _ hv (by nofun))) hd

end Pins

section Inst

open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.F7 ConLecheX86.Prove.Env
open ConLecheX86.Link.Kept (DecKept)
open ConLecheX86.Prove.F9.FlushInst (KeepW capViewCM)
open ConLecheX86.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.Prove.Cap16.PartStep (promoteCM)
open ConLecheX86.Prove.Cap16.PartLaws (rvC)

variable [XHost] (M : LMap) (F11 Front : Outer) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLaws rd room cap preB)
  {RV : RehashView (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L) (bvarViewCM M F11 Front Lw L)}

end Inst

end ConLecheX86.Prove.Cap16.EnvLegB

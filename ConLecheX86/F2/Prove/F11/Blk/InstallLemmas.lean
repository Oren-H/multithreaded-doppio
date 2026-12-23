import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.F11.Blk.InstallLemmas

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.Env.Block

namespace ConLecheX86.F2.Prove.F11.Blk.IPfx
open_if_ns ConLecheX86.Prove.F11.Blk.IPfx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk

/-! ## The view -/

/-! ## Framing ENV's words above `et` -/

/-- A prefix CREC's offset lies below `et` (with its six header words). -/
theorem envRep_off_bound {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (h : EnvRep st V img e)
    {k o : Nat} (ho : e.off[k]? = some o) : ∃ c, V.base.consts[k]? = some c ∧ o + 6 ≤ e.et := by
  have hk : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  rw [h.off_len] at hk
  refine ⟨V.base.consts[k], Array.getElem?_eq_getElem hk, ?_⟩
  exact (h.crec k _ o (Array.getElem?_eq_getElem hk) ho).1

theorem envRep_frame_ews {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {ws : List (BitVec 64)}
    (h : EnvRep st V img e) (hl : ws.length = e.ews.length) (ha : AgreeBelow e.ews ws e.et) :
    EnvRep st V img { e with ews := ws } where
  et_pos := h.et_pos
  et_le := by show e.et ≤ ws.length; rw [hl]; exact h.et_le
  ews_cap := by show ws.length < 2 ^ 32; rw [hl]; exact h.ews_cap
  rt_le := h.rt_le
  eb_geom := by show 0 < e.eb.toNat ∧ e.eb.toNat + 8 * ws.length ≤ 2 ^ 64; rw [hl]; exact h.eb_geom
  rb_geom := h.rb_geom
  ob_geom := h.ob_geom
  rb_eb := h.rb_eb
  ows_len := h.ows_len
  mws_len := h.mws_len
  rws_len := h.rws_len
  off_len := h.off_len
  off_pos := h.off_pos
  off_mono := h.off_mono
  crec k c o hc ho := (h.crec k c o hc ho).frame ha
  word := h.word
  decl_name := h.decl_name
  own_decl := h.own_decl
  name := h.name
  tile k o ho := by
    obtain ⟨_, _, hb⟩ := envRep_off_bound h ho
    show o + crecSize ws o = (e.off[k + 1]?).getD e.et
    rw [ConLecheX86.Prove.F11.Blk.IPfx.crecSize_frame ha (by omega)]
    exact h.tile k o ho
  own := h.own
  tables := by
    show V.base.tables.toList = (List.range V.base.consts.size).filterMap (tableOfK V ws e.off)
    rw [h.tables]
    apply ConLecheX86.Prove.F11.Blk.IPfx.fm_congr
    intro k _
    unfold tableOfK
    cases hc : V.base.consts[k]? with
    | none => rfl
    | some c =>
      cases ho : e.off[k]? with
      | none => rfl
      | some o =>
        dsimp only
        have hb := (h.crec k c o hc ho).1
        exact (ConLecheX86.Prove.F11.Blk.IPfx.tabOf_frame c ha hb (fun h4 h5 => h.tables_in k c o hc ho h4 h5)).symm
  tables_in k c o hc ho := by
    have hb := (h.crec k c o hc ho).1
    show kindOf ws o = 4 → c5Of ws o ≠ 0 → c5Of ws o + tableWords (fld (ws.getD (c5Of ws o) 0) 32 32) ≤ e.et
    rw [ConLecheX86.Prove.F11.Blk.IPfx.kindOf_frame ha (by omega), ConLecheX86.Prove.F11.Blk.IPfx.c5Of_frame ha (by omega)]
    intro h4 h5
    have hin := h.tables_in k c o hc ho h4 h5
    have hlt : c5Of e.ews o < e.et := by unfold tableWords at hin; omega
    rw [ha _ hlt]
    exact hin
  n_le := h.n_le
  ovl_len := h.ovl_len
  ovl := h.ovl
  map := by show e.mws = mapAt { e with ews := ws } e.n; rw [ConLecheX86.Prove.F11.Blk.IPfx.mapAt_ews]; exact h.map
  probe j hj := by
    show entSlot e j < SLOTS ∧ ProbeEnd (mapAt { e with ews := ws } j) (entName e j) (entSlot e j) ∧
      entPrev e j = (mapAt { e with ews := ws } j).getD (entSlot e j) 0
    rw [ConLecheX86.Prove.F11.Blk.IPfx.mapAt_ews]; exact h.probe j hj
  fresh := h.fresh
  laid k c o hc ho := ConLecheX86.F2.Prove.Env.Laid.laid_frame h ha hc ho
  w0 := by
    have hw : ws.getD (0 + 0 / 2) 0 = e.ews.getD (0 + 0 / 2) 0 := ha _ (by have := h.et_pos; omega)
    have hz := h.w0
    show ConLecheX86.Prove.Env.u32At ws 0 0 = 0
    unfold ConLecheX86.Prove.Env.u32At at hz ⊢
    rw [hw]; exact hz
  thm0 k o ho hk := by
    obtain ⟨c, -, hb⟩ := envRep_off_bound h ho
    have hwo : ws.getD o 0 = e.ews.getD o 0 := ha o (by omega)
    have hw2 : ws.getD (o + 2 + 1 / 2) 0 = e.ews.getD (o + 2 + 1 / 2) 0 := ha _ (by omega)
    have hk' : kindOf e.ews o = 3 := by unfold kindOf at hk ⊢; rw [← hwo]; exact hk
    have hz := h.thm0 k o ho hk'
    show ConLecheX86.Prove.Env.u32At ws (o + 2) 1 = 0
    unfold ConLecheX86.Prove.Env.u32At at hz ⊢
    rw [hw2]; exact hz

/-! ## The chain -/

/-- `nwFold` keeps the arena's length. -/
theorem nwFold_length (ews : List (BitVec 64)) : ∀ (ws : List (BitVec 32)) (offs : List Nat),
    (ConLecheX86.F2.Prove.Env.Block.nwFold ews ws offs).length = ws.length
  | _, [] => rfl
  | ws, o :: offs => by
    show (ConLecheX86.F2.Prove.Env.Block.nwFold ews
      (ConLecheX86.F2.Prove.Env.Block.setNW ws (ConLecheX86.Prove.Env.Block.nameAt ews o) o) offs).length = _
    rw [nwFold_length ews _ offs, ConLecheX86.F2.Prove.Env.Block.setNW_length]

/-- A handle with an entry in a well-formed store lies below `top` and has a node. -/
theorem live_of_nodes {st : Store} (hwf : st.WF2) {h : Handle} (hn : (st.nodes[h]?).isSome = true) :
    h < st.top ∧ (st.node? h).isSome = true := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  exact ⟨lt_top_of_nodes hwf.toWF hent, by simp [Store.node?, hent]⟩

/-- A level handle that decodes is live (`FireLive`'s levels). -/
theorem live_of_decodeL {st : Store} (hwf : st.WF2) {h : Handle} (hd : (st.decodeL h).isSome = true) :
    h < st.top ∧ (st.node? h).isSome = true :=
  live_of_nodes hwf (ConLecheX86.Link.isSome_nodes_of_decodeL hd)

/-- A pin handle that decodes is live (`FireLive`'s pins). -/
theorem live_of_decodeE {st : Store} (hwf : st.WF2) {h : Handle} (hd : (st.decodeE h).isSome = true) :
    h < st.top ∧ (st.node? h).isSome = true :=
  live_of_nodes hwf (ConLecheX86.Link.isSome_nodes_of_decodeE hd)

theorem fireDead_of_fireAt {ws : List (BitVec 64)} {st : Store} {lim o : Nat} {fv : RecRuleFireH}
    (hwf : st.WF2)
    (hA : kindOf ws o = 6 → Laid.FireWalked ws o →
      ConLecheX86.Prove.Env.FireAt ws lim (Laid.fireBase ws o) fv)
    (hF : ConLecheX86.Prove.F7.FireLive st fv) : Laid.FireDead ws st o := by
  intro hk hw _
  have hfa := hA hk hw
  have hb := hw.1
  cases fv with
  | plain =>
    have h0 : Laid.fireBase ws o = 0 := hfa
    apply absurd h0
    simp only [Laid.fireBase, Laid.rulesExtent]
    omega
  | levels lvls =>
    obtain ⟨-, -, hkb, hlen, hrd⟩ := hfa
    have hlv : Laid.fireLv ws o = lvls.length := hlen
    refine ⟨fun _ i hi => ?_, fun h1 => absurd (h1.symm.trans hkb) (by decide)⟩
    rw [hlv] at hi
    rw [hrd i hi]
    exact live_of_decodeL hwf (hF lvls[i] (List.getElem_mem hi))
  | nested lvls pins =>
    obtain ⟨-, -, -, hlen, hrd, hpl⟩ := hfa
    have hlv : Laid.fireLv ws o = lvls.length := hlen
    refine ⟨fun _ i hi => ?_, fun _ i hi => ?_⟩
    · rw [hlv] at hi
      rw [hrd i hi]
      exact live_of_decodeL hwf (hF.1 lvls[i] (List.getElem_mem hi))
    · have hp : Laid.firePin ws o = Laid.fireBase ws o + 1 + (lvls.length + 1) / 2 := by
        show Laid.fireBase ws o + 1 + (Laid.fireLv ws o + 1) / 2 = _
        rw [hlv]
      rw [hp] at hi ⊢
      rw [hpl.2.1] at hi
      rw [hpl.2.2 i hi]
      exact live_of_decodeE hwf (hF.2 pins[i] (List.getElem_mem hi))

/-- **One area-1 make extends the hand-out**: an old record keeps its own, since its statement already
quantifies over the later words, and the new record gets one from `CrecLaidW`'s fire conjunct and `FireLive` of
the make's `fv`. -/
theorem blockFire_step {e : EnvImg} {j0 sz : Nat} {L : List CInfoH} {c : CInfoH} {tb : Option ProjTableH}
    {ws' : List (BitVec 64)} {fv : RecRuleFireH} {st : Store} (hwf : st.WF2) (hB : BlockAt e.ews e.et j0 L)
    (hm : CrecMadeE e ws' sz c tb fv) (hFi : ConLecheX86.Prove.F11.Blk.IPfx.BlockFire e.ews e.et j0 L.length st)
    (hF : ConLecheX86.Prove.F7.FireLive st fv)
    (hoffs : chainOffs ws' j0 (L.length + 1) = chainOffs e.ews j0 L.length ++ [e.et]) :
    ConLecheX86.Prove.F11.Blk.IPfx.BlockFire ws' (e.et + sz) j0 (L.length + 1) st := by
  obtain ⟨-, -, ha, -, hsz, hcr, -, hL⟩ := hm
  have hlen : (chainOffs e.ews j0 L.length).length = L.length := chainOffs_length _ _ _
  have h6 : 6 ≤ crecSize ws' e.et := hL.1.1.1
  intro i o ho ws st' hag htop hnode
  rw [hoffs] at ho
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left (by rw [hlen]; exact hi)] at ho
    exact hFi i o ho ws st' (fun j hj => (hag j (by omega)).trans (ha j hj)) htop hnode
  · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at ho
    have hi' : i - L.length = 0 := by
      rcases Nat.eq_zero_or_pos (i - L.length) with h0 | h0
      · exact h0
      · rw [List.getElem?_eq_none (by simp; omega)] at ho; cases ho
    rw [hi'] at ho
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
    subst ho
    exact (fireDead_of_fireAt hwf hL.2.2 hF).frame hcr hL.1.1
      (Laid.tileAgree_of_below (by omega) h6 (by omega) hag) htop hnode

end ConLecheX86.F2.Prove.F11.Blk.IPfx

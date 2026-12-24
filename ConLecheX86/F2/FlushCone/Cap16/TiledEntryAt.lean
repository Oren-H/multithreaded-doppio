import ConLecheX86.F2.Prove.Head.KnotB
import ConLecheX86.F2.M4a.FrontPacked
import ConLecheX86.F2.FlushCone.Cap16.FlushTiledEntry
import ConLecheX86.F2.FlushCone.Cap16.PartRetopEntry
import ConLecheX86.F2.Prove.F9.ClCheckCapLiveRetopAt
import ConLecheX86.F2.Prove.F9.AcceptTAtAt
import ConLecheX86.F2.FlushCone.Cap16.HtFront
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM tiles_of_node_below theFlushCM)
open ConLecheX86.F2.Prove.F9.ClCheckCap (retopSt GtRSmAt RetopHypAt movedG tierOkSm)
open ConLecheX86.F2.Prove.Cap16.PartTiled (movedG_env scanBelow_at_top)
open ConLecheX86.F2.Flush.Tiers (scrBase SecondRun zoneU zoneU_ge)

namespace ConLecheX86.F2.Prove.Cap16.TiledEntryAt

section
variable [XHost] [SecondRun] {L2 : Lim2} {F11 Front : Outer L2} {M : LMap} {Ln : Nat}
  {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray}

theorem tiled_entry_cmAt (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)
    {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState}
    (hinitS : ∀ n st, (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)).store (ini n st) = st)
    (hinit : ConLecheX86.Link.InitOK (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
      (ConLecheX86.Link.KOKB false) ini)
    (hini2 : ∀ n st, (ini n st).pair2 = ∅)
    {S B : BitVec 64} {σ : St L2} {g g' : DG (theOuterCM F11 Front M Ln)}
    (hG : GtRSmAt M L2 rd room cap preB ini F11 Front Ln S B σ g g')
    (hes : (capViewCM F11 Front M Ln).es g'.o = g'.w.env.eb + BitVec.ofNat 64 (8 * g'.w.env.et))
    (hetb : 8 * g'.w.env.et < 2 ^ 64)
    (hfit : g'.w.env.eb.toNat + 8 * g'.w.env.ews.length < 2 ^ 64)
    (hzr : M.arenaLimit + zoneU + 2 ≤ M.arenaWords) :
    TiledW (capViewCM F11 Front M Ln) (retopSt M.arenaWords σ) g' := by
  obtain ⟨wt, rfl, hR, htie⟩ := hG
  obtain ⟨b, pb, rs, hfr⟩ := hR.front
  have hwf : σ.core.store.WF := hR.rep.1.wf
  have hwf2 : σ.core.store.WF2 := hR.rep.1.wf2
  have htop : g.w.img.top = σ.core.store.top := hR.rep.1.top
  have hok : scrBase σ.core.store.top ≤ M.arenaWords := hR.tier
  have hAW2 : M.arenaWords ≤ ConLecheX86.F2.Model.Layout.C_ARENA_WORDS := hR.words
  have hC2 : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS = 2 ^ 32 := rfl
  have hC : ConLecheX86.Model.Layout.C_ARENA_WORDS = 2 ^ 32 := rfl
  have hAW : M.arenaWords ≤ ConLecheX86.Model.Layout.C_ARENA_WORDS := by omega
  have hle : σ.core.store.top ≤ scrBase σ.core.store.top := Nat.le_add_right _ _
  have hlt : σ.core.store.top < 2 ^ 64 := by omega
  have hslt : scrBase σ.core.store.top < 2 ^ 64 := by omega
  have hpt : (capViewCM F11 Front M Ln).pt (movedG F11 Front M Ln g wt).o = σ.core.store.top := by
    show (BitVec.ofNat 64 g.w.img.top).toNat = _
    rw [htop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hsb : (capViewCM F11 Front M Ln).sb (movedG F11 Front M Ln g wt).o = scrBase σ.core.store.top := by
    show (BitVec.ofNat 64 (scrBase g.w.img.top)).toNat = _
    rw [htop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslt]
  have hT0 : σ.core.store.TiledS2 σ.core.store.top :=
    ConLecheX86.Link.frontH_tiledS2F2 (C := knotCoreF2 L2 (knotBodiesF2 L2)) (prep := Prep.prepH)
      (init := ini) hinitS hfr
  have hnode : ∀ h, (retopSt M.arenaWords σ).rs.store.node? h = σ.core.store.node? h :=
    fun h => ConLecheX86.Link.retop_node? hwf _ _ h
  have hbelow : ∀ {c : Handle}, (σ.core.store.nodes[c]?).isSome = true → c < σ.core.store.top := by
    intro c hc
    obtain ⟨ent, he⟩ := Option.isSome_iff_exists.mp hc
    exact hwf.lt_top he
  obtain ⟨P, hB⟩ :=
    ((ConLecheX86.F2.Prove.F9.AcceptTAtAt.linksM3RAt L2 hrd h1 h2 hinitS hinit).front hfr).1
  have hscan : ConLecheX86.F2.Prove.F9.FlushInst.scanW (capViewCM F11 Front M Ln)
      (movedG F11 Front M Ln g wt) = (movedG F11 Front M Ln g wt).w.env.et := by
    unfold ConLecheX86.F2.Prove.F9.FlushInst.scanW
    rw [hes, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hetb]
    first
      | omega
      | exact Nat.mul_div_cancel_left _ (by omega)
  have hEnv := hR.rep.2.2.1
  have hA32 : M.arenaWords ≤ 2 ^ 32 := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hpt]; exact tiles_of_node_below (fun h _ => hnode h) hT0
  · rw [hpt]; exact hwf.top_pos
  · rw [hpt, hsb]; exact hle
  · rw [hsb]; omega
  · rw [hsb]
    show scrBase σ.core.store.top ≤ M.arenaWords
    exact hok
  · rw [hpt]
    refine ⟨fun k => ?_, ?_, ?_⟩
    · show σ.wk.get k < σ.core.store.top
      have hk : σ.core.store.decodeN (σ.wk.get k) = some k.name := hR.rep.2.2.2.1.wkOK k
      exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeN (by rw [hk]; rfl))
    · show σ.inl.1 < σ.core.store.top
      have hk : σ.core.store.decodeN σ.inl.1 = some .anonymous := hB.inl.anon
      exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeN (by rw [hk]; rfl))
    · show σ.inl.2 < σ.core.store.top
      have hk : σ.core.store.decodeL σ.inl.2 = some .zero := hB.inl.lzero
      exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeL (by rw [hk]; rfl))
  ·
    rw [hes, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hetb]
    exact ⟨(movedG F11 Front M Ln g wt).w.env.et, rfl⟩
  ·
    rw [hes, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hetb]
    first
      | omega
      | exact Nat.le_of_eq (Nat.mul_div_cancel_left _ (by omega))
  ·
    exact hfit
  ·
    rw [hscan, movedG_env, hsb]
    exact scanBelow_at_top (s := σ) hwf2 hEnv.rep hEnv.envDec hle
  ·
    intro h h1 _
    rw [hpt] at h1
    rw [ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt_store]
    exact ConLecheX86.F2.Prove.Cap16.RetopEntry.z_empty_of_top h1
  ·
    rw [hsb, ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt_store]
    exact ConLecheX86.F2.Prove.Cap16.RetopEntry.sb_top_entry _ _ _
  ·
    rw [ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt_store]
    exact ConLecheX86.F2.Prove.Cap16.RetopEntry.stok_entry hwf2 hle hok hA32
  ·
    intro k c hc
    exact absurd hc (ConLecheX86.F2.Prove.Cap16.StepFront.frontH_no_const
      (C := knotCoreF2 L2 (knotBodiesF2 L2)) (prep := Prep.prepH) (init := ini) hfr)
  ·
    intro k o hoff
    exfalso
    have hlen : (movedG F11 Front M Ln g wt).w.env.off.length = 0 := by
      rw [movedG_env, hEnv.rep.off_len]
      show σ.env.consts.size = 0
      rw [ConLecheX86.F2.Prove.Cap16.StepFront.frontH_env_empty (C := knotCoreF2 L2 (knotBodiesF2 L2))
        (prep := Prep.prepH) (init := ini) hfr]
      rfl
    rw [List.getElem?_eq_none (by omega)] at hoff
    exact nomatch hoff
  ·
    have hae : (capViewCM F11 Front M Ln).ae (movedG F11 Front M Ln g wt).o
        = (capViewCM F11 Front M Ln).ae g.o := by
      unfold ConLecheX86.F2.Prove.F9.ClCheckCap.movedG
      exact congrArg (fun b : BitVec 64 => b.toNat)
        ConLecheX86.F2.Prove.F9.ClCheckCap.movedGV_arenaEnd
    rw [ConLecheX86.F2.Prove.F9.ClCheckCap.retopSt_cap, hae]
    exact (htie.arenaEnd_toNat hAW).symm
  ·
    rw [hpt]
    obtain ⟨nil, hn, ht, hf⟩ := hR.rep.2.2.2.2.2.bools
    have hlow : ∀ {c : Handle} {v : Node}, σ.core.store.node? c = some v → c < σ.core.store.top := by
      intro c v hc
      apply hbelow
      first
        | simpa [Store.node?] using congrArg Option.isSome hc
        | (unfold Store.node? at hc
           cases e : σ.core.store.nodes[c]? with
           | none => simp [e] at hc
           | some _ => rfl)
    exact ⟨nil, _, _, hlow hn, hlow ht, hlow hf, (hnode nil).trans hn, (hnode _).trans ht, (hnode _).trans hf⟩
  ·
    exact ⟨(ConLecheX86.Link.retop_decodeN hwf _ _ _).trans hB.inl.anon,
      (ConLecheX86.Link.retop_decodeL hwf _ _ _).trans hB.inl.lzero, hB.inl.ctx⟩
  ·
    rw [hpt]
    intro i v hv hr
    have hd := (ConLecheX86.Prove.F9.Pin.decAt_closed hB.inl.ctx).mp (hR.rep.2.2.2.1.bi.2 i v hv)
    cases v with
    | s x => exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeS (Option.isSome_iff_exists.mpr ⟨x, hd⟩))
    | n x => exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeN (Option.isSome_iff_exists.mpr ⟨x, hd⟩))
    | l x => exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeL (Option.isSome_iff_exists.mpr ⟨x, hd⟩))
    | ls x => exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeLs (Option.isSome_iff_exists.mpr ⟨x, hd⟩))
    | e x => exact hbelow (ConLecheX86.Link.isSome_nodes_of_decodeE (Option.isSome_iff_exists.mpr ⟨x, hd⟩))
    | r x => exact absurd rfl (hr x)
  ·
    rw [hpt]
    have hfp : ConLecheX86.Model.Store.PadsOK2 σ.core.store g.w.img.us := hR.pads
    have hok0 : ConLecheX86.Prove.Store.StoreImgOK2 σ.core.store g.w.img := hR.rep.1
    have hlen : g.w.img.us.length = σ.core.store.cap := hok0.arena.len
    have htle : σ.core.store.top ≤ σ.core.store.cap := hok0.wf2.top_le
    have htp : 0 < σ.core.store.top := hok0.wf2.toWF.top_pos
    show ConLecheX86.Model.Store.EdgeZAt _ (g.w.img.us ++ wt) _
    refine ConLecheX86.F2.Prove.F9.FlushInst.edgeZAt_of_below
      (ConLecheX86.Model.Store.TopEdgeZ2.edgeZAt hfp.2) (fun h _ => hnode h) ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  ·
    rw [hpt]
    have hfp : ConLecheX86.Model.Store.PadsOK2 σ.core.store g.w.img.us := hR.pads
    have hok0 : ConLecheX86.Prove.Store.StoreImgOK2 σ.core.store g.w.img := hR.rep.1
    have hlen : g.w.img.us.length = σ.core.store.cap := hok0.arena.len
    have htle : σ.core.store.top ≤ σ.core.store.cap := hok0.wf2.top_le
    show ConLecheX86.Model.Store.PadsBelow _ (g.w.img.us ++ wt) _
    refine ConLecheX86.Model.Store.PadsBelow.of_below
      (ConLecheX86.Model.Store.PadsBelow.of_padsZero2N hfp.1 (Nat.le_refl _))
      (ConLecheX86.Model.Store.TopEdgeZ2.edgeZAt hfp.2) (fun h _ => hnode h) ?_
    intro u hu
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  ·
    rw [hpt, hsb]
    refine ConLecheX86.Prove.Store.RoomAt.of_room ?_
    exact Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ ConLecheX86.F2.Flush.Tiers.R0CAP16.C_PROMO_Z) zoneU_ge) σ.core.store.top
  ·
    rw [hsb]
    have htle : σ.core.store.top ≤ M.arenaLimit := by rw [← hR.cap]; exact hR.rep.1.wf2.top_le
    have hae : (capViewCM F11 Front M Ln).ae (movedG F11 Front M Ln g wt).o = M.arenaWords := by
      show (movedG F11 Front M Ln g wt).o.2.arenaEnd.toNat = _
      rw [show (movedG F11 Front M Ln g wt).o.2.arenaEnd = g.o.2.arenaEnd from
        ConLecheX86.F2.Prove.F9.ClCheckCap.movedGV_arenaEnd]
      exact htie.arenaEnd_toNat hAW
    rw [hae]
    show σ.core.store.top + zoneU + 2 ≤ M.arenaWords
    omega
  ·
    rw [hpt]
    show g.w.img.fl ≤ _
    rw [← hR.rep.1.top]; exact hR.rep.1.floor
  ·
    obtain ⟨n, st, hcore⟩ := ConLecheX86.F2.Prove.Cap16.StepFront.frontH_core
      (C := knotCoreF2 L2 (knotBodiesF2 L2)) (prep := Prep.prepH) (init := ini) hfr
    refine ConLecheX86.Link.RState.second_of_empty ?_
    show σ.core.pair2 = ∅
    rw [hcore]; exact hini2 n st

/-- **The front's three ENV facts move with the retop, at the twin relation**. -/
theorem frontEnv_movedAt {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState}
    {S B : BitVec 64} {σ : St L2} {g g' : DG (theOuterCM F11 Front M Ln)}
    (hG : GtRSmAt M L2 rd room cap preB ini F11 Front Ln S B σ g g')
    (h : ConLecheX86.F2.Prove.Cap16.HtFront.FrontEnvW g) :
    ConLecheX86.F2.Prove.Cap16.HtFront.FrontEnvW g' := by
  obtain ⟨wt, rfl, _⟩ := hG
  unfold ConLecheX86.F2.Prove.Cap16.HtFront.FrontEnvW at h ⊢
  obtain ⟨hes, hetb, hfit⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [ConLecheX86.F2.Prove.Cap16.HtFront.es_movedG, movedG_env]
    exact hes
  · rw [movedG_env]
    exact hetb
  · rw [movedG_env]
    exact hfit

theorem tiledW_frontAt (hrd : ConLecheX86.Link.Renum.ReaderLinks rd) (h1 : 1 ≤ cap) (h2 : cap ≤ 2 ^ 32)
    {ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState}
    (hinitS : ∀ n st, (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2)).store (ini n st) = st)
    (hinit : ConLecheX86.Link.InitOK (ConLecheX86.Model.knotCoreF2 L2 (ConLecheX86.Model.knotBodiesF2 L2))
      (ConLecheX86.Link.KOKB false) ini)
    (hini2 : ∀ n st, (ini n st).pair2 = ∅)
    {S B : BitVec 64} {σ : St L2} {g g' : DG (theOuterCM F11 Front M Ln)}
    (hG : GtRSmAt M L2 rd room cap preB ini F11 Front Ln S B σ g g')
    (h : ConLecheX86.F2.Prove.Cap16.HtFront.FrontEnvW g)
    (hzr : M.arenaLimit + zoneU + 2 ≤ M.arenaWords) :
    TiledW (capViewCM F11 Front M Ln) (retopSt M.arenaWords σ) g' := by
  obtain ⟨hes, hetb, hfit⟩ := frontEnv_movedAt hG h
  exact tiled_entry_cmAt hrd h1 h2 hinitS hinit hini2 hG hes hetb hfit hzr

end

end ConLecheX86.F2.Prove.Cap16.TiledEntryAt

import ConLecheX86.F2.FlushCone.Cap16.TopValueInv
import ConLecheX86.F2.FlushCone.Cap16.PromoteTopInv
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Flush.PromoteGo2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.TiledEnd2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.FlushCone.Cap16.PartPromoteEntryInv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open X86WP
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvGeom kindOf c5Of tableAt tableOfK)
open ConLecheX86.F2.Prove.Env (EnvRep)

namespace ConLecheX86.F2.Prove.Cap16.Top.Entry54

open ConLecheX86.Prove.Cap16.Top (mapCv TabRow IsMapH not_isMapH_id)
open ConLecheX86.Prove.Cap16.Top.Entry54 (cv_mapH_id fire_mapH_id rule_mapH_id rule_mapH_id_fun caps_mapH_id
  cinfo_mapH_id ptab_mapH_id opt_mapH_id opt_map_self litres_cap)
open ConLecheX86.F2.Prove.Cap16.Top
open ConLecheX86.F2.Flush.Promote

variable [XHost]

/-! ## The zone store and the entry ghost -/

/-- The store the makers start from: `x.stc` with its capacity cut to `S_PROMO_LIMIT` (`CutStoreOK2.imgok`/`vok`
are stated at it). -/
def zoneSt {V : Tables2} (x : PromoArgs2 V) : Store := { x.stc with cap := x.pl }

def entryGhostZ {V : Tables2} (x : PromoArgs2 V) (sc : Scr V) : Ghost V where
  st := zoneSt x
  img := zoneImg x
  vi := x.vi
  e := x.e
  V := x.fe.base
  rho := id
  i := x.ss
  sc := sc

structure EntryArgs {V : Tables2} (x : PromoArgs2 V) : Prop where
  below_scan : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c →
    x.e.off[k]? = some o → o < x.ss → ∀ h ∈ CInfoH.hs c, h < x.sb
  below_scan_tab : ∀ (k : Nat) (c : CInfoH) (o : Nat) (tb : ProjTableH),
    x.fe.base.consts[k]? = some c → x.e.off[k]? = some o → o < x.ss →
      tableOfK x.fe x.e.ews x.e.off k = some tb → ∀ h ∈ ProjTableH.hs tb, h < x.sb
  imgok : StoreImgOK2 (zoneSt x) (zoneImg x)
  lit : LitResOK x.stc x.lr
  vok : V.ok (zoneSt x) (zoneImg x) x.vi
  rep : EnvRep x.stc ⟨x.fe.base, [], x.fe.wk⟩ (zoneImg x) x.e
  nodes_below : ∀ h : Handle, h < x.P → x.stc.nodes[h]? = x.st.nodes[h]?
  /-- The cut keeps the open variables (`CutAt.ctx`). -/
  ctx : x.stc.ctx = x.st.ctx
  packed : Packed2 x.stc x.img.us
  top : x.stc.top = x.P

/-! ## Facts that read the store only through `node?` and `declOf` do not see the capacity -/

theorem envRep_cap {st : Store} {V : ConLecheX86.Model.EnvV} {img : StoreImg2} {e : EnvImg}
    (hR : EnvRep st V img e) (c : Nat) : EnvRep { st with cap := c } V img e :=
  { et_pos := hR.et_pos, et_le := hR.et_le, ews_cap := hR.ews_cap, rt_le := hR.rt_le, eb_geom := hR.eb_geom,
    rb_geom := hR.rb_geom, ob_geom := hR.ob_geom, rb_eb := hR.rb_eb,
    ows_len := hR.ows_len, mws_len := hR.mws_len, rws_len := hR.rws_len, off_len := hR.off_len,
    off_pos := hR.off_pos, off_mono := hR.off_mono, crec := hR.crec, word := hR.word, decl_name := hR.decl_name,
    own_decl := hR.own_decl, name := hR.name, tile := hR.tile, own := hR.own, tables := hR.tables,
    tables_in := hR.tables_in, n_le := hR.n_le, ovl_len := hR.ovl_len, ovl := hR.ovl, map := hR.map,
    probe := hR.probe, fresh := hR.fresh,
    laid := hR.laid, w0 := hR.w0, thm0 := hR.thm0 }

omit [XHost] in
/-- **The tiling, from the units to the store, across the capacity change**: the unit-list tiling `Tiles2` (nodes, and pads whose tag byte is 0) gives the store-only `TilesS2`
(nodes, and pads) of the same store with any capacity; neither reads `cap`, and `TilesS2` drops the pad bytes. -/
theorem tiles_cap {st : Store} {us : List (BitVec 32)} {a b : Nat} (h : Tiles2 st us a b) (c : Nat) :
    ({ st with cap := c } : Store).TilesS2 a b := by
  induction h with
  | refl a => exact .refl a
  | node a b ent he _ ih => exact .node a b ent he ih
  | pad a b hodd hnone _ _ ih => exact .pad a b hodd hnone ih

omit [XHost] in
/-- **The pads of a unit tiling have tag byte 0**: every pad unit in `[a, b)` (`PadAt`: odd, no node covers
it) is met by the walk as a pad step, whose tag byte `Tiles2` fixes to 0; inside a node step the unit is covered. -/
theorem tiles_pads {st : Store} {us : List (BitVec 32)} {a b : Nat} (h : Tiles2 st us a b) :
    ∀ u, a ≤ u → u < b → st.PadAt u → (us.getD u 0).toNat % 256 = 0 := by
  induction h with
  | refl a => intro u h1 h2; lia
  | node a b ent hn _ ih =>
    intro u hau hub hpad
    by_cases hu : u < a + ent.node.units
    · exact absurd ⟨hau, hu⟩ (hpad.2 a ent hn)
    · exact ih u (by lia) hub hpad
  | pad a b _ _ htag _ ih =>
    intro u hau hub hpad
    rcases Nat.eq_or_lt_of_le hau with rfl | hlt
    · exact htag
    · exact ih u hlt hub hpad

theorem renOK_low {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V} {h : Handle} (hid : gh.rho h = h)
    (hlt : h < x.sb) : RenOK x gh h := by
  unfold RenOK
  exact ⟨fun hle => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle)).elim, fun _ => hid⟩

theorem tableOfK_at {V : Tables2} {x : PromoArgs2 V} {k o : Nat} {c : CInfoH}
    (hc : x.fe.base.consts[k]? = some c) (ho : x.e.off[k]? = some o) (h4 : kindOf x.e.ews o = 4)
    (h5 : c5Of x.e.ews o ≠ 0) : tableOfK x.fe x.e.ews x.e.off k = some (entryTab x o c) := by
  unfold tableOfK
  rw [hc, ho]
  exact ite_eq_left ⟨h4, h5⟩

/-! ## The entry invariant -/

theorem entry_inv {V : Tables2}
    (hP : ∀ {st : Store} {img : StoreImg2} {vi : V.Img}, V.ok st img vi → PayloadOK2 st img.us)
    (x : PromoArgs2 V) (sc : Scr V) (hsc : SrcIs V x.st x.sb sc) (hold : sc.old = scrW x) (hZ : ZoneOK2 x) (hEB : EnvAtBoundary2 x) (harena : ArenaOK2 x.st x.img.us)
    (hpay : PayloadOK2 x.st x.img.us) (hwf2 : x.st.WF2) (hA : EntryArgs x) :
    Inv x (entryGhostZ x sc) (fun _ c => c) (fun _ => []) := by
  have hwfZ : (zoneSt x).WF := hA.imgok.wf
  have hcut : (zoneImg x).us ++ scrW x = x.img.us := List.take_append_drop x.pl x.img.us
  have hsrc : ConLecheX86.Prove.Cap16.SrcAgree x.st (zoneSt x) x.sb := by
    refine ⟨fun h ent hsb he => ?_, hA.ctx⟩
    by_cases hP' : h < x.P
    · show x.stc.nodes[h]? = some ent
      rw [hA.nodes_below h hP']; exact he
    · rw [hZ.zone_empty h (Nat.le_of_not_lt hP') hsb] at he
      cases he
  have hscr : ScratchOK x.st (zoneImg x).us (scrW x) := by
    refine (⟨hwf2, ?_, ?_⟩ : x.st.WF2 ∧ ArenaOK2 x.st ((zoneImg x).us ++ scrW x) ∧
      PayloadOK2 x.st ((zoneImg x).us ++ scrW x))
    · rw [hcut]; exact harena
    · rw [hcut]; exact hpay
  have hpadsZ : ConLecheX86.Model.Store.PadsZero2 (zoneSt x) (zoneImg x).us := by
    intro u hu hpad
    have hlt : u < x.pl := Nat.lt_of_lt_of_le hu hwfZ.top_le
    rcases Nat.lt_or_ge u 2 with h2 | h2
    · have h1 : u = 1 := by have := hpad.1; lia
      subst h1
      rw [hA.imgok.arena.unit1]; rfl
    · have htz : (x.img.us.getD u 0).toNat % 256 = 0 := tiles_pads hA.packed u h2 hu hpad
      show ((x.img.us.take x.pl).getD u 0).toNat % 256 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hlt, ← List.getD_eq_getElem?_getD]
      exact htz
  have hedgeZ : ConLecheX86.Model.Store.TopEdgeZ2 (zoneSt x) (zoneImg x).us := by
    intro g e hg hend
    have hlt : (zoneSt x).top - 1 < x.pl := by
      have := hwfZ.top_le
      have hcap : (zoneSt x).cap = x.pl := rfl
      have := Node.units_pos e.node
      ((try simp only [Handle] at *); lia)
    have htz : (x.img.us.getD ((zoneSt x).top - 1) 0).toNat % 256 = 0 :=
      ConLecheX86.Model.Store.Tiles2.edge_zero (st := x.stc)
        (fun h₁ e₁ h₂ e₂ => hA.imgok.wf2.apart h₁ e₁ h₂ e₂) hA.packed g e hg (hA.imgok.wf2.span g e hg).1 hend
    show ((x.img.us.take x.pl).getD ((zoneSt x).top - 1) 0).toNat % 256 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hlt, ← List.getD_eq_getElem?_getD]
    exact htz
  have hrow : ∀ (o : Nat) (c : CInfoH), kindOf x.e.ews o = 4 → c5Of x.e.ews o ≠ 0 →
      TabRow x.e.ews o c (entryTab x o c) := fun o c h4 h5 => ⟨h4, h5, rfl⟩
  exact
    { scan_lo := Nat.le_refl x.ss
      scan_hi := hZ.scan
      boundary := hEB.scan_at
      renamed_below := fun k c o hc ho hi h hh =>
        renOK_low (gh := entryGhostZ x sc) rfl (hA.below_scan k c o hc ho hi h hh)
      renamed_cur := by
        intro k c o _ _ _ h hh
        simp at hh
      view_below := fun k o _ _ => opt_mapH_id (x.fe.base.consts[k]?)
      view_cur := fun k o _ _ => opt_map_self (x.fe.base.consts[k]?)
      view_above := fun _ _ _ _ => rfl
      keeps_low := fun h _ hlt => hA.nodes_below h hlt
      entries := hwfZ.span
      index := hwfZ.index
      wf := hwfZ
      children := fun h v _ _ hn => ConLecheX86.Prove.Cap16.TopValue.kids_live hwfZ hn
      grow := ⟨rfl, fun _ _ => rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      imgok := hA.imgok
      litres := litres_cap hA.lit x.pl
      thm_low := hEB.thm_word
      arena := hA.imgok.arena
      payload := hP hA.vok
      pads := ⟨hpadsZ.toN, hedgeZ⟩
      vok := hA.vok
      src_agree := hsrc
      scratch := by rw [show (entryGhostZ x sc).sc.old = scrW x from hold]; exact hscr
      src_is := hsc
      sc_old := hold
      img_top := hA.imgok.top
      img_limit := rfl
      in_zone := hwfZ.top_le
      rep := envRep_cap hA.rep x.pl
      floor := rfl
      older := rfl
      geom := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      et := rfl
      off := rfl
      word0 := hEB.env_word0
      tails := hEB.tails_in
      fire_at_cur := fun k o ho _ => hEB.fire_at k o ho
      fire_cur := fun k o ho hle => hEB.fire k o ho hle
      tapp := rfl
      tlam := rfl
      tpi := rfl
      tapp_lg := rfl
      tlam_lg := rfl
      tpi_lg := rfl
      tab_below := by
        intro k c o _ _ _ h4 h5
        show TabRow x.e.ews o (c.mapH id) ((entryTab x o c).mapH id)
        rw [cinfo_mapH_id, ptab_mapH_id]
        exact hrow o c h4 h5
      tab_cur := fun k c o _ _ _ h4 h5 =>
        ⟨fun hm => absurd hm not_isMapH_id, fun _ => hrow o c h4 h5⟩
      tab_above := fun k c o _ _ _ h4 h5 => hrow o c h4 h5
      tab_ren := by
        intro k c o hc ho hlt h4 h5 u hu
        rcases hlt with hlt | ⟨_, hm⟩
        · exact renOK_low (gh := entryGhostZ x sc) rfl
            (hA.below_scan_tab k c o _ hc ho hlt (tableOfK_at hc ho h4 h5) u hu)
        · exact absurd hm not_isMapH_id
      packed := tiles_cap hA.packed x.pl
      grows := ConLecheX86.Link.Kept.Grows.refl _
      c5_eq := fun _ _ _ => rfl
      cache := by
        intro h hP hlt
        have h1 : h < x.stc.top := hlt
        have h2 := hA.top
        lia }

end ConLecheX86.F2.Prove.Cap16.Top.Entry54

import ConLecheX86.FlushCone.Cap16.PromoArgsInst
import ConLecheX86.F2.FlushCone.Cap16.PromoArgsCM
import ConLecheX86.F2.FlushCone.Cap16.PromoteLawCM
import ConLecheX86.F2.FlushCone.Prove.Cap16.PartRehashLawsCM
import ConLecheX86.F2.FlushCone.Cap16.PromoteBvarCM
import ConLecheX86.F2.FlushCone.Cap16.PartEnvFacts
import ConLecheX86.F2.FlushCone.Cap16.PartFireLive
import ConLecheX86.F2.FlushCone.Cap16.PartEnvGate
import ConLecheX86.F2.Prove.F9.FlushInstW
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.IfaceWholeR

open Kraken.X64

open X86WP (XHost)
open X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg kindOf u32At)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG IfaceWholeLaws IfaceWholeLawsR fvW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (TiledW capViewCM theFlushCM DeclFacts2)
open ConLecheX86.F2.Flush.Rehash (RehashView2)
open ConLecheX86.Cap16.BvarSweep (BvarView BvarOKBelow sweepScr)
open ConLecheX86.F2.Prove.Cap16.Part119 (PromoData M2Pure ghost PV)
open ConLecheX86.F2.Prove.Cap16.PartStep (ICM)
open ConLecheX86.F2.Prove.Cap16.BvarCM (bvarViewCM)
open ConLecheX86.F2.Prove.Cap16.RehashLawsCM (rvCM_ok)
open ConLecheX86.Prove.Cap16 (PromoTopCell cutTo FireLive)
open ConLecheX86.F2.Flush.Promote

namespace ConLecheX86.F2.Prove.Cap16.PromoArgsInst

open ConLecheX86.Prove.Cap16.PromoArgsInst (low_of_node)

/-! ## The open entry facts -/

/-- **The entry facts `Tiled`, `Inv` and `M2Pure` do not carry**. -/
structure EntryArgsCM {V : Tables2} (x : PromoArgs2 V) : Prop where
  z_empty : ∀ h : Handle, x.P ≤ h → h < x.sb → x.st.nodes[h]? = none
  gate : ConLecheX86.Prove.Cap16.EnvGate.EnvFactsG x.fe.base x.e x.sb

/-! ## `low_split` from liveness at every height and the empty gap -/

/-- **`live` and `low_split` from liveness at every height.** -/
theorem split_of_allLive {V : Tables2} (x : PromoArgs2 V)
    (hz : ∀ h : Handle, x.P ≤ h → h < x.sb → x.st.nodes[h]? = none)
    (hall : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c,
      h < x.st.top ∧ (x.st.node? h).isSome) :
    (∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c,
      x.sb ≤ h → h < x.st.top ∧ (x.st.node? h).isSome) ∧
    (∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c,
      h < x.sb → h < x.P) :=
  ⟨fun k c hc h hm _ => hall k c hc h hm,
   fun k c hc h hm hsb => low_of_node hz (hall k c hc h hm).2 hsb⟩

/-- **`tables_live` and `low_split_tab` from liveness at every height.** -/
theorem split_of_allLive_tab {V : Tables2} (x : PromoArgs2 V)
    (hz : ∀ h : Handle, x.P ≤ h → h < x.sb → x.st.nodes[h]? = none)
    (hall : ∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
      h < x.st.top ∧ (x.st.node? h).isSome) :
    (∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
      x.sb ≤ h → h < x.st.top ∧ (x.st.node? h).isSome) ∧
    (∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
      h < x.sb → h < x.P) :=
  ⟨fun j tb ht h hm _ => hall j tb ht h hm,
   fun j tb ht h hm hsb => low_of_node hz (hall j tb ht h hm).2 hsb⟩

/-! ## The cut store's tiling with pads, on the rehashed units -/

/-- **The tiling with pads of the cut store**, read on units that agree with the tiled ones below `P` up to
`HalfCut` (a unit kept, or a unit zeroed): a node below `P` is the cut store's, a pad's zero tag byte stays zero. -/
theorem packed_cut {st : Store} {us us' : List (BitVec 32)} {P sb : Nat} (hT : TiledTo2 st us P)
    (hlow : ∀ j, j < P → ConLecheX86.Prove.Cap16.HalfCut sb (us.getD j 0).toNat (us'.getD j 0).toNat) :
    Packed2 (cutTo st P) us' := by
  have key : ∀ a b, Tiles2 st us a b → b = P → Tiles2 (cutTo st P) us' a b := by
    intro a b h
    induction h with
    | refl a => intro _; exact Tiles2.refl a
    | node a b ent hn ht ih =>
      intro hb
      have hle := ConLecheX86.F2.Flush.Rehash.Tiles2.le ht
      have hu := Node.units_pos ent.node
      have hlt : a < P := by omega
      refine Tiles2.node a b ent ?_ (ih hb)
      unfold cutTo
      rw [ConLecheX86.Link.restrict_nodes, if_pos (by simp [hlt])]
      exact hn
    | pad a b hodd hn htag ht ih =>
      intro hb
      have hle := ConLecheX86.F2.Flush.Rehash.Tiles2.le ht
      have hlt : a < P := by omega
      refine Tiles2.pad a b hodd ?_ ?_ (ih hb)
      · unfold cutTo
        rw [ConLecheX86.Link.restrict_nodes]
        split
        · exact hn
        · rfl
      · rcases hlow a hlt with e | ⟨e, -⟩
        · rw [e]; exact htag
        · rw [e]
  exact key 2 P hT rfl

section
variable [XHost] (M : LMap) {L2 : Lim2} (F11 Front : Outer L2) (Lw : Nat) {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
  (DF : DeclFacts2 L2)

/-! ## What `Inv` gives -/

/-- **The literal result word** is the store's (the kept part's `lit`). -/
theorem lit_of_inv (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (hI : (ICM M F11 Front Lw L).Inv s g) :
    LitResOK s.rs.store g.w.kept.lr := by
  obtain ⟨⟨-, -, -, -, hk⟩, -⟩ := hI
  exact hk.2.lit.2

/-- **The environment bytes at the entry image.** -/
theorem rep_of_inv (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (hI : (ICM M F11 Front Lw L).Inv s g) :
    EnvRep s.rs.store (fvW s) g.w.img g.w.env := by
  obtain ⟨⟨-, -, he, -, -⟩, -⟩ := hI
  exact he.rep

/-- **The overlay is empty at the boundary** (`EnvRep.ovl_len` at `fvW`, whose overlay is `[]`). -/
theorem ovl_of_inv (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (hI : (ICM M F11 Front Lw L).Inv s g) :
    g.w.env.n = 0 :=
  (rep_of_inv M F11 Front Lw L s g hI).ovl_len.symm

/-- **The table decodes** (`EnvOKW.envDec` at `fvW`). -/
theorem dec_of_inv (s : St L2) (g : DG (theOuterCM F11 Front M Lw)) (hI : (ICM M F11 Front Lw L).Inv s g) :
    (((fvW s).base.decode s.rs.store)).isSome = true := by
  obtain ⟨⟨-, -, he, -, -⟩, -⟩ := hI
  exact he.envDec

/-! ## The arguments -/

/-- **`PromoLaws.args` at `theFlushCM`**, from the flush's `Tiled`, the interface's `Inv`, `BvarOKBelow`,
`M2Pure` and the open entry facts `EntryArgsCM`. -/
theorem args_pv (D : PromoData (ICM M F11 Front Lw L)) (W : BvarView (ICM M F11 Front Lw L))
    (RV : RehashView2 (ICM M F11 Front Lw L) (theFlushCM M F11 Front Lw L DF) W)
    (hst : ∀ s : St L2, W.store s = s.rs.store)
    (hpt : ∀ S B s g, RV.pt S B s g = g.o.2.promoTop.toNat)
    (hsb : ∀ S B s g, (W.scr S B s g).toNat = g.o.2.scrBase.toNat)
    (hfe : ∀ S B s g, D.fe S B s g = fvW s) (he : ∀ S B s g, D.e S B s g = g.w.env)
    (hlr : ∀ S B s g, D.lr S B s g = g.w.kept.lr)
    (hpl : ∀ S B s g, D.pl S B s g = g.o.2.promoLimit.toNat)
    (hss : ∀ S B s g, D.ss S B s g = (g.o.2.envScan - g.w.env.eb).toNat / 8)
    (hRV : ∀ S B s g, RV.img S B s g = g.w.img)
    (hent : ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure W RV S B s g img' g' → EntryArgsCM (ghost W RV D S B s g img' g' lo)) :
    ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      BvarOKBelow (W.store s) (sweepScr (W.bv S B s g) (W.scr S B s g).toNat) (W.scr S B s g).toNat →
      M2Pure W RV S B s g img' g' →
        BeforeRehash2 (ghost W RV D S B s g img' g' lo) ∧ ZoneOK2 (ghost W RV D S B s g img' g' lo) ∧
        EnvAtBoundary2 (ghost W RV D S B s g img' g' lo) ∧ CutStoreOK2 (ghost W RV D S B s g img' g' lo) ∧
        ArenaOK2 (W.store s) img'.us ∧ PayloadOK2 (W.store s) img'.us ∧ LitResOK (W.store s) (D.lr S B s g) := by
  intro S B s g img' g' lo hT hI hbv hM
  have E := hent S B s g img' g' lo hT hI hM
  have hT' : TiledW (capViewCM F11 Front M Lw) s g := hT
  have h1 := hT'.pos
  have hps := hT'.pt_sb
  have hsb2 := hT'.sb_lt
  have hcap := hT'.sb_cap
  have hps' : g.o.2.promoTop.toNat ≤ g.o.2.scrBase.toNat := hps
  have hplsb : g.o.2.promoLimit.toNat = g.o.2.scrBase.toNat := hT'.pl_sb
  have z_zone : RV.pt S B s g ≤ D.pl S B s g := by rw [hpt, hpl]; omega
  have z_below : D.pl S B s g ≤ (W.scr S B s g).toNat := by rw [hpl, hsb]; omega
  have hok := RV.ok S B s g hT hI
  have htl := RV.tiled S B s g hT hI
  have hle := RV.pt_le S B s g hT hI
  have hP2 : 2 ≤ RV.pt S B s g := RV.pt_pos S B s g hT
  obtain ⟨htab, hcut, har, hpay, -, -⟩ := hM
  have hlit : LitResOK (W.store s) (D.lr S B s g) := by
    rw [hlr, hst s]; exact lit_of_inv M F11 Front Lw L s g hI
  have hP1 : 1 ≤ RV.pt S B s g := by omega
  have hroom : ConLecheX86.Prove.Store.RoomAt (W.store s) (RV.pt S B s g) (D.pl S B s g) := by
    rw [hst s, hpt, hpl, hplsb]; exact hT'.pt_room
  have hPsb : RV.pt S B s g ≤ (W.scr S B s g).toNat := by rw [hpt, hsb]; exact hps
  have hflP : img'.fl ≤ RV.pt S B s g := by rw [htab.keep.1, hRV, hpt]; exact hT'.fl_pt
  have htieP : ∀ h v, (cutTo (W.store s) (RV.pt S B s g)).node? h = some v → h < img'.fl → img'.old.node? h = some v := fun h v hv hl => by
    obtain ⟨ent, he, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [htab.keep.1] at hl
    rw [htab.keep.2]
    exact hok.1.tie h _ (Option.map_eq_some_iff.mpr ⟨ent, (ConLecheX86.F2.Prove.Cap16.PartPromoArgs.cut_nodes_some he).2, rfl⟩) hl
  have hsb32 : (W.scr S B s g).toNat ≤ 2 ^ 32 := by rw [hsb]; exact hsb2
  have hsbcap : (W.scr S B s g).toNat ≤ (W.store s).cap := by rw [hsb, hst s]; exact hcap
  have hplcap : D.pl S B s g ≤ (W.store s).cap := Nat.le_trans z_below hsbcap
  have hwf : (W.store s).WF2 := hok.1.wf2
  have hdec : ((D.fe S B s g).base.decode (W.store s)).isSome = true := by
    rw [hfe, hst s]; exact dec_of_inv M F11 Front Lw L s g hI
  have hsp := split_of_allLive (ghost W RV D S B s g img' g' lo) E.z_empty
    (fun k c hc => ConLecheX86.F2.Prove.Cap16.EnvFacts.live_of_decode hwf hdec hc)
  have hspt := split_of_allLive_tab (ghost W RV D S B s g img' g' lo) E.z_empty
    (fun j tb ht => ConLecheX86.F2.Prove.Cap16.EnvFacts.tables_live_of_decode hwf hdec ht)
  have hBR := ConLecheX86.F2.Prove.Cap16.PartPromoArgs.before_rehash (ghost W RV D S B s g img' g' lo) hok rfl htl
    hP1 hPsb hsb32 hle
  have hrep0 : EnvRep (W.store s) (D.fe S B s g) (RV.img S B s g) (D.e S B s g) := by
    rw [hst s, hfe, hRV, he]; exact rep_of_inv M F11 Front Lw L s g hI
  have hrep : EnvRep (W.store s) (D.fe S B s g) img' (D.e S B s g) :=
    ConLecheX86.F2.Prove.Cap16.PartPromoArgs.envRep_of_nw hrep0
      (ConLecheX86.F2.Prove.Cap16.PartPromoArgs.nw_keep (fun h nm hv => hcut.decl h nm hv) hcut.high)
  have hfire : ∀ (k o : Nat), (D.e S B s g).off[k]? = some o → D.ss S B s g ≤ o →
      FireLive (D.e S B s g).ews (W.scr S B s g).toNat (W.store s) o :=
    fun k o ho hle => by
      have ho' : g.w.env.off[k]? = some o := by rw [← he S B s g]; exact ho
      have hle' : (g.o.2.envScan - g.w.env.eb).toNat / 8 ≤ o := by rw [← hss S B s g]; exact hle
      have hfd0 := hT'.fire_dead k o ho' hle' g.w.env.ews (W.store s) (fun _ _ => rfl)
        (by rw [hst s]; exact Nat.le_refl _) (fun x hx => by rw [hst s]; exact hx)
      have hfd : ConLecheX86.Prove.Cap16.EnvFacts.FireDeadW (D.e S B s g).ews (W.store s) o := by
        rw [he S B s g]; exact hfd0
      exact ConLecheX86.F2.Prove.Cap16.EnvFacts.fire_of_decode hwf hdec hrep
        (fun k' o' ho' => ConLecheX86.Prove.Cap16.EnvFacts.fireNamedW_of_laid (E.gate.fire_named k' o' ho')) ho
        hfd _
  have hscan : D.ss S B s g ≤ (D.e S B s g).et := by
    rw [hss, he]; exact hT'.ss_le
  have hSB : ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow s (D.e S B s g) (D.ss S B s g) (W.scr S B s g).toNat := by
    rw [hss, he, hsb]; exact hT'.scan_below
  have hscan_at : D.ss S B s g < (D.e S B s g).et → ∃ k : Nat, (D.e S B s g).off[k]? = some (D.ss S B s g) :=
    fun hlt => hSB.scan_at hlt
  have hmono : (D.e S B s g).off.Pairwise (· < ·) := hrep.off_mono
  have hcs : ∀ (k : Nat) (c : CInfoH), (D.fe S B s g).base.consts[k]? = some c → s.env.consts[k]? = some c := by
    intro k c hc; rw [hfe] at hc; exact hc
  have hbelow : ∀ (k : Nat) (c : CInfoH) (o : Nat), (D.fe S B s g).base.consts[k]? = some c →
      (D.e S B s g).off[k]? = some o → o < D.ss S B s g → ∀ h ∈ CInfoH.hs c, h < (W.scr S B s g).toNat :=
    fun k c o hc ho hlt => (hSB.of_lt hmono (hcs k c hc) ho hlt).1
  have hbelow_tab : ∀ (k : Nat) (c : CInfoH) (o : Nat) (tb : ProjTableH),
      (D.fe S B s g).base.consts[k]? = some c → (D.e S B s g).off[k]? = some o → o < D.ss S B s g →
        ConLecheX86.Prove.Env.tableOfK (D.fe S B s g) (D.e S B s g).ews (D.e S B s g).off k = some tb →
          ∀ h ∈ ProjTableH.hs tb, h < (W.scr S B s g).toNat := by
    intro k c o tb hc ho hlt ht
    have hx := (hSB.of_lt hmono (hcs k c hc) ho hlt).2.2
    have ht' : (if ConLecheX86.Prove.Env.kindOf (D.e S B s g).ews o = 4 ∧
        ConLecheX86.Prove.Env.c5Of (D.e S B s g).ews o ≠ 0 then
        some (ConLecheX86.Prove.Env.tableAt (D.e S B s g).ews (ConLecheX86.Prove.Env.c5Of (D.e S B s g).ews o) c)
        else none) = some tb := by
      have h0 := ht
      unfold ConLecheX86.Prove.Env.tableOfK at h0
      rw [hc, ho] at h0
      exact h0
    by_cases hk : ConLecheX86.Prove.Env.kindOf (D.e S B s g).ews o = 4 ∧
        ConLecheX86.Prove.Env.c5Of (D.e S B s g).ews o ≠ 0
    · rw [if_pos hk] at ht'
      have heq := Option.some.inj ht'
      subst heq
      exact (hx hk.1 hk.2).2
    · rw [if_neg hk] at ht'
      cases ht'
  have henvfits : (D.e S B s g).eb.toNat + 8 * (D.e S B s g).et < 2 ^ 64 := by
    have hle1 : (D.e S B s g).et ≤ (D.e S B s g).ews.length := hrep.et_le
    have hfit : (D.e S B s g).eb.toNat + 8 * (D.e S B s g).ews.length < 2 ^ 64 := by
      rw [he]; exact hT'.env_fit
    omega
  have hn0 : (D.e S B s g).n = 0 := by rw [he]; exact ovl_of_inv M F11 Front Lw L s g hI
  have hname : ∀ (k : Nat) (c : CInfoH), (D.fe S B s g).base.consts[k]? = some c → c.cv.name < RV.pt S B s g :=
    fun k c hc => hsp.2 k c hc c.cv.name (ConLecheX86.Prove.Cap16.PartPromoArgs.name_mem_hs c)
      (E.gate.name_low k c hc)
  have hns := ConLecheX86.F2.Prove.Cap16.PartPromoArgs.no_straddle2 hwf htl
  have hcrep := ConLecheX86.F2.Prove.Cap16.PartPromoArgs.envRep_cut (pl := D.pl S B s g) hrep hns z_zone hn0 hname
  have hfe' : D.fe S B s g = ⟨(D.fe S B s g).base, [], (D.fe S B s g).wk⟩ := by rw [hfe]; rfl
  have hpl3 : 3 ≤ D.pl S B s g := by
    obtain ⟨n0, _, _, hn0, _, _, en, _, _⟩ := hT'.bools_low
    have en' : (W.store s).node? n0 = some (.ls []) := by rw [hst s]; exact en
    have hn2 : 2 ≤ n0 := by
      cases hx : (W.store s).nodes[n0]? with
      | none => simp [Store.node?, hx] at en'
      | some ent => exact (hwf.span n0 ent hx).1
    have hn0' : n0 < RV.pt S B s g := by rw [hpt]; exact hn0
    have h3 : ∀ a b c : Nat, 2 ≤ a → a < b → b ≤ c → 3 ≤ c := by intro a b c h1 h2 h3; omega
    exact h3 n0 _ _ hn2 hn0' z_zone
  refine ⟨hBR, ⟨z_zone, z_below, hplcap, E.z_empty, hwf.toWF, hscan, hpl3⟩, ?_, ?_,
    ConLecheX86.F2.Prove.Cap16.PartPromoArgs.arena_uncut hok.1.wf2 hok.1.arena hcut.len hcut.high har,
    ConLecheX86.F2.Prove.Cap16.PartPromoArgs.payload_uncut hok.2.2 hcut.high hpay, hlit⟩
  · exact ⟨hrep, hn0, hsp.1, hspt.1, hsp.2, hspt.2, E.gate.thm_word, E.gate.name_low, henvfits,
      E.gate.env_word0, hscan_at, E.gate.tails_in, E.gate.fire_at, hfire, hbelow, hbelow_tab⟩
  · refine ⟨ConLecheX86.F2.Prove.Cap16.PartPromoArgs.zone_imgok hwf htl hP2 z_zone hplcap htab har
      (hok.1.top ▸ hle) hok.1.behind hcut.low hroom hflP htieP, hlit,
      packed_cut htl hcut.low, ?_, ?_⟩
    · exact ⟨⟨⟨ConLecheX86.Prove.Cap16.PartPromoArgs.zone_bvarOK hbv hPsb E.z_empty,
        GenOKx.congr htab.tgen (fun _ => rfl),
        ConLecheX86.F2.Prove.Cap16.PartPromoArgs.zone_payload hns z_zone hpay⟩,
        ConLecheX86.Prove.Cap16.PartPromoArgs.zone_declLive⟩,
        ConLecheX86.F2.Prove.Cap16.PartPromoArgs.zone_declWord hcrep⟩
    · rw [hfe'] at hcrep
      exact hcrep

theorem args_at (D : PromoData (ICM M F11 Front Lw L))
    (VT : BitVec 64 → BitVec 64 → St L2 → DG (theOuterCM F11 Front M Lw) → SepProp)
    (v_tab : ∀ S B s g, (bvarViewCM M F11 Front Lw L).VR S B s g =
      (StoreCells2 B S g.w.img ∗ GenCells S g.w.tv.gen ∗ PromoTopCell S g.o.2.promoTop.toNat ∗ VT S B s g))
    (hpt : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → g.o.2.promoTop.toNat ≤ s.core.store.top)
    (hpads : ∀ (s : St L2) (g : DG (theOuterCM F11 Front M Lw)), (theFlushCM M F11 Front Lw L DF).Tiled s g →
      (ICM M F11 Front Lw L).Inv s g → EdgeZAt s.core.store g.w.img.us g.o.2.promoTop.toNat)
    (hfe : ∀ S B s g, D.fe S B s g = fvW s) (he : ∀ S B s g, D.e S B s g = g.w.env)
    (hlr : ∀ S B s g, D.lr S B s g = g.w.kept.lr)
    (hpl : ∀ S B s g, D.pl S B s g = g.o.2.promoLimit.toNat)
    (hss : ∀ S B s g, D.ss S B s g = (g.o.2.envScan - g.w.env.eb).toNat / 8)
    (hent : ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      M2Pure (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads) S B s g img' g' →
        EntryArgsCM (ghost (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads) D
          S B s g img' g' lo)) :
    ∀ S B s g img' g' lo, (theFlushCM M F11 Front Lw L DF).Tiled s g → (ICM M F11 Front Lw L).Inv s g →
      BvarOKBelow ((bvarViewCM M F11 Front Lw L).store s)
        (sweepScr ((bvarViewCM M F11 Front Lw L).bv S B s g) ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat)
        ((bvarViewCM M F11 Front Lw L).scr S B s g).toNat →
      M2Pure (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads) S B s g img' g' →
        BeforeRehash2 (ghost (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads) D
          S B s g img' g' lo) ∧
        ZoneOK2 (ghost (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads) D
          S B s g img' g' lo) ∧
        EnvAtBoundary2 (ghost (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads) D
          S B s g img' g' lo) ∧
        CutStoreOK2 (ghost (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads) D
          S B s g img' g' lo) ∧
        ArenaOK2 ((bvarViewCM M F11 Front Lw L).store s) img'.us ∧
        PayloadOK2 ((bvarViewCM M F11 Front Lw L).store s) img'.us ∧
        LitResOK ((bvarViewCM M F11 Front Lw L).store s) (D.lr S B s g) :=
  args_pv M F11 Front Lw L DF D (bvarViewCM M F11 Front Lw L) (rvCM_ok M F11 Front Lw L DF VT v_tab hpt hpads)
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hfe he hlr hpl hss (fun _ _ _ _ => rfl) hent

end

end ConLecheX86.F2.Prove.Cap16.PromoArgsInst

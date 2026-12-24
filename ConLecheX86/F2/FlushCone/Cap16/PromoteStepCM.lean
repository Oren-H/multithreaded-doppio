import ConLecheX86.F2.FlushCone.Cap16.PromoteInstB
import ConLecheX86.F2.Prove.F9.FlushInstComp
import ConLecheX86.F2.Model2.Flush2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.Prove.F9.FlushPromoteC
import ConLecheX86.FlushCone.Cap16.DecodeCongr

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (KeepW TiledW capViewCM tiles_of_node_below)
open ConLecheX86.Prove.F9.FlushInst (D5Env)
open ConLecheX86.F2.Prove.F9.ClCheckCap (FlSemW InvW envW)
open ConLecheX86.Model.Cap16 (NodesAgree node_congr decodeE_below decodeN_below decodeL_below decodeLs_below)

namespace ConLecheX86.F2.Prove.Cap16.PartStep

/-- The nodes below `P` agreeing give the decodes below `P` kept. -/
theorem decKept_of_agree {st st' : Store} {P : Nat} (hwf : st.WF) (hag : NodesAgree st st' P) :
    ConLecheX86.Link.Kept.DecKept st st' (fun h => decide (h < P)) := by
  refine ⟨hag.2, fun G h x hK hd => ?_, fun h x hK hd => ?_, fun h x hK hd => ?_, fun h x hK hd => ?_⟩
  · have hh : h < P := by simpa using hK
    rw [decodeE_below (st := st.withCtx G) (st' := st'.withCtx G) (ConLecheX86.Link.wf_withCtx hwf G) ⟨hag.1, rfl⟩ hh]; exact hd
  · have hh : h < P := by simpa using hK
    rw [decodeN_below hwf hag hh]; exact hd
  · have hh : h < P := by simpa using hK
    rw [decodeL_below hwf hag hh]; exact hd
  · have hh : h < P := by simpa using hK
    rw [decodeLs_below hwf hag hh]; exact hd

/-- **The state after the promotion.** -/
def afterSt {L2 : Lim2} (σ : St L2) (P : Nat) (st2 : Store) (rho : Handle → Handle) : St L2 :=
  { σ with
    core := RState.flushT2 (fun h => decide (h < P)) st2 σ.rs
    env := σ.env.mapH rho }

theorem afterSt_store {L2 : Lim2} (σ : St L2) (P : Nat) (st2 : Store) (rho : Handle → Handle) :
    (afterSt σ P st2 rho).rs.store = st2 := rfl

theorem flSem_after (hD5 : D5Env) {L2 : Lim2} {σ : St L2} {P Z : Nat} {st2 : Store} {rho : Handle → Handle}
    {roots : Handle → Prop} (hwf : σ.rs.store.WF) (hwf2 : st2.WF) (hlow : NodesAgree σ.rs.store st2 P)
    (hden : ConLecheX86.Cap16.capPromote_denote σ.rs.store st2 Z st2.top rho roots)
    (hc : ∀ c ∈ σ.env.consts.toList, ∀ x ∈ c.hs, roots x)
    (ht : ∀ t ∈ σ.env.tables.toList, ∀ x ∈ t.hs, roots x)
    (hroots : ∀ r, roots r → r < Z → r < P)
    (hinv : InvW σ → InvW (afterSt σ P st2 rho)) : FlSemW σ (afterSt σ P st2 rho) := by
  refine ⟨rfl, fun hI => ⟨hinv hI, ?_, rfl⟩⟩
  obtain ⟨E0, hB⟩ := hI
  have hdec : σ.env.decode σ.rs.store = some E0 := hB.dec
  have h' := hD5 σ.env σ.rs.store st2 Z P rho roots hc ht hden (decKept_of_agree hwf hlow) hroots E0 hdec
  have e1 : (afterSt σ P st2 rho).env.decode (afterSt σ P st2 rho).core.store = some E0 := h'
  have e2 : σ.env.decode σ.core.store = some E0 := hdec
  unfold envW
  rw [e1, e2]

section
variable [XHost] {L2 : Lim2} {F11 Front : Outer L2} {M : LMap} {Lw : Nat}

/-- **The layout after the promotion**: `S_PROMO_TOP := top`, `S_ENV_SCAN := eb + 8 * et` of the image's ENV
(`cap_promote` writes `S_ENV_SCAN := S_ENV_TOP`; its post's `ScanCell S e' e'.et`), the image `w`, the rest kept. -/
def afterG (g : DG (theOuterCM F11 Front M Lw)) (w : ConLecheX86.F2.Prove.View.WholeImg) (top : Nat) :
    DG (theOuterCM F11 Front M Lw) :=
  { g with w := w, o := (g.o.1, { g.o.2 with
      promoTop := BitVec.ofNat 64 top
      envScan := w.env.eb + BitVec.ofNat 64 (8 * w.env.et) }) }

/-- **`KeepW ∧ TiledW4` at the state and layout after the promotion.** -/
theorem keepTiled_after {σ : St L2} {g : DG (theOuterCM F11 Front M Lw)} {st2 : Store} {rho : Handle → Handle}
    {w : ConLecheX86.F2.Prove.View.WholeImg} {pl : Nat}
    (hT : TiledW (capViewCM F11 Front M Lw) σ g) (hwf : σ.rs.store.WF)
    (hlow : NodesAgree σ.rs.store st2 g.o.2.promoTop.toNat)
    (hgrow : g.o.2.promoTop.toNat ≤ st2.top) (htop : st2.top ≤ pl) (hpl : pl ≤ g.o.2.scrBase.toNat)
    (hpk : st2.TiledS2 st2.top) (hwf2 : st2.WF) (hsem : FlSemW σ (afterSt σ g.o.2.promoTop.toNat st2 rho))
    (hgeo : ConLecheX86.Prove.Env.EnvGeom g.w.env w.env) (hetle : w.env.et ≤ w.env.ews.length)
    (hscA : ConLecheX86.F2.Prove.F9.FlushInst.ScanBelow (afterSt σ g.o.2.promoTop.toNat st2 rho) w.env w.env.et
      g.o.2.scrBase.toNat)
    (hnames : ∀ (k : Nat) (c : ConLecheX86.Model.CInfoH),
      (afterSt σ g.o.2.promoTop.toNat st2 rho).env.consts[k]? = some c → c.cv.name < st2.top)
    (hoff : ∀ (k o : Nat), w.env.off[k]? = some o → o < w.env.et)
    (hhs : w.hs = g.w.hs) (hedge : ConLecheX86.Model.Store.TopEdgeZ2 st2 w.img.us)
    (hpb : ConLecheX86.Model.Store.PadsBelow st2 w.img.us st2.top)
    (hrm : ConLecheX86.Prove.Store.RoomAt st2 st2.top g.o.2.scrBase.toNat) (hfl : w.img.fl ≤ st2.top) :
    KeepW (capViewCM F11 Front M Lw) σ g (afterSt σ g.o.2.promoTop.toNat st2 rho) (afterG g w st2.top) ∧
      ConLecheX86.F2.Prove.F9.FlushInst.TiledW4 (capViewCM F11 Front M Lw) (afterSt σ g.o.2.promoTop.toNat st2 rho)
        (afterG g w st2.top) := by
  have hsr : g.o.2.scrBase.toNat + 2 ≤ g.o.2.arenaEnd.toNat := hT.sb_room
  obtain ⟨_h1, h2, _h3, h4, _h5, h6, h7, _h8, _h9, h10, _h11, _h12, _h13, _h14, _h15, _h16, _h17,
    h18, h19, h20⟩ := hT.toTiledB
  have h2' : 1 ≤ g.o.2.promoTop.toNat := h2
  have h4' : g.o.2.scrBase.toNat ≤ 2 ^ 32 := h4
  have hlt : st2.top < 2 ^ 64 := by omega
  have hpt' : (capViewCM F11 Front M Lw).pt (afterG g w st2.top).o = st2.top := by
    show (BitVec.ofNat 64 st2.top).toNat = st2.top
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlt
  have hsb' : (capViewCM F11 Front M Lw).sb (afterG g w st2.top).o = g.o.2.scrBase.toNat := rfl
  have hpt : (capViewCM F11 Front M Lw).pt g.o = g.o.2.promoTop.toNat := rfl
  have hag : NodesAgree σ.rs.store st2 g.o.2.promoTop.toNat := hlow
  have hd : (capViewCM F11 Front M Lw).es (afterG g w st2.top).o - (afterG g w st2.top).w.env.eb =
      BitVec.ofNat 64 (8 * w.env.et) := by
    show w.env.eb + BitVec.ofNat 64 (8 * w.env.et) - w.env.eb = _
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have hfit : w.env.eb.toNat + 8 * w.env.ews.length < 2 ^ 64 := by
    rw [hgeo.1, hgeo.2.1]; exact h10
  have hsc : ConLecheX86.F2.Prove.F9.FlushInst.scanW (capViewCM F11 Front M Lw) (afterG g w st2.top) = w.env.et := by
    unfold ConLecheX86.F2.Prove.F9.FlushInst.scanW
    rw [hd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.mul_div_cancel_left _ (by decide)
  refine ⟨⟨?_, ?_, ?_, hsem⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpt', hpt]; exact hgrow
  · rw [afterSt_store, hpt]; exact decKept_of_agree hwf hag
  · intro h hh
    rw [hpt] at hh
    rw [afterSt_store]
    exact node_congr hag hh
  · rw [hpt', afterSt_store]
    exact hpk
  · rw [hpt']; omega
  · rw [hpt', hsb']; omega
  · rw [hsb']; exact h4'
  · rw [hpt']
    exact ⟨fun k => Nat.lt_of_lt_of_le (h6.1 k) hgrow, Nat.lt_of_lt_of_le h6.2.1 hgrow,
      Nat.lt_of_lt_of_le h6.2.2 hgrow⟩
  · exact h7
  · rw [hd, BitVec.toNat_ofNat]
    exact (Nat.dvd_mod_iff (by decide : 8 ∣ 2 ^ 64)).mpr (Nat.dvd_mul_right 8 _)
  · rw [hd, BitVec.toNat_ofNat]
    exact Nat.div_le_of_le_mul (Nat.mod_le _ _)
  · exact hfit
  · rw [hsc, hsb']
    exact hscA
  ·
    rw [hpt', hsb', afterSt_store]
    intro h ha _
    cases hn : st2.nodes[h]? with
    | none => rfl
    | some ent => exact absurd (hwf2.lt_top hn) (Nat.not_lt.mpr ha)
  ·
    rw [hpt']; exact hnames
  ·
    rw [hsc]; exact hoff
  ·
    rw [hpt', afterSt_store]
    exact ConLecheX86.Prove.Cap16.ZeroAfter.BoolsLow.mono
      (fun h v hh hv => by rw [node_congr hag hh]; exact hv) rfl hgrow h18
  ·
    rw [afterSt_store]
    exact ⟨(decKept_of_agree hwf hag).n _ _ (by simp only [decide_eq_true_eq]; exact h6.2.1) h19.anon,
      (decKept_of_agree hwf hag).l _ _ (by simp only [decide_eq_true_eq]; exact h6.2.2) h19.lzero, hag.2.trans h19.ctx⟩
  ·
    have h20' : ConLecheX86.Prove.F9.PinsLow w.hs g.o.2.promoTop.toNat := by
      rw [hhs]; exact h20
    rw [hpt']
    exact ConLecheX86.Prove.F9.PinsLow.mono hgrow h20'
  ·
    rw [hpt', afterSt_store]
    exact ConLecheX86.Model.Store.TopEdgeZ2.edgeZAt hedge
  ·
    rw [hpt', afterSt_store]
    exact hpb
  ·
    rw [hpt', hsb', afterSt_store]
    exact hrm
  ·
    exact hsr
  ·
    rw [hpt']; exact hfl
  ·
    exact ConLecheX86.Link.RState.second_of_empty rfl

end

end ConLecheX86.F2.Prove.Cap16.PartStep

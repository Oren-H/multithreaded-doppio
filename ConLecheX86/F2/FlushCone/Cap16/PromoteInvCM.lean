import ConLecheX86.F2.FlushCone.Cap16.PromoteStepCM

open Kraken.X64

open X86WP (XHost)
open ConLecheX86.Model
open ConLecheX86.Link
open ConLecheX86.Link.Kept
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.F2.Prove.F9.FlushInst (KeepW TiledW TiledW4 capViewCM)
open ConLecheX86.Prove.F9.FlushInst (D5Env)
open ConLecheX86.F2.Prove.F9.ClCheckCap (FlSemW InvW envW)
open ConLecheX86.Model.Cap16 (NodesAgree)

namespace ConLecheX86.F2.Prove.Cap16.PartStep

/-- **`InvW` at the state after the promotion.** -/
theorem invW_after {L2 : Lim2} (hD5 : D5Env) {σ : St L2} {P Z : Nat} {st2 : Store} {rho : Handle → Handle}
    {roots : Handle → Prop} (hwf : σ.rs.store.WF) (hwf2 : st2.WF) (hlow : NodesAgree σ.rs.store st2 P)
    (hden : ConLecheX86.Cap16.capPromote_denote σ.rs.store st2 Z st2.top rho roots)
    (hc : ∀ c ∈ σ.env.consts.toList, ∀ x ∈ c.hs, roots x)
    (ht : ∀ t ∈ σ.env.tables.toList, ∀ x ∈ t.hs, roots x)
    (hroots : ∀ r, roots r → r < Z → r < P)
    (hA3 : ∀ env : ConLeche.Env, σ.rs.store.ResOK env → EnvOK σ.rs.store σ.env env →
      st2.ResOK env ∧ EnvOK st2 (σ.env.mapH rho) env)
    (hwk : ∀ k, σ.wk.get k < P) (hinl : σ.inl.1 < P ∧ σ.inl.2 < P) :
    InvW σ → InvW (afterSt σ P st2 rho) := by
  intro hI
  obtain ⟨E0, hB⟩ := hI
  have hk : DecKept σ.rs.store st2 (fun h => decide (h < P)) := decKept_of_agree hwf hlow
  have hK0 : KOK E0 E0 (ConLecheX86.Model.Arms.view σ) σ.rs.up := hB.kok.up.toKOK
  have hctx : st2.ctx = [] := hk.ctx.trans hB.kok.closed
  obtain ⟨hres, hb⟩ := hA3 E0 hK0.res hK0.base
  have hv : EnvOKV st2 ⟨σ.env.mapH rho, [], σ.wk⟩ E0 :=
    EnvOKV.ren hb hK0.view.wk hk (fun k => by simpa using hwk k)
  have hkok : KOK E0 E0 ⟨σ.env.mapH rho, [], σ.wk⟩ (RState.flushT2 (fun h => decide (h < P)) st2 σ.rs).up :=
    KOK.flushT2 hK0 hk hwf2 hb hv hres hctx
  have hlok : LOK E0 E0 ⟨σ.env.mapH rho, [], σ.wk⟩ (RState.flushT2 (fun h => decide (h < P)) st2 σ.rs).up :=
    LOK.of_stale hv (fun i w hget =>
      ⟨fun l hl => Nat.lt_of_le_of_ne ((hB.kok.up.lok.stamps i w hget).1 l hl)
          ((hB.kok.up.lok.boundary rfl i w hget).1 l hl),
        fun l hl => Nat.lt_of_le_of_ne ((hB.kok.up.lok.stamps i w hget).2 l hl)
          ((hB.kok.up.lok.boundary rfl i w hget).2 l hl)⟩) (fun i w hget => by
        have h0 : (RState.flushT2 (fun h => decide (h < P)) st2 σ.rs).up.pair = {} := rfl
        rw [h0] at hget; simp at hget) hB.kok.up.lok.at2 (fun _ _ _ _ => Std.HashMap.getElem?_empty)
  have hdec : σ.env.decode σ.rs.store = some E0 := hB.dec
  have hdec' := hD5 σ.env σ.rs.store st2 Z P rho roots hc ht hden hk hroots E0 hdec
  refine ⟨E0, ⟨⟨hB.kok.flag, hctx, ⟨hkok, hlok⟩⟩, hdec', hB.facts, hB.envWF, ?_⟩⟩
  exact ⟨hk.n σ.inl.1 _ (by simpa using hinl.1) hB.inl.anon, hk.l σ.inl.2 _ (by simpa using hinl.2) hB.inl.lzero, hctx⟩

section
variable [XHost] {L2 : Lim2} {F11 Front : Outer L2} {M : LMap} {Lw : Nat}

/-- **THE PROMOTION'S STEP AT `theFlushCM`**: `KeepW ∧ TiledW4` at the state and layout after, from the post's
facts and the entry's. `P` is the entry's `S_PROMO_TOP`, `Z` its `S_SCR_BASE`. -/
theorem promote_step_cm (hD5 : D5Env) {σ : St L2} {g : DG (theOuterCM F11 Front M Lw)} {st2 : Store}
    {rho : Handle → Handle} {w : ConLecheX86.F2.Prove.View.WholeImg} {pl : Nat} {roots : Handle → Prop}
    (hT : TiledW (capViewCM F11 Front M Lw) σ g) (hwf : σ.rs.store.WF) (hwf2 : st2.WF)
    (hlow : NodesAgree σ.rs.store st2 g.o.2.promoTop.toNat)
    (hgrow : g.o.2.promoTop.toNat ≤ st2.top) (htop : st2.top ≤ pl) (hpl : pl ≤ g.o.2.scrBase.toNat)
    (hpk : st2.TiledS2 st2.top)
    (hden : ConLecheX86.Cap16.capPromote_denote σ.rs.store st2 g.o.2.scrBase.toNat st2.top rho roots)
    (hc : ∀ c ∈ σ.env.consts.toList, ∀ x ∈ c.hs, roots x)
    (ht : ∀ t ∈ σ.env.tables.toList, ∀ x ∈ t.hs, roots x)
    (hroots : ∀ r, roots r → r < g.o.2.scrBase.toNat → r < g.o.2.promoTop.toNat)
    (hA3 : ∀ env : ConLeche.Env, σ.rs.store.ResOK env → EnvOK σ.rs.store σ.env env →
      st2.ResOK env ∧ EnvOK st2 (σ.env.mapH rho) env)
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
      TiledW4 (capViewCM F11 Front M Lw) (afterSt σ g.o.2.promoTop.toNat st2 rho) (afterG g w st2.top) :=
  keepTiled_after hT hwf hlow hgrow htop hpl hpk hwf2
    (flSem_after hD5 hwf hwf2 hlow hden hc ht hroots
      (invW_after hD5 hwf hwf2 hlow hden hc ht hroots hA3 hT.wkinl.1 hT.wkinl.2)) hgeo hetle hscA hnames hoff
    hhs hedge hpb hrm hfl

end

end ConLecheX86.F2.Prove.Cap16.PartStep

import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopAt
import ConLecheX86.F2.Prove.F9.ClCheckCapLiveRetop
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store
open X86WP (XHost)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St Outer DG RecLiveW)
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (CapTie theOuterCM)
open ConLecheX86.Model (Lim2)

namespace ConLecheX86.F2.Prove.F9.ClCheckCap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.ClCheckCap

section
variable [XHost] (M : LMap) (L2 : Lim2) (rd : ConLecheX86.Model.Parse.LineReader)
  (room : ConLecheX86.Model.Parse.Room)
  (cap : Nat) (preB : ByteArray) (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState)

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

def GtRSmAt (F11 Front : Outer L2) (Ln : Nat) (_S _B : BitVec 64) (σ : St L2)
    (g g' : DG (theOuterCM F11 Front M Ln)) : Prop :=
  ∃ wt, g' = movedG F11 Front M Ln g wt ∧ RetopHypAt M L2 rd room cap preB ini σ g.w wt ∧ CapTie M Ln g.o.2

def LiveRetopAt (F11 Front : Outer L2) (Ln : Nat)
    (Lv : St L2 → DG (theOuterCM F11 Front M Ln) → ConLecheX86.Model.DeclH → Prop) : Prop :=
  ∀ (S B : BitVec 64) (σ : St L2) (g g' : DG (theOuterCM F11 Front M Ln)) (rs : List ConLecheX86.Model.DeclH)
    (r : ConLecheX86.Model.DeclH), GtRSmAt M L2 rd room cap preB ini F11 Front Ln S B σ g g' →
    (∃ b pb, (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB ini).front b pb = .ok (σ, rs)) →
    r ∈ rs → ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW (theOuterCM F11 Front M Ln) σ g r → Lv (retopSt M.arenaWords σ) g' r

end

/-! ## Proved at the flush interface's liveness -/

section
variable [XHost]

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

theorem liveRetopAt_the (M : LMap) (rd : ConLecheX86.Model.Parse.LineReader)
    (room : ConLecheX86.Model.Parse.Room) (cap : Nat) (preB : ByteArray)
    (ini : Nat → ConLecheX86.Model.Store → ConLecheX86.Model.RState) {L2 : Lim2} (F11 Front : Outer L2)
    (Ln : Nat) :
    LiveRetopAt M L2 rd room cap preB ini F11 Front Ln
      (F2.Prove.F9.FlushInst.LiveFW (capViewCM F11 Front M Ln)) := by
  intro S B σ g g' rs r hG _ _ hl
  obtain ⟨wt, hg', hR, _⟩ := hG
  subst hg'
  have hso := hR.rep.1
  have hwf : σ.core.store.WF := hso.wf
  have hrt : σ.rs.store.top = σ.core.store.top := rfl
  have hrec := ConLecheX86.F2.Prove.F9.IfaceWhole.LiveGW.rec _ hl
  have hnode : ∀ h : Nat, (retopSt M.arenaWords σ).rs.store.node? h = σ.rs.store.node? h := ConLecheX86.Link.retop_node? hwf _ _
  refine ⟨(recLiveW_retop M.arenaWords hwf hrec).withStretch _ (ConLecheX86.F2.Prove.F9.FlushInst.stretchW_of hrec.2.1 (fun b e he _ h1 h2 => ?_) hl.2.2.2), ?_⟩
  · have hok0 : ConLecheX86.Prove.Store.StoreImgOK2 σ.core.store g.w.img := hR.rep.1
    have hspan := hok0.wf2.span b e he
    have hlen : g.w.img.us.length = σ.core.store.cap := hok0.arena.len
    have htle : σ.core.store.top ≤ σ.core.store.cap := hok0.wf2.top_le
    have hback : ∀ (h : Nat) (x : ConLecheX86.Model.Entry), (retopSt M.arenaWords σ).rs.store.nodes[h]? = some x → ∃ y : ConLecheX86.Model.Entry, σ.rs.store.nodes[h]? = some y ∧ y.node = x.node :=
      fun h x hx => ConLecheX86.Model.Store.nodes_of_node? ((hnode h).symm.trans (ConLecheX86.Model.Store.node?_of_nodes hx))
    have hfwd : ∀ (h : Nat) (x : ConLecheX86.Model.Entry), σ.rs.store.nodes[h]? = some x → ∃ y : ConLecheX86.Model.Entry, (retopSt M.arenaWords σ).rs.store.nodes[h]? = some y ∧ y.node = x.node :=
      fun h x hx => ConLecheX86.Model.Store.nodes_of_node? ((hnode h).trans (ConLecheX86.Model.Store.node?_of_nodes hx))
    refine (h1 h2).keep (P := σ.core.store.top) (fun h _ => hnode h) (Nat.le_add_right _ _) (fun u hu hp hl hr => ?_) he (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right e.node.units_pos) hspan.2)
    show ((g.w.img.us ++ wt).getD u 0).toNat % 256 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    obtain ⟨h, x, hx, hu2⟩ := hl
    obtain ⟨x2, hx2⟩ := hr
    obtain ⟨y, hy, hy2⟩ := hback h x hx
    obtain ⟨y2, hy3, -⟩ := hback _ x2 hx2
    refine hR.pads.1 u hu ⟨hp.1, fun g ent hg => ?_⟩ ⟨h, y, hy, by rw [hy2]; exact hu2⟩ ⟨y2, hy3⟩
    obtain ⟨z, hz, hz2⟩ := hfwd g ent hg
    rw [← hz2]
    exact hp.2 g z hz
  intro h hh
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hl.1
  have hlt : h < σ.core.store.top := decl_below hwf hD h hh
  have hc : ConLecheX86.F2.Model.Layout.C_ARENA_WORDS = 4294967296 := rfl
  have h1 : σ.core.store.top ≤ σ.core.store.cap := hwf.top_le
  have h2 := hR.cap
  have h3 := hR.limit
  have h4 := hR.words
  have hle : σ.core.store.top ≤ 4294967296 := by omega
  have h64 : σ.core.store.top < 2 ^ 64 := Nat.lt_of_le_of_lt hle (by decide)
  show h < (movedG F11 Front M Ln g wt).o.2.promoTop.toNat
  unfold movedG
  rw [movedGV_promoTop]
  show h < (BitVec.ofNat 64 g.w.img.top).toNat
  rw [BitVec.toNat_ofNat, hso.top, hrt, Nat.mod_eq_of_lt h64]
  exact hlt

end

end ConLecheX86.F2.Prove.F9.ClCheckCap

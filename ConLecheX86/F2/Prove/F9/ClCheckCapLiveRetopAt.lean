import ConLecheX86.F2.Prove.F9.M3RU5
import ConLecheX86.F2.Prove.F9.ClCheckCapRetopAt
import ConLecheX86.F2.Prove.F9.ClCheckCapLiveRetop
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.M3RU5R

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

def GtRSmAt (F11 Front : Outer L2) (Ln : Nat) (_S _B : BitVec 64) (σ : St L2)
    (g g' : DG (theOuterCM F11 Front M Ln)) : Prop :=
  ∃ wt, g' = movedG F11 Front M Ln g wt ∧ RetopHypAt M L2 rd room cap preB ini σ g.w wt ∧ CapTie M Ln g.o.2

def LiveRetopAt (F11 Front : Outer L2) (Ln : Nat)
    (Lv : St L2 → DG (theOuterCM F11 Front M Ln) → ConLecheX86.Model.DeclH → Prop) : Prop :=
  ∀ (S B : BitVec 64) (σ : St L2) (g g' : DG (theOuterCM F11 Front M Ln)) (rs : List ConLecheX86.Model.DeclH)
    (r : ConLecheX86.Model.DeclH), GtRSmAt M L2 rd room cap preB ini F11 Front Ln S B σ g g' →
    (∃ b pb, (ConLecheX86.F2.Link.theCheckerM3RAtU5R L2 rd room cap preB ini).front b pb = .ok (σ, rs)) →
    r ∈ rs → RecLiveW σ r → Lv (retopSt M.arenaWords σ) g' r

end

/-! ## Proved at the flush interface's liveness -/

section
variable [XHost]

/-- **`LiveRetopAt` at the flush interface's liveness, proved**, at every init: `liveRetop_the`'s proof. -/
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
  refine ⟨recLiveW_retop M.arenaWords hwf hl, ?_⟩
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

/-! ## The instances at the untwinned init -/

section
variable [XHost] {M : LMap} {L2 : Lim2} {rd : ConLecheX86.Model.Parse.LineReader}
  {room : ConLecheX86.Model.Parse.Room} {cap : Nat} {preB : ByteArray} {F11 Front : Outer L2} {Ln : Nat}

end

end ConLecheX86.F2.Prove.F9.ClCheckCap

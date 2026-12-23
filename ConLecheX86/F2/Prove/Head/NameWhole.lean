import ConLecheX86.F2.Prove.Head.NameFacts
import ConLecheX86.Hand.Prove.F7.CvHit

open Kraken.X64

open X86WP X86WP.Heap SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (LiveE)
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Prove.View.WholeM (wholeKView)

namespace ConLecheX86.F2.Prove.Head

variable [XHost] (M : LMap) {L2 : Lim2} (L : ConLecheX86.F2.Prove.View.WholeLaws L2)

theorem name_whole {fe : EnvV} {x : KImg (KView.withEnv (wholeKView M L))} {σ : RState} (hr : KRep (KView.withEnv (wholeKView M L)) fe x σ) :
    x.hs.length = 4096 ∧ (x.hs.getD 5 0#32).toNat = fe.wk.get .natSuccName ∧
      ∀ (c : Handle) (v : NodeN), σ.store.node? c = some (.n v) →
        numCls ((x.img.us.getD (c + 5) 0#32).toNat % 32) = numH fe c ∧ (8 ≤ (x.img.us.getD (c + 5) 0#32).toNat % 32 ↔ 8 ≤ numH fe c) := by
  have hH : ConLecheX86.Prove.View.HOKW fe σ.store x.hs := hr.2.2.2.1
  refine ⟨hH.bi.1, (hH.wk .natSuccName).2, fun c v hn => ?_⟩
  have h := num_ok _ hr hn
  exact ⟨h, by rw [← h]; exact (numCls_ge8 _).symm⟩

theorem kept_whole {fe : EnvV} {img : StoreImg2} {kp : (wholeKView M L).Kept} {σ : RState} (h : (wholeKView M L).keptOK fe img kp σ) {c n us : Handle}
    (hv : σ.store.viewE? c = some (.const n us)) :
    ((img.us.getD (c + 7) 0#32).toNat = 0 → σ.constVal.get? c = none) ∧
    ((img.us.getD (c + 7) 0#32).toNat ≠ 0 → σ.constVal.get? c = some (img.us.getD (c + 7) 0#32).toNat ∧ LiveE σ.store (img.us.getD (c + 7) 0#32).toNat) := by
  obtain ⟨h1, h2⟩ := ConLecheX86.Hand.Prove.F7.CvHit.cvT9_wholeM M L h c ⟨n, us, ConLecheX86.Link.node?_of_viewE hv⟩
  rw [ConLecheX86.Prove.Kept.dec32_def, ConLecheX86.F2.Prove.Kept.cvalRead] at h1
  refine ⟨fun h0 => by rw [h1, ite_eq_left h0], fun h0 => ?_⟩
  rw [ite_eq_right h0] at h1
  exact ⟨h1, h2 _ h1⟩

end ConLecheX86.F2.Prove.Head

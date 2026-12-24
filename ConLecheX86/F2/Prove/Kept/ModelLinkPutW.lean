import ConLecheX86.F2.Prove.Kept.XPutW
import ConLecheX86.F2.Prove.Kept.ModelLink
import ConLecheX86.F2.Prove.F7.WhnfCuts2

open Kraken.X64

open X86WP.Heap (fld)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Kept
open ConLecheX86.Prove.Kept.Fresh (freshStore)
open ConLecheX86.F2.Prove.Kept.TypePut (FreshOK)

namespace ConLecheX86.F2.Prove.Kept

theorem putWMF2_old {L : Lim2} {fe : EnvV} {e : Bool} {c : BitVec 64} {k v : Handle} {s : RState} (h : (e || !s.store.resBit k) = true) :
    putWMF2 L fe e c k v s = putUMF2 L fe e .whnf k v s := by
  show (if (e || !s.store.resBit k) = true then putUMF2 L fe e .whnf k v else _ : RM Unit) s = _
  rw [ite_eq_left h]

theorem putWMF2_straight {L : Lim2} {fe : EnvV} {e : Bool} {c : BitVec 64} {k v : Handle} {s : RState} (h : (e || !s.store.resBit k) = false) :
    putWMF2 L fe e c k v s = .ok ((), s.xPutW (quietAt fe c k s) k fun x => { x with whnfP := some v }) := by
  show (if (e || !s.store.resBit k) = true then putUMF2 L fe e .whnf k v else _ : RM Unit) s = _
  rw [ite_eq_right (by rw [h]; decide)]
  rfl

theorem probeU_state {fe : EnvV} {e : Bool} {sl : Slot} {i : Handle} {σ σ' : RState} {r : Option Handle} (h : probeU fe e sl i σ = .ok (r, σ')) : σ' = σ := by
  rw [ConLecheX86.Link.probeU_run] at h
  cases h; rfl

theorem probeU_count (fe : EnvV) (e : Bool) (sl : Slot) (i : Handle) (σ : RState) (r : Option Handle) (σ' : RState) (h : probeU fe e sl i σ = .ok (r, σ')) :
    σ'.hm.w.deepSeen = σ.hm.w.deepSeen := by rw [probeU_state h]

theorem quiet_eq {s : RState} {img : StoreImg2} (hok : StoreImgOK2 s.store img) {fe : EnvV} {h : Nat} (hl : ConLecheX86.Prove.F7.LiveE s.store h) {ovl : BitVec 64} (hov : ovl = 0#64 ↔ fe.ovl = [])
    (c : BitVec 64) : XPutW.quietW img.us h c s.hm.w.deepSeen ovl = quietAt fe c h s := by
  unfold XPutW.quietW quietAt
  have h1 : (ovl == 0#64) = fe.ovl.isEmpty := by
    cases he : fe.ovl with
    | nil => rw [hov.mpr he]; rfl
    | cons a l =>
      have : ovl ≠ 0#64 := fun h0 => by rw [hov.mp h0] at he; cases he
      simp [this]
  have h2 : (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) == 0#16) = (s.store.lbr h == 0) := by
    have := ConLecheX86.F2.Prove.F7.Whnf.lbr_test hok hl
    by_cases h0 : s.store.lbr h = 0
    · rw [h0, this.mpr h0]; rfl
    · have h3 : BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16) ≠ 0#16 := fun h4 => h0 (this.mp h4)
      rw [beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h0]
  rw [h1, h2]

theorem link_x_putW {L2 : Lim2} {x : XPutW.ArgsW} {s : RState} {t1m t2m : SideImg} {p : PairImg} {q : PairHome.HImg} {c : BitVec 64} {g : Bool} {img' : StoreImg2}
    (hr : KRel L2 s x.fx.img.us t1m t2m x.t p q) (hh32 : x.h < 2 ^ 32) (h0 : x.h ≠ 0) (hv0 : x.v ≠ 0) (hv : x.v < 2 ^ 32) (hs : XPutW.Straight x)
    (hq : XPutW.quietW x.fx.img.us x.h c x.n x.fx.ovl = g) :
    KRel L2 (s.xPutW g x.h fun a => { a with whnfP := some x.v }) x.fx.img.us t1m t2m (XPutW.xAfterW x c img') p q := by
  unfold XPutW.xAfterW
  rw [ite_eq_left hs, hq]
  refine ⟨ConLecheX86.F2.Roots.Prove.Kept.T12Rel.congr hr.t12 (ConLecheX86.Link.RState.xPutW_t1 ..) (ConLecheX86.Link.RState.xPutW_t2 ..) (ConLecheX86.Link.RState.xPutW_store ..) (by rw [ConLecheX86.Link.RState.xPutW_eq]),
    hr.x.putKW g hh32 h0 hv0 hv, hr.pair.congr (ConLecheX86.Link.RState.xPutW_pairTab ..) (by rw [ConLecheX86.Link.RState.xPutW_eq]) (by rw [ConLecheX86.Link.RState.xPutW_eq])⟩

end ConLecheX86.F2.Prove.Kept

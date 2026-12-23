import ConLecheX86.M3k.Model
import ConLecheX86.Prove.Kept.XView
import ConLecheX86.Prove.Kept.PairView
import ConLecheX86.Prove.Kept.T12View
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Model2.Memo3
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Kept.ModelRel

open Kraken.X64

open ConLecheX86.Model X86WP.Heap ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Kept
open_if_ns ConLecheX86.Prove.Kept
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept

/-! ## T1 / T2 -/

structure T12Rel (L2 : Lim2) (s : RState) (us : List (BitVec 32)) (t1m t2m : SideImg) : Prop where
  t1 : ∀ h, ConLecheX86.Prove.Kept.IsE s.store h → s.store.smallAt h = false → s.t1.get? h = dec32 (us.getD (h + 4) 0#32).toNat
  t2 : ∀ h, ConLecheX86.Prove.Kept.IsE s.store h → s.store.smallAt h = false → s.t2.get? h = dec32 (us.getD (h + 5) 0#32).toNat
  side1 : SideView s.store (fun h => s.t1.get? h) t1m
  side2 : SideView s.store (fun h => s.t2.get? h) t2m
  cnt1 : t1m.count = s.cnt1
  cnt2 : t2m.count = s.cnt2
  lim1 : t1m.limit = L2.t1
  lim2 : t2m.limit = L2.t2
  t1dom : ∀ h, (s.t1.get? h).isSome → ConLecheX86.Prove.Kept.IsE s.store h
  t2dom : ∀ h, (s.t2.get? h).isSome → ConLecheX86.Prove.Kept.IsE s.store h

/-! ## T3-T5: the X-map and its records -/

namespace XImg

open_if_ns ConLecheX86.Prove.Kept.XImg
end XImg

/-! ## T7: the PAIR -/

namespace PairImg

open_if_ns ConLecheX86.Prove.Kept.PairImg
end PairImg

/-! ## All of them -/

structure KRel (L2 : Lim2) (s : RState) (us : List (BitVec 32)) (t1m t2m : SideImg) (t : XImg) (p : PairImg) :
    Prop where
  t12 : T12Rel L2 s us t1m t2m
  x : ConLecheX86.Prove.Kept.XRel s t
  pair : ConLecheX86.Prove.Kept.PairRel s p

/-! ### The model's tables, by `rfl` -/

theorem M.putURaw_ff_whnfCore (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L false .whnfCore k v = { s with t2 := s.t2.put2 s.store L.t2 k v } := rfl
theorem M.putURaw_ff_infer (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L false .infer k v = { s with t1 := s.t1.put2 s.store L.t1 k v } := rfl
theorem M.putURaw_ff_whnf (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L false .whnf k v = s.xPut k fun x => { x with whnfP := some v } := rfl
theorem M.putURaw_ff_inferIO (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L false .inferIO k v = s.xPut k fun x => { x with inferIOP := some v } := rfl
theorem M.putURaw_tt_whnfCore (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L true .whnfCore k v = s.xPut k fun x => { x with whnfCoreE := some v } := rfl
theorem M.putURaw_tt_whnf (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L true .whnf k v = s.xPut k fun x => { x with whnfE := some v } := rfl
theorem M.putURaw_tt_infer (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L true .infer k v = s.xPut k fun x => { x with inferE := some v } := rfl
theorem M.putURaw_tt_inferIO (L : Lim2) (s : RState) (k v : Handle) :
    s.putURaw2 L true .inferIO k v = s.xPut k fun x => { x with inferIOE := some v } := rfl

theorem M.putU_def (L : Lim2) (s : RState) (fe : EnvV) (e : Bool) (sl : Slot) (k v : Handle) :
    s.putUF2 L fe e sl k v = if s.store.resBit k then s.putURaw2 L e sl k v
      else if !fe.ovl.isEmpty && sl.kept e then s.putLRaw (sl.sid e) k v else s := rfl
end ConLecheX86.F2.Prove.Kept

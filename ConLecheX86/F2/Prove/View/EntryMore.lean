import ConLecheX86.Prove.View.EntryMore
import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Kept
open ConLecheX86.Link ConLecheX86.Link.Kept
open ConLecheX86.Prove.View (lit_entry)

namespace ConLecheX86.F2.Prove.View
open_if_ns ConLecheX86.Prove.View

theorem keptMore_entry {fe : EnvV} {k : KeptW} {σ : RState} {env : Env}
    (hmemo : ∀ (e : Bool) (sl : Slot) (key : Handle), ((σ.memos e).get sl).get? key = none)
    (hgw : ∀ p, σ.getW p = none)
    (hls : ∀ u, σ.lsimp.get? u = none)
    (hct : ∀ h, σ.constTy.get? h = none)
    (hcv : ∀ h, σ.constVal.get? h = none)
    (hrb : ∀ key, σ.ruleBody.get? key = none)
    (hwb : k.wb.toNat + 8 * ConLecheX86.Prove.Walk.aWords ≤ 2 ^ 64)
    (hlsp : k.lsp.length = ConLecheX86.F2.Model.Layout.C_LIMB / 8)
    (hmax : σ.maxNatSize = ConLeche.Cached.maxNatSizeDefault)
    (hbools : ∃ nil : Handle, σ.store.node? nil = some (.ls []) ∧
      σ.store.node? k.bt.toNat = some (.e (.const (fe.wk.get .boolTrueName) nil)) ∧
      σ.store.node? k.bf.toNat = some (.e (.const (fe.wk.get .boolFalseName) nil)))
    (hdecl : ∀ h, σ.store.declOf h = 0)
    (hnat : σ.store.natRes = false) (hstr : σ.store.strRes = (false, false))
    (hlr : k.lr.toNat % 2 ^ 8 = 0)
    (hctx : σ.store.ctx = []) (hok : EnvOK σ.store fe.base env) (hwk : WkOK σ.store fe.wk)
    (hres : ConLecheX86.Model.Store.ResOK env σ.store)
    (hmem : ConLecheX86.F2.Prove.Kept.MemoTable.KeptTblOK fe σ k.mem)
    (hloc : σ.loc = ∅ := by first | rfl | assumption) :
    KeptMore fe k σ where
  live := by
    refine ⟨fun e sl key v h => ?_, .none hgw⟩
    rw [hmemo e sl key] at h
    exact absurd h (by simp)
  wfit := hwb
  lsBack := by
    intro u v h
    rw [hls u] at h
    exact absurd h (by simp)
  liveT89 := by
    intro h v hv
    rcases hv with hv | hv
    · rw [hct h] at hv; exact absurd hv (by simp)
    · rw [hcv h] at hv; exact absurd hv (by simp)
  liveRB := by
    intro key v h
    rw [hrb key] at h
    exact absurd h (by simp)
  maxNat := hmax
  limbLen := hlsp
  bools := hbools
  lit := lit_entry hdecl hnat hstr hlr
  res := RBase.of_envOK hctx hok hwk hres
  lrHi := by omega
  llive := LocLive.of_empty hloc
  mem := hmem

end ConLecheX86.F2.Prove.View

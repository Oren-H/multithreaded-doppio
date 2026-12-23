import ConLecheX86.M4a.Real
import ConLecheX86.Prove.F0.LayoutMapInit
import ConLecheX86.Prove.Kept.ModelInit

open Kraken.X64

namespace ConLecheX86.Link

open ConLeche ConLecheX86.Model

variable {P env : Env} {fe : EnvV}

/-- `RState.getU_emptyTables` at a literal that writes `xRecLim`: the
unary probes read `t1`, `t2` and `xrec`, none of which this literal
sets, so the same case split answers. -/
theorem RState.getU_emptyTablesX {st : Store} {mn nS nX nP nL xr : Nat} {hm : ConLecheX86.Model.HmSt} (e : Bool) (sl : Slot) (k : Handle) :
    RState.getU
        { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP,
          localLog := nL, xRecLim := xr, hm := hm } e sl k = none := by
  cases e <;> cases sl <;> simp [RState.getU, Memo.get?_empty]

theorem RState.getB_emptyTablesX {st : Store} {mn nS nX nP nL xr : Nat} {hm : ConLecheX86.Model.HmSt} (e : Bool) (k : Handle × Handle) :
    RState.getB
        { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP,
          localLog := nL, xRecLim := xr, hm := hm } e k = none :=
  RState.getB_of_pair_empty _ e k rfl

theorem kok_initX {st : Store} {mn nS nX nP nL xr : Nat} {hm : ConLecheX86.Model.HmSt} (hwf : st.WF) (hbase : EnvOK st fe.base P)
    (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P) (hT' : ViewEnv P env) :
    KOK P env fe
        { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP,
          localLog := nL, xRecLim := xr, hm := hm } where
  tabP := hT
  tabC := hT'
  wf := hwf
  base := hbase
  view := hview
  res := hres
  plain := ⟨fun sl k v h => by
      cases sl <;>
        simp [RState.plain, RState.memos, MemoSet.get, RState.getU_emptyTablesX] at h,
    fun a b r h => by
      simp [RState.plain, RState.memos, RState.getB_emptyTablesX] at h⟩
  eagerM := ⟨fun sl k v h => by
      cases sl <;>
        simp [RState.eagerM, RState.memos, MemoSet.get, RState.getU_emptyTablesX] at h,
    fun a b r h => by
      simp [RState.eagerM, RState.memos, RState.getB_emptyTablesX] at h⟩
  constTy := fun k i h => by simp [Memo.get?_empty] at h
  constVal := fun k i h => by simp [Memo.get?_empty] at h
  ruleBody := fun c j ls i h => by
    rw [RState.ruleBody_of_ruleC_empty _ _ rfl] at h; cases h
  lsimp := fun u v h => by simp [Memo.get?_empty] at h
  lnz := fun u b h => by simp [Memo.get?_empty] at h
  eqv := fun u v b h => by
    rw [RState.eqv_of_leqvC_empty _ _ rfl] at h; cases h
  inst := fun k vs d r h => by simp [Memo.get?_empty] at h

/-- **`KOKL.init` with `xRecLim` quantified too**: `LOK` holds
vacuously at the empty T15, exactly as there. -/
theorem kokL_initX {st : Store} {mn nS nX nP nL xr : Nat} {hm : ConLecheX86.Model.HmSt} (hwf : st.WF) (hbase : EnvOK st fe.base P)
    (hview : EnvOKV st fe env) (hres : st.ResOK P) (hT : HeadEnv P) (hT' : ViewEnv P env) :
    KOKL P env fe
        { store := st, maxNatSize := mn, sideLog := nS, xLog := nX, pairLog := nP,
          localLog := nL, xRecLim := xr, hm := hm } where
  toKOK := kok_initX hwf hbase hview hres hT hT'
  lok :=
    { view := hview
      way0 := fun i w h => by simp at h
      way1 := fun i w h => by simp at h
      stamps := fun i w h => by simp at h
      boundary := fun _ i w h => by simp at h
      pairs := fun i w h => by simp at h }

/-! ## The same at the map's entry state -/

/-! ## `InitOK` at the map's entry state -/

end ConLecheX86.Link

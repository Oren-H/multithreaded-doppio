import ConLecheX86.F2.Model.Layout
import ConLecheX86.M3k.Model
import ConLecheX86.F2.Model2.Memo2
import ConLecheX86.F2.Prove.F0.LayoutMap

open ConLecheX86.F2.Model.Layout
open ConLecheX86.Model (RState Store clog2 xLogOfF2 localLogOfF2)

namespace ConLecheX86.F2.Prove.F0.LayoutMap

def sideLogAt (mx inLen : Nat) : Nat := max C_SIDE_MINLOG (min mx (clog2 (inLen >>> C_SIDE_DIVLOG)))

/-- XMAP capacity at the largest log `mx`: `clamp (clog2 (inLen >>> C_XMAP_DIVLOG)) C_XMAP_MINLOG mx`. -/
def xLogAt (mx inLen : Nat) : Nat := max C_XMAP_MINLOG (min mx (clog2 (inLen >>> C_XMAP_DIVLOG)))

def pairLogAt (mx inLen : Nat) : Nat := max C_PAIR_MINLOG (min mx (clog2 (inLen >>> C_PAIR_DIVLOG)))

def initAt (M : LMap) (st : Store) (inLen : Nat) : RState :=
  { store := st, sideLog := sideLogAt M.sideMaxLog inLen, xLog := xLogAt M.xmapMaxLog inLen,
    pairLog := pairLogAt M.pairMaxLog inLen, localLog := localLogOfF2 inLen, xRecLim := M.cXrec,
    hm := ConLecheX86.Model.HmSt.entry M.cXstk, strict := false }

/-- The three maxLogs are at least the MINLOG rows, in both maps. -/
structure LMap.LogsOK (M : LMap) : Prop where
  side : C_SIDE_MINLOG ≤ M.sideMaxLog
  xmap : C_XMAP_MINLOG ≤ M.xmapMaxLog
  pair : C_PAIR_MINLOG ≤ M.pairMaxLog

theorem full_logsOK : full.LogsOK := ⟨by decide, by decide, by decide⟩

theorem small_logsOK (L : Nat) : (small L).LogsOK :=
  ⟨show C_SIDE_MINLOG ≤ C_SIDE_MAXLOG_SM by decide, show C_XMAP_MINLOG ≤ C_XMAP_MAXLOG_SM by decide,
    show C_PAIR_MINLOG ≤ C_PAIR_MAXLOG_SM by decide⟩

section
variable {M : LMap} (h : M.LogsOK) (st : Store) (inLen : Nat)
include h

theorem initAt_sideLog_le : (initAt M st inLen).sideLog ≤ M.sideMaxLog := by
  have := h.side
  simp only [initAt, sideLogAt]
  omega

theorem initAt_xLog_le : (initAt M st inLen).xLog ≤ M.xmapMaxLog := by
  have := h.xmap
  simp only [initAt, xLogAt]
  omega

theorem initAt_pairLog_le : (initAt M st inLen).pairLog ≤ M.pairMaxLog := by
  have := h.pair
  simp only [initAt, pairLogAt]
  omega

end

theorem initAt_hm (M : LMap) (st : Store) (inLen : Nat) : (initAt M st inLen).hm = ConLecheX86.Model.HmSt.entry M.cXstk := rfl

theorem initAt_store (M : LMap) (st : Store) (inLen : Nat) : (initAt M st inLen).store = st := rfl

/-- The openings' question is off at the entry. -/
theorem initAt_strict (M : LMap) (st : Store) (inLen : Nat) : (initAt M st inLen).strict = false := rfl

/-- No name is given at the entry. -/
theorem initAt_opened (M : LMap) (st : Store) (inLen : Nat) : (initAt M st inLen).opened = [] := rfl

/-- No depth is noted at the entry. -/
theorem initAt_lows (M : LMap) (st : Store) (inLen : Nat) : (initAt M st inLen).lows = [] := rfl

end ConLecheX86.F2.Prove.F0.LayoutMap

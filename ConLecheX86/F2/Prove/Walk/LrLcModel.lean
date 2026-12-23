import ConLecheX86.F2.Prove.Walk.LrSide
import ConLecheX86.Hand.Lx.Sim

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.Hand.Lx

namespace ConLecheX86.F2.Prove.Walk.Lr
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk

theorem lp_of_gx {k : LxKey} {ks us : List Handle} {h r : Handle} {s s' : ILPX} (hwf : s.st.WF2) (hl : LvOK ks us s.st = true)
    (hd : (s.st.decodeE h).isSome) (hlp : s.st.hasLP h = true) (hk : KeyOK k ks us s.st) (hok : LxAll s.st s.lx)
    (hw : gxGo (slOf k) k ks us h s = some (r, s')) :
    lpGo ks us h s.st = some (r, s'.st) ∧ Fix (lpGo ks us h) s'.st r ∧ LxAll s'.st s'.lx ∧ Grown s.st s'.st := by
  obtain ⟨⟨tab, hb, -⟩, hall, hg⟩ := gxGo_sim hwf hl hd hlp hk hok hw _ (TabR.empty ks us s.st) (ConLecheX86.F2.Prove.F5c.LPTabDec.empty s.st)
  have h1 : lpGo ks us h s.st = some (r, s'.st) := by
    unfold lpGo
    have hb' : instLPGoTF2 ks us h { st := s.st } = some (r, { st := s'.st, tab := tab }) := hb
    rw [hb']
  exact ⟨h1, lpGo_fix hwf hl hg.2.2 h1, hall, hg⟩

/-- The key of a call whose names stand in the pool names its pairs. -/
theorem keyOK_pin {p : PinP} {st : Store} {ws : List (BitVec 64)} (hpin : PinOK p ws) (hp : p.pooled = true) (hf : PinFix p)
    (hlv : st.viewLs? p.usn = some p.us) : KeyOK (keyAt (poolWs ws) p.usn p.ks.length p.pa) p.ks p.us st := by
  obtain ⟨-, -, -, hnm⟩ := hpin hp
  refine ⟨p.us, hlv, ?_, ?_, ?_⟩
  · show (namesAt (poolWs ws) p.pa p.ks.length).length = p.ks.length
    simp [namesAt]
  · show p.ks.length ≤ p.us.length
    rw [hf.len]; exact Nat.le_refl _
  · show SameLookup p.ks p.us (namesAt (poolWs ws) p.pa p.ks.length) (p.us.take p.ks.length)
    rw [hnm, ← hf.len, List.take_length]
    exact fun _ => rfl

/-- `inst_lparams_x`'s answer on a term with level names, not every name standing for itself, is the level walk's. -/
theorem lp_of_wt {ks us : List Handle} {h r : Handle} {st st' : Store} (hlp : st.hasLP h = true) (hid : lpIdPairs st ks us = false)
    (hw : instLPWTF2 memoAlways st ks us h = some (r, st')) : lpGo ks us h st = some (r, st') := by
  unfold instLPWTF2 at hw
  simp only [hlp, hid, Bool.not_true, Bool.false_eq_true, ite_false] at hw
  unfold lpGo
  exact hw

end ConLecheX86.F2.Prove.Walk.Lr

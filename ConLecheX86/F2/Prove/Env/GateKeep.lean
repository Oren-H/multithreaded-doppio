import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.Prove.Env.GateKeep

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg CRecOK KindAt crecSize kindOf c5Of u32At tableWords listWords AgreeBelow)

namespace ConLecheX86.F2.Prove.Env.Laid
open_if_ns ConLecheX86.Prove.Env.Laid
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Env

/-- **A prefix record of an `EnvRep` lies below the top** (`EnvRep.tile`, and the next offset's header). -/
theorem tile_end {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hR : EnvRep st V img e) {k o : Nat}
    (ho : e.off[k]? = some o) : o + crecSize e.ews o ≤ e.et := by
  have ht := hR.tile k o ho
  have hl : k < e.off.length := (List.getElem?_eq_some_iff.mp ho).1
  cases hn : e.off[k + 1]? with
  | none => rw [hn] at ht; simp only [Option.getD_none] at ht; omega
  | some o' =>
    rw [hn] at ht
    simp only [Option.getD_some] at ht
    have hl' : k + 1 < e.off.length := (List.getElem?_eq_some_iff.mp hn).1
    have hc : ∃ c, V.base.consts[k + 1]? = some c := by
      have := hR.off_len
      exact ⟨V.base.consts[k + 1]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨c, hc⟩ := hc
    have := (hR.crec (k + 1) c o' hc hn).1
    omega

/-- **Every word below the old top kept: every prefix record stays laid out** (the old records of an install). -/
theorem laid_frame {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hR : EnvRep st V img e)
    {ws' : List (BitVec 64)} (hb : AgreeBelow e.ews ws' e.et) {k : Nat} {c : CInfoH} {o : Nat}
    (hc : V.base.consts[k]? = some c) (ho : e.off[k]? = some o) : LaidOut ws' o c :=
  (hR.laid k c o hc ho).frame (hR.crec k c o hc ho) (ConLecheX86.Prove.Env.Laid.tileAgree_of_below (tile_end hR ho) (hR.laid k c o hc ho).1.1 hR.et_pos hb)

theorem fireDead_frame {st s s' : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hR : EnvRep st V img e)
    {ws' : List (BitVec 64)} (hb : AgreeBelow e.ews ws' e.et) {k : Nat} {c : CInfoH} {o : Nat}
    (hc : V.base.consts[k]? = some c) (ho : e.off[k]? = some o) (hd : FireDead e.ews s o)
    (htop : s.top ≤ s'.top) (hnode : ∀ x, (s.node? x).isSome → (s'.node? x).isSome) : FireDead ws' s' o :=
  hd.frame (hR.crec k c o hc ho) (hR.laid k c o hc ho).1
    (ConLecheX86.Prove.Env.Laid.tileAgree_of_below (tile_end hR ho) (hR.laid k c o hc ho).1.1 hR.et_pos hb) htop hnode

end ConLecheX86.F2.Prove.Env.Laid

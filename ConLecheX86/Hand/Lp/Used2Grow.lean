import ConLecheX86.Hand.Lp.Used2

open Kraken.X64

namespace ConLecheX86.Hand.Lp

open ConLecheX86.Model

/-- A claim holds over a longer injective first dictionary. -/
theorem Claim2.mono1 {D E D2 : List Handle} {o : Option (List Handle)} {m1 m2 : BitVec 64}
    (h : Claim2 D D2 o m1 m2) (hnd : (D ++ E).Nodup) : Claim2 (D ++ E) D2 o m1 m2 := by
  intro hb
  obtain ⟨N, P, Q, e, ha, hb2, hP, hQ, hN⟩ := h hb
  refine ⟨N, P, Q, e, ?_, hb2, fun n hn => List.mem_append_left _ (hP n hn), hQ, hN⟩
  rw [ha, maskOf_append_dict]
  intro n hn hE
  exact (List.nodup_append.mp hnd).2.2 n (hP n hn) n hE rfl

/-- A claim holds over every injective first dictionary that extends it. -/
theorem Claim2.prefix1 {D D' D2 : List Handle} {o : Option (List Handle)} {m1 m2 : BitVec 64}
    (h : Claim2 D D2 o m1 m2) (hp : D <+: D') (hnd : D'.Nodup) : Claim2 D' D2 o m1 m2 := by
  obtain ⟨E, rfl⟩ := hp
  exact h.mono1 hnd

/-- The side table's invariant holds over every injective first dictionary that extends it. -/
theorem LpInv2.prefix1 {st : Store} {U : Handle → Option (List Handle)} {D D' D2 : List Handle}
    {ws : List (BitVec 64)} (h : LpInv2 st U D D2 ws) (hp : D <+: D') (hnd : D'.Nodup) :
    LpInv2 st U D' D2 ws := by
  obtain ⟨hl, hn2, hs⟩ := h
  refine ⟨hl, hn2, fun i hi hk => ?_⟩
  obtain ⟨hnode, hc⟩ := hs i hi hk
  exact ⟨hnode, hc.prefix1 hp hnd⟩

end ConLecheX86.Hand.Lp

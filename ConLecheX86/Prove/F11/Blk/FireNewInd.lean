import ConLecheX86.Prove.F11.Blk.InstallLemmas
import ConLecheX86.Prove.F11.Blk.ArmBridge
import ConLecheX86.Prove.Env.BlockRep

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block

namespace ConLecheX86.Prove.F11.Blk.FireNewInd

/-- **The install's hand-out IS the new records' fire fact**: the AFTER image carries the install's own words
and top (`hews`, `het`: `BlockFire` is stated at the state the loop leaves, which is where the records are) and
its offsets are some list followed by the block's chain (`hoff`) whose length is the BEFORE image's
(`hlen`), so every offset past that length is a record of the chain and the hand-out answers `EnvFireNew` with
the same three word and store hypotheses. Nothing but the LENGTH of the before image's offsets is read, which
is what lets the call site hand in the install ghost's own list instead of the split's. -/
theorem envFireNew_of_blockFire {e e' : EnvImg} {ws : List (BitVec 64)} {et j0 n : Nat} {off0 : List Nat}
    {st : Store} (hews : e'.ews = ws) (het : e'.et = et) (hlen : off0.length = e.off.length)
    (hoff : e'.off = off0 ++ chainOffs ws j0 n)
    (hBF : ConLecheX86.Prove.F11.Blk.IPfx.BlockFire ws et j0 n st) :
    ConLecheX86.Prove.F11.Blk.EnvFireNew e e' st := by
  intro k o hk ho ws2 st' hag htop hnode
  rw [hoff, List.getElem?_append_right (by omega)] at ho
  refine hBF (k - off0.length) o ho ws2 st' (fun j hj => ?_) htop hnode
  rw [← hews]
  exact hag j (by rw [het]; exact hj)

theorem envFireNew_mono {e e' : EnvImg} {st st2 : Store} (htop : st.top ≤ st2.top)
    (hnode : ∀ h, (st.node? h).isSome = true → (st2.node? h).isSome = true)
    (hF : ConLecheX86.Prove.F11.Blk.EnvFireNew e e' st) :
    ConLecheX86.Prove.F11.Blk.EnvFireNew e e' st2 := by
  intro k o hk ho ws st' hag htop2 hnode2
  exact hF k o hk ho ws st' hag (Nat.le_trans htop htop2) (fun x hx => hnode2 x (hnode x hx))

end ConLecheX86.Prove.F11.Blk.FireNewInd

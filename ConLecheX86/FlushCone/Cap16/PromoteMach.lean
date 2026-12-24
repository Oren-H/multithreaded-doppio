import ConLecheX86.FlushCone.Cap16.PromoteRename
import ConLecheX86.FlushCone.Prove.Cap16.PartRehash
import ConLecheX86.FlushCone.Prove.Cap16.RehashStage
import ConLecheX86.Prove.Env.View
import ConLecheX86.Prove.Store.GenMakers
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.M3k.Iface
import ConLecheX86.M4a.Env

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom EnvRep kindOf crecSize u32At)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)

namespace ConLecheX86.Prove.Cap16

variable [XHost]

/-- `S_PROMO_LIMIT`, the end of the promotion zone. -/
def O_PROMO_LIMIT : Nat := 2112

def promoNeed : Nat := 160

/-- `S_ENV_SCAN`, the first CREC byte a flush has not scanned. -/
def O_ENV_SCAN : Nat := 1272

/-- The zone words `cap_promote` reads at its entry and leaves as they are: the scratch base and the zone's
end. (The zone's top, `S_PROMO_TOP`, is written and is a separate cell.) -/
def ZoneCells (S : BitVec 64) (pl sb : Nat) : SepProp :=
  ((S + BitVec.ofNat 64 O_PROMO_LIMIT) ↦₆₄ BitVec.ofNat 64 pl) ∗
    ((S + BitVec.ofNat 64 O_SCR_BASE) ↦₆₄ BitVec.ofNat 64 sb)

/-- The scan mark (`S_ENV_SCAN`), as an ADDRESS: the CREC word offset `ss` of the ENV area `e`, i.e. the first
CREC the flush has not scanned. `S_ENV_TOP` is `EnvCells`', not this one's. -/
def ScanCell (S : BitVec 64) (e : EnvImg) (ss : Nat) : SepProp :=
  (S + BitVec.ofNat 64 O_ENV_SCAN) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * ss))

/-! ## The ghost of a call -/

/-- What the caller hands over. `cap_promote` takes no register argument: `r14` is the state block and `r15`
the arena base, as everywhere in the store family. -/
structure PromoArgs (V : Tables) where
  /-- The store as the flush found it, scratch nodes included: what the promotion READS. -/
  st : Store
  /-- That store cut to the persistent tier, which the four tables hold after step 1. -/
  stc : Store
  /-- The store image at the flush's entry. -/
  img0 : StoreImg
  /-- The store image after step 1: this part's entry image. -/
  img : StoreImg
  /-- The T_GEN image at the flush's entry. -/
  g0 : GenImg
  /-- The T_GEN image after step 1. -/
  g : GenImg
  /-- `S_PROMO_TOP` at the entry: the zone's first free handle. -/
  P : Nat
  /-- `S_PROMO_LIMIT`. -/
  pl : Nat
  /-- `S_SCR_BASE`. -/
  sb : Nat
  /-- The environment view the knot holds at the boundary: its table `fe.base` carries the constant records
  (`consts`) and the projection tables (`tables`) the scan walks, and its overlay is empty there. -/
  fe : EnvV
  /-- The machine image of the environment: ENV, the overlay, OVLMAP and
  the overlay records, with their state words. -/
  e : EnvImg
  /-- `S_ENV_SCAN` as a word offset in ENV: the first CREC the flush has not scanned. -/
  ss : Nat
  /-- `S_STACK_LIMIT` (`S + 56`), which `cap_promote_go` tests at its entry. -/
  lim : BitVec 64
  /-- The lowest byte of the stack area: the walk pushes and recurses, so the area `[lo, rsp)` is owned by
  the contract. -/
  lo : BitVec 64
  vi : V.Img
  /-- The word in `S_LIT_RES` (`S + 704`), which the three literal makers take beside `V.cells` and which
  therefore has to be owned here as well: every callee's `pre` holds
  `LitCell S lr` and its `args` ask `LitResOK st lr`. -/
  lr : BitVec 64

def FireAtW (ews : List (BitVec 64)) (o : Nat) : Prop :=
  kindOf ews o = 6 → ∀ i : Nat, i < (EnvFrame.rulesExtent ews o).2 / 2 →
    ConLecheX86.Prove.Store.fld (ews.getD ((EnvFrame.rulesExtent ews o).1 + 2 * i + 1) 0) 32 32 = 0 ∨
    ConLecheX86.Prove.Store.fld (ews.getD ((EnvFrame.rulesExtent ews o).1 + 2 * i + 1) 0) 32 32 = (EnvFrame.fireExtent ews o).1

def FireLive (ews : List (BitVec 64)) (sb : Nat) (src : Store) (o : Nat) : Prop :=
  kindOf ews o = 6 → EnvFrame.FireWalked ews o →
    ((ConLecheX86.Prove.Store.fld (ews.getD (EnvFrame.fireBase ews o) 0) 0 8 = 1 ∨ ConLecheX86.Prove.Store.fld (ews.getD (EnvFrame.fireBase ews o) 0) 0 8 = 2) →
      ∀ i : Nat, i < EnvFrame.fireLv ews o → sb ≤ u32At ews (EnvFrame.fireBase ews o + 1) i →
        u32At ews (EnvFrame.fireBase ews o + 1) i < src.top ∧
          (src.node? (u32At ews (EnvFrame.fireBase ews o + 1) i)).isSome) ∧
    (ConLecheX86.Prove.Store.fld (ews.getD (EnvFrame.fireBase ews o) 0) 0 8 = 1 →
      ∀ i : Nat, i < u32At ews (EnvFrame.firePin ews o) 0 → sb ≤ u32At ews (EnvFrame.firePin ews o) (i + 1) →
        u32At ews (EnvFrame.firePin ews o) (i + 1) < src.top ∧
          (src.node? (u32At ews (EnvFrame.firePin ews o) (i + 1))).isSome)

/-- **The scratch tier's words, a cell group of their own**: the
words past the makers' arena, from `B + 8 * lim` on, where `lim` is the makers' limit (= their `cap`, so
`ArenaOK` of the joined list `ws ++ sws` places the read store's nodes at their own indices). The makers never
own these cells, so a call keeps them by the frame. Defined here so that
`capPromoteC`'s post can return them. -/
def ScratchCells (B : BitVec 64) (lim : Nat) (sws : List (BitVec 64)) : SepProp :=
  (B + BitVec.ofNat 64 (8 * lim)) ↦₆₄* sws

/-! ## The contract -/

end ConLecheX86.Prove.Cap16

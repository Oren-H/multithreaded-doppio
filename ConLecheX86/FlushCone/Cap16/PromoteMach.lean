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

def CacheZero (st : Store) (ws : List (BitVec 64)) (P : Nat) : Prop :=
  ∀ h, P ≤ h → h < st.top →
    (((∃ e, st.node? h = some (.e e)) ∨ (∃ l, st.node? h = some (.l l)) ∨
          (∃ v, st.node? h = some (.n v))) →
        ws.getD (h + 2) 0#64 = 0#64) ∧
    ((∃ n us, st.node? h = some (.e (.const n us))) → ws.getD (h + 3) 0#64 = 0#64)

structure BeforeRehash {V : Tables} (x : PromoArgs V) : Prop where
  imgs : GenImgsOK x.st x.img0 x.g0
  cut : CutAt x.st x.P x.stc
  tiled : x.st.TiledTo x.P
  tier : x.P ≤ x.sb
  top : x.P ≤ x.img0.top
  sb_lt : x.sb ≤ 2 ^ 32
  sb_pos : 0 < x.sb

/-- **The zone**: it lies below the scratch tier, the arena holds no node in it yet (the model `Pre`'s
`zone_empty`), and the scan mark is inside ENV. -/
structure ZoneOK {V : Tables} (x : PromoArgs V) : Prop where
  zone : x.P ≤ x.pl
  below_scratch : x.pl ≤ x.sb
  zone_cap : x.pl ≤ x.st.cap
  zone_empty : ∀ h : Handle, x.P ≤ h → h < x.sb → x.st.nodes[h]? = none
  wf : x.st.WF
  scan : x.ss ≤ x.e.et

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

structure EnvAtBoundary {V : Tables} (x : PromoArgs V) : Prop where
  rep : EnvRep x.st x.fe x.img x.e
  ovl_empty : x.e.n = 0
  live : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c,
    x.sb ≤ h → h < x.st.top ∧ (x.st.node? h).isSome
  /-- The same for the projection tables, whose bodies `cap_promote_proj` rewrites. -/
  tables_live : ∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
    x.sb ≤ h → h < x.st.top ∧ (x.st.node? h).isSome
  low_split : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → ∀ h ∈ CInfoH.hs c,
    h < x.sb → h < x.P
  /-- The same for the projection tables (the bodies `cap_promote_proj` walks). -/
  low_split_tab : ∀ (j : Nat) (tb : ProjTableH), x.fe.base.tables[j]? = some tb → ∀ h ∈ ProjTableH.hs tb,
    h < x.sb → h < x.P
  thm_word : ∀ (k o : Nat), x.e.off[k]? = some o → kindOf x.e.ews o = 3 →
    u32At x.e.ews (o + 2) 1 < x.sb
  name_low : ∀ (k : Nat) (c : CInfoH), x.fe.base.consts[k]? = some c → c.cv.name < x.sb
  /-- **ENV DOES NOT REACH THE TOP OF THE ADDRESS SPACE**. `EnvRep.eb_geom` is the weak
  form `eb + 8 * |ews| ≤ 2 ^ 64` on purpose, so `eb + 8 * et = 2 ^ 64` is admitted; there the loop's own test
  `cmpq 1256(%r14), %r12; jae cap_promote__done` compares against the word 0 and jumps on the FIRST record,
  and the measure of the scan reads `4 * 2 ^ 64`. It holds whenever ENV is not completely full. -/
  env_fits : x.e.eb.toNat + 8 * x.e.et < 2 ^ 64
  /-- **ENV'S WORD 0 IS RESERVED** (`off_pos` says no record sits there). With its low half zero, a list "at
  offset 0" is the empty list, which is what the callees' zero path returns. -/
  env_word0 : u32At x.e.ews 0 0 = 0
  /-- **THE SCAN MARK IS AT A RECORD BOUNDARY**, so the first turn of the loop has
  a record to read. The later turns get it from `EnvRep.tile`. -/
  scan_at : x.ss < x.e.et → ∃ k : Nat, x.e.off[k]? = some x.ss
  /-- **EVERY RECORD KEEPS TO ITS TILE**: its header is six words, its level list
  and its kind's tails lie inside it. `EnvRep` does not say so, and the arms' writes need it to leave the other
  records' bytes alone (`EnvFrame.EnvRep.of_write`). -/
  tails_in : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    ConLecheX86.Prove.Cap16.EnvFrame.TailsIn x.e.ews o c
  /-- **A REC's rules name no fire but the one by position**. -/
  fire_at : ∀ (k o : Nat), x.e.off[k]? = some o → FireAtW x.e.ews o
  fire : ∀ (k o : Nat), x.e.off[k]? = some o → x.ss ≤ o → FireLive x.e.ews x.sb x.st o
  below_scan : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c →
    x.e.off[k]? = some o → o < x.ss → ∀ h ∈ CInfoH.hs c, h < x.sb
  /-- The same for a projection table, which belongs to the IND record that points at it (`tableOfK`): below
  the mark its bodies hold no scratch handle either. `cap_promote_proj` rewrites those bodies, so without this
  the tables of the records below the mark would have to be walked again. -/
  below_scan_tab : ∀ (k : Nat) (c : CInfoH) (o : Nat) (tb : ProjTableH),
    x.fe.base.consts[k]? = some c → x.e.off[k]? = some o → o < x.ss →
      ConLecheX86.Prove.Env.tableOfK x.fe x.e.ews x.e.off k = some tb →
        ∀ h ∈ ProjTableH.hs tb, h < x.sb

structure CutStoreOK {V : Tables} (x : PromoArgs V) : Prop where
  /-- The cut store, with its capacity cut to the zone's end, is what the zone image describes (its top is the
  zone's base, its limit the zone's end). -/
  imgok : StoreImgOK { x.stc with cap := x.pl }
    { x.img with ws := x.img.ws.take x.pl, top := x.P, limit := x.pl }
  /-- The literal result is still the one the flush interned. -/
  lit : LitResOK x.stc x.lr
  packed : x.stc.Packed
  /-- The other tables of the family describe that store at that image. -/
  vok : V.ok { x.stc with cap := x.pl }
    { x.img with ws := x.img.ws.take x.pl, top := x.P, limit := x.pl } x.vi
  /-- The environment bytes stand for the entry's table at the CUT store too: the records' handles are the
  same, and the store only enters `EnvRep` through what the handles decode to (`st.node?`, `st.declOf`: no
  field of `EnvRep` reads the capacity, so this one stays at `x.stc`). -/
  rep : ConLecheX86.Prove.Env.EnvRep x.stc ⟨x.fe.base, [], x.fe.wk⟩
    { x.img with ws := x.img.ws.take x.pl, top := x.P, limit := x.pl } x.e

/-- **The scratch tier's words, a cell group of their own**: the
words past the makers' arena, from `B + 8 * lim` on, where `lim` is the makers' limit (= their `cap`, so
`ArenaOK` of the joined list `ws ++ sws` places the read store's nodes at their own indices). The makers never
own these cells, so a call keeps them by the frame. Defined here so that
`capPromoteC`'s post can return them. -/
def ScratchCells (B : BitVec 64) (lim : Nat) (sws : List (BitVec 64)) : SepProp :=
  (B + BitVec.ofNat 64 (8 * lim)) ↦₆₄* sws

/-! ## The contract -/

end ConLecheX86.Prove.Cap16

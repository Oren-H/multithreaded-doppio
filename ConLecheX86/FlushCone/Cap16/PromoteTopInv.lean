import ConLecheX86.FlushCone.Cap16.PromoteTopCuts

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom EnvRep CRecOK)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)
open ConLecheX86.Cap16 (denoteAgree)

namespace ConLecheX86.Prove.Cap16.Top

open ConLecheX86.Prove.Cap16

variable [XHost]

def mapCv (ρ : Handle → Handle) : CInfoH → CInfoH
  | .axiomInfo v => .axiomInfo (v.mapH ρ)
  | .defnInfo v x h => .defnInfo (v.mapH ρ) x h
  | .thmInfo v => .thmInfo (v.mapH ρ)
  | .indInfo v c => .indInfo (v.mapH ρ) c
  | .ctorInfo v nP nF T => .ctorInfo (v.mapH ρ) nP nF T
  | .recInfo v mI rP isK rs => .recInfo (v.mapH ρ) mI rP isK rs

structure Ghost (V : Tables) where
  /-- The store after the fields already promoted. -/
  st : Store
  /-- The store image at that store. -/
  img : StoreImg
  /-- The image of the other tables at that store (`V` is the table family the five callees are stated
  over; at the instantiation it is T_GEN). -/
  vi : V.Img
  /-- The machine image of the environment at that store. -/
  e : EnvImg
  /-- The constant table the ENV bytes stand for at that store (the view's `base`; its overlay is empty from
  the entry to the return). -/
  V : EnvT
  rho : Handle → Handle
  i : Nat

def RenOK {V : Tables} (x : PromoArgs V) (gh : Ghost V) (h : Handle) : Prop :=
  (x.sb ≤ h → gh.rho h < gh.st.top ∧ denoteAgree x.st gh.st h (gh.rho h)) ∧ (h < x.sb → gh.rho h = h)

/-- **The scratch tier's words**: the entry image's words past the zone's end. The
makers' arena is the first `pl` words; these follow it, are read and never written. -/
def scrW {V : Tables} (x : PromoArgs V) : List (BitVec 64) := x.img.ws.drop x.pl

/-- **The makers' image at the entry**: the first `pl` words of the entry image,
top `P` (`S_ARENA_TOP := S_PROMO_TOP`), limit `pl` (`S_ARENA_LIMIT := S_PROMO_LIMIT`). The scratch words past
it are `scrW x`, a cell group of their own. -/
def zoneImg {V : Tables} (x : PromoArgs V) : StoreImg :=
  { x.img with ws := x.img.ws.take x.pl, top := x.P, limit := x.pl }

def TabRow (ews : List (BitVec 64)) (o : Nat) (row : CInfoH) (t : ProjTableH) : Prop :=
  ConLecheX86.Prove.Env.kindOf ews o = 4 ∧ ConLecheX86.Prove.Env.c5Of ews o ≠ 0 ∧
    ConLecheX86.Prove.Env.tableAt ews (ConLecheX86.Prove.Env.c5Of ews o) row = t

def entryTab {V : Tables} (x : PromoArgs V) (o : Nat) (c : CInfoH) : ProjTableH :=
  ConLecheX86.Prove.Env.tableAt x.e.ews (ConLecheX86.Prove.Env.c5Of x.e.ews o) c

/-- The phase renames the whole row: `cur` is `CInfoH.mapH` (the phase after `cap_promote_proj`, `AtDone`). -/
def IsMapH (cur : (Handle → Handle) → CInfoH → CInfoH) : Prop := ∀ (ρ : Handle → Handle) (c : CInfoH),
  cur ρ c = CInfoH.mapH ρ c

structure Inv {V : Tables} (x : PromoArgs V) (gh : Ghost V)
    (cur : (Handle → Handle) → CInfoH → CInfoH) (hsCur : CInfoH → List Handle) : Prop where
  scan_lo : x.ss ≤ gh.i
  scan_hi : gh.i ≤ x.e.et
  boundary : gh.i < x.e.et → ∃ k : Nat, x.e.off[k]? = some gh.i
  /-- THE RENAMING, on the records already walked: every handle field of a record below `r12` has been
  promoted. -/
  renamed_below : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c →
    x.e.off[k]? = some o → o < gh.i → ∀ h ∈ CInfoH.hs c, RenOK x gh h
  renamed_cur : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c →
    x.e.off[k]? = some o → o = gh.i → ∀ h ∈ hsCur c, RenOK x gh h
  view_below : ∀ (k o : Nat), x.e.off[k]? = some o → o < gh.i →
    gh.V.consts[k]? = (x.fe.base.consts[k]?).map (CInfoH.mapH gh.rho)
  view_cur : ∀ (k o : Nat), x.e.off[k]? = some o → o = gh.i →
    gh.V.consts[k]? = (x.fe.base.consts[k]?).map (cur gh.rho)
  view_above : ∀ (k o : Nat), x.e.off[k]? = some o → gh.i < o →
    gh.V.consts[k]? = x.fe.base.consts[k]?
  keeps_low : ∀ (h : Handle), 1 ≤ h → h < x.P → gh.st.nodes[h]? = x.st.nodes[h]?
  entries : ∀ (h : Handle) (ent : Entry), gh.st.nodes[h]? = some ent → 1 ≤ h ∧ h + ent.node.words ≤ gh.st.top
  index : ∀ (v : Node) (h : Handle), gh.st.index[v]? = some h ↔ gh.st.node? h = some v
  wf : gh.st.WF
  children : ∀ (h : Handle) (v : Node), 1 ≤ h → h < gh.st.top → gh.st.node? h = some v →
    ∀ c ∈ v.kids, 1 ≤ c ∧ c < gh.st.top
  /-- THE IMAGES. The arena has only grown, and it encodes the current store. -/
  grow : Grow (zoneImg x) gh.img
  /-- The makers' image stands for the makers' store, and the literal word is right for it: every callee's
  `args` asks both. -/
  imgok : StoreImgOK gh.st gh.img
  litres : LitResOK gh.st x.lr
  thm_low : ∀ (k o : Nat), x.e.off[k]? = some o → ConLecheX86.Prove.Env.kindOf gh.e.ews o = 3 →
    ConLecheX86.Prove.Env.u32At gh.e.ews (o + 2) 1 < x.sb
  arena : ArenaOK gh.st gh.img.ws
  payload : PayloadOK gh.st gh.img.ws
  vok : V.ok gh.st gh.img gh.vi
  /-- **THE TWO STORES.** `x.st` is the store the flush left, with the scratch tier, which the promotion
  READS; `gh.st` is the store the makers build in, whose top is the zone's. They agree below the scratch base,
  and the read store's nodes lie in the same arena word array, so every callee's `ScratchOK`/`SrcAgree`
  premises are available at the arms. -/
  src_agree : SrcAgree x.st gh.st x.sb
  scratch : ScratchOK x.st gh.img.ws (scrW x)
  /-- The zone words the entry wrote: the top follows the store, the limit is `S_PROMO_LIMIT`. -/
  img_top : gh.img.top = gh.st.top
  img_limit : gh.img.limit = x.pl
  /-- The promotion stays inside the zone. -/
  in_zone : gh.st.top ≤ x.pl
  rep : EnvRep gh.st ⟨gh.V, [], x.fe.wk⟩ gh.img gh.e
  geom : EnvGeom x.e gh.e
  et : gh.e.et = x.e.et
  off : gh.e.off = x.e.off
  word0 : ConLecheX86.Prove.Env.u32At gh.e.ews 0 0 = 0
  /-- The records keep to their tiles in the CURRENT words: the walk overwrites handle words
  inside a record, so the next write's frame reads the tails here, not at the entry. -/
  tails : ∀ (k : Nat) (c : CInfoH) (o : Nat), gh.V.consts[k]? = some c → x.e.off[k]? = some o →
    ConLecheX86.Prove.Cap16.EnvFrame.TailsIn gh.e.ews o c
  fire_at_cur : ∀ (k o : Nat), x.e.off[k]? = some o → gh.i ≤ o → FireAtW gh.e.ews o
  fire_cur : ∀ (k o : Nat), x.e.off[k]? = some o → gh.i ≤ o → FireLive gh.e.ews x.sb x.st o
  /-- The four table bases and generations are the entry's: the promotion interns into them, it does not move
  them (the conjuncts `capPromoteC.post` ends with). -/
  tapp : gh.img.tapp.base = x.img.tapp.base
  tlam : gh.img.tlam.base = x.img.tlam.base
  tpi : gh.img.tpi.base = x.img.tpi.base
  tapp_lg : gh.img.tapp.lg = x.img.tapp.lg
  tlam_lg : gh.img.tlam.lg = x.img.tlam.lg
  tpi_lg : gh.img.tpi.lg = x.img.tpi.lg
  tab_below : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    o < gh.i → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 → ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 →
    TabRow gh.e.ews o (c.mapH gh.rho) ((entryTab x o c).mapH gh.rho)
  tab_cur : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    o = gh.i → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 → ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 →
    (IsMapH cur → TabRow gh.e.ews o (cur gh.rho c) ((entryTab x o c).mapH gh.rho)) ∧
    (¬ IsMapH cur → TabRow gh.e.ews o (cur gh.rho c) (entryTab x o (cur gh.rho c)))
  tab_above : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    gh.i < o → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 → ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 →
    TabRow gh.e.ews o c (entryTab x o c)
  tab_ren : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    (o < gh.i ∨ (o = gh.i ∧ IsMapH cur)) → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 →
    ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 → ∀ u ∈ ProjTableH.hs (entryTab x o c), RenOK x gh u
  packed : gh.st.Packed
  grows : ConLecheX86.Link.Kept.Grows { x.stc with cap := x.pl } gh.st
  c5_eq : ∀ (k o : Nat), x.e.off[k]? = some o →
    ConLecheX86.Prove.Env.c5Of gh.e.ews o = ConLecheX86.Prove.Env.c5Of x.e.ews o
  cache : ConLecheX86.Prove.Cap16.CacheZero gh.st gh.img.ws x.P

omit [XHost] in
/-- **A run of halves that misses word `o + 5` keeps `c5`**. -/
theorem c5Of_setHalves_out {ws : List (BitVec 64)} {j : Nat} {vs : List (BitVec 32)}
    (hj : j + vs.length ≤ 2 * ws.length) (o : Nat) (h : 2 * (o + 5) + 1 < j ∨ j + vs.length ≤ 2 * (o + 5)) :
    ConLecheX86.Prove.Env.c5Of (ConLecheX86.Prove.Cap16.EnvFrame.setHalves ws j vs) o =
      ConLecheX86.Prove.Env.c5Of ws o := by
  unfold ConLecheX86.Prove.Env.c5Of
  rw [ConLecheX86.Prove.Cap16.EnvFrame.getD_setHalves_out ws j vs hj (o + 5) h]

omit [XHost] in
theorem TabRow.frame {ws ws' : List (BitVec 64)} {lim o : Nat} {c row : CInfoH} {t : ProjTableH}
    (h : TabRow ws o row t) (hc : CRecOK ws lim o c) (ht : ConLecheX86.Prove.Cap16.EnvFrame.TailsIn ws o c)
    (ha : ConLecheX86.Prove.Cap16.EnvFrame.TileAgree ws ws' o)
    (h6 : 6 ≤ ConLecheX86.Prove.Env.crecSize ws o) : TabRow ws' o row t := by
  obtain ⟨h4, h5, hT⟩ := h
  have hw := ConLecheX86.Prove.Cap16.EnvFrame.table_agree hc ht ha h4 h5
  obtain ⟨ek, e5⟩ := ConLecheX86.Prove.Cap16.EnvFrame.kind_c5_frame ha h6
  refine ⟨by rw [ek]; exact h4, by rw [e5]; exact h5, ?_⟩
  rw [e5, ConLecheX86.Prove.Cap16.EnvFrame.tableAt_frame hw]
  exact hT

omit [XHost] in
/-- `AtDone`'s phase renames the whole row. -/
theorem isMapH_mapH : IsMapH CInfoH.mapH := fun _ _ => rfl

omit [XHost] in
/-- `AtArm`'s phase does not (an IND's `all` is kept). -/
theorem not_isMapH_mapCv : ¬ IsMapH mapCv := by
  intro h
  have e := h (fun _ => 1) (.indInfo default { all := [0] })
  simp [mapCv, CInfoH.mapH, IndCapsH.mapH] at e

omit [XHost] in
/-- `AtHead`'s phase does not. -/
theorem not_isMapH_id : ¬ IsMapH (fun _ c => c) := by
  intro h
  have e := h (fun _ => 1) (.indInfo default { all := [0] })
  simp [CInfoH.mapH, IndCapsH.mapH] at e

/-- **The frame of `cap_promote`**: four saved registers and the alignment pad, 40 bytes, so the stack
pointer at every cut from `crec` on is the entry's less 40. -/
def frame : Nat := 40

def Mem {V : Tables} (x : PromoArgs V) (gh : Ghost V) (B S r : BitVec 64) : SepProp :=
  StoreCells B S gh.img ∗ V.cells S gh.vi ∗ LitCell S x.lr ∗ EnvCells S gh.e ∗
    PromoTopCell S x.P ∗ ZoneCells S x.pl x.sb ∗ ScanCell S x.e x.ss ∗ LimitCell S x.lim ∗
    StackCells x.lo r ∗ ScratchCells B x.pl (scrW x)

def ScanAt {V : Tables} (gh : Ghost V) (s : MachineData) : Prop :=
  s.regs.r12.toBitVec = gh.e.eb + BitVec.ofNat 64 (8 * gh.i)

end ConLecheX86.Prove.Cap16.Top

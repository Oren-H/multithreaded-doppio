import ConLecheX86.F2.FlushCone.Cap16.MovedCall
import ConLecheX86.FlushCone.Cap16.PromoteTopCuts
import ConLecheX86.F2.FlushCone.Cap16.TopEnvFrame
import ConLecheX86.F2.FlushCone.Cap16.PromoteCode2
import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Flush.PromoteStmt
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.GateKeep
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.TiledS2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.FlushCone.Cap16.PromoteTopInv

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvGeom CRecOK)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.Prove.F5c (StackCells StackFit)
open ConLecheX86.Cap16 (denoteAgree)

namespace ConLecheX86.F2.Prove.Cap16.Top
open_if_ns ConLecheX86.Prove.Cap16.Top
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Cap16 ConLecheX86.Prove.Cap16.Top

open_if_ns ConLecheX86.F2.Prove.Cap16
open ConLecheX86.F2.Flush.Promote

variable [XHost]

structure Ghost (V : Tables2) where
  /-- The store after the fields already promoted. -/
  st : Store
  /-- The store image at that store. -/
  img : StoreImg2
  /-- The image of the other tables at that store (`V` is the table family the five callees are stated
  over; at the instantiation it is T_GEN). -/
  vi : V.Img
  sc : Scr V
  /-- The machine image of the environment at that store. -/
  e : EnvImg
  /-- The constant table the ENV bytes stand for at that store (the view's `base`; its overlay is empty from
  the entry to the return). -/
  V : EnvT
  rho : Handle → Handle
  i : Nat

def RenOK {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (h : Handle) : Prop :=
  (x.sb ≤ h → gh.rho h < gh.st.top ∧ denoteAgree x.st gh.st h (gh.rho h)) ∧ (h < x.sb → gh.rho h = h)

def scrW {V : Tables2} (x : PromoArgs2 V) : List (BitVec 32) := x.img.us.drop x.pl

/-- **The makers' image at the entry**: the first `pl` words of the entry image,
top `P` (`S_ARENA_TOP := S_PROMO_TOP`), limit `pl` (`S_ARENA_LIMIT := S_PROMO_LIMIT`). The scratch words past
it are `scrW x`, a cell group of their own. -/
def zoneImg {V : Tables2} (x : PromoArgs2 V) : StoreImg2 :=
  { x.img with us := x.img.us.take x.pl, top := x.P, limit := x.pl }

def entryTab {V : Tables2} (x : PromoArgs2 V) (o : Nat) (c : CInfoH) : ProjTableH :=
  ConLecheX86.Prove.Env.tableAt x.e.ews (ConLecheX86.Prove.Env.c5Of x.e.ews o) c

structure Inv {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V)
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
  grow : Grow2 (zoneImg x) gh.img
  /-- The makers' image stands for the makers' store, and the literal word is right for it: every callee's
  `args` asks both. -/
  imgok : StoreImgOK2 gh.st gh.img
  litres : LitResOK gh.st x.lr
  thm_low : ∀ (k o : Nat), x.e.off[k]? = some o → ConLecheX86.Prove.Env.kindOf gh.e.ews o = 3 →
    ConLecheX86.Prove.Env.u32At gh.e.ews (o + 2) 1 < x.sb
  arena : ArenaOK2 gh.st gh.img.us
  payload : PayloadOK2 gh.st gh.img.us
  pads : ConLecheX86.Model.Store.PadsOK2 gh.st gh.img.us
  vok : V.ok gh.st gh.img gh.vi
  /-- **THE TWO STORES.** `x.st` is the store the flush left, with the scratch tier, which the promotion
  READS; `gh.st` is the store the makers build in, whose top is the zone's. They agree below the scratch base,
  and the read store's nodes lie in the same arena word array, so every callee's `ScratchOK`/`SrcAgree`
  premises are available at the arms. -/
  src_agree : SrcAgree x.st gh.st x.sb
  scratch : ScratchOK x.st gh.img.us gh.sc.old
  src_is : SrcIs V x.st x.sb gh.sc
  sc_old : gh.sc.old = scrW x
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
  floor : gh.img.fl = x.img.fl
  older : gh.img.old = x.img.old
  tab_below : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    o < gh.i → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 → ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 →
    ConLecheX86.Prove.Cap16.Top.TabRow gh.e.ews o (c.mapH gh.rho) ((entryTab x o c).mapH gh.rho)
  tab_cur : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    o = gh.i → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 → ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 →
    (ConLecheX86.Prove.Cap16.Top.IsMapH cur → ConLecheX86.Prove.Cap16.Top.TabRow gh.e.ews o (cur gh.rho c) ((entryTab x o c).mapH gh.rho)) ∧
    (¬ ConLecheX86.Prove.Cap16.Top.IsMapH cur → ConLecheX86.Prove.Cap16.Top.TabRow gh.e.ews o (cur gh.rho c) (entryTab x o (cur gh.rho c)))
  tab_above : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    gh.i < o → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 → ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 →
    ConLecheX86.Prove.Cap16.Top.TabRow gh.e.ews o c (entryTab x o c)
  tab_ren : ∀ (k : Nat) (c : CInfoH) (o : Nat), x.fe.base.consts[k]? = some c → x.e.off[k]? = some o →
    (o < gh.i ∨ (o = gh.i ∧ ConLecheX86.Prove.Cap16.Top.IsMapH cur)) → ConLecheX86.Prove.Env.kindOf x.e.ews o = 4 →
    ConLecheX86.Prove.Env.c5Of x.e.ews o ≠ 0 → ∀ u ∈ ProjTableH.hs (entryTab x o c), RenOK x gh u
  packed : gh.st.TiledS2 gh.st.top
  grows : ConLecheX86.Link.Kept.Grows { x.stc with cap := x.pl } gh.st
  c5_eq : ∀ (k o : Nat), x.e.off[k]? = some o →
    ConLecheX86.Prove.Env.c5Of gh.e.ews o = ConLecheX86.Prove.Env.c5Of x.e.ews o
  cache : F2.Flush.Promote.CacheZero2 gh.st gh.img.us x.P

theorem Inv.keep_below {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hinv : Inv x gh cur hsCur) :
    ∀ j, j < x.P → gh.img.us.getD j 0#32 = x.img.us.getD j 0#32 := by
  have hpl : x.P ≤ x.pl := by
    have h1 : (zoneImg x).top ≤ gh.img.top := hinv.grow.top
    have h2 := hinv.img_top
    have h3 := hinv.in_zone
    simp only [zoneImg] at h1
    lia
  intro j hj
  have hpl' : j < x.pl := by lia
  have hold := hinv.grow.old j (by simpa only [zoneImg] using hj)
  simp only [zoneImg] at hold
  have h2 : (List.take x.pl x.img.us).getD j (0 : BitVec 32) = x.img.us.getD j (0 : BitVec 32) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hpl']
  exact hold.trans h2

theorem Inv.decl_below {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hinv : Inv x gh cur hsCur) (hc : ConLecheX86.Prove.Cap16.CutAt x.st x.P x.stc) :
    ∀ n, n < x.P → gh.st.declOf n = x.st.declOf n := by
  intro n hn
  have hdecl : gh.st.decl = x.stc.decl := hinv.grows.decl
  have hd : gh.st.declOf n = x.stc.declOf n := by simp only [Store.declOf, hdecl]
  rw [hd]
  exact hc.declOf_below n hn

abbrev AtHead {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop :=
  Inv x gh (fun _ c => c) (fun _ => [])

abbrev AtArm {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop := Inv x gh ConLecheX86.Prove.Cap16.Top.mapCv (fun c => c.cv.hs)

abbrev AtDone {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) : Prop := Inv x gh CInfoH.mapH CInfoH.hs

def Mem {V : Tables2} (x : PromoArgs2 V) (gh : Ghost V) (B S r : BitVec 64) : SepProp :=
  StoreCells2 B S gh.img ∗ V.cells S gh.vi ∗ LitCell S x.lr ∗ EnvCells S gh.e ∗
    PromoTopCell S x.P ∗ ZoneCells S x.pl x.sb ∗ ScanCell S x.e x.ss ∗ LimitCell S x.lim ∗
    StackCells x.lo r ∗ ScratchCells2 B x.pl (gh.sc.cur gh.vi)

structure Regs {V : Tables2} (x : PromoArgs2 V) (t s : MachineData) : Prop where
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - BitVec.ofNat 64 ConLecheX86.Prove.Cap16.Top.frame
  df : s.df = false
  /-- The entry's alignment: the entry sits at `8 mod 16` after the caller's `callq`, so an arm,
  at the entry's `rsp` less the frame of 40, stands at `0 mod 16`, which its own `callq` asks. -/
  align : t.regs.rsp.toBitVec.toNat % 16 = 8
  kept : Kept t s
  /-- The caller's own premises, which every inner call needs again (the images, `S_SCR_BASE ≤ 2 ^ 32`, the
  zone, the stack area and the fit). -/
  args : (capPromoteC2 V).args x t.noMem
  acc : (capPromoteC2 V).acc x t.noMem

def ScanAt {V : Tables2} (gh : Ghost V) (s : MachineData) : Prop :=
  s.regs.r12.toBitVec = gh.e.eb + BitVec.ofNat 64 (8 * gh.i)

theorem Inv.wf2 {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hinv : Inv x gh cur hsCur) : gh.st.WF2 :=
  hinv.imgok.wf2

theorem Inv.scr_len {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hinv : Inv x gh cur hsCur) : (gh.sc.cur gh.vi).length = (scrW x).length :=
  (hinv.src_is.len hinv.vok).trans (congrArg List.length hinv.sc_old)

theorem Inv.scr_acc {V : Tables2} {x : PromoArgs2 V} {gh : Ghost V}
    {cur : (Handle → Handle) → CInfoH → CInfoH} {hsCur : CInfoH → List Handle}
    (hinv : Inv x gh cur hsCur) {B S : BitVec 64} (hsa : StoreAcc2 B S x.img) :
    ScratchAcc B gh.img.limit gh.sc.old := by
  obtain ⟨-, -, -, -, -, hw, -⟩ := hsa
  have h1 := hinv.imgok.floor
  have h2 := hinv.img_top
  have h3 := hinv.in_zone
  have h4 := hinv.floor
  have h5 := hinv.scratch.2.1.len
  rw [hinv.sc_old] at h5
  have h6 := hinv.scratch.1.cap_le
  have h7 := hinv.imgok.arena.len
  have h8 := hinv.imgok.limit
  have h9 := hinv.img_limit
  have hl : (scrW x).length = x.img.us.length - x.pl := by simp only [scrW, List.length_drop]
  rw [List.length_append] at h5
  unfold ScratchAcc
  rw [h9, hinv.sc_old]
  by_cases hz : (scrW x).length = 0
  · rw [hz]; exact WrOK.zero _
  · refine hw.within ?_
    have e : B + BitVec.ofNat 64 (4 * x.pl) - (B + BitVec.ofNat 64 (4 * x.img.fl)) =
        BitVec.ofNat 64 (4 * (x.pl - x.img.fl)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    lia

end ConLecheX86.F2.Prove.Cap16.Top

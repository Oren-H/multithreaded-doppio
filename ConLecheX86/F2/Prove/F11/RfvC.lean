import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.Prove.F11.NestState
import ConLecheX86.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.Prove.Store.GenMakersVC
import ConLecheX86.Prove.Store.MakerC
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.F5.MkAppNC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.RfvC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F5.MkAppNC2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.Rfv
open_if_ns ConLecheX86.Prove.F11.Rfv
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

variable [XHost]

/-! ## The memo of `ib_replace_fvars` (T14 kind 10) -/

/-- **What a live slot of kind 10 holds** at the store `st`, for the call's top map `F`: for the visit `(h, n)` the
key encodes, the memo-free walk at `F`'s level `n` returns the slot's result from `st`, leaving `st` as it is. -/
def RfvP (F : FvMap) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ h n, h < 2 ^ 32 → n < 2 ^ 32 → key = ConLecheX86.Prove.F11.Rfv.rfvKey h n → ConLecheX86.F2.Prove.F11.Replace.Stable (FvMap.atLevel F n) st h res.toNat

/-! ## The ghost state and the callees -/

/-- The ghost values of a call of the cycle (`ib_replace_fvars_go`, `ib_fv_map_at`, `ib_nest_hole_img`): the store,
its image, the other tables' image, the top map, the T14 area, its base, the generation, the
stack limit. -/
structure RA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  F : FvMap
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

def RCells {V : Tables2} (S B M : BitVec 64) (x : RA V) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 64)) :
    SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ WalkCells S x.lim x.gen x.wbase ws ∗ FvRO M x.F

/-- What every call of the cycle asks at its entry `t` (besides its argument registers). -/
def REntry {V : Tables2} (dm dd : Nat) (x : RA V) (t : MachineData) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ FvMapOK x.st x.F ∧
    ConLecheX86.Prove.F11.Rfv.LevelOK x.F t.regs.r12.toBitVec.toNat ∧ t.regs.r12.toBitVec.toNat < 2 ^ 32 ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (RfvP x.F x.st) ConLecheX86.Prove.F11.Rfv.rfvKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat)

def RAfter {V : Tables2} (S : BitVec 64) (x : RA V) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (ws' : List (BitVec 64)) : Prop :=
  StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow2 x.img img' ∧
    ws'.length = aWords ∧ MemoOK (RfvP x.F st') ConLecheX86.Prove.F11.Rfv.rfvKind x.gen ws' ∧ StampsLe x.gen ws' ∧
    ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F11.Rfv.rfvKind → LiveFrom k x.gen x.ws x.gen ws'

/-- The access facts of a call of the cycle. -/
def RAcc {V : Tables2} (x : RA V) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧
    RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords)

/-! ## The contracts at the reservation `dd` -/

/-- **`ib_replace_fvars_go(rdi h)`**: the memo-free walk at the top map's level `r12` (`rfv (F.atLevel r12) h`). -/
def goC (V : Tables2) (dm dd : Nat) : Contract (RA V) where
  pre x t := RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.ws
  args x t := REntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜ConLecheX86.F2.Prove.F11.Replace.rfv (FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat x.st =
        some (s.regs.rax.toBitVec.toNat, st') ∧ RAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
    RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws'
  ends _ t a s := ConLecheX86.Prove.F11.Rfv.REnds t a s
  acc x t := RAcc x t

/-- **`ib_fv_map_at(rdi i)`**: `fvAt (F.atLevel r12) i` (`rax` = the handle, `0` for none). -/
def fvAtC (V : Tables2) (dm dd : Nat) : Contract (RA V) where
  pre x t := RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.ws
  args x t := REntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32
  post x t s := ∃∗ o : Option Handle, ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ∃∗ ws' : List (BitVec 64),
    ⌜ConLecheX86.F2.Prove.F11.Replace.fvAt (FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat x.st = some (o, st') ∧
      s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F11.Rfv.optH o ∧ RAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
    RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws'
  ends _ t a s := ConLecheX86.Prove.F11.Rfv.REnds t a s
  acc x t := RAcc x t

/-- **`ib_nest_hole_img(rdi i)`** for a `holeImg ctx prog _` top map: `holeS ctx prog r12 i`. -/
def holeC (V : Tables2) (dm dd : Nat) : Contract (RA V) where
  pre x t := RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.ws
  args x t := REntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ ∃ ctx prog N, x.F = .holeImg ctx prog N
  post x t s := ∃∗ o : Option Handle, ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ∃∗ ws' : List (BitVec 64),
    ⌜(∀ ctx prog N, x.F = .holeImg ctx prog N →
        ConLecheX86.F2.Prove.F11.Replace.holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st = some (o, st')) ∧
      s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F11.Rfv.optH o ∧ RAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
    RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws'
  ends _ t a s := ConLecheX86.Prove.F11.Rfv.REnds t a s
  acc x t := RAcc x t

structure RfvCallees (V : Tables2) (dm : Nat) : Prop where
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  keep : TablesKeep2 V
  letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")
  sort : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort")
  const : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets dm (Kraken.Labels.label! "st_mk_const")
  fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar")
  lzero : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm (Kraken.Labels.label! "st_mk_lzero")
  appN : (ConLecheX86.F2.Prove.F5.MkAppN.mkAppNC V).Meets dm (Kraken.Labels.label! "mk_app_n")
  /-- `walk_wrap`, called by the top only -/
  wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  dm_lt : dm < 2 ^ 32

/-- The three functions of the cycle at every reservation below `dd` (the induction hypothesis). -/
def RBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (goC V dm dd').Meets dd' (Kraken.Labels.label! "ib_replace_fvars_go") ∧
    (fvAtC V dm dd').Meets dd' (Kraken.Labels.label! "ib_fv_map_at") ∧
    (holeC V dm dd').Meets dd' (Kraken.Labels.label! "ib_nest_hole_img")

/-! ## The top: `ib_replace_fvars(rdi map, rsi e)` -/

/-- The ghost values of a call of `ib_replace_fvars`. -/
structure TA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  F : FvMap
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

def rfvTopC (V : Tables2) (dm dd : Nat) : Contract (TA V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ FvRO t.regs.rdi.toBitVec x.F
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ FvMapOK x.st x.F ∧
    t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    32 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64),
    ⌜ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ ConLecheX86.Prove.F11.Rfv.rfvKind → LiveFrom k x.gen x.ws gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ FvRO t.regs.rdi.toBitVec x.F)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧
    RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords)

end ConLecheX86.F2.Prove.F11.Rfv

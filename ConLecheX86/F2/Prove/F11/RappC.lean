import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.Prove.F11.RfvC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.QRepStep
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Store.MkApp2C
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp

open ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

variable [XHost]

/-! ## The memo of `ib_replace_apps` (T14 kind 11) -/

/-- The T14 kind of `ib_replace_apps` (R0 `WM_OFF_RAPP` = 11 * C_WALK_BYTES). -/
abbrev rappKind : Nat := 11

/-- **What a live slot of kind 11 holds** at the store `st`, for the call's `(names, us, n)`: for the handle `h`
its key is, the memo-free walk returns the slot's result from `st`, leaving `st` as it is. -/
def RappP (names : List Handle) (us : Handle) (n : Nat) (st : Store) (key : BitVec 64) (res : BitVec 32) : Prop :=
  ∀ h, h < 2 ^ 32 → key = BitVec.ofNat 64 h → ConLecheX86.F2.Prove.F11.Replace.rapp names us 0 n h st = some (res.toNat, st)

/-! ## `ib_ph_app` (a leaf) -/

/-- The answer word of `ib_ph_app`: `c | v << 32`, `0` for none (a name handle is never 0). -/
def phW : Option (Handle × Handle) → Nat
  | some (c, v) => c + v * 2 ^ 32
  | none => 0

/-- The ghost of a call of `ib_ph_app`: the store and its image. -/
structure PhA where
  st : Store
  img : StoreImg2

/-- **`ib_ph_app(rdi e)`** with `n` = `r13`: `phApp? 0 e n` (`phAppS 0 st e n`); reads the arena only. -/
def phC : Contract PhA where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  args x t := StoreImgOK2 x.st x.img ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  post x t s := ⌜∃ o, phAppS 0 x.st t.regs.rdi.toBitVec.toNat t.regs.r13.toBitVec.toNat = some o ∧
      s.regs.rax.toBitVec.toNat = phW o⌝ ∗
    StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  ends _ _ _ _ := False
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img

/-! ## `ib_canon_sub` -/

/-- The ghost of a call of `ib_canon_sub`: the store, its images, the names, the constant's name `c` and level
list `v` (`rdi = c | v << 32`). -/
structure CsA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  names : List Handle
  c : Handle
  v : Handle

/-- **`ib_canon_sub(rdi c | v << 32)`** with `rbx` = the names (`rbp` of them), `r12` = us, `r13` = n:
`nestCanonSub names us n c v` (`canonSubS`; `rax` = the handle, `0` for none). -/
def csC (V : Tables2) : Contract (CsA V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    HsRO t.regs.rbx.toBitVec x.names
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rdi.toBitVec.toNat = x.c + x.v * 2 ^ 32 ∧ x.c < 2 ^ 32 ∧ x.v < 2 ^ 32 ∧
    t.regs.rbp.toBitVec.toNat = x.names.length ∧ t.regs.r12.toBitVec.toNat < 2 ^ 32 ∧
    t.regs.r13.toBitVec.toNat + x.names.length ≤ 2 ^ 64
  post x t s := ∃∗ o : Option Handle, ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ⌜ConLecheX86.F2.Prove.F11.Replace.canonSubS x.names t.regs.r12.toBitVec.toNat t.regs.r13.toBitVec.toNat x.c x.v x.st = some (o, st') ∧
      s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F11.Rfv.optH o ∧ StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧
      V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      HsRO t.regs.rbx.toBitVec x.names)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi

/-! ## `ib_replace_apps_go` -/

/-- The ghost values of a call of `ib_replace_apps_go`: the store, its image, the other tables' image, the names,
`us`, `n`, the T14 area, its base, the generation, the stack limit. -/
structure PA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  names : List Handle
  us : Handle
  n : Nat
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

/-- The memory of a call of the cycle at `S` (`r14`), `B` (`r15`), the names at `P` (`rbx`). -/
def PCells {V : Tables2} (S B P : BitVec 64) (x : PA V) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 64)) :
    SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ WalkCells S x.lim x.gen x.wbase ws ∗ HsRO P x.names

/-- What `ib_replace_apps_go` asks at its entry `t` (besides `rdi`). -/
def PEntry {V : Tables2} (dm dd : Nat) (x : PA V) (t : MachineData) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rbp.toBitVec.toNat = x.names.length ∧ t.regs.r12.toBitVec.toNat = x.us ∧ x.us < 2 ^ 32 ∧
    t.regs.r13.toBitVec.toNat = x.n ∧ x.n + x.names.length ≤ 2 ^ 64 ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    MemoOK (RappP x.names x.us x.n x.st) rappKind x.gen x.ws ∧ StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat)

def PAfter {V : Tables2} (S : BitVec 64) (x : PA V) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (ws' : List (BitVec 64)) : Prop :=
  StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow2 x.img img' ∧
    ws'.length = aWords ∧ MemoOK (RappP x.names x.us x.n st') rappKind x.gen ws' ∧ StampsLe x.gen ws' ∧
    ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws x.gen ws'

/-- The access facts of `ib_replace_apps_go`. -/
def PAcc {V : Tables2} (x : PA V) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧
    RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords)

/-- **`ib_replace_apps_go(rdi h)`** at the reservation `dd`: the memo-free walk `rapp names us 0 n h`. -/
def rgoC (V : Tables2) (dm dd : Nat) : Contract (PA V) where
  pre x t := PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.ws
  args x t := PEntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64),
    ⌜ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      PAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
    PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws'
  ends _ t a s := GiveUpAt t a s
  acc x t := PAcc x t

/-- **What the cycle calls**, as hypotheses (each discharged where the callee is proved). -/
structure RappCallees (V : Tables2) (dm : Nat) : Prop where
  app : MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi")
  keep : TablesKeep2 V
  letE : (mkLetVC V).Meets dm (Kraken.Labels.label! "st_mk_let")
  proj : (mkProjVC V).Meets dm (Kraken.Labels.label! "st_mk_proj")
  sort : (mkSortVC V).Meets dm (Kraken.Labels.label! "st_mk_sort")
  fvar : (mkFVarVC V).Meets dm (Kraken.Labels.label! "st_mk_fvar")
  lzero : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets dm (Kraken.Labels.label! "st_mk_lzero")
  /-- `walk_wrap`, called by the top only -/
  wrap : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  dm_lt : dm < 2 ^ 32

/-- `ib_replace_apps_go` at every reservation below `dd` (the induction hypothesis). -/
def RappBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → (rgoC V dm dd').Meets dd' (Kraken.Labels.label! "ib_replace_apps_go")

/-! ## The top: `ib_replace_apps(rdi p, rsi k, rdx us, rcx n, r8 e)` -/

/-- The ghost values of a call of `ib_replace_apps`. -/
structure PTA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  names : List Handle
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64

/-- **The contract of `ib_replace_apps`** at the reservation `dd + 48` (`dd` the walk's): `rax` and the store are
the memo-free walk's (`rapp names us 0 n e`, `us` = `rdx`, `n` = `rcx`); the walk bumps the generation (or wraps),
so after it no slot of another kind is live unless it was before with the same contents. -/
def rappTopC (V : Tables2) (dm dd : Nat) : Contract (PTA V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ HsRO t.regs.rdi.toBitVec x.names
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rsi.toBitVec.toNat = x.names.length ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 32 ∧
    t.regs.rcx.toBitVec.toNat + t.regs.rsi.toBitVec.toNat ≤ 2 ^ 64 ∧
    t.regs.r8.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.r8.toBitVec.toNat).isSome ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧ StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    48 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32,
    ∃∗ ws' : List (BitVec 64),
    ⌜ConLecheX86.F2.Prove.F11.Replace.rapp x.names t.regs.rdx.toBitVec.toNat 0 t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st =
        some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ rappKind → LiveFrom k x.gen x.ws gen' ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ HsRO t.regs.rdi.toBitVec x.names)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (t.regs.r14.toBitVec + 532#64) 4 ∧
    RdOK (t.regs.r14.toBitVec + 928#64) 8 ∧ WrOK x.wbase (8 * aWords)

end ConLecheX86.F2.Prove.F11.Rapp

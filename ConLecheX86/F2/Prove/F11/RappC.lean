import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.MakerC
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
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.BwClear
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

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

def RappP (names : List Handle) (us : Handle) (n : Nat) (st : Store) (e _d : Nat) (res : BitVec 32) : Prop :=
  ConLecheX86.F2.Prove.F11.Replace.rapp names us 0 n e st = some (res.toNat, st)

abbrev RappM (names : List Handle) (us : Handle) (n : Nat) (st : Store) (N : Nat) (c : NumSt) : Prop := ConLecheX86.F2.Prove.Walk.Wn.Key.Memo (ConLecheX86.F2.Prove.Walk.Wn.Key.Says (2 ^ 32) 65535 N (RappP names us n st)) N c

def RCells (S lim : BitVec 64) (c : NumSt) : SepProp := ((S + 56#64) ↦₆₄ lim) ∗ NumCells S c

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

structure PA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  names : List Handle
  us : Handle
  n : Nat
  nst : NumSt
  num : Nat
  lim : BitVec 64
  mark : BitVec 64
  pl : Place

/-- The memory of a call of the cycle at `S` (`r14`), `B` (`r15`), the names at `P` (`rbx`). -/
def PCells {V : Tables2} (S B P : BitVec 64) (x : PA V) (img : StoreImg2) (vi : V.Img) (ws : NumSt) :
    SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ RCells S x.lim ws ∗ HsRO P x.names

/-- What `ib_replace_apps_go` asks at its entry `t` (besides `rdi`). -/
def PEntry {V : Tables2} (dm dd : Nat) (x : PA V) (t : MachineData) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rbp.toBitVec.toNat = x.names.length ∧ t.regs.r12.toBitVec.toNat = x.us ∧ x.us < 2 ^ 32 ∧
    t.regs.r13.toBitVec.toNat = x.n ∧ x.n + x.names.length ≤ 2 ^ 64 ∧
    RappM x.names x.us x.n x.st x.num x.nst ∧ x.nst.wk.mark = x.mark ∧ IsPlace x.pl ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat)

def PAfter {V : Tables2} (S : BitVec 64) (x : PA V) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (ws' : NumSt) : Prop :=
  StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow2 x.img img' ∧
    RappM x.names x.us x.n st' x.num ws' ∧ ws'.old = x.nst.old ∧ ws'.wk.mark = x.mark

/-- The access facts of `ib_replace_apps_go`. -/
def PAcc {V : Tables2} (x : PA V) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords) ∧ WkAcc t.regs.r14.toBitVec

/-- **`ib_replace_apps_go(rdi h)`** at the reservation `dd`: the memo-free walk `rapp names us 0 n h`. -/
def rgoC (V : Tables2) (dm dd : Nat) : Contract (PA V) where
  pre x t := PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.nst
  args x t := PEntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : NumSt,
    ⌜ConLecheX86.F2.Prove.F11.Replace.rapp x.names x.us 0 x.n t.regs.rdi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      PAfter t.regs.r14.toBitVec x st' img' vi' ws'⌝ ∗
    PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws'
  ends _ t a s := GiveUpAt t a s
  acc x t := PAcc x t

open ConLecheX86.F2.Prove.Walk.Whole (OutcomeW MeetsW)

structure RappLeft (names : List Handle) (us : Handle) (n : Nat) (h : Handle) (st stp : Store) : Prop where
  wf : stp.WF
  ext : Ext st stp
  run : ConLecheX86.F2.Prove.F11.Replace.rapp names us 0 n h stp = ConLecheX86.F2.Prove.F11.Replace.rapp names us 0 n h st

def RappFull {V : Tables2} (dd : Nat) (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) (s : MachineState) : Prop :=
  s.pc = Kraken.Labels.label! "wk_own_full" ∧ s.data.regs.r14 = t.regs.r14 ∧ s.data.regs.r15 = t.regs.r15 ∧ s.data.df = false ∧
    ∃ (st' : Store) (img' : StoreImg2) (vi' : V.Img) (ws' : NumSt), PAfter t.regs.r14.toBitVec x st' img' vi' ws' ∧
      RappLeft x.names x.us x.n t.regs.rdi.toBitVec.toNat x.st st' ∧
      (s.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws' ∗ R)))

abbrev RappOut (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp) (ra : Int64) (t : MachineData) : MachineState → Prop :=
  OutcomeW (rgoC V dm dd) (RappFull dd) dd x R ra t

def RappWhole {V : Tables2} (S B P : BitVec 64) (h : Handle) (x : PA V) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : NumSt,
    ⌜PAfter S x st' img' vi' ws' ∧ RappLeft x.names x.us x.n h x.st st'⌝ ∗ PCells S B P x img' vi' ws'

theorem RappFull.whole {V : Tables2} {dd : Nat} {x : PA V} {R : SepProp} {ra : Int64} {t : MachineData} {s : MachineState} (h : RappFull dd x R ra t s) :
    s.pc = Kraken.Labels.label! "wk_own_full" ∧ s.data.regs.r14 = t.regs.r14 ∧ s.data.regs.r15 = t.regs.r15 ∧ s.data.df = false ∧
      (s.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (RappWhole t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec t.regs.rdi.toBitVec.toNat x ∗ R))) := by
  obtain ⟨h1, h2, h3, h4, st', img', vi', ws', hp, hl, hm⟩ := h
  exact ⟨h1, h2, h3, h4, Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (Entails.sepExists_right st' (Entails.sepExists_right img'
    (Entails.sepExists_right vi' (Entails.sepExists_right ws' (pure_intro ⟨hp, hl⟩)))))))) hm⟩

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
  look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns
  clear : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  dm_lt : dm < 2 ^ 32

/-- `ib_replace_apps_go` at every reservation below `dd` (the induction hypothesis). -/
def RappBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (rgoC V dm dd') (RappFull dd') dd' (Kraken.Labels.label! "ib_replace_apps_go")

/-! ## The top: `ib_replace_apps(rdi p, rsi k, rdx us, rcx n, r8 e)` -/

/-- The ghost values of a call of `ib_replace_apps`. -/
structure PTA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  names : List Handle
  nst : NumSt
  lim : BitVec 64

def rappTopC (V : Tables2) (dm dd : Nat) : Contract (PTA V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    RCells t.regs.r14.toBitVec x.lim x.nst ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8 ∗ HsRO t.regs.rdi.toBitVec x.names
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.rsi.toBitVec.toNat = x.names.length ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 32 ∧
    t.regs.rcx.toBitVec.toNat + t.regs.rsi.toBitVec.toNat ≤ 2 ^ 64 ∧
    t.regs.r8.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.r8.toBitVec.toNat).isSome ∧
    NumOK x.nst ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + dm ≤ dd + x.lim.toNat) ∧
    96 ≤ t.regs.rsp.toBitVec.toNat
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : NumSt,
    ⌜ConLecheX86.F2.Prove.F11.Replace.rapp x.names t.regs.rdx.toBitVec.toNat 0 t.regs.rcx.toBitVec.toNat t.regs.r8.toBitVec.toNat x.st =
        some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      NumOK ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      RCells t.regs.r14.toBitVec x.lim ws' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8 ∗ HsRO t.regs.rdi.toBitVec x.names)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    RdOK (t.regs.r14.toBitVec + 56#64) 8 ∧ ConLecheX86.F2.Prove.Walk.Wn.NumAcc t.regs.r14.toBitVec

end ConLecheX86.F2.Prove.F11.Rapp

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
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.WholeCall
import ConLecheX86.F2.Prove.Walk.TwoSt
import ConLecheX86.F2.Prove.F11.RfvLeft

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
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says KLookRuns)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW OutcomeW)
open ConLecheX86.F2.Prove.Walk (TwoSt TwoOK TwoWalk TwoAcc)

variable [XHost]

def RfvP (F : FvMap) (st : Store) (e d : Nat) (r : BitVec 32) : Prop :=
  ConLecheX86.F2.Prove.F11.Replace.Stable (FvMap.atLevel F (65534 - d)) st e r.toNat

def RfvM (F : FvMap) (st : Store) (N : Nat) (c : NumSt) : Prop := Memo (Says (2 ^ 32) 65535 N (RfvP F st)) N c

def NWalk (S lim : BitVec 64) (c : NumSt) : SepProp := ((S + 56#64) ↦₆₄ lim) ∗ NumCells S c

/-! ## The ghost state and the callees -/

structure RA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  F : FvMap
  nst : NumSt
  lim : BitVec 64

def RCells {V : Tables2} (S B M : BitVec 64) (x : RA V) (img : StoreImg2) (vi : V.Img) (c : NumSt) :
    SepProp :=
  StoreCells2 B S img ∗ V.cells S vi ∗ NWalk S x.lim c ∗ FvRO M x.F

/-- What every call of the cycle asks at its entry `t` (besides its argument registers). -/
def REntry {V : Tables2} (dm dd : Nat) (x : RA V) (t : MachineData) : Prop :=
  StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ FvMapOK x.st x.F ∧
    ConLecheX86.Prove.F11.Rfv.LevelOK x.F t.regs.r12.toBitVec.toNat ∧ t.regs.r12.toBitVec.toNat ≤ 65534 ∧
    RfvM x.F x.st x.nst.num x.nst ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat)

def RAfter {V : Tables2} (S : BitVec 64) (x : RA V) (st' : Store) (img' : StoreImg2) (vi' : V.Img)
    (c' : NumSt) : Prop :=
  StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc S vi' ∧ Grow2 x.img img' ∧
    RfvM x.F st' x.nst.num c' ∧ c'.wk.mark = x.nst.wk.mark

/-- The access facts of a call of the cycle. -/
def RAcc {V : Tables2} (x : RA V) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ ConLecheX86.F2.Prove.Walk.Wn.NumAcc t.regs.r14.toBitVec

/-! ## The contracts at the reservation `dd` -/

/-- **`ib_replace_fvars_go(rdi h)`**: the memo-free walk at the top map's level `r12` (`rfv (F.atLevel r12) h`). -/
def goC (V : Tables2) (dm dd : Nat) : Contract (RA V) where
  pre x t := RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.nst
  args x t := REntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ c' : NumSt,
    ⌜ConLecheX86.F2.Prove.F11.Replace.rfv (FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat x.st =
        some (s.regs.rax.toBitVec.toNat, st') ∧ RAfter t.regs.r14.toBitVec x st' img' vi' c'⌝ ∗
    RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' c'
  ends _ t a s := ConLecheX86.Prove.F11.Rfv.REnds t a s
  acc x t := RAcc x t

/-- **`ib_fv_map_at(rdi i)`**: `fvAt (F.atLevel r12) i` (`rax` = the handle, `0` for none). -/
def fvAtC (V : Tables2) (dm dd : Nat) : Contract (RA V) where
  pre x t := RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.nst
  args x t := REntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32
  post x t s := ∃∗ o : Option Handle, ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ∃∗ c' : NumSt,
    ⌜ConLecheX86.F2.Prove.F11.Replace.fvAt (FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat x.st = some (o, st') ∧
      s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F11.Rfv.optH o ∧ RAfter t.regs.r14.toBitVec x st' img' vi' c'⌝ ∗
    RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' c'
  ends _ t a s := ConLecheX86.Prove.F11.Rfv.REnds t a s
  acc x t := RAcc x t

/-- **`ib_nest_hole_img(rdi i)`** for a `holeImg ctx prog _` top map: `holeS ctx prog r12 i`. -/
def holeC (V : Tables2) (dm dd : Nat) : Contract (RA V) where
  pre x t := RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi x.nst
  args x t := REntry dm dd x t ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ ∃ ctx prog N, x.F = .holeImg ctx prog N
  post x t s := ∃∗ o : Option Handle, ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
    ∃∗ c' : NumSt,
    ⌜(∀ ctx prog N, x.F = .holeImg ctx prog N →
        ConLecheX86.F2.Prove.F11.Replace.holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st = some (o, st')) ∧
      s.regs.rax.toBitVec.toNat = ConLecheX86.Prove.F11.Rfv.optH o ∧ RAfter t.regs.r14.toBitVec x st' img' vi' c'⌝ ∗
    RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' c'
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
  clear : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")
  look : KLookRuns
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  dm_lt : dm < 2 ^ 32

noncomputable def goRun {V : Tables2} (x : RA V) (t : MachineData) (st : Store) : Option (Handle × Store) :=
  ConLecheX86.F2.Prove.F11.Replace.rfv (FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat st

noncomputable def fvRun {V : Tables2} (x : RA V) (t : MachineData) (st : Store) : Option (Option Handle × Store) :=
  ConLecheX86.F2.Prove.F11.Replace.fvAt (FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat st

def LeftCells {V : Tables2} {α : Type} (run : Store → Option (α × Store)) (S B M : BitVec 64) (x : RA V) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ c' : NumSt, ⌜ConLecheX86.F2.Prove.F11.Replace.Left run x.st st' ∧ RAfter S x st' img' vi' c'⌝ ∗ RCells S B M x img' vi' c'

def RBack {V : Tables2} {α : Type} (run : RA V → MachineData → Store → Option (α × Store)) (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  st.pc = Kraken.Labels.label! "wk_own_full" ∧ st.data.regs.r14 = t.regs.r14 ∧ st.data.regs.r15 = t.regs.r15 ∧ st.data.df = false ∧ Kept t st.data ∧
    (st.data.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      (LeftCells (run x t) t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x ∗ R)))

/-- The three functions of the cycle at every reservation below `dd` (the induction hypothesis). -/
def RBelow (V : Tables2) (dm dd : Nat) : Prop :=
  ∀ dd', dd' < dd → MeetsW (goC V dm dd') (RBack goRun dd') dd' (Kraken.Labels.label! "ib_replace_fvars_go") ∧
    MeetsW (fvAtC V dm dd') (RBack fvRun dd') dd' (Kraken.Labels.label! "ib_fv_map_at") ∧
    MeetsW (holeC V dm dd') (RBack fvRun dd') dd' (Kraken.Labels.label! "ib_nest_hole_img")

/-! ## The top: `ib_replace_fvars(rdi map, rsi e)` -/

structure TA (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  F : FvMap
  nst : TwoSt
  lim : BitVec 64

def rfvTopC (V : Tables2) (dm dd : Nat) : Contract (TA V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    TwoWalk t.regs.r14.toBitVec x.lim x.nst ∗ FvRO t.regs.rdi.toBitVec x.F
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ FvMapOK x.st x.F ∧
    t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rsi.toBitVec.toNat).isSome ∧ TwoOK x.nst ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    64 ≤ t.regs.rsp.toBitVec.toNat ∧ 80 ≤ dd + 32
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ c' : TwoSt,
    ⌜ConLecheX86.F2.Prove.F11.Replace.rfv x.F t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ TwoOK c' ∧ c'.wb = x.nst.wb⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      TwoWalk t.regs.r14.toBitVec x.lim c' ∗ FvRO t.regs.rdi.toBitVec x.F)
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ TwoAcc t.regs.r14.toBitVec x.nst

end ConLecheX86.F2.Prove.F11.Rfv

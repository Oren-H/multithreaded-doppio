import ConLecheX86.Hand.Lx.KeepC
import ConLecheX86.Hand.Lx.IlpXOwn
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Gen.OpenIf
import Kraken.X64.Parser
import X86WP.Core

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (StackCells StackFit WalkCells)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx

namespace ConLecheX86.F2.Prove.Walk.WmLv

/-- `wm_lv` (11 instructions of `wm_run.s`). -/
def code : Program := ⸨prog|
wm_lv:
  movl 8(%r15,%rsi,4), %r11d
  movl 16(%r15,%r11,4), %eax
  movq 1248(%r14), %r8
  leaq (%r8,%rax,8), %r9
  movl 12(%r9), %eax
  movl %edi, %ecx
  movl 12(%r15,%rsi,4), %edx
  leaq 16(%r15,%rdx,4), %rsi
  leaq 4(%r8,%rax,8), %rdi
  movl (%r8,%rax,8), %edx
  jmp inst_lparams_x⸩

structure Args (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  L : Handle
  cn : Handle
  usn : Handle
  e : EnvImg
  o : Nat
  c : CInfoH
  us : List Handle
  ws : List (BitVec 64)
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64
  lo : BitVec 64
  lxb : BitVec 64
  lxws : List (BitVec 64)
  /-- the installed constants' level names, by the name's handle -/
  nmOf : Handle → Option (List Handle)

/-- The memory of a call. -/
def Mem {V : Tables2} (x : Args V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32) (ws lxws : List (BitVec 64)) : SepProp :=
  LxCells S x.lxb lxws ∗ (StoreCells2 B S img ∗ (V.cells S vi ∗ (LimitCell S x.lim ∗ (WalkCells S gen x.wbase ws ∗ (StackCells x.lo r ∗ EnvCells S x.e)))))

/-- What holds of the ghost values: `L` names the constant whose record is `c`, its levels are `us`, at least as many as names. -/
structure Pre {V : Tables2} (x : Args V) : Prop where
  ok : StoreImgOK2 x.st x.img
  vok : V.ok x.st x.img x.vi
  view : x.st.viewE? x.L = some (.const x.cn x.usn)
  link : ConLecheX86.F2.Prove.Env.nw x.img.us x.cn = x.o
  rec_ : CRecOK x.e.ews x.e.et x.o x.c
  et : x.e.et ≤ x.e.ews.length
  eb : x.e.eb.toNat + 8 * x.e.ews.length ≤ 2 ^ 64
  lvls : x.st.viewLs? x.usn = some x.us
  len : x.c.cv.lps.length ≤ x.us.length
  wlen : x.ws.length = aWords
  wbase : x.wbase.toNat + 8 * aWords ≤ 2 ^ 64
  stamps : StampsLe x.gen x.ws
  lx : LxOK x.st x.lxb x.lxws
  lxb : x.lxb.toNat + 8 * lxWordsN ≤ 2 ^ 64
  na : NaOK x.nmOf x.lxb x.lxws
  en : x.e.n < 2 ^ 64
  name : x.e.n = 0 → x.nmOf x.cn = some x.c.cv.lps

variable [XHost]

/-- **The contract of `wm_lv`** (`rdi` = the term, `rsi` = the constant node). -/
def wmLvC (V : Tables2) : Contract (Args V) where
  pre x t := Mem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws x.lxws
  args x t := Pre x ∧ t.regs.rsi.toBitVec.toNat = x.L ∧ t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧
    (∃ E, x.st.decodeE t.regs.rdi.toBitVec.toNat = some E) ∧ StackFit x.lo x.lim t.regs.rsp.toBitVec 48
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ lxws' : List (BitVec 64),
    ⌜instLPWTF2 memoAlways x.st x.c.cv.lps x.us t.regs.rdi.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws' ∧ LiveFrom 0 x.gen x.ws gen' ws'⌝ ∗
    Mem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec img' vi' gen' ws' lxws'
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧ EnvAcc x.e ∧
    WrOK x.wbase (8 * aWords) ∧ StackArea x.lo t.regs.rsp.toBitVec ∧ LxAcc t.regs.r14.toBitVec x.lxb

/-! ## `inst_lparams_x` with the lists and the overlay's count lent, the memo's clause kept -/

open ConLecheX86.Hand.Lx.IlpXOwn (ilpXOwn ilpXQ)

/-- What the caller keeps of `ilpXKC`'s post. -/
def ilpXKQ' {V : Tables2} (x : LXArgs V) (t s : MachineData) : SepProp :=
  ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64),
    ∃∗ lxws' : List (BitVec 64),
    ⌜instLPWTF2 memoAlways x.st x.L.ksL x.L.vsL t.regs.rcx.toBitVec.toNat = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ StoreStep2 x.st st' x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ LxOK st' x.lxb lxws' ∧ NaOK x.nmOf x.lxb lxws' ∧ LiveFrom 0 x.gen x.ws gen' ws'⌝ ∗
    (LxCells t.regs.r14.toBitVec x.lxb lxws' ∗
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ (V.cells t.regs.r14.toBitVec vi' ∗
        (LimitCell t.regs.r14.toBitVec x.lim ∗ (WalkCells t.regs.r14.toBitVec gen' x.wbase ws' ∗
          StackCells x.lo t.regs.rsp.toBitVec)))))

def ilpXKOwnC (V : Tables2) : Contract (LXArgs V) := lendC (ilpXKC V) ilpXOwn ilpXQ ilpXKQ'

omit [XHost] in
theorem ilpXKQ'_noRO {V : Tables2} (x : LXArgs V) (t s : MachineData) : SepProp.NoRO (ilpXKQ' x t s) := by
  simp only [ilpXKQ', LxCells, StoreCells2, HotCells, LimitCell, WalkCells, StackCells]
  repeat (first
    | exact SepProp.NoRO.pointsTo64 _ _ | exact SepProp.NoRO.pointsTo32 _ _
    | exact SepProp.NoRO.pointsToWords64 _ _
    | exact ConLecheX86.F2.Prove.F5c.CtAt.Facts.words32_noRO _ _
    | exact ConLecheX86.F2.Prove.F5c.CtAt.Facts.words32s_noRO _ _ | exact SepProp.NoRO.memRegion _ _
    | exact SepProp.NoRO.pure _ | exact V.noro _ _
    | refine SepProp.NoRO.sepConj ?_ ?_ | refine SepProp.NoRO.sepExists fun _ => ?_)

theorem ilpXKOwn_meets {V : Tables2} {d : Nat} {e : Int64} (h : (ilpXKC V).Meets d e) : (ilpXKOwnC V).Meets d e := by
  unfold ilpXKOwnC
  refine meets_lend h _ (fun x t => ((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ x.L.cells) ilpXQ ilpXKQ'
    (fun x t => Lends.sepConj (Lends.pointsTo64 _ _) (ConLecheX86.Prove.F5c.LPLend.lends_lists x.L))
    (fun x t => ?_) (fun x t s => ?_) ilpXKQ'_noRO
  · simp only [ilpXKC, ilpXC, ilpXQ, ConLecheX86.F2.Prove.F5c.CtAt.Facts.ilpQ, ConLecheX86.F2.Prove.F5c.LPMem]
    exact Entails.of_eq (by ac_rfl)
  · simp only [ilpXKC, ilpXKQ', ConLecheX86.F2.Prove.F5c.LPMem, sepExists_sepConj]
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine sepExists_elim fun a => entails_trans ?_ (sepExists_intro a)
    refine entails_trans (Entails.of_eq ?_)
      (sepConj_mono_right (entails_anyHeap (((t.regs.r14.toBitVec + oOvlN) ↦₆₄ᵣ x.ovl) ∗ x.L.cells)))
    ac_rfl

end ConLecheX86.F2.Prove.Walk.WmLv

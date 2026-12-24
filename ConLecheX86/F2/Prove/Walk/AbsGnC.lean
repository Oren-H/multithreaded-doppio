import ConLecheX86.F2.Prove.Walk.AbsGoC
import ConLecheX86.F2.Prove.Walk.AbsGoStep
import ConLecheX86.F2.Prove.Walk.WnMemo
import ConLecheX86.F2.Prove.Walk.WkLaw
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

abbrev absKeyN (e c N : Nat) : BitVec 64 := Wn.keyP e c N

def AbsQ (d k : Nat) (st : Store) (N : Nat) : BitVec 64 → BitVec 32 → Prop := Wn.Key.Says (2 ^ 32) 65535 N fun e c r => StableR d k st e c r.toNat

abbrev AbsKeep (d k : Nat) (st : Store) (c : Wn.NumSt) : Prop := Wn.Key.Memo (AbsQ d k st c.num) c.num c

def AbnMemo (d k : Nat) (st : Store) (gen : BitVec 32) (ws : List (BitVec 64)) (c : Wn.NumSt) : Prop :=
  MemoOK (AbsP d k st) absWalkKind gen ws ∧ AbsKeep d k st c

def fixN (c : Wn.NumSt) := (c.num, c.old, c.wk.mark)

theorem num_of {a b : Wn.NumSt} (h : fixN a = fixN b) : a.num = b.num := congrArg Prod.fst h

theorem AbsKeep.ext {d k : Nat} {st st' : Store} {c : Wn.NumSt} (hwf : st.WF) (hx : Ext st st') (hwf' : st'.WF) (h : AbsKeep d k st c) : AbsKeep d k st' c :=
  h.mono (Wn.Key.Says.mono fun _ _ _ hp => StableW.mono (awr_facts d k) hp hwf hx hwf')

theorem AbsQ.of_run {d k : Nat} {st0 st : Store} {c : Wn.NumSt} (h : AbsKeep d k st c) {e a : Nat} (he : e < 2 ^ 32) (ha : a < 65534) (hwf0 : st0.WF) (hd : (st0.decodeE e).isSome)
    {r : BitVec 32} (hrun : awr d k e a st0 = some (r.toNat, st)) (hwf : st.WF) : AbsQ d k st c.num (absKeyN e a c.num) r :=
  Wn.Key.Says.mkP he (by lia) h.pos h.ok.num (StableW.of_run (awr_facts d k) hwf0 hd hrun (Ext.refl _) hwf)

theorem absKeyN_of {d k : Nat} {st : Store} {c : Wn.NumSt} (h : AbsKeep d k st c) {e a : Nat} (he : e < 2 ^ 32) (ha : a < 65534) : Wn.Key.KeyOf c.num (absKeyN e a c.num) :=
  Wn.keyP_of he (by lia) h.pos h.ok.num

theorem AbsKeep.put {d k : Nat} {st : Store} {c : Wn.NumSt} (h : AbsKeep d k st c) {i : Wn.Place} (hi : Wn.IsPlace i) {key : BitVec 64} (hk : Wn.Key.KeyOf c.num key) {r : BitVec 32}
    (hs : AbsQ d k st c.num key r) : AbsKeep d k st (Wn.Key.putK c i key r) := by
  show Wn.Key.Memo (AbsQ d k st (Wn.Key.putK c i key r).num) (Wn.Key.putK c i key r).num _
  rw [Wn.Key.putK_num]
  exact Wn.Key.Memo.put h hi hk hs

theorem fixN_putK (c : Wn.NumSt) (i : Wn.Place) (key : BitVec 64) (r : BitVec 32) : fixN (Wn.Key.putK c i key r) = fixN c := by
  simp only [fixN, Wn.Key.putK_num, Wn.Key.putK_old, Wn.Key.putK_mark]

theorem AbnMemo.ext {d k : Nat} {st st' : Store} {gen : BitVec 32} {ws : List (BitVec 64)} {c : Wn.NumSt} (hwf : st.WF) (hx : Ext st st') (hwf' : st'.WF)
    (h : AbnMemo d k st gen ws c) : AbnMemo d k st' gen ws c := ⟨h.1.mono fun _ _ hp => AbsGo.AbsP.mono hwf hx hwf' hp, h.2.ext hwf hx hwf'⟩

structure AbnArgs (V : Tables2) extends AbsArgs V where
  nst : Wn.NumSt

variable [XHost]

def absGnC (V : Tables2) (m dd : Nat) : Contract (AbnArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ Wn.NumCells t.regs.r14.toBitVec x.nst
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.d + x.k * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ x.k < 2 ^ 32 ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < 65534 ∧ fvCut x.st t.regs.rdi.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    AbnMemo x.d x.k x.st x.gen x.ws x.nst ∧ StampsLe x.gen x.ws ∧
    (48 + m ≤ x.lim.toNat ∧ 32 ≤ m ∧ 32 ≤ dd) ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64), ∃∗ nst' : Wn.NumSt,
    ⌜awr x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ AbnMemo x.d x.k st' x.gen ws' nst' ∧ StampsLe x.gen ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws') ∧ fixN nst' = fixN x.nst⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws' ∗ Wn.NumCells t.regs.r14.toBitVec nst')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    (WrOK x.wbase (8 * aWords) ∧ WrOK (t.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) ∧ ConLecheX86.Hand.Kept.WkTab.WkAcc t.regs.r14.toBitVec ∧ WrOK t.regs.r14.toBitVec 4096)

end ConLecheX86.F2.Prove.Walk

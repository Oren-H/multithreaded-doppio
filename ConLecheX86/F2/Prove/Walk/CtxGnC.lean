import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

structure GnArgs (V : Tables2) extends CtxArgs V where
  c48 : BitVec 64

theorem ClSays.of_run {d : Nat} {vs opened : List Handle} {st0 st : Store} {e c a : Nat} {r : BitVec 32} (hc : c < 65534) (hwf0 : st0.WF) (hd : (st0.decodeE e).isSome)
    (hrun : clGoF2 d vs e c st0 = some (a, st)) (hwf : st.WF) (hr : r.toNat = a) : ClSays d vs opened st e c r := by
  rw [ClSays.walk hc, hr]
  exact StableW.of_run (cl_facts d vs) hwf0 hd hrun (Ext.refl _) hwf

structure GnMemo (st : Store) (d : Nat) (vs opened : List Handle) (pw : PW) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop where
  d_ : pw.d = d
  vs_ : pw.vs = vs
  first : Wn.Key.First (ClQ d vs opened st pw.nst.num) pw.nst.wn
  old : pw.nst.old = pw.nst.num → MemoOK (ClP d vs st) absWalkKind gen ws

def PW.fixN (pw : PW) := (pw.top, pw.d, pw.vs, pw.nst.num, pw.nst.wk.mark)

theorem PW.fixN_of {a b : PW} (h : a.fix = b.fix) : a.fixN = b.fixN := by
  simp only [PW.fix, PW.fixN, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

theorem PW.topN {a b : PW} (h : a.fixN = b.fixN) : a.top = b.top := congrArg Prod.fst h

theorem PW.numN {a b : PW} (h : a.fixN = b.fixN) : a.nst.num = b.nst.num := by
  simp only [PW.fixN, Prod.mk.injEq] at h
  exact h.2.2.2.1

theorem PW.markN {a b : PW} (h : a.fixN = b.fixN) : a.nst.wk.mark = b.nst.wk.mark := by
  simp only [PW.fixN, Prod.mk.injEq] at h
  exact h.2.2.2.2

variable [XHost]

def gnC (V : Tables2) (top m dd : Nat) : Contract (GnArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    CxCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.d + x.vs.length * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧
    (x.vs.length < 2 ^ 32 ∧ Nest x.toCtxArgs t.regs.r14.toBitVec t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < top ∧ fvCut x.st t.regs.rdi.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    GnMemo x.st x.d x.vs x.opened x.pw x.gen x.ws ∧ StampsLe x.gen x.ws ∧
    (48 + m ≤ x.lim.toNat ∧ 32 ≤ m ∧ 32 ≤ dd) ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ gen' : BitVec 32, ∃∗ ws' : List (BitVec 64), ∃∗ pw' : PW, ∃∗ c' : BitVec 64,
    ⌜clGoF2 x.d x.vs t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ GnMemo st' x.d x.vs x.opened pw' gen' ws' ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ pw'.fixN = x.pw.fixN ∧ PwOK st' x.opened pw'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      CxCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' x.low x.cw pw' ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c'))
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ WrOK (t.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords)

abbrev ctxGnC (V : Tables2) (m dd : Nat) : Contract (GnArgs V) := gnC V 65534 m dd

abbrev ctxGnOldC (V : Tables2) (m dd : Nat) : Contract (GnArgs V) := gnC V absLim m dd

omit [XHost] in
theorem GnMemo.ext {st st' : Store} {d : Nat} {vs opened : List Handle} {pw : PW} {gen : BitVec 32} {ws : List (BitVec 64)} (h : GnMemo st d vs opened pw gen ws) (hwf : st.WF)
    (hwf' : st'.WF) (hx : Ext st st') : GnMemo st' d vs opened pw gen ws :=
  ⟨h.d_, h.vs_, h.first.mono (ClQ.ext hwf hwf' hx), fun e => (h.old e).mono fun _ _ hp e c he hc hk => StableW.mono (cl_facts d vs) (hp e c he hc hk) hwf hx hwf'⟩

end ConLecheX86.F2.Prove.Walk

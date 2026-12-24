import ConLecheX86.F2.Prove.Walk.AbsGnC
import ConLecheX86.F2.Prove.Walk.AbsGoHC
import ConLecheX86.F2.Prove.Walk.AbsGoHFacts
import ConLecheX86.F2.Prove.Walk.AbsSelf
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

namespace AbsGnH
open ConLecheX86.F2.Prove.Walk.AbsGoH (tcut_iff tcut_false tmask_hi)

theorem cutI {st0 st : Store} {img : StoreImg2} {d : Nat} {e h : Handle} {v : NodeE} (hcut : absHCut st0 d e = false) (hok : StoreImgOK2 st img)
    (hv : st.viewE? h = some v) (hd : (st.decodeE h).isSome) : (img.us.getD h 0#32 &&& 2048#32 = 0#32) ↔ absTCut st d h = true := by
  rw [← tmask_hi (absHCut_8 hcut)]; exact tcut_iff hok hv hd d

theorem cutT {st0 st : Store} {img : StoreImg2} {d : Nat} {e h : Handle} {v : NodeE} (hcut : absHCut st0 d e = false) (hok : StoreImgOK2 st img)
    (hv : st.viewE? h = some v) (hd : (st.decodeE h).isSome) (hb : img.us.getD h 0#32 &&& 2048#32 = 0#32) : absTCut st d h = true := (cutI hcut hok hv hd).1 hb

theorem cutF {st0 st : Store} {img : StoreImg2} {d : Nat} {e h : Handle} {v : NodeE} (hcut : absHCut st0 d e = false) (hok : StoreImgOK2 st img)
    (hv : st.viewE? h = some v) (hd : (st.decodeE h).isSome) (hb : (img.us.getD h 0#32 &&& 2048#32 == 0#32) = false) : absTCut st d h = false :=
  tcut_false hok hv hd d (by rw [tmask_hi (absHCut_8 hcut)]; exact hb)

end AbsGnH

variable [XHost]

def absGnHC (V : Tables2) (m dd : Nat) : Contract (AbnArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ Wn.NumCells t.regs.r14.toBitVec x.nst
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧
    t.regs.r13.toBitVec.toNat = x.d + x.k * 2 ^ 32 ∧ x.d < 2 ^ 32 ∧ x.k < 2 ^ 32 ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
    t.regs.rsi.toBitVec.toNat < 65534 ∧ absHCut x.st x.d t.regs.rdi.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    AbnMemo x.d x.k x.st x.gen x.ws x.nst ∧ StampsLe x.gen x.ws ∧
    (48 + m ≤ x.lim.toNat ∧ 32 ≤ m ∧ 32 ≤ dd) ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + m ≤ dd + x.lim.toNat)
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : List (BitVec 64), ∃∗ nst' : Wn.NumSt,
    ⌜awrE x.d x.k t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat x.st = some (s.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ AbnMemo x.d x.k st' x.gen ws' nst' ∧ StampsLe x.gen ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws x.gen ws') ∧ fixN nst' = fixN x.nst⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase ws' ∗ Wn.NumCells t.regs.r14.toBitVec nst')
  ends _ t a s := GiveUpAt t a s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    (WrOK x.wbase (8 * aWords) ∧ WrOK (t.regs.r14.toBitVec + Wn.oWn) (8 * Wn.wnWords) ∧ ConLecheX86.Hand.Kept.WkTab.WkAcc t.regs.r14.toBitVec ∧ WrOK t.regs.r14.toBitVec 4096)

end ConLecheX86.F2.Prove.Walk

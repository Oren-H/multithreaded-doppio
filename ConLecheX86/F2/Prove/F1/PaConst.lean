import ConLecheX86.Prove.F1.PaConst
import ConLecheX86.F2.Prove.F1.ApplyB
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.F1.ApplyLN
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Apply (IdCells IdAcc)
open ConLecheX86.Prove.F1.ListBuf

namespace ConLecheX86.F2.Prove.F1.PaConst
open_if_ns ConLecheX86.Prove.F1.PaConst

variable [XHost]

open ConLecheX86.Prove.F1.Apply (drop3 any_absorb any_frame Kept.trans')

theorem exprEntryF2_const {p : PState} {i n : Nat} {us : List Nat} {hl h : Handle} {st1 st2 : Store}
    (hi : i = p.exprs.size) (hi32 : i < 2 ^ 32) (hn : n < p.names.size) (hus : ∀ u ∈ us, u < p.levels.size)
    (hm1 : p.st.internLsC2 (us.map (fun u => p.levels[u]?.getD 0)) = some (hl, st1))
    (hm2 : st1.mkConst2 p.names[n] hl = some (h, st2)) :
    exprEntryF2 p i (.const n us) = .ok { p with st := st2, exprs := p.exprs.push h } := by
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2]
  rw [ConLecheX86.Prove.F1.PaConst.mapM_lk hus]
  simp only [lk, liftO, Array.getElem?_eq_getElem hn, h32, and_self, ite_true, bind, Except.bind, hm1, hm2]
  rfl

/-- A handle that decodes as a level list lies below `2^32`. -/
theorem lt32_of_decodeLs2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeLs h).isSome) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := ConLecheX86.Prove.F1.PaConst.live_of_decodeLs hd
  ConLecheX86.F2.Prove.F1.Apply.lt32_of_node hok hv

end ConLecheX86.F2.Prove.F1.PaConst

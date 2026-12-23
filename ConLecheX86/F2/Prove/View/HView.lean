import ConLecheX86.F2.Prove.View.Whole
import ConLecheX86.F2.Prove.View.HFacts
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.View.HFacts
import ConLecheX86.Prove.View.HSlotFacts

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.View

variable {fe : EnvV} {st : Store} {img : StoreImg2} {hs : List (BitVec 32)}

theorem sorryLive_of_hOKW (hok : StoreImgOK2 st img) (h : ConLecheX86.Prove.View.HOKW fe st hs) :
    fe.wk.get .sorryAxName ≠ 0 ∧ ∃ v, st.node? (fe.wk.get .sorryAxName) = some (.n v) :=
  ConLecheX86.Prove.View.sorryLive_of_wkOK hok.wf h.wkOK

theorem lzero_of_hOKW (hok : StoreImgOK2 st img) (h : ConLecheX86.Prove.View.HOKW fe st hs) :
    hs.length = 4096 ∧ st.index[Node.l .zero]? = some (hs.getD 66 0#32).toNat :=
  ConLecheX86.Prove.View.lzero_of_pins hok.wf h.bi

theorem natSlots_of_hOKW (hok : StoreImgOK2 st img) (h : ConLecheX86.Prove.View.HOKW fe st hs) : hs.length = 4096 ∧
    (∀ σ : RState, σ.store = st → Red.const0F2 natZeroName σ = .ok ((hs.getD 70 0#32).toNat, σ) ∧
      Red.const0F2 natSuccName σ = .ok ((hs.getD 71 0#32).toNat, σ)) ∧
    ConLecheX86.Prove.F7.LiveE st (hs.getD 70 0#32).toNat ∧
      ConLecheX86.Prove.F7.LiveE st (hs.getD 71 0#32).toNat :=
  ConLecheX86.F2.Prove.View.natSlots_of_pins hok.wf h.bi

end ConLecheX86.F2.Prove.View

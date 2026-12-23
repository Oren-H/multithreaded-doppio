import ConLecheX86.F2.Prove.Store.StoreTables
import ConLecheX86.Prove.Store.BvarLimit

open Kraken.X64

open ConLecheX86.Model

namespace ConLecheX86.Prove.Store

variable [X86WP.XHost] in
/-- Every expression a handle decodes to has `bvarBound ≤ 65536`, from `storeT2.ok`. -/
theorem storeT2_decode_bvarBound {st : Store} {img : StoreImg2} {ti : StoreTImg} {h : Handle}
    {E : ConLeche.Expr} (hwf : st.WF) (hok : storeT2.ok st img ti) (hd : st.decodeE h = some E) :
    E.bvarBound ≤ 65536 :=
  hok.1.decode_bvarBound hwf hd

end ConLecheX86.Prove.Store

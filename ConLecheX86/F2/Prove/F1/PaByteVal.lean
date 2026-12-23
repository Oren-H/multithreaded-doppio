import ConLecheX86.F2.Prove.F1.PaByteValCode
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Model2.Copy1
import X86WP.Mech.Conseq
import ConLecheX86.F2.Model2.Copy2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche.Frontend ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.Apply

namespace ConLecheX86.F2.Prove.F1.PaByteVal

theorem exprEntryF2_byte : ByteEntry exprEntryF2 := by
  intro p i b hb h st1 st2 hi hi32 hs1 hmk
  subst hi
  have h32 : p.exprs.size < 2 ^ 32 := hi32
  simp only [exprEntryF2, nextId, exprNodeMkF2, liftO, h32, and_self, ite_true, bind, Except.bind, hs1, hmk]
  rfl

variable [XHost]

/-- The contract of `pa_byteval` with the word `lr` at `S_LIT_RES`. -/
noncomputable abbrev paByteValCT (V : Tables2) (lr : BitVec 64) : Contract (Args V ExprRec) :=
  ConLecheX86.F2.Prove.Twin.applyBICT V exprEntryF2 regs (buf lr) (buf lr) bufAcc (fun p => LitResOK p.st lr)

/-- **`pa_byteval` meets `paByteValCT`** on every host that holds its code, at every placement `k`, when the code at
`st_intern_str` meets `internBytesVC V b` for every byte string `b` and the code at `st_mk_bytelit` meets
`mkByteLitVC V lr`, with any reservation `dg`. -/
theorem pa_byteval_meets_code {k : Nat} (hk : XInfixAt code k) (V : Tables2) (lr : BitVec 64) {dg : Nat}
    (hdg : dg + 16 < 2 ^ 64)
    (hin : ∀ b : ByteArray, (internBytesVC V b).Meets dg (Kraken.Labels.label! "st_intern_str"))
    (hmk : (mkByteLitVC V lr).Meets dg (Kraken.Labels.label! "st_mk_bytelit")) :
    (paByteValCT V lr).Meets (dg + 16) (Kraken.Labels.label! "pa_byteval") := by
  refine Contract.Meets.refine (paByteVal_meets_code hk V exprEntryF2 exprEntryF2_byte lr hdg hin hmk)
    (fun y t m R hargs hacc _ => ?_)
  refine ⟨y, emp, ?_, hargs, hacc, fun s => ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact entails_refl _
  · rw [sepConj_emp]
    show (∃∗ p' : PState, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ids', _) ⊢ (∃∗ p' : PState, ∃∗ img' : StoreImg2,
      ∃∗ vi' : V.Img, ∃∗ ids', _)
    refine SepProp.sepExists_elim fun p' => SepProp.sepExists_elim fun img' => SepProp.sepExists_elim fun vi' =>
      SepProp.sepExists_elim fun ids' => ?_
    refine Entails.sepExists_right p' (Entails.sepExists_right img' (Entails.sepExists_right vi'
      (Entails.sepExists_right ids' ?_)))
    refine ConLecheX86.Prove.Twin.pure_mono (fun h => ?_) _
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨h9.nm, h9.lv, h9.ex, h9.cap⟩⟩

end ConLecheX86.F2.Prove.F1.PaByteVal

import ConLecheX86.F2.FlushCone.Cap16.PartPromoteGo2
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenByteMakersVC
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16
open_if_ns ConLecheX86.Prove.Cap16 ConLecheX86.Prove

variable [XHost]

structure Makers (V : Tables2) : Prop where
  nanon : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkNAnon2) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_nanon")
  lzero : (mkVC2 V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_lzero")
  app : (mkVC2 V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkApp2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
    (Kraken.Labels.label! "st_mk_app")
  lam : (mkVC2 V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkLam2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
    (Kraken.Labels.label! "st_mk_lam")
  pi : (mkVC2 V (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
      (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
    (fun st t => st.mkForallE2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
    (Kraken.Labels.label! "st_mk_pi")
  bvar : (ConLecheX86.F2.Prove.Store.mkBVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_bvar")
  fvar : (ConLecheX86.F2.Prove.Store.mkFVarVC V).Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  sort : (ConLecheX86.F2.Prove.Store.mkSortVC V).Meets 0 (Kraken.Labels.label! "st_mk_sort")
  const : (ConLecheX86.F2.Prove.Store.mkConstVC V).Meets 0 (Kraken.Labels.label! "st_mk_const")
  letE : (ConLecheX86.F2.Prove.Store.mkLetVC V).Meets 0 (Kraken.Labels.label! "st_mk_let")
  proj : (ConLecheX86.F2.Prove.Store.mkProjVC V).Meets 0 (Kraken.Labels.label! "st_mk_proj")
  natLit : ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkNatLitVC V lr).Meets 0
    (Kraken.Labels.label! "st_mk_natlit")
  strLit : ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkStrLitVC V lr).Meets 0
    (Kraken.Labels.label! "st_mk_strlit")
  byteLit : ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkByteLitVC V lr).Meets 0
    (Kraken.Labels.label! "st_mk_bytelit")
  lsucc : (ConLecheX86.F2.Prove.Store.mkLSuccVC V).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  lmax : (ConLecheX86.F2.Prove.Store.mkLMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  limax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax")
  lparam : (ConLecheX86.F2.Prove.Store.mkLParamVC V).Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  nstr : (ConLecheX86.F2.Prove.Store.mkNStrVC V).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  nnum : (ConLecheX86.F2.Prove.Store.mkNNumVC V).Meets 0 (Kraken.Labels.label! "st_mk_nnum")
  llist : ∀ hs : List (BitVec 32), (ConLecheX86.F2.Prove.Store.mkLListVC V hs).Meets 0
    (Kraken.Labels.label! "st_mk_llist")
  bignat : ∀ (lr : BitVec 64) (ls : List (BitVec 64)),
    (ConLecheX86.F2.Prove.Store.mkBigNatVC V lr ls).Meets 0 (Kraken.Labels.label! "st_mk_bignat")
  internStr : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVC V y).Meets 0
    (Kraken.Labels.label! "st_intern_str")
  decl : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us
  payload : ∀ st img vi, V.ok st img vi → PayloadOK2 st img.us

end ConLecheX86.F2.Prove.Cap16

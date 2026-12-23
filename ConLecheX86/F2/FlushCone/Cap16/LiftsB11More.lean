import ConLecheX86.F2.FlushCone.Cap16.LiftsPV
import ConLecheX86.F2.Compose.Bridge.B11More

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Makers54C16

variable [XHost]

/-- **`LiftsS` less the six fields `B11More` gives** (`natLit`, `strLit`, `byteLit`, `bignat`, `internStr`,
`internBytes`). -/
structure LiftsSRest : Prop where
  nanon : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
    (mkVC2 storeT2 (fun _ _ _ => True) (fun st _ => st.mkNAnon2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nanon")
  lzero : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
    (mkVC2 storeT2 (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") →
    (mkVC2 storeT2 (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkApp2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_app")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") →
    (mkVC2 storeT2 (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLam2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") →
    (mkVC2 storeT2 (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkForallE2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_pi")
  bvar : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
    (ConLecheX86.F2.Prove.Store.mkBVarVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_bvar")
  fvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
    (ConLecheX86.F2.Prove.Store.mkFVarVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  sort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort") →
    (ConLecheX86.F2.Prove.Store.mkSortVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_sort")
  const : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") →
    (ConLecheX86.F2.Prove.Store.mkConstVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_const")
  letE : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let") →
    (ConLecheX86.F2.Prove.Store.mkLetVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_let")
  proj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") →
    (ConLecheX86.F2.Prove.Store.mkProjVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_proj")
  lsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
    (ConLecheX86.F2.Prove.Store.mkLSuccVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  lmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
    (ConLecheX86.F2.Prove.Store.mkLMaxVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  limax : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") →
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_limax")
  lparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") →
    (ConLecheX86.F2.Prove.Store.mkLParamVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  nstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
    (ConLecheX86.F2.Prove.Store.mkNStrVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  nnum : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets 0 (Kraken.Labels.label! "st_mk_nnum") →
    (ConLecheX86.F2.Prove.Store.mkNNumVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_nnum")
  llist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") →
    ∀ hs : List (BitVec 32), (ConLecheX86.F2.Prove.Store.mkLListVC storeT2 hs).Meets 0 (Kraken.Labels.label! "st_mk_llist")

theorem liftsS_of_rest (R : LiftsSRest) : LiftsS where
  nanon := R.nanon
  lzero := R.lzero
  app := R.app
  lam := R.lam
  pi := R.pi
  bvar := R.bvar
  fvar := R.fvar
  sort := R.sort
  const := R.const
  letE := R.letE
  proj := R.proj
  natLit := fun h lr => ConLecheX86.F2.Compose.Bridge.B11.mkNatLitVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h lr
  strLit := fun h lr => ConLecheX86.F2.Compose.Bridge.B11.mkStrLitVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h lr
  byteLit := fun h lr => ConLecheX86.F2.Compose.Bridge.B11.mkByteLitVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h lr
  lsucc := R.lsucc
  lmax := R.lmax
  limax := R.limax
  lparam := R.lparam
  nstr := R.nstr
  nnum := R.nnum
  llist := R.llist
  bignat := fun h lr ls => ConLecheX86.F2.Compose.Bridge.B11.mkBigNatVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h lr ls
  internStr := fun h y => ConLecheX86.F2.Compose.Bridge.B11.internStrVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h y
  internBytes := fun h y => ConLecheX86.F2.Compose.Bridge.B11.internBytesVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h y

/-- **`Lifts` from `LiftsSRest`** (`lifts_of_S` after `liftsS_of_rest`). -/
theorem lifts_of_rest (R : LiftsSRest) : Lifts := lifts_of_S (liftsS_of_rest R)

end ConLecheX86.F2.Prove.Cap16.Makers54C16

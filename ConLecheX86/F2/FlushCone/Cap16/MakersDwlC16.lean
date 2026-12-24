import ConLecheX86.F2.FlushCone.Cap16.PromoteGoMakers
import ConLecheX86.F2.FlushCone.Cap16.PromoteInst
import ConLecheX86.F2.FlushCone.Cap16.PromoteMeets
import ConLecheX86.F2.Prove.F10.Mk0
import ConLecheX86.F2.Prove.Store.GenVar2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkLam
import ConLecheX86.F2.Prove.Store.MkBVar2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Store.GenMkLit2
import ConLecheX86.F2.Prove.Store.MkLSucc2
import ConLecheX86.F2.Prove.Store.MkLMax2
import ConLecheX86.F2.Prove.Store.MkLIMax2
import ConLecheX86.F2.Prove.Store.MkLParam2
import ConLecheX86.F2.Prove.Store.MkNStr2
import ConLecheX86.F2.Prove.Store.MkNNum2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenChunkMk2
import ConLecheX86.F2.Prove.Store.GenVarProof2
import ConLecheX86.F2.Prove.Store.GenChunkMkStr2
import ConLecheX86.Compose.HostOf
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.Compose.Placed3.Base
import ConLecheX86.Hand.Prove.F1.PsHex
import ConLecheX86.F2.Prove.F1.PaByteValCode
import ConLecheX86.F2.Prove.F10.PartTwinC
import ConLecheX86.F2.Prove.Store.GenMkByteLit2
import ConLecheX86.F2.Prove.Store.GenFixCuts2
import ConLecheX86.F2.Prove.Store.MkPiBehind
import ConLecheX86.F2.Prove.Store.MkPiTags
import ConLecheX86.F2.Prove.Store.MkPiNew
import ConLecheX86.F2.Prove.Store.MkPiTable
import ConLecheX86.F2.Prove.Store.MkFVarFix2
import ConLecheX86.F2.Prove.Store.MkConstFix2
import ConLecheX86.F2.Prove.Store.MkLetBehind2
import ConLecheX86.F2.Prove.Store.MkLetTable2
import ConLecheX86.F2.Prove.Store.MkLetNode2
import ConLecheX86.F2.Prove.Store.MkLListRW2
import ConLecheX86.F2.Prove.Store.MkLList2
import ConLecheX86.F2.Prove.Store.MkLListMiss2
import ConLecheX86.F2.Prove.Store.MkLListProbe2
import ConLecheX86.F2.Prove.Store.MkLListWay2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open Kraken.X64.Parser
open ConLecheX86.Compose (HostOf)
open ConLecheX86.F2.Prove.Cap16 (Makers)
open ConLecheX86.F2.Prove.Cap16.Part119 (PV)

namespace ConLecheX86.F2.Prove.Cap16.Makers54C16

variable [XHost]

structure Lifts : Prop where
  nanon : ConLecheX86.F2.Prove.F10.Mk0.mkNAnonC.Meets 0 (Kraken.Labels.label! "st_mk_nanon") →
    (mkVC2 PV (fun _ _ _ => True) (fun st _ => st.mkNAnon2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nanon")
  lzero : ConLecheX86.F2.Prove.F10.Mk0.mkLZeroC.Meets 0 (Kraken.Labels.label! "st_mk_lzero") →
    (mkVC2 PV (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app") →
    (mkVC2 PV (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkApp2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_app")
  lam : ConLecheX86.F2.Prove.Store.mkLamC.Meets 0 (Kraken.Labels.label! "st_mk_lam") →
    (mkVC2 PV (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkLam2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_lam")
  pi : ConLecheX86.F2.Prove.Store.mkPiC.Meets 0 (Kraken.Labels.label! "st_mk_pi") →
    (mkVC2 PV (fun st _ t => (st.decodeE t.regs.rdi.toBitVec.toNat).isSome ∧
        (st.decodeE t.regs.rsi.toBitVec.toNat).isSome)
      (fun st t => st.mkForallE2 t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat) []).Meets 0
      (Kraken.Labels.label! "st_mk_pi")
  bvar : ConLecheX86.F2.Prove.Store.MkBVar.mkBVarC.Meets 0 (Kraken.Labels.label! "st_mk_bvar") →
    (ConLecheX86.F2.Prove.Store.mkBVarVC PV).Meets 0 (Kraken.Labels.label! "st_mk_bvar")
  fvar : ConLecheX86.F2.Prove.Store.MkFVar.mkFVarC.Meets 0 (Kraken.Labels.label! "st_mk_fvar") →
    (ConLecheX86.F2.Prove.Store.mkFVarVC PV).Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  sort : ConLecheX86.F2.Prove.Store.MkSort.mkSortC.Meets 0 (Kraken.Labels.label! "st_mk_sort") →
    (ConLecheX86.F2.Prove.Store.mkSortVC PV).Meets 0 (Kraken.Labels.label! "st_mk_sort")
  const : ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") →
    (ConLecheX86.F2.Prove.Store.mkConstVC PV).Meets 0 (Kraken.Labels.label! "st_mk_const")
  letE : ConLecheX86.F2.Prove.Store.MkLet.mkLetC.Meets 0 (Kraken.Labels.label! "st_mk_let") →
    (ConLecheX86.F2.Prove.Store.mkLetVC PV).Meets 0 (Kraken.Labels.label! "st_mk_let")
  proj : ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") →
    (ConLecheX86.F2.Prove.Store.mkProjVC PV).Meets 0 (Kraken.Labels.label! "st_mk_proj")
  natLit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkNatLitVC PV lr).Meets 0 (Kraken.Labels.label! "st_mk_natlit")
  strLit : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkStrLitVC PV lr).Meets 0 (Kraken.Labels.label! "st_mk_strlit")
  byteLit : ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 (Kraken.Labels.label! "st_mk_bytelit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkByteLitVC PV lr).Meets 0 (Kraken.Labels.label! "st_mk_bytelit")
  lsucc : ConLecheX86.F2.Prove.Store.MkLSucc.mkLSuccC.Meets 0 (Kraken.Labels.label! "st_mk_lsucc") →
    (ConLecheX86.F2.Prove.Store.mkLSuccVC PV).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  lmax : ConLecheX86.F2.Prove.Store.MkLMax.mkLMaxC.Meets 0 (Kraken.Labels.label! "st_mk_lmax") →
    (ConLecheX86.F2.Prove.Store.mkLMaxVC PV).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  limax : ConLecheX86.F2.Prove.Store.MkLIMax.mkLIMaxC.Meets 0 (Kraken.Labels.label! "st_mk_limax") →
    (ConLecheX86.F2.Prove.Store.mkLIMaxVC PV).Meets 0 (Kraken.Labels.label! "st_mk_limax")
  lparam : ConLecheX86.F2.Prove.Store.MkLParam.mkLParamC.Meets 0 (Kraken.Labels.label! "st_mk_lparam") →
    (ConLecheX86.F2.Prove.Store.mkLParamVC PV).Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  nstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
    (ConLecheX86.F2.Prove.Store.mkNStrVC PV).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  nnum : ConLecheX86.F2.Prove.Store.MkNNum.mkNNumC.Meets 0 (Kraken.Labels.label! "st_mk_nnum") →
    (ConLecheX86.F2.Prove.Store.mkNNumVC PV).Meets 0 (Kraken.Labels.label! "st_mk_nnum")
  llist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") →
    ∀ hs : List (BitVec 32), (ConLecheX86.F2.Prove.Store.mkLListVC PV hs).Meets 0 (Kraken.Labels.label! "st_mk_llist")
  bignat : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 (Kraken.Labels.label! "st_mk_bignat") →
    ∀ (lr : BitVec 64) (ls : List (BitVec 64)),
      (ConLecheX86.F2.Prove.Store.mkBigNatVC PV lr ls).Meets 0 (Kraken.Labels.label! "st_mk_bignat")
  internStr : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str") →
    ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVC PV y).Meets 0 (Kraken.Labels.label! "st_intern_str")
  internBytes : ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 (Kraken.Labels.label! "st_intern_str") →
    ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC PV y).Meets 0 (Kraken.Labels.label! "st_intern_str")

theorem payloadLaw_pv : ConLecheX86.F2.Prove.Cap16.Top.Meets110.PayloadLaw PV :=
  fun h => h.1.1.2.2

end ConLecheX86.F2.Prove.Cap16.Makers54C16

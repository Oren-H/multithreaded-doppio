import ConLecheX86.F2.FlushCone.Cap16.LiftsB11More
import ConLecheX86.F2.Compose.Bridge.B11Lvl
import ConLecheX86.F2.Compose.Bridge.B11Makers
import ConLecheX86.F2.Compose.Bridge.B11Zero
import ConLecheX86.F2.Compose.Bridge.B11ChunkH2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Cap16.Makers54C16

variable [XHost]

structure LiftsSLeft : Prop where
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
  nstr : ConLecheX86.F2.Prove.Store.MkNStr.mkNStrC.Meets 0 (Kraken.Labels.label! "st_mk_nstr") →
    (ConLecheX86.F2.Prove.Store.mkNStrVC storeT2).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  llist : ConLecheX86.F2.Prove.Store.MkLList.mkLListC.Meets 0 (Kraken.Labels.label! "st_mk_llist") →
    ∀ hs : List (BitVec 32), (ConLecheX86.F2.Prove.Store.mkLListVC storeT2 hs).Meets 0 (Kraken.Labels.label! "st_mk_llist")

theorem liftsSRest_of_left (R : LiftsSLeft) : LiftsSRest where
  nanon := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkNAnonVC2_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  lzero := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkLZeroVC2_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  app := R.app
  lam := R.lam
  pi := R.pi
  bvar := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkBVarVC_of_native_T h
  fvar := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkFVarVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  sort := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkSortVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  const := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkConstVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  letE := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkLetVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  proj := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkProjVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  lsucc := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkLSuccVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  lmax := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkLMaxVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  limax := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkLIMaxVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  lparam := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkLParamVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  nstr := R.nstr
  nnum := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkNNumVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  llist := R.llist

/-- **`Lifts` from `LiftsSLeft`** (`lifts_of_rest` after `liftsSRest_of_left`). -/
theorem lifts_of_left (R : LiftsSLeft) : Lifts := lifts_of_rest (liftsSRest_of_left R)

/-- **The three hot makers' forms at `storeT2`** (F10's `BiInit.LiftHot`: `app_vc`, `lam_vc`, `pi_vc`). -/
structure LiftsSHot : Prop where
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

/-- **`LiftsSLeft` from `LiftsSHot`**: `st_mk_nstr` and `st_mk_llist` by `B11ChunkH2` at `genPartT`. -/
theorem liftsSLeft_of_hot (R : LiftsSHot) : LiftsSLeft where
  app := R.app
  lam := R.lam
  pi := R.pi
  nstr := fun h => ConLecheX86.F2.Compose.Bridge.B11.mkNStrVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h
  llist := fun h hs => ConLecheX86.F2.Compose.Bridge.B11.mkLListVC_of_native ConLecheX86.F2.Compose.Bridge.B11.genPartT h hs

/-- **`Lifts` from `LiftsSHot`** (`lifts_of_left` after `liftsSLeft_of_hot`). -/
theorem lifts_of_hot (R : LiftsSHot) : Lifts := lifts_of_left (liftsSLeft_of_hot R)

end ConLecheX86.F2.Prove.Cap16.Makers54C16

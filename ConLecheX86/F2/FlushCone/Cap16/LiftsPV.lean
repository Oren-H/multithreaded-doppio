import ConLecheX86.F2.FlushCone.Cap16.MakersDwlC16
import ConLecheX86.F2.Compose.Bridge.DeclLiveT
import ConLecheX86.F2.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Roots.Prove.PinsC16.MkWhole
import ConLecheX86.F2.Store.InternC2Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.F2.Compose.Bridge (mkVC_dwl mkVC_dwlN dlT)
open ConLecheX86.F2.Prove.Cap16.Part119 (PV)

namespace ConLecheX86.F2.Prove.Cap16.Makers54C16

/-- **`mkVC_dwl`'s `hDW`**: one `internC2` keeps the declaration words, of a node that is no name, or of a name whose
word 2 is fresh when the store has no declared handle at or above its top. -/
theorem declWord_internC2 {st st' : Store} {img img' : StoreImg2} {v : Node} {h : Handle}
    (hd : DeclWordOK2 st img.us) (hok : StoreImgOK2 st img) (hi : st.internC2 v = some (h, st'))
    (hgr : Grow2 img img')
    (hv : (∀ p, v ≠ .n p) ∨ (Fresh02 img img' h 2 ∧ ConLecheX86.Prove.Pins.DeclLive st)) :
    DeclWordOK2 st' img'.us := by
  rcases ConLecheX86.Model.Store.internC2_cases hi with ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩ | ⟨hm, -⟩
  · exact ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_grow hd hok hgr
  · exact ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_hitSt hd hok hgr
  · rw [ConLecheX86.Model.Store.internC2_miss hm] at hi
    exact ConLecheX86.F2.Prove.PinsC16.DeclWordOK.of_intern hd hok hi hgr
      (hv.imp id fun ⟨hf, hl⟩ => ⟨hf, ConLecheX86.F2.Prove.PinsC16.DeclLive.place_zero hl v⟩)

/-- A fixed maker's `intern2` is its `internC2`. -/
theorem fixedC2 {st st' : Store} {v : Node} {h : Handle} (hm : st.intern2 v = some (h, st'))
    (hg : v.chunk2 = false) : st.internC2 v = some (h, st') :=
  (ConLecheX86.Model.Store.internC2_fixed hg).trans hm

variable [XHost]

structure LiftsS : Prop where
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
  natLit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkNatLitVC storeT2 lr).Meets 0 (Kraken.Labels.label! "st_mk_natlit")
  strLit : ConLecheX86.F2.Prove.Store.MkStrLit.mkStrLitC.Meets 0 (Kraken.Labels.label! "st_mk_strlit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkStrLitVC storeT2 lr).Meets 0 (Kraken.Labels.label! "st_mk_strlit")
  byteLit : ConLecheX86.F2.Prove.Store.MkByteLit.mkByteLitC.Meets 0 (Kraken.Labels.label! "st_mk_bytelit") →
    ∀ lr : BitVec 64, (ConLecheX86.F2.Prove.Store.mkByteLitVC storeT2 lr).Meets 0 (Kraken.Labels.label! "st_mk_bytelit")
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
  bignat : ConLecheX86.F2.Prove.Store.MkBigNat.mkBigNatC.Meets 0 (Kraken.Labels.label! "st_mk_bignat") →
    ∀ (lr : BitVec 64) (ls : List (BitVec 64)),
      (ConLecheX86.F2.Prove.Store.mkBigNatVC storeT2 lr ls).Meets 0 (Kraken.Labels.label! "st_mk_bignat")
  internStr : ConLecheX86.F2.Prove.Store.InternStr.internStrC.Meets 0 (Kraken.Labels.label! "st_intern_str") →
    ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVC storeT2 y).Meets 0 (Kraken.Labels.label! "st_intern_str")
  internBytes : ConLecheX86.F2.Prove.Store.InternBytes.internBytesC.Meets 0 (Kraken.Labels.label! "st_intern_str") →
    ∀ y : ByteArray, (ConLecheX86.F2.Prove.Store.internBytesVC storeT2 y).Meets 0 (Kraken.Labels.label! "st_intern_str")

theorem lifts_of_S (S : LiftsS) : Lifts where
  nanon := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.nanon h)
  lzero := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.lzero h)
  app := fun h => mkVC_dwlN (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl, fun _ h => by cases h⟩) declWord_internC2 (S.app h)
  lam := fun h => mkVC_dwlN (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl, fun _ h => by cases h⟩) declWord_internC2 (S.lam h)
  pi := fun h => mkVC_dwlN (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl, fun _ h => by cases h⟩) declWord_internC2 (S.pi h)
  bvar := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.bvar h)
  fvar := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 (ConLecheX86.Link.mkFVar2_ok hm).2 rfl⟩) declWord_internC2 (S.fvar h)
  sort := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.sort h)
  const := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.const h)
  letE := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.letE h)
  proj := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.proj h)
  natLit := fun h lr => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, hm⟩) declWord_internC2 (S.natLit h lr)
  strLit := fun h lr => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.strLit h lr)
  byteLit := fun h lr => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.byteLit h lr)
  lsucc := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.lsucc h)
  lmax := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.lmax h)
  limax := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.limax h)
  lparam := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.lparam h)
  nstr := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.nstr h)
  nnum := fun h => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, fixedC2 hm rfl⟩) declWord_internC2 (S.nnum h)
  llist := fun h hs => mkVC_dwlN (fun _ _ _ _ hm => ⟨.ls _, hm, fun _ h => by cases h⟩) declWord_internC2 (S.llist h hs)
  bignat := fun h lr ls => mkVC_dwl (by simp) (fun _ _ _ _ hm => ⟨_, hm⟩) declWord_internC2 (S.bignat h lr ls)
  internStr := fun h y => mkVC_dwlN (fun _ _ _ _ hm => ⟨.s _, hm, fun _ h => by cases h⟩) declWord_internC2 (S.internStr h y)
  internBytes := fun h y => mkVC_dwlN (fun _ _ _ _ hm => ⟨ConLecheX86.Model.bytesNode y, hm, fun _ h => by
      rcases ConLecheX86.Link.bytesNode_cases y with ⟨_, -, h1⟩ | ⟨-, h1⟩ <;> (rw [h1] at h; cases h)⟩) declWord_internC2
    (S.internBytes h y)

end ConLecheX86.F2.Prove.Cap16.Makers54C16

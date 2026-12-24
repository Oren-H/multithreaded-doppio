import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M6.BiRunLink
import ConLecheX86.M6.BiRunSplit
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Model2.Flush2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.GenView2
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.FrontPads2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F10.BiInit.Defs

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.F2.Prove.F10.BiInit
open_if_ns ConLecheX86.Prove.F10.BiInit
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.BiInit

/-! ## The model side: the H slots and the name nodes' word 2 -/

def NameW2 (st : Store) (us : List (BitVec 32)) (fl : Handle → Nat) : Prop :=
  ∀ h, (st.decodeN h).isSome → us.getD (h + 4) 0 = 0 ∧ us.getD (h + 5) 0 = BitVec.ofNat 32 (fl h)

def ElW2 (st : Store) (us : List (BitVec 32)) : Prop :=
  ∀ h, ((∃ e, st.node? h = some (.e e)) ∨ (∃ l, st.node? h = some (.l l))) → st.smallAt h = false →
    us.getD (h + 4) 0 = 0 ∧ us.getD (h + 5) 0 = 0

def ConstW3 (st : Store) (us : List (BitVec 32)) : Prop :=
  ∀ h, (∃ n ls, st.node? h = some (.e (.const n ls))) → us.getD (h + 6) 0 = 0 ∧ us.getD (h + 7) 0 = 0

structure Geom (img img' : StoreImg2) : Prop where
  len : img'.us.length = img.us.length
  top : img.top ≤ img'.top
  tabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg
  keep : img'.fl = img.fl ∧ img'.old = img.old

theorem Geom.refl (img : StoreImg2) : Geom img img := ⟨rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem Geom.trans {a b c : StoreImg2} (h1 : Geom a b) (h2 : Geom b c) : Geom a c := by
  obtain ⟨l1, t1, ⟨a1, a2, a3, a4, a5, a6⟩, k1, k2⟩ := h1
  obtain ⟨l2, t2, ⟨b1, b2, b3, b4, b5, b6⟩, m1, m2⟩ := h2
  exact ⟨l2.trans l1, Nat.le_trans t1 t2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6⟩, m1.trans k1, m2.trans k2⟩

theorem Geom.of_grow {img img' : StoreImg2} (h : Grow2 img img') : Geom img img' := ⟨h.len, h.top, h.tabs, h.keep⟩

theorem Geom.set (img : StoreImg2) (i : Nat) (w : BitVec 32) : Geom img { img with us := img.us.set i w } :=
  ⟨List.length_set .., Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem StoreAcc2.of_geom' [XHost] {B S : BitVec 64} {img img' : StoreImg2} (h : StoreAcc2 B S img) (hg : Geom img img') :
    StoreAcc2 B S img' := h.of_geom hg.len hg.tabs hg.keep

/-! ## The other tables and the makers -/

structure BiTabs where
  V : Tables2
  flag : ∀ {st : Store} {img : StoreImg2} {vi : V.Img} {h : Handle} {w : BitVec 32}, (st.decodeN h).isSome →
    StoreImgOK2 st img → V.ok st img vi → V.ok st { img with us := img.us.set (h + 5) w } vi

variable [XHost]

structure BiMakers0 (T : BiTabs) : Prop where
  str : ∀ (x : String) (bs : List (BitVec 8)), (mkVC2 T.V
    (fun _ _ t => bs = (utf8Bytes x).map UInt8.toBitVec ∧ ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi = bs.length)
    (fun st _ => st.internSC2 x) [] (fun t => t.regs.rdi.toBitVec ↦ᵣ bs)
    (fun t => RdOK t.regs.rdi.toBitVec bs.length)).Meets 0 (Kraken.Labels.label! "st_intern_str")
  nanon : (mkVC2 T.V (fun _ _ _ => True) (fun st _ => st.mkNAnon2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nanon")
  nstr : (mkVC2 T.V (fun st _ t => (st.decodeN (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome ∧ (st.decodeS (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)).isSome)
    (fun st t => st.mkNStr2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  lzero : (mkVC2 T.V (fun _ _ _ => True) (fun st _ => st.mkLZero2) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  lsucc : (mkVC2 T.V (fun st _ t => (st.decodeL (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome)
    (fun st t => st.mkLSucc2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  lmax : (mkVC2 T.V (fun st _ t => (st.decodeL (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome ∧ (st.decodeL (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)).isSome)
    (fun st t => st.mkLMax2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  lparam : (mkVC2 T.V (fun st _ t => (st.decodeN (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome)
    (fun st t => st.mkLParam2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  llist : ∀ us : List (BitVec 32), (mkVC2 T.V
    (fun st _ t => (∀ h ∈ us, (st.decodeL h.toNat).isSome) ∧ ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi = us.length)
    (fun st _ => st.internLsC2 (us.map (·.toNat))) [] (fun t => ConLecheX86.Prove.Store.pointsToWords32 t.regs.rdi.toBitVec us)
    (fun t => RdOK t.regs.rdi.toBitVec (4 * us.length))).Meets 0 (Kraken.Labels.label! "st_mk_llist")
  sort : (mkVC2 T.V (fun st _ t => (st.decodeL (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome)
    (fun st t => st.mkSort2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_sort")
  const : (mkVC2 T.V (fun st img t => DeclWordOK2 st img.us ∧ (st.decodeN (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome ∧
      (st.decodeLs (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)).isSome)
    (fun st t => st.mkConst2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)) [2, 3]).Meets 0 (Kraken.Labels.label! "st_mk_const")
  bvar : (mkVC2 T.V (fun _ _ _ => True) (fun st t => st.mkBVar2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_bvar")
  fvar : (mkVC2 T.V (fun st _ t => (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)).isSome)
    (fun st t => st.mkFVar2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  app : (mkVC2 T.V (fun st _ t => (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome ∧ (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)).isSome)
    (fun st t => st.mkApp2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : (mkVC2 T.V (fun st _ t => (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome ∧ (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)).isSome)
    (fun st t => st.mkLam2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : (mkVC2 T.V (fun st _ t => (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome ∧ (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)).isSome)
    (fun st t => st.mkForallE2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi)) []).Meets 0 (Kraken.Labels.label! "st_mk_pi")
  proj : (mkVC2 T.V (fun st img t => DeclWordOK2 st img.us ∧ (st.decodeN (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)).isSome ∧
      (st.decodeE (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdx)).isSome)
    (fun st t => st.mkProj2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rsi) (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdx)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_proj")

/-- **The 17 makers bi_init calls**: those of `BiMakers0` and `st_mk_natlit`, which reads the word `S_LIT_RES` of the
state block: the view `T.V` holds that word and its meaning. -/
structure BiMakers (T : BiTabs) : Prop extends BiMakers0 T where
  natlit : (mkVC2 T.V (fun _ _ _ => True) (fun st t => st.mkNatLit2 (ConLecheX86.Prove.F10.BiInit.rg t.regs.rdi)) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_natlit")

/-! ## The contract -/

/-- The ghost values of a call: the store and its images, the H slots, the two bool words' old contents, the
table (step words, string bytes), the model's slots and flag list at the entry, the ghost run's start. -/
structure Args (T : BiTabs) where
  st : Store
  img : StoreImg2
  vi : T.V.Img
  hs : List (BitVec 32)
  bt : BitVec 64
  bf : BitVec 64
  ws : List (BitVec 64)
  bs : List UInt8
  H0 : Nat → Option Handle
  fl0 : List (Handle × Nat)
  g0 : BG

/-- The model's step words. -/
abbrev Args.mws {T : BiTabs} (x : Args T) : List Nat := x.ws.map BitVec.toNat
/-- The model's run state at the entry. -/
abbrev Args.r0 {T : BiTabs} (x : Args T) : BiSt := ⟨x.st, x.H0, x.fl0⟩

/-- The memory of a call at the arena base `B`, the state block `S`. -/
def BiCells (T : BiTabs) (B S : BitVec 64) (img : StoreImg2) (vi : T.V.Img) (hs : List (BitVec 32))
    (bt bf : BitVec 64) (ws : List (BitVec 64)) (bs : List UInt8) : SepProp :=
  (StoreCells2 B S img ∗ T.V.cells S vi) ∗ ConLecheX86.Prove.F10.BiInit.HCells S hs bt bf ∗ ConLecheX86.Prove.F10.BiInit.RoCells ws bs

/-- What holds of the model and the images: the ghost run succeeds, the images stand for the store. -/
def ArgsOK {T : BiTabs} (x : Args T) : Prop :=
  StoreImgOK2 x.st x.img ∧ T.V.ok x.st x.img x.vi ∧ ConLecheX86.Prove.F10.BiInit.HRel x.H0 x.hs ∧ Rel x.st x.H0 x.g0.H ∧
    FRel x.st x.fl0 x.g0.flags ∧ NameW2 x.st x.img.us (flagT x.fl0) ∧ ElW2 x.st x.img.us ∧ ConstW3 x.st x.img.us ∧
    (∀ h, x.st.declOf h = 0) ∧ (∀ p ∈ x.fl0, p.2 < 256) ∧
    (runG x.bs x.mws x.g0).isSome ∧ x.ws.length < 2 ^ 60 ∧ x.bs.length < 2 ^ 60 ∧
    ConLecheX86.Model.Store.FrontPads2 x.st x.img.us ∧ x.st.ctx = [] ∧ x.img.fl = 0

/-- The access facts of a call. -/
def ArgsAcc {T : BiTabs} (x : Args T) (t : MachineData) : Prop :=
  StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ T.V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK (t.regs.r14.toBitVec + 8192#64) 16384 ∧ RdOK ConLecheX86.Prove.F10.BiInit.stepsA (8 * x.ws.length) ∧ RdOK ConLecheX86.Prove.F10.BiInit.nstepsA 8 ∧
    RdOK ConLecheX86.Prove.F10.BiInit.strlenA 8 ∧ RdOK ConLecheX86.Prove.F10.BiInit.strsA x.bs.length

/-- **The contract of `bi_init`** (reservation 48: four pushes, the pad, a maker's return cell). -/
def biInitC (T : BiTabs) : Contract (Args T) where
  pre x t := BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.hs x.bt x.bf x.ws x.bs
  args x _ := ArgsOK x
  acc x t := ArgsAcc x t
  post x t _ := ∃∗ rN : BiSt, ∃∗ img' : StoreImg2, ∃∗ vi' : T.V.Img, ∃∗ hs' : List (BitVec 32),
    ⌜runStepsF2 x.bs x.mws x.r0 = some rN ∧ StoreImgOK2 rN.st img' ∧ T.V.ok rN.st img' vi' ∧ Geom x.img img' ∧
      T.V.acc t.regs.r14.toBitVec vi' ∧ ConLecheX86.Prove.F10.BiInit.HRel rN.H hs' ∧ NameW2 rN.st img'.us (flagT rN.flags) ∧
      ElW2 rN.st img'.us ∧ ConstW3 rN.st img'.us ∧ ConLecheX86.Model.Store.FrontPads2 rN.st img'.us⌝ ∗
    BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' hs' (ConLecheX86.Prove.F10.BiInit.boolW hs' 67) (ConLecheX86.Prove.F10.BiInit.boolW hs' 68) x.ws x.bs
  ends _ t a s := GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"

end ConLecheX86.F2.Prove.F10.BiInit

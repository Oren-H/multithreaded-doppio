import ConLecheX86.Prove.Store.Tables
import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.M6.BiRunLink
import ConLecheX86.M6.BiRunSplit
import AsmRead

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)

namespace ConLecheX86.Prove.F10.BiInit

/-! ## The model side: the H slots and the name nodes' word 2 -/

/-- **The H area** (`S + 8192`, 4096 u32 slots) stands for the model's slots: every slot the model wrote holds the
handle. -/
def HRel (H : Nat → Option Handle) (hs : List (BitVec 32)) : Prop :=
  hs.length = cBIH ∧ ∀ i h, H i = some h → (hs.getD i 0).toNat = h

/-- **Word 2 of every live name node** is its flag byte at bits 32..39 and 0 elsewhere (the declaration half 0:
nothing installed): `flag << 32`. -/
def NameW2 (st : Store) (ws : List (BitVec 64)) (fl : Handle → Nat) : Prop :=
  ∀ h, (st.decodeN h).isSome → ws.getD (h + 2) 0 = BitVec.ofNat 64 (fl h * 2 ^ 32)

/-- **No memo answer in word 2 of an expression or level node**: the
expression and level nodes' cache word is 0. -/
def ElW2 (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ h, ((∃ e, st.node? h = some (.e e)) ∨ (∃ l, st.node? h = some (.l l))) → ws.getD (h + 2) 0 = 0

/-- **No memo answer in word 3 of a constant node**: the constant nodes'
second cache word is 0. -/
def ConstW3 (st : Store) (ws : List (BitVec 64)) : Prop :=
  ∀ h, (∃ n us, st.node? h = some (.e (.const n us))) → ws.getD (h + 3) 0 = 0

structure Geom (img img' : StoreImg) : Prop where
  len : img'.ws.length = img.ws.length
  top : img.top ≤ img'.top
  tabs : img'.tapp.base = img.tapp.base ∧ img'.tapp.lg = img.tapp.lg ∧ img'.tlam.base = img.tlam.base ∧
    img'.tlam.lg = img.tlam.lg ∧ img'.tpi.base = img.tpi.base ∧ img'.tpi.lg = img.tpi.lg

theorem Geom.refl (img : StoreImg) : Geom img img := ⟨rfl, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Geom.trans {a b c : StoreImg} (h1 : Geom a b) (h2 : Geom b c) : Geom a c := by
  obtain ⟨l1, t1, a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨l2, t2, b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨l2.trans l1, Nat.le_trans t1 t2, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
    b6.trans a6⟩

theorem Geom.of_grow {img img' : StoreImg} (h : Grow img img') : Geom img img' := ⟨h.len, h.top, h.tabs⟩

theorem Geom.set (img : StoreImg) (i : Nat) (w : BitVec 64) : Geom img { img with ws := img.ws.set i w } :=
  ⟨List.length_set .., Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The other tables and the makers -/

structure BiTabs where
  V : Tables
  flag : ∀ {st : Store} {img : StoreImg} {vi : V.Img} {h : Handle} {w : BitVec 64}, (st.decodeN h).isSome →
    StoreImgOK st img → V.ok st img vi → V.ok st { img with ws := img.ws.set (h + 2) w } vi

variable [XHost]

/-- The register argument `r` as a handle. -/
abbrev rg (r : UInt64) : Nat := r.toBitVec.toNat

structure BiMakers (T : BiTabs) : Prop where
  str : ∀ (x : String) (bs : List (BitVec 8)), (mkVC T.V
    (fun _ _ t => bs = (utf8Bytes x).map UInt8.toBitVec ∧ rg t.regs.rsi = bs.length)
    (fun st _ => st.internS x) [] (fun t => t.regs.rdi.toBitVec ↦ᵣ bs)
    (fun t => RdOK t.regs.rdi.toBitVec bs.length)).Meets 0 (Kraken.Labels.label! "st_intern_str")
  nanon : (mkVC T.V (fun _ _ _ => True) (fun st _ => st.mkNAnon) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nanon")
  nstr : (mkVC T.V (fun st _ t => (st.decodeN (rg t.regs.rdi)).isSome ∧ (st.decodeS (rg t.regs.rsi)).isSome)
    (fun st t => st.mkNStr (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_nstr")
  lzero : (mkVC T.V (fun _ _ _ => True) (fun st _ => st.mkLZero) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lzero")
  lsucc : (mkVC T.V (fun st _ t => (st.decodeL (rg t.regs.rdi)).isSome)
    (fun st t => st.mkLSucc (rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lsucc")
  lmax : (mkVC T.V (fun st _ t => (st.decodeL (rg t.regs.rdi)).isSome ∧ (st.decodeL (rg t.regs.rsi)).isSome)
    (fun st t => st.mkLMax (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lmax")
  lparam : (mkVC T.V (fun st _ t => (st.decodeN (rg t.regs.rdi)).isSome)
    (fun st t => st.mkLParam (rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lparam")
  llist : ∀ us : List (BitVec 32), (mkVC T.V
    (fun st _ t => (∀ h ∈ us, (st.decodeL h.toNat).isSome) ∧ rg t.regs.rsi = us.length)
    (fun st _ => st.internLs (us.map (·.toNat))) [] (fun t => t.regs.rdi.toBitVec ↦₃₂* us)
    (fun t => RdOK t.regs.rdi.toBitVec (4 * us.length))).Meets 0 (Kraken.Labels.label! "st_mk_llist")
  sort : (mkVC T.V (fun st _ t => (st.decodeL (rg t.regs.rdi)).isSome)
    (fun st t => st.mkSort (rg t.regs.rdi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_sort")
  const : (mkVC T.V (fun st img t => DeclWordOK st img.ws ∧ (st.decodeN (rg t.regs.rdi)).isSome ∧
      (st.decodeLs (rg t.regs.rsi)).isSome)
    (fun st t => st.mkConst (rg t.regs.rdi) (rg t.regs.rsi)) [2, 3]).Meets 0 (Kraken.Labels.label! "st_mk_const")
  bvar : (mkVC T.V (fun _ _ _ => True) (fun st t => st.mkBVar (rg t.regs.rdi)) [2]).Meets 0
    (Kraken.Labels.label! "st_mk_bvar")
  fvar : (mkVC T.V (fun st _ t => (st.decodeE (rg t.regs.rsi)).isSome)
    (fun st t => st.mkFVar (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_fvar")
  app : (mkVC T.V (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
    (fun st t => st.mkApp (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_app")
  lam : (mkVC T.V (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
    (fun st t => st.mkLam (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_lam")
  pi : (mkVC T.V (fun st _ t => (st.decodeE (rg t.regs.rdi)).isSome ∧ (st.decodeE (rg t.regs.rsi)).isSome)
    (fun st t => st.mkForallE (rg t.regs.rdi) (rg t.regs.rsi)) [2]).Meets 0 (Kraken.Labels.label! "st_mk_pi")

/-! ## The contract -/

/-- The `.rodata` labels. -/
abbrev stepsA : BitVec 64 := (Kraken.Labels.label! "bi_init__steps").toBitVec
abbrev nstepsA : BitVec 64 := (Kraken.Labels.label! "bi_init__nsteps").toBitVec
abbrev strlenA : BitVec 64 := (Kraken.Labels.label! "bi_init__strlen").toBitVec
abbrev strsA : BitVec 64 := (Kraken.Labels.label! "bi_init__strs").toBitVec

/-- The ghost values of a call: the store and its images, the H slots, the two bool words' old contents, the
table (step words, string bytes), the model's slots and flag list at the entry, the ghost run's start. -/
structure Args (T : BiTabs) where
  st : Store
  img : StoreImg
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

/-- The table's read-only cells. -/
def RoCells (ws : List (BitVec 64)) (bs : List UInt8) : SepProp :=
  (stepsA ↦₆₄ᵣ* ws) ∗ (nstepsA ↦₆₄ᵣ BitVec.ofNat 64 ws.length) ∗ (strlenA ↦₆₄ᵣ BitVec.ofNat 64 bs.length) ∗
    (strsA ↦ᵣ bs.map UInt8.toBitVec)

/-- The H area and the two bool words. -/
def HCells (S : BitVec 64) (hs : List (BitVec 32)) (bt bf : BitVec 64) : SepProp :=
  ((S + 8192#64) ↦₃₂* hs) ∗ ((S + 728#64) ↦₆₄ bt) ∗ ((S + 736#64) ↦₆₄ bf)

/-- The memory of a call at the arena base `B`, the state block `S`. -/
def BiCells (T : BiTabs) (B S : BitVec 64) (img : StoreImg) (vi : T.V.Img) (hs : List (BitVec 32))
    (bt bf : BitVec 64) (ws : List (BitVec 64)) (bs : List UInt8) : SepProp :=
  (StoreCells B S img ∗ T.V.cells S vi) ∗ HCells S hs bt bf ∗ RoCells ws bs

/-- The two bool words after the loop: the slots 67 and 68, zero-extended. -/
abbrev boolW (hs : List (BitVec 32)) (i : Nat) : BitVec 64 := (hs.getD i 0).setWidth 64

/-- What holds of the model and the images: the ghost run succeeds, the images stand for the store. -/
def ArgsOK {T : BiTabs} (x : Args T) : Prop :=
  StoreImgOK x.st x.img ∧ T.V.ok x.st x.img x.vi ∧ HRel x.H0 x.hs ∧ Rel x.st x.H0 x.g0.H ∧
    FRel x.st x.fl0 x.g0.flags ∧ NameW2 x.st x.img.ws (flagT x.fl0) ∧ ElW2 x.st x.img.ws ∧ ConstW3 x.st x.img.ws ∧
    (∀ h, x.st.declOf h = 0) ∧ (∀ p ∈ x.fl0, p.2 < 256) ∧
    (runG x.bs x.mws x.g0).isSome ∧ x.ws.length < 2 ^ 60 ∧ x.bs.length < 2 ^ 60

/-- The access facts of a call. -/
def ArgsAcc {T : BiTabs} (x : Args T) (t : MachineData) : Prop :=
  StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ T.V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK (t.regs.r14.toBitVec + 8192#64) 16384 ∧ RdOK stepsA (8 * x.ws.length) ∧ RdOK nstepsA 8 ∧
    RdOK strlenA 8 ∧ RdOK strsA x.bs.length

/-- **The contract of `bi_init`** (reservation 48: four pushes, the pad, a maker's return cell). -/
def biInitC (T : BiTabs) : Contract (Args T) where
  pre x t := BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.hs x.bt x.bf x.ws x.bs
  args x _ := ArgsOK x
  acc x t := ArgsAcc x t
  post x t _ := ∃∗ rN : BiSt, ∃∗ img' : StoreImg, ∃∗ vi' : T.V.Img, ∃∗ hs' : List (BitVec 32),
    ⌜runSteps x.bs x.mws x.r0 = some rN ∧ StoreImgOK rN.st img' ∧ T.V.ok rN.st img' vi' ∧ Geom x.img img' ∧
      T.V.acc t.regs.r14.toBitVec vi' ∧ HRel rN.H hs' ∧ NameW2 rN.st img'.ws (flagT rN.flags) ∧
      ElW2 rN.st img'.ws ∧ ConstW3 rN.st img'.ws⌝ ∗
    BiCells T t.regs.r15.toBitVec t.regs.r14.toBitVec img' vi' hs' (boolW hs' 67) (boolW hs' 68) x.ws x.bs
  ends _ t a s := GiveUpAt t a s ∧ a = Kraken.Labels.label! "cl_exhausted"

end ConLecheX86.Prove.F10.BiInit

import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.Hand.Prove.F5c.GxEntry2
import ConLecheX86.Hand.Prove.F5c.ILPXApp3
import ConLecheX86.Hand.Prove.F5c.ILPXLoop2
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import X86WP.Heap.Words
import ConLecheX86.M1.LinkBase
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.CalleesC
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.ILPCode
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Walk.LiftGoFacts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (StoreStep cStackSlack LimitCell)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Miss

open ConLecheX86.Hand.Lx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo
open_if_ns ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo

/-! ## `rfl` restatements of other modules' definitions -/

theorem lpMem_eq {V : Tables2} (x : GXArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32)
    (ws : List (BitVec 64)) :
    LPMem x.toLPArgs B S r img vi gen ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ ((S + 56#64) ↦₆₄ x.lim) ∗
      (((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws)) ∗ StackCells x.lo r) := rfl

theorem cStackSlack_def : cStackSlack = 331776 := rfl

/-! ## The seven words below the return cell -/

theorem split8 {a b : BitVec 64} {n k : Nat} (hab : a + 8#64 = b) (hnk : n = 8 + k) (hn : n ≤ 2 ^ 64) :
    memRegion a n = memRegion a 8 ∗ memRegion b k := by
  subst hnk; rw [memRegion_split a 8 k hn]; rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hab]

theorem frame7_eq (t : MachineData) (a1 a2 a3 w3 w2 w1 w0 : BitVec 64) :
    Frame7 t a1 a2 a3 w3 w2 w1 w0 =
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ a1) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ a2) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ a3) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
        ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) := rfl

/-- The entry's ghost state's cells, unfolded. -/
theorem lscells_ofArgs {V : Tables2} (x : GXArgs V) (t : MachineData) :
    LSCells x t (LS.ofArgs x) = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ x.L.cells ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* x.ws)) ∗ LxTCells t.regs.r14.toBitVec x.lxb x.tws) := rfl

/-! ## The stack below the entry's stack pointer -/

theorem stack_acc [XHost] {lo r : BitVec 64} (hsa : StackArea lo r) (h56 : lo.toNat + 56 ≤ r.toNat) (k : Nat)
    (hk : k ≤ 56) : WrOK (r - BitVec.ofNat 64 k) 8 ∧ RdOK (r - BitVec.ofNat 64 k) 8 := by
  have hS := StackArea.guard hsa (slack := 56) h56
  have e : r - BitVec.ofNat 64 56 + BitVec.ofNat 64 (56 - k) = r - BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    have := r.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have h1 := hS.2.sub (56 - k) 8 (by lia)
  have h2 := hS.1.sub (56 - k) 8 (by lia)
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The memory after the pushes, in the arm regions' form -/

/-- The store's cells besides the arena (`StoreCells2` = the arena's units ∗ these). -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

theorem storeCells_eq (B S : BitVec 64) (img : StoreImg2) :
    StoreCells2 B S img = (X86WP.Heap.pointsToWords32 B img.us) ∗ StoreRest S img := rfl

/-- The ghost state's cells besides the arena. -/
def LSRest {V : Tables2} (x : GXArgs V) (S : BitVec 64) (ls : LS V) : SepProp :=
  StoreRest S ls.img ∗ V.cells S ls.vi ∗ x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S x.gen x.wbase x.ws ∗
    LxTCells S x.lxb ls.lxws

/-- The memory at an arm's cut with the stack pointer `r` (= the entry's `- 56`), the arena base `B`, the state
block `S`. -/
def MemA {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r B S : BitVec 64) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R

theorem mem7_eq {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ lxOff x (keyOf t)) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
        ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us) ∗ StoreRest t.regs.r14.toBitVec ls.img) ∗
        V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R := rfl

/-- The frame's addresses from the arm's stack pointer. -/
theorem fr_addr {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 56) :
    t = r + 56#64 ∧ t - 8#64 = r + 48#64 ∧ t - 16#64 = r + 40#64 ∧ t - 24#64 = r + 32#64 ∧
      t - 32#64 = r + 24#64 ∧ t - 40#64 = r + 16#64 ∧ t - 48#64 = r + 8#64 ∧ t - 56#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem mem7_memA {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    Mem7 x R ra t ls w0 w1 w2 w3 ⊢ MemA x R ra t r B S ls w0 w1 w2 w3 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  rw [mem7_eq, e1, e2, e3, e4, e5, e6, e7, e0, ← hB, ← hS]
  show _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R
  xent

theorem memA_mem7 {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    MemA x R ra t r B S ls w0 w1 w2 w3 ⊢ Mem7 x R ra t ls w0 w1 w2 w3 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  rw [mem7_eq, e1, e2, e3, e4, e5, e6, e7, e0, ← hB, ← hS]
  show _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R ⊢ _
  xent

theorem ofArgs_img {V : Tables2} (x : GXArgs V) : (LS.ofArgs x).img = x.img := rfl

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- A load of at most 4 bytes at unit `j` of the arena, from `MemA`. -/
theorem memA_rd {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (j : Nat) (w : Width) (hj : j < ls.img.us.length) (hw : w.bytes ≤ 4)
    {addr : BitVec 64} (haddr : addr = B + BitVec.ofNat 64 (4 * j)) {v : w.type}
    (hv : (ls.img.us.getD j 0#32).setWidth w.bits = v) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr w v := by
  subst haddr hv
  refine MemRd.of_pts32_low (F := ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗
    ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗ ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
    ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0) ∗ StackCells x.lo r ∗
    ((X86WP.Heap.pointsToWords32 B (ls.img.us.take j)) ∗
      (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * j) + 4#64) (ls.img.us.drop (j + 1)))) ∗
    LSRest x S ls ∗ R) ?_ hw
  unfold MemA
  rw [WordList.words32_cell B _ j hj]
  xent

/-- The text's scaled index with no displacement (scale 4: a handle counts 4-byte units). -/
theorem ix_addr0 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  lia

theorem pushed_def {V : Tables2} (x : GXArgs V) (t : MachineData) (w0 w1 w2 w3 : BitVec 64) :
    Pushed x t w0 w1 w2 w3 = Frame7 t (keyOf t) (lxOff x (keyOf t)) t.regs.r13.toBitVec w3 w2 w1 w0 := rfl

theorem mem7_def {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗ (LSCells x t ls ∗ R) := rfl

/-- The tag byte of unit `j` (the low byte of the header unit). -/
theorem tag8_unit (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  have := (us.getD j 0).isLt
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  lia

/-- What the dispatch needs of a node: its children lie below it. -/
def KidsLt (h : Nat) : NodeE → Prop
  | .app f a => f < h ∧ a < h
  | .lam ty b => ty < h ∧ b < h
  | .forallE ty b => ty < h ∧ b < h
  | .letE ty v b => ty < h ∧ v < h ∧ b < h
  | .fvar _ ty => ty < h
  | .proj _ _ e => e < h
  | _ => True

theorem view_kids {st : Store} {h : Handle} {E : ConLeche.Expr} (hd : st.decodeE h = some E) :
    ∃ v, st.viewE? h = some v ∧ KidsLt h v := by
  cases E with
  | bvar i => exact ⟨_, ConLecheX86.Link.decodeE_bvar_inv hd, trivial⟩
  | fvar idx ety =>
    obtain ⟨_, ty, -, hv, hl, -⟩ := ConLecheX86.Link.decodeE_fvar_inv hd; exact ⟨_, hv, hl⟩
  | sort u => obtain ⟨uh, hv, -⟩ := ConLecheX86.Link.decodeE_sort_inv hd; exact ⟨_, hv, trivial⟩
  | const n us => obtain ⟨nh, ush, hv, -⟩ := ConLecheX86.Link.decodeE_const_inv hd; exact ⟨_, hv, trivial⟩
  | app ef ea =>
    obtain ⟨f, a, hv, hf, ha, -⟩ := ConLecheX86.Link.decodeE_app_inv hd; exact ⟨_, hv, hf, ha⟩
  | lam et eb =>
    obtain ⟨ty, b, hv, h1, h2, -⟩ := ConLecheX86.Link.decodeE_lam_inv hd; exact ⟨_, hv, h1, h2⟩
  | forallE et eb =>
    obtain ⟨ty, b, hv, h1, h2, -⟩ := ConLecheX86.Link.decodeE_forallE_inv hd; exact ⟨_, hv, h1, h2⟩
  | letE et ev eb =>
    obtain ⟨ty, v, b, hv, h1, h2, h3, -⟩ := ConLecheX86.Link.decodeE_letE_inv hd; exact ⟨_, hv, h1, h2, h3⟩
  | lit l =>
    cases l with
    | natVal n => exact ⟨_, ConLecheX86.Link.decodeE_natLit_inv hd, trivial⟩
    | strVal z => obtain ⟨sh, hv, -⟩ := ConLecheX86.Link.decodeE_strLit_inv hd; exact ⟨_, hv, trivial⟩
    | byteArrayVal z => obtain ⟨sh, hv, -⟩ := ConLecheX86.Link.decodeE_byteLit_inv hd; exact ⟨_, hv, trivial⟩
  | proj n i e =>
    obtain ⟨nh, eh, hv, -, h2, -⟩ := ConLecheX86.Link.decodeE_proj_inv hd; exact ⟨_, hv, h2⟩

theorem idx_rdi {s t : MachineData} (hrdi : s.regs.rdi = t.regs.rdi) (h32 : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
  rw [hrdi, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; lia

theorem memA_rd_r13 {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S addr : BitVec 64} (haddr : addr = r + 32#64) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 t.regs.r13.toBitVec := by
  rw [haddr]
  refine MemRd.of_pts64 (F := ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗
    ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R) ?_
  unfold MemA; xent

theorem memA_rd_ret {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S addr : BitVec 64} (haddr : addr = r + 56#64) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 ra.toBitVec := by
  rw [haddr]
  refine MemRd.of_pts64 (F := ((r + 48#64) ↦₆₄ keyOf t) ∗
    ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗ ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
    ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R) ?_
  unfold MemA; xent

/-- The seven frame words are owned regions of 8 bytes. -/
theorem frame7_region (r a1 a2 a3 w3 w2 w1 w0 : BitVec 64) :
    (((r - 8#64) ↦₆₄ a1) ∗ ((r - 16#64) ↦₆₄ a2) ∗ ((r - 24#64) ↦₆₄ a3) ∗ ((r - 32#64) ↦₆₄ w3) ∗
      ((r - 40#64) ↦₆₄ w2) ∗ ((r - 48#64) ↦₆₄ w1) ∗ ((r - 56#64) ↦₆₄ w0)) ⊢
    (memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 40#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8) :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (pointsTo64_memRegion _ _))))))

/-- **The memory at the leaf return**: the frame given back to the stack area, the entry's memory (LX's cells
unchanged). -/
theorem memA_ret {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec)
    (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat) :
    MemA x R ra t r B S (LS.ofArgs x) w0 w1 w2 w3 ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((LxTCells t.regs.r14.toBitVec x.lxb x.tws ∗
        LPMem x.toLPArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec x.img x.vi x.gen x.ws) ∗ R) := by
  refine entails_trans (memA_mem7 hr hB hS) ?_
  rw [mem7_def, pushed_def, frame7_eq]
  refine entails_trans (sepConj_mono_right (sepConj_mono_left (frame7_region _ _ _ _ _ _ _ _))) ?_
  have e1 : t.regs.rsp.toBitVec - 56#64 + 8#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 48#64 + 8#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 + 8#64 = t.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : t.regs.rsp.toBitVec - 16#64 + 8#64 = t.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [lpMem_eq, stackCells_below (n := 56) h56, split8 e1 (k := 48) rfl (by decide),
    split8 e2 (k := 40) rfl (by decide), split8 e3 (k := 32) rfl (by decide), split8 e4 (k := 24) rfl (by decide),
    split8 e5 (k := 16) rfl (by decide), split8 e6 (k := 8) rfl (by decide), lscells_ofArgs]
  xent

theorem tag_of_eq {c : BitVec 8} {n : Nat} (_hn : n < 256) (h : BitVec.setWidth 32 c = BitVec.ofNat 32 n) :
    c.toNat = n := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at h1
  have := c.isLt
  lia

theorem tag_of_ne {c : BitVec 8} {n : Nat} (_hn : n < 256)
    (h : (BitVec.setWidth 32 c == BitVec.ofNat 32 n) = false) : c.toNat ≠ n := by
  intro hc
  have e : BitVec.setWidth 32 c = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    have := c.isLt
    lia
  simp [e] at h

theorem limCell (S lim : BitVec 64) : LimitCell S lim = ((S + 56#64) ↦₆₄ lim) := rfl

theorem walkCells (S : BitVec 64) (g : BitVec 32) (wb : BitVec 64) (ws : List (BitVec 64)) :
    WalkCells S g wb ws = (((S + 532#64) ↦₃₂ g) ∗ ((S + 928#64) ↦₆₄ wb) ∗ (wb ↦₆₄* ws)) := rfl

/-- The frame's four other words opened out of the stack area. -/
theorem mem3_open {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V} {m : Mem 64}
    (h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat) (hm : m ⊨ Mem3 x R ra t ls) : ∃ w3 w2 w1 w0, m ⊨ Mem7 x R ra t ls w0 w1 w2 w3 := by
  have hl := t.regs.rsp.toBitVec.isLt
  have e1 : t.regs.rsp.toBitVec - 56#64 + 8#64 = t.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 48#64 + 8#64 = t.regs.rsp.toBitVec - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e0 : t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 32 = t.regs.rsp.toBitVec - 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ConLecheX86.Hand.Prove.F5c.ILPX.App3.mem3_eq', stackCells_below (n := 32) (r := t.regs.rsp.toBitVec - 24#64) (by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia), e0,
    split8 e1 (k := 24) rfl (by decide), split8 e2 (k := 16) rfl (by decide), split8 e3 (k := 8) rfl (by decide)] at hm
  simp only [memRegion_eight, sepConj_sepExists, sepExists_sepConj] at hm
  obtain ⟨w3, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨w2, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨w1, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  obtain ⟨w0, hm⟩ := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.sat_ex hm
  refine ⟨w3, w2, w1, w0, ?_⟩
  unfold Mem7 Pushed LSCells
  rw [frame7_eq]
  unfold Pushed3 at hm
  xsep hm

theorem split24 (r : BitVec 64) : memRegion (r - BitVec.ofNat 64 24) 24 = memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  rw [show (24 : Nat) = 8 + 16 from rfl, memRegion_split _ 8 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, memRegion_split _ 8 8 (by decide)]
  rw [show r - BitVec.ofNat 64 (8 + (8 + 8)) + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The function of an application at `w9`: unit 1. -/
theorem rdFn {P F : SepProp} {B w9 : BitVec 64} {us : List (BitVec 32)} {j : Nat} {v : BitVec 32}
    (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hw : w9.toNat = j) (hj : j + 1 < us.length)
    (hj4 : 4 * j + 4 < 2 ^ 64) (hv : us.getD (j + 1) 0#32 = v) :
    X86WP.MemRd (SepProp.Satisfies P) (B + w9 * 4#64 + 4#64) .W32 v := by
  have hB := B.isLt
  have hea : (B + w9 * 4#64 + 4#64 - B).toNat = 4 * (j + 1) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw]
    lia
  have e4 : 4 * (j + 1) / 4 = j + 1 := by lia
  have hr := X86WP.Heap.MemRd.of_words32_in h hea (by lia) (by rw [e4]; exact hj)
  rw [e4, hv] at hr
  exact hr

/-- A region's memory at hand: another assertion that the memory has. -/
theorem wpS_pick [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {M : DataMem → Prop}
    (h : ∀ m, M m → ∃ M' : DataMem → Prop, M' m ∧ wpS p Q E s M') : wpS p Q E s M := fun m hm => by
  obtain ⟨M', h1, h2⟩ := h m hm; exact h2 m h1

end ConLecheX86.Hand.Prove.F5c.ILPX.Miss

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Hand.Prove.F5c.ILPX.Miss
open ConLecheX86.Prove.F5c.ILPGo.Const (drop_of)
open_if_ns ConLecheX86.F2.Prove.F5c

variable [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The region of the entry**: the stack guard, the pushes (`rdx` = the key word, `rcx` = the slot's offset, `r13`), the node's tag byte: another node than an
application goes on at `notapp`; of an application the first child is asked. -/
theorem r_entry {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N) (x : GXArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hfa, hrdx, hrcx, hmiss⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hpx, -, hsh, hdec0, -, -, -, -, hrdi32, hdec, hlp, hfit⟩, hN⟩,
    ⟨⟨hacc, hvacc, hlacc, hwA, hsa⟩, hlxacc⟩, hal⟩ := id hfa
  have hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hst]
  have hrbx : s.regs.rbx = t.regs.rbx := by rw [hst]
  have hrbp : s.regs.rbp = t.regs.rbp := by rw [hst]
  have hr12 : s.regs.r12 = t.regs.r12 := by rw [hst]
  have h14 : s.regs.r14 = t.regs.r14 := by rw [hst]
  have h15 : s.regs.r15 = t.regs.r15 := by rw [hst]
  have hdf : s.df = false := by rw [hst]; exact hdf0
  have hkept : Kept t s := Kept.intro
  have hrdi : s.regs.rdi = t.regs.rdi := by rw [hst]
  have hr13 : s.regs.r13 = t.regs.r13 := by rw [hst]
  have hrdx : s.regs.rdx.toBitVec = keyOf t := by rw [hst]; exact hrdx
  have hrcx : s.regs.rcx.toBitVec = lxOff x (keyOf t) := by rw [hst]; exact hrcx
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  rw [goCbX_pre, lpMem_eq, ← h14, ← h15, ← hsp]
  xstep 3
  ·
    xend
    exact go_exh GiveUp.exhausted h14 h15 hdf hkept (drop_of (by xent) hm)
  have hlim : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    have hg := ConLecheX86.F2.Prove.F5c.ILPGo.Entry.ult_eq (by assumption : s.regs.rsp.toBitVec.ult x.lim = false)
    simp only [decide_eq_false_iff_not, Nat.not_lt] at hg
    rw [← hsp]; exact hg
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by
    have := hfit.1; rw [cStackSlack_def] at this; rw [hsp]; lia
  obtain ⟨hrs, hws⟩ := StackArea.guard hsa (slack := 24) (by rw [← hsp]; exact h24)
  rw [← hsp] at hrs hws
  obtain ⟨E, hE⟩ := hdec
  obtain ⟨v, hv, hkids⟩ := view_kids hE
  obtain ⟨⟨res, hhdr⟩, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpx.1 hv
  have hwp := Node.units_pos (.e v)
  have hspan' : hOf t + (Node.e v).units ≤ x.img.us.length := hspan
  have hh' : hOf t < 2 ^ 32 := hh32
  have htag : (BitVec.setWidth 8 (x.img.us.getD (hOf t) 0#32)).toNat = tagOf (.e v) := by
    rw [tag8_unit]; exact hhdr.tag
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := by rw [h15]; exact hacc.arena
  have hrb := hB
  have hBl := s.regs.r15.toBitVec.isLt
  have hw9 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t := idx_rdi hrdi hrdi32
  have hdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)) = t.regs.rdi.toBitVec := by apply BitVec.eq_of_toNat_eq; exact hw9
  have hOK0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpx hsh hdec0 hvacc
  have hr24 : s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by rw [hsp]
  have hmem3 : ∀ m : DataMem, SepProp.Satisfies (((s.regs.rsp.toBitVec - 24#64 + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64 + 16#64) ↦₆₄ keyOf t) ∗
      ((s.regs.rsp.toBitVec - 24#64 + 8#64) ↦₆₄ lxOff x (keyOf t)) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ StackCells x.lo (s.regs.rsp.toBitVec - 24#64) ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ x.L.cells ∗
        LimitCell s.regs.r14.toBitVec x.lim ∗ WalkCells s.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells s.regs.r14.toBitVec x.lxb x.tws) ∗ R)) m →
      SepProp.Satisfies (Mem3 x R ra t (LS.ofArgs x)) m := fun m hm => by rw [ConLecheX86.Hand.Prove.F5c.ILPX.App3.mem3_fr hr24, ← h15, ← h14]; exact hm
  have q0 : s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q1 : s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have q2 : s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [q0, q1, q2] at hmem3
  rw [stackCells_below (n := 24) h24, split24, storeCells_eq]
  xstep 4
  rw [hdi]
  have hw9' : t.regs.rdi.toBitVec.toNat = hOf t := rfl
  have heaT : (s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 - s.regs.r15.toBitVec).toNat = 4 * hOf t := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9']; lia
  have hokT : RdOK (s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64) 1 := hrb.within (by rw [heaT]; lia)
  refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64) (w := .W8) (v := BitVec.setWidth 8 (x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32))
    (ConLecheX86.F2.Prove.F5c.ILPTop.rdTagU (F := ?_) (by xent) hw9' (by lia) (by lia)) (fun hrdT => ?_)
  xstep 2
  all_goals clear hrdT hokT heaT
  ·
    rename_i hb
    refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) .notapp rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
    case pre =>
      refine ⟨⟨hr24, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hfa, hlim⟩, rfl, hmiss, fun f a ha => ?_⟩
      rw [hv] at ha; cases ha
      exact (beq_eq_false_iff_ne.mp hb) (BitVec.eq_of_toNat_eq (by show (BitVec.setWidth 8 (x.img.us.getD (hOf t) 0#32)).toNat = _; rw [htag]; rfl))
    case mem => refine hmem3 m ?_; rw [hrdx, hrcx, hr13] at hm; rw [storeCells_eq, limCell, walkCells]; xsep hm
    case meas => show 2 ^ 72 < 2 ^ 73; decide
  ·
    rename_i hb
    have ht : tagOf (.e v) = 5 := by
      rw [← htag]; show (BitVec.setWidth 8 (x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32)).toNat = 5; rw [hb]; rfl
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    have hu3 : hOf t + 3 ≤ x.img.us.length := hspan
    have hfld' : x.img.us.getD (hOf t + 1) 0#32 = BitVec.ofNat 32 f ∧
        x.img.us.getD (hOf t + 2) 0#32 = BitVec.ofNat 32 a := hfld
    have hfh : f < hOf t := hkids.1
    have hah : a < hOf t := hkids.2
    have hf32 : f < 2 ^ 32 := Nat.lt_trans hfh hh32
    obtain ⟨kf, -⟩ := ConLecheX86.Prove.Walk.kids_app hpx.1.wf hv
    have hfl := (ConLecheX86.Prove.Store.kid_facts2 hpx.1 kf).2.1
    have hbt : @LT.lt Nat _ t.regs.rdi.toBitVec.toNat (2 ^ 32) := hh32
    have heaF : (s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 4#64 - s.regs.r15.toBitVec).toNat = 4 * hOf t + 4 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hw9']; lia
    have hokF : RdOK (s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 4#64) 4 := hrb.within (by rw [heaF]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r15.toBitVec + t.regs.rdi.toBitVec * 4#64 + 4#64) (w := .W32) (v := BitVec.ofNat 32 f)
      (rdFn (F := ?_) (by xent) hw9' (by lia) (by lia) hfld'.1) (fun hrdF => ?_)
    xstep 2
    clear hrdF hokF heaF
    rw [ConLecheX86.F2.Prove.F5c.ILPTop.setW64 hf32]
    have hwf : (BitVec.ofNat 64 f).toNat = f := ConLecheX86.Prove.F5c.ILPGo.Const.ofNat_toNat_of_lt hf32
    have hf32' : @LT.lt Nat _ f (2 ^ 32) := hf32
    have heaG : (s.regs.r15.toBitVec + BitVec.ofNat 64 f * 4#64 - s.regs.r15.toBitVec).toNat = 4 * f := by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, hwf, BitVec.toNat_ofNat]; lia
    have hokG : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 f * 4#64) 4 := hrb.within (by rw [heaG]; lia)
    refine ConLecheX86.Prove.F5c.ILPGo.Const.wpS_rd_intro (a := s.regs.r15.toBitVec + BitVec.ofNat 64 f * 4#64) (w := .W32) (v := x.img.us.getD f 0#32)
      (ConLecheX86.Hand.Prove.F5c.ILPX.Loop.rdHdr (F := ?_) (by xent) hwf (by lia) (by lia)) (fun hrdG => ?_)
    xstep 2
    all_goals clear hrdG hokG heaG
    ·
      rename_i hz
      have hcut : x.st.hasLP f = false := (ConLecheX86.Hand.Prove.F5c.ILPX.App.lp_iff hpx.1 kf).1 hz
      refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.appF f a (LS.ofArgs x)) rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre =>
        refine ⟨⟨hr24, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hfa, hlim⟩, rfl, hmiss, hv, hfh, hah, ?_, ?_, hOK0, ?_⟩
        · show enterM x f (LS.msX x (LS.ofArgs x)) = some ((BitVec.ofNat 64 f).toNat, LS.msX x (LS.ofArgs x))
          rw [hwf]; exact gx_enter_cut (s := LS.msX x (LS.ofArgs x)) hcut
        · show (BitVec.ofNat 64 f).toNat < 2 ^ 32
          rw [hwf]; exact hf32
        · show (x.st.decodeE (BitVec.ofNat 64 f).toNat).isSome
          rw [hwf]; exact kf
      case mem => refine hmem3 m ?_; rw [hrdx, hrcx, hr13] at hm; rw [storeCells_eq, limCell, walkCells]; xsep hm
      case meas => show 25 < 2 ^ 73; decide
    ·
      rename_i hz
      have hne : ¬ (x.img.us.getD f 0#32 &&& 512#32 = 0#32) := by
        intro h; rw [h] at hz; exact absurd hz (by decide)
      have hlpf : x.st.hasLP f = true := by
        cases hb : x.st.hasLP f
        · exact absurd ((ConLecheX86.Hand.Prove.F5c.ILPX.App.lp_iff hpx.1 kf).2 hb) hne
        · rfl
      refine ConLecheX86.Hand.Prove.F5c.ILPX.App3.go_call3 (ls := LS.ofArgs x) H X86WP.tgt_label ⟨hr24, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hfa, hlim⟩ hOK0 hwf hf32 kf hlpf
        (entails_trans ?_ (Entails.of_eq (by rw [ConLecheX86.Hand.Prove.F5c.ILPX.App3.mem3_fr hr24, ← h15, ← h14, q0, q1, q2]))) ?_
      · rw [hrdx, hrcx, hr13]; show _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ x.L.cells ∗ LimitCell s.regs.r14.toBitVec x.lim ∗ WalkCells s.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells s.regs.r14.toBitVec x.lxb x.tws) ∗ _); rw [storeCells_eq, limCell, walkCells]; xent
      intro s' ls' hch _
      xrun hk
      refine X86WP.Loop.exit_cut (C := cuts V N x R ra t) (.appF f a ls') rfl (fun m hm => ⟨?pre, ?mem, ?meas⟩)
      case pre => exact ⟨⟨hr24, hrbx, hrbp, hr12, h14, h15, rfl, hkept, hfa, hlim⟩, rfl, hmiss, hv, hfh, hah, hch⟩
      case mem => exact hm
      case meas => show 25 < 2 ^ 73; decide

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The region of `notapp`**: the frame lowered by the four words; the dispatch to the arms' cuts with the node's view and its children below it;
any other tag (bvar, natLit, strLit) is its own answer, returned with LX unchanged. -/
theorem r_notapp {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N) (x : GXArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) .notapp := by
  xenter hk
  obtain ⟨⟨hsp, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hfa, hlim⟩, h13r, hmiss, hnapp⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hpx, -, hsh, hdec0, -, -, -, -, hrdi32, hdec, hlp, hfit⟩, hN⟩,
    ⟨⟨hacc, hvacc, hlacc, hwA, hsa⟩, hlxacc⟩, hal⟩ := id hfa
  have h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; rw [cStackSlack_def] at this; lia
  have k24 := (stack_acc hsa h56 24 (by lia)).2
  have k0 := (stack_acc hsa h56 0 (by lia)).2
  have e24 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [← hsp] at k24
  rw [BitVec.sub_zero, e24] at k0
  obtain ⟨E, hE⟩ := hdec
  obtain ⟨v, hv, hkids⟩ := view_kids hE
  obtain ⟨⟨res, hhdr⟩, -, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpx.1 hv
  have hwp := Node.units_pos (.e v)
  have hspan' : hOf t + (Node.e v).units ≤ x.img.us.length := hspan
  have htag : (BitVec.setWidth 8 (x.img.us.getD (hOf t) 0#32)).toNat = tagOf (.e v) := by
    rw [tag8_unit]; exact hhdr.tag
  refine wpS_pick (fun m hm => ?_)
  obtain ⟨w3, w2, w1, w0, hm2⟩ := mem3_open h56 hm
  refine ⟨_, hm2, ?_⟩
  have hr13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13r]
  have r0 := memA_rd (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1) (w2 := w2)
    (w3 := w3) (r := s.regs.rsp.toBitVec - 32#64) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) (hOf t)
    .W8 (by rw [ofArgs_img]; lia) (by decide)
    (addr := s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64)
    (by rw [ix_addr0 _ _ _ hr13']) (v := (x.img.us.getD (hOf t) 0#32).setWidth 8) rfl
  have a0 : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64) 1 := by
    rw [ix_addr0 _ _ _ hr13', h15]
    exact hacc.2.1.sub (4 * hOf t) 1 (by lia)
  have hr56 : s.regs.rsp.toBitVec - 32#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 56 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hrsr : s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hB := congrArg UInt64.toBitVec h15
  have hS := congrArg UInt64.toBitVec h14
  refine wpS_ent (mem7_memA hr56 hB hS) ?_
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨hok, hvok, hLok, hlen, hwb, hsl⟩ := id hpx
  have rA := memA_rd_r13 (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1)
    (w2 := w2) (w3 := w3) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec) (r := s.regs.rsp.toBitVec - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have rR := memA_rd_ret (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1)
    (w2 := w2) (w3 := w3) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec + 24#64) (r := s.regs.rsp.toBitVec - 32#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  ·
    rename_i hz
    have ht : tagOf (.e v) = 4 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨n, vs, rfl⟩ : ∃ n vs, v = .const n vs := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.const n vs w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact hv
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | exact h13r
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i hz
    have ht : tagOf (.e v) = 3 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by
      cases v <;> first | exact ⟨_, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.sort u w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact hv
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | exact h13r
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i hz
    have ht : tagOf (.e v) = 7 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .forallE ty b := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.bin ty b w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨.inr hv, hkids.1, hkids.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | exact h13r
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i hz
    have ht : tagOf (.e v) = 6 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨ty, b, rfl⟩ : ∃ ty b, v = .lam ty b := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.bin ty b w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨.inl hv, hkids.1, hkids.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | exact h13r
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i hz
    have ht : tagOf (.e v) = 2 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨idx, ty, rfl⟩ : ∃ idx ty, v = .fvar idx ty := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.fvar idx ty w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | exact h13r
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i hz
    have ht : tagOf (.e v) = 8 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨ty, vv, b, rfl⟩ : ∃ ty vv b, v = .letE ty vv b := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.lett ty vv b w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids.1, hkids.2.1, hkids.2.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | exact h13r
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i hz
    have ht : tagOf (.e v) = 11 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by
      cases v <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.proj sn i e w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | exact h13r
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i n4 n3 n7 n6 n2 n8 n11
    have hleaf : goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (hOf t, LS.msX x (LS.ofArgs x)) := by
      have m4 : tagOf (.e v) ≠ 4 := fun h => tag_of_ne (by decide) n4 (htag.trans h)
      have m3 : tagOf (.e v) ≠ 3 := fun h => tag_of_ne (by decide) n3 (htag.trans h)
      have m7 : tagOf (.e v) ≠ 7 := fun h => tag_of_ne (by decide) n7 (htag.trans h)
      have m6 : tagOf (.e v) ≠ 6 := fun h => tag_of_ne (by decide) n6 (htag.trans h)
      have m2 : tagOf (.e v) ≠ 2 := fun h => tag_of_ne (by decide) n2 (htag.trans h)
      have m8 : tagOf (.e v) ≠ 8 := fun h => tag_of_ne (by decide) n8 (htag.trans h)
      have m11 : tagOf (.e v) ≠ 11 := fun h => tag_of_ne (by decide) n11 (htag.trans h)
      cases v
      case bvar i => exact gx_bvar hmiss hv
      case natLit n => exact gx_lit hmiss hv (.inl ⟨_, rfl⟩)
      case strLit z => exact gx_lit hmiss hv (.inr ⟨_, rfl⟩)
      all_goals first | exact absurd hv (hnapp _ _) | exact absurd rfl m4 | exact absurd rfl m3 | exact absurd rfl m7 |
        exact absurd rfl m6 | exact absurd rfl m2 | exact absurd rfl m8 | exact absurd rfl m11
    xend
    refine go_ret x.st x.img x.vi x.tws ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      ⟨?hres, hok, hvok, hvacc, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hsh, hdec0⟩ ?hm
    case hm => exact SepProp.Satisfies.mono (memA_ret hr56 hB hS h56) hm
    case hres =>
      try xnormt
      rw [show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = hOf t by have hb : @LT.lt Nat _ (hOf t) (2 ^ 32) := hh32; simp only [BitVec.toNat_setWidth, hr13']; lia]; exact hleaf
    all_goals (try xnormt)
    all_goals first | assumption | (rw [hsp]) | rfl

end ConLecheX86.Hand.Prove.F5c.ILPX

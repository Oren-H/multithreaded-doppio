import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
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

theorem cStackSlack_def : cStackSlack = 1048576 := rfl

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
    omega
  have h1 := hS.2.sub (56 - k) 8 (by omega)
  have h2 := hS.1.sub (56 - k) 8 (by omega)
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The memory after the pushes, in the arm regions' form -/

/-- The store's cells besides the arena (`StoreCells2` = the arena's units ∗ these). -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

/-- The ghost state's cells besides the arena. -/
def LSRest {V : Tables2} (x : GXArgs V) (S : BitVec 64) (ls : LS V) : SepProp :=
  StoreRest S ls.img ∗ V.cells S ls.vi ∗ x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S x.gen x.wbase x.ws ∗
    LxTCells S x.lxb ls.lxws

/-- The memory at an arm's cut with the stack pointer `r` (= the entry's `- 56`), the arena base `B`, the state
block `S`. -/
def MemA {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r B S : BitVec 64) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R

theorem mem7_eq {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ lxAddr x (keyOf t)) ∗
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
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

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
    ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗ ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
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
  omega

theorem pushed_def {V : Tables2} (x : GXArgs V) (t : MachineData) (w0 w1 w2 w3 : BitVec 64) :
    Pushed x t w0 w1 w2 w3 = Frame7 t (keyOf t) (lxAddr x (keyOf t)) t.regs.r13.toBitVec w3 w2 w1 w0 := rfl

theorem mem7_def {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗ (LSCells x t ls ∗ R) := rfl

/-- **The memory after the pushes** (`rdx` = the key word, `rcx` = the slot's address, `r13` pushed, `rsp` lowered
by 56) in the arm regions' form `MemA`. -/
theorem pushed_memA {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData}
    {r vd vc v13 w0 w1 w2 w3 B S : BitVec 64} (hd : vd = keyOf t) (hc : vc = lxAddr x (keyOf t))
    (h13 : v13 = t.regs.r13.toBitVec) (hr : r = t.regs.rsp.toBitVec) (hB : B = t.regs.r15.toBitVec)
    (hS : S = t.regs.r14.toBitVec) :
    ((r - 24#64) ↦₆₄ v13 ∗ (r - 16#64) ↦₆₄ vc ∗ (r - 8#64) ↦₆₄ vd ∗ r ↦₆₄ ra.toBitVec ∗
      ((r - 32#64) ↦₆₄ w3 ∗ (r - 40#64) ↦₆₄ w2 ∗ (r - 48#64) ↦₆₄ w1 ∗ (r - 56#64) ↦₆₄ w0) ∗
        StackCells x.lo (r - 56#64) ∗
          (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
            x.L.cells ∗ (t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗ ((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen ∗
              (t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase ∗ x.wbase ↦₆₄* x.ws) ∗
              LxTCells t.regs.r14.toBitVec x.lxb x.tws) ∗ R) ⊢
      MemA x R ra t (r - 56#64) B S (LS.ofArgs x) w0 w1 w2 w3 := by
  refine entails_trans ?_ (mem7_memA (by rw [hr]) hB hS)
  subst hd hc h13 hr
  rw [mem7_def, pushed_def, frame7_eq, lscells_ofArgs]
  xent

/-- The tag byte of unit `j` (the low byte of the header unit). -/
theorem tag8_unit (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 8 (us.getD j 0#32)).toNat = ConLecheX86.Prove.Store.fld (hdrAt us j) 0 8 := by
  rw [show (0#32 : BitVec 32) = 0 from rfl]
  have := (us.getD j 0).isLt
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one]
  omega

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
    obtain ⟨ty, hv, hl, -⟩ := ConLecheX86.Link.decodeE_fvar_inv hd; exact ⟨_, hv, hl⟩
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
  rw [hrdi, BitVec.toNat_setWidth, BitVec.toNat_setWidth]; omega

theorem memA_rd_r13 {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S addr : BitVec 64} (haddr : addr = r + 32#64) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 t.regs.r13.toBitVec := by
  rw [haddr]
  refine MemRd.of_pts64 (F := ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗
    ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ (X86WP.Heap.pointsToWords32 B ls.img.us) ∗ LSRest x S ls ∗ R) ?_
  unfold MemA; xent

theorem memA_rd_ret {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S addr : BitVec 64} (haddr : addr = r + 56#64) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 ra.toBitVec := by
  rw [haddr]
  refine MemRd.of_pts64 (F := ((r + 48#64) ↦₆₄ keyOf t) ∗
    ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗ ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗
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
  have e1 : t.regs.rsp.toBitVec - 56#64 + 8#64 = t.regs.rsp.toBitVec - 48#64 := by bv_omega
  have e2 : t.regs.rsp.toBitVec - 48#64 + 8#64 = t.regs.rsp.toBitVec - 40#64 := by bv_omega
  have e3 : t.regs.rsp.toBitVec - 40#64 + 8#64 = t.regs.rsp.toBitVec - 32#64 := by bv_omega
  have e4 : t.regs.rsp.toBitVec - 32#64 + 8#64 = t.regs.rsp.toBitVec - 24#64 := by bv_omega
  have e5 : t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 := by bv_omega
  have e6 : t.regs.rsp.toBitVec - 16#64 + 8#64 = t.regs.rsp.toBitVec - 8#64 := by bv_omega
  rw [lpMem_eq, stackCells_below (n := 56) h56, split8 e1 (k := 48) rfl (by decide),
    split8 e2 (k := 40) rfl (by decide), split8 e3 (k := 32) rfl (by decide), split8 e4 (k := 24) rfl (by decide),
    split8 e5 (k := 16) rfl (by decide), split8 e6 (k := 8) rfl (by decide), lscells_ofArgs]
  xent

theorem tag_of_eq {c : BitVec 8} {n : Nat} (_hn : n < 256) (h : BitVec.setWidth 32 c = BitVec.ofNat 32 n) :
    c.toNat = n := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow] at h1
  have := c.isLt
  omega

theorem tag_of_ne {c : BitVec 8} {n : Nat} (_hn : n < 256)
    (h : (BitVec.setWidth 32 c == BitVec.ofNat 32 n) = false) : c.toNat ≠ n := by
  intro hc
  have e : BitVec.setWidth 32 c = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
    have := c.isLt
    omega
  simp [e] at h

end ConLecheX86.Hand.Prove.F5c.ILPX.Miss

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c ConLecheX86.Prove.F5c.ILPGo

open ConLecheX86.Hand.Prove.F5c.ILPX.Miss
open_if_ns ConLecheX86.F2.Prove.F5c

variable [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The region of `miss`**: the pushes (`rdx` = the key word, `rcx` = the slot's address, `r13`), the frame
lowered by 56, the node's tag byte; the dispatch to the arms' cuts with the node's view and its children below it;
any other tag (bvar, natLit, strLit) is its own answer, returned with LX unchanged. -/
theorem r_miss {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N) (x : GXArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) (a1 a2 a3 w3 w2 w1 w0 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.miss a1 a2 a3 w3 w2 w1 w0) := by
  xenter hk
  obtain ⟨hF, hrdi, hrdx, hrcx, hr13, hmiss⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, hrbx, hrbp, hr12, h14, h15, hdf, hkept, hfa, hlim⟩ := hF
  obtain ⟨hdf0, ⟨⟨hpx, -, hsh, hdec0, -, -, -, -, hrdi32, hdec, hlp, hfit⟩, hN⟩,
    ⟨⟨hacc, hvacc, hlacc, hwA, hsa⟩, hlxacc⟩, hal⟩ := id hfa
  rw [BitVec.sub_zero] at hsp
  have h56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hfit.1; rw [cStackSlack_def] at this; omega
  have k8 := stack_acc hsa h56 8 (by omega)
  have k16 := stack_acc hsa h56 16 (by omega)
  have k24 := stack_acc hsa h56 24 (by omega)
  have k0 := stack_acc hsa h56 0 (by omega)
  rw [BitVec.sub_zero, ← hsp] at k0
  rw [← hsp] at k8 k16 k24
  obtain ⟨k8w, k8r⟩ := k8
  obtain ⟨k16w, k16r⟩ := k16
  obtain ⟨k24w, k24r⟩ := k24
  obtain ⟨k0w, k0r⟩ := k0
  obtain ⟨E, hE⟩ := hdec
  obtain ⟨v, hv, hkids⟩ := view_kids hE
  obtain ⟨⟨res, hhdr⟩, -, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpx.1 hv
  have hwp := Node.units_pos (.e v)
  have hspan' : hOf t + (Node.e v).units ≤ x.img.us.length := hspan
  have htag : (BitVec.setWidth 8 (x.img.us.getD (hOf t) 0#32)).toNat = tagOf (.e v) := by
    rw [tag8_unit]; exact hhdr.tag
  have r0 := memA_rd (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1) (w2 := w2)
    (w3 := w3) (r := s.regs.rsp.toBitVec - 56#64) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) (hOf t)
    .W8 (by rw [ofArgs_img]; omega) (by decide)
    (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64)
    (by rw [ix_addr0 _ _ _ (idx_rdi hrdi hrdi32)]) (v := (x.img.us.getD (hOf t) 0#32).setWidth 8) rfl
  have a0 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) * 4#64) 1 := by
    rw [ix_addr0 _ _ _ (idx_rdi hrdi hrdi32), h15]
    exact (RdOK.of_wr hacc.2.1).sub (4 * hOf t) 1 (by omega)
  rw [frame7_eq, lscells_ofArgs, ← hsp]
  xrun hk
  refine wpS_ent (pushed_memA hrdx hrcx (congrArg UInt64.toBitVec hr13) hsp
    (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
  have hr56 : s.regs.rsp.toBitVec - 56#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 56 := by rw [hsp]
  have hB := congrArg UInt64.toBitVec h15
  have hS := congrArg UInt64.toBitVec h14
  obtain ⟨k1, k2, k3, k4⟩ := hkept
  obtain ⟨hok, hvok, hLok, hlen, hwb, hsl⟩ := id hpx
  have rA := memA_rd_r13 (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1)
    (w2 := w2) (w3 := w3) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec - 24#64) (r := s.regs.rsp.toBitVec - 56#64) (by bv_omega)
  have rR := memA_rd_ret (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1)
    (w2 := w2) (w3 := w3) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec) (r := s.regs.rsp.toBitVec - 56#64) (by bv_omega)
  xrun hk
  ·
    rename_i hz
    have ht : tagOf (.e v) = 5 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.app f a w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact ⟨hv, hkids.1, hkids.2⟩
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i hz
    have ht : tagOf (.e v) = 4 := htag.symm.trans (tag_of_eq (by decide) hz)
    obtain ⟨n, vs, rfl⟩ : ∃ n vs, v = .const n vs := by
      cases v <;> first | exact ⟨_, _, rfl⟩ | exact absurd ht (by simp [tagOf])
    xcut (.const n vs w0 w1 w2 w3)
    · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, hfa, hlim⟩, ?_, hmiss⟩, ?view⟩
      case view => exact hv
      all_goals (try xnormt)
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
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
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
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
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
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
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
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
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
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
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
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
      all_goals first | assumption | (rw [hsp]) | (apply BitVec.eq_of_toNat_eq; exact idx_rdi hrdi hrdi32)
    · exact SepProp.Satisfies.mono (memA_mem7 hr56 hB hS) hm
  ·
    rename_i n5 n4 n3 n7 n6 n2 n8 n11
    have hleaf : goM x (hOf t) (LS.msX x (LS.ofArgs x)) = some (hOf t, LS.msX x (LS.ofArgs x)) := by
      have m5 : tagOf (.e v) ≠ 5 := fun h => tag_of_ne (by decide) n5 (htag.trans h)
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
      all_goals first | exact absurd rfl m5 | exact absurd rfl m4 | exact absurd rfl m3 | exact absurd rfl m7 |
        exact absurd rfl m6 | exact absurd rfl m2 | exact absurd rfl m8 | exact absurd rfl m11
    xend
    refine go_ret x.st x.img x.vi x.tws ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩
      ⟨?hres, hok, hvok, hvacc, ConLecheX86.F2.Prove.F5c.ILPGo.StoreStep.refl _ _, hsh, hdec0⟩ ?hm
    case hm => exact SepProp.Satisfies.mono (memA_ret hr56 hB hS h56) hm
    case hres =>
      try xnormt
      first | (rw [idx_rdi hrdi hrdi32]; exact hleaf) | exact hleaf
    all_goals (try xnormt)
    all_goals first | assumption | (rw [hsp]) | rfl

end ConLecheX86.Hand.Prove.F5c.ILPX

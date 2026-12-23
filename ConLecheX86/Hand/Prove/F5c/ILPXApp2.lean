import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.Hand.Lx.ModelG
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.Store.Bits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.App

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx

/-! ## The memory at an arm's cut, in the arm's own registers -/

/-- The store's cells besides the arena (`StoreCells2` = the arena units ∗ these). -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

variable [XHost]

/-- The ghost state's cells besides the arena. -/
def LSRest {V : Tables2} (x : GXArgs V) (S : BitVec 64) (ls : LS V) : SepProp :=
  StoreRest S ls.img ∗ V.cells S ls.vi ∗ x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S x.gen x.wbase x.ws ∗ LxTCells S x.lxb ls.lxws

/-- **The memory at an arm's cut** with the stack pointer `r` (= the entry's `- 56`), the arena base `B`, the
state block `S`: the return cell, the frame's seven words, the stack area below `r`, the arena units, the rest. -/
def MemA {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r B S : BitVec 64) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ X86WP.Heap.pointsToWords32 B ls.img.us ∗ LSRest x S ls ∗ R

omit [XHost] in
theorem mem7_eq {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ keyOf t) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ lxAddr x (keyOf t)) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ w3) ∗
        ((t.regs.rsp.toBitVec - 40#64) ↦₆₄ w2) ∗ ((t.regs.rsp.toBitVec - 48#64) ↦₆₄ w1) ∗
        ((t.regs.rsp.toBitVec - 56#64) ↦₆₄ w0)) ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us ∗ StoreRest t.regs.r14.toBitVec ls.img) ∗
        V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R := rfl

omit [XHost] in
/-- The frame's addresses from the arm's stack pointer. -/
theorem fr_addr {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 56) :
    t = r + 56#64 ∧ t - 8#64 = r + 48#64 ∧ t - 16#64 = r + 40#64 ∧ t - 24#64 = r + 32#64 ∧
      t - 32#64 = r + 24#64 ∧ t - 40#64 = r + 16#64 ∧ t - 48#64 = r + 8#64 ∧ t - 56#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

omit [XHost] in
theorem mem7_memA {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    Mem7 x R ra t ls w0 w1 w2 w3 ⊢ MemA x R ra t r B S ls w0 w1 w2 w3 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  rw [mem7_eq, e1, e2, e3, e4, e5, e6, e7, e0, ← hB, ← hS]
  show _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R
  xent

omit [XHost] in
theorem memA_mem7 {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 56)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    MemA x R ra t r B S ls w0 w1 w2 w3 ⊢ Mem7 x R ra t ls w0 w1 w2 w3 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := fr_addr hr
  rw [mem7_eq, e1, e2, e3, e4, e5, e6, e7, e0, ← hB, ← hS]
  show _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R ⊢ _
  xent

omit [XHost] in
theorem ofArgs_img {V : Tables2} (x : GXArgs V) : (LS.ofArgs x).img = x.img := rfl

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

omit [XHost] in
theorem memA_rd {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} (j : Nat) (hj : j < ls.img.us.length)
    {addr : BitVec 64} (haddr : addr = B + BitVec.ofNat 64 (4 * j)) {v : BitVec 32}
    (hv : ls.img.us.getD j 0#32 = v) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W32 v := by
  subst haddr hv
  have h : MemA x R ra t r B S ls w0 w1 w2 w3 ⊢ X86WP.Heap.pointsToWords32 B ls.img.us ∗
      (((r + 56#64) ↦₆₄ ra.toBitVec) ∗ ((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗
        ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗
        ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0) ∗ StackCells x.lo r ∗ LSRest x S ls ∗ R) := by
    unfold MemA; xent
  rw [X86WP.Heap.WordList.words32_cell B _ j hj, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts32 h

omit [XHost] in
/-- The address `a + idx * 4 + c` of the text, with `idx` holding `n`. -/
theorem ix_addr (a idx : BitVec 64) (n c : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (4 * n + c) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

omit [XHost] in
theorem ix_addr0 (a idx : BitVec 64) (n : Nat) (hi : idx.toNat = n) :
    a + idx * 4#64 = a + BitVec.ofNat 64 (4 * n) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hi]
  omega

/-- The access of a load at byte `c` of unit `n` of the arena. -/
theorem arena_rd {B idx : BitVec 64} {len n c w : Nat} (hB : WrOK B (4 * len)) (hi : idx.toNat = n)
    (hle : 4 * n + c + w ≤ 4 * len) : RdOK (B + idx * 4#64 + BitVec.ofNat 64 c) w := by
  rw [ix_addr _ _ _ _ hi]; exact (RdOK.of_wr hB).sub _ _ hle

theorem arena_rd0 {B idx : BitVec 64} {len n w : Nat} (hB : WrOK B (4 * len)) (hi : idx.toNat = n)
    (hle : 4 * n + w ≤ 4 * len) : RdOK (B + idx * 4#64) w := by
  rw [ix_addr0 _ _ _ hi]; exact (RdOK.of_wr hB).sub _ _ hle

omit [XHost] in
theorem zx_ofNat {f : Nat} (hf : f < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat = f := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- `Mem7` with the ghost state's cells written out (the store's cells as one). -/
theorem mem7_eq' {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R) := rfl

omit [XHost] in
/-- The callee's memory at the ghost value `LXArgs.at x ls`, written out. -/
theorem lpMem_at {V : Tables2} (x : GXArgs V) (ls : LS V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (gen : BitVec 32) (ws : List (BitVec 64)) :
    LPMem (LXArgs.at x ls).toLPArgs B S r img vi gen ws = StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗
      LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗ StackCells x.lo r := rfl

/-- Opening an existential of a callee's post. -/
theorem wpS_open {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {P : α → SepProp}
    (h : ∀ a, wpS p Q E s (SepProp.Satisfies (A ∗ (P a ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ ((∃∗ a, P a) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepExists_sepConj P F, sepConj_sepExists A] at hp
  obtain ⟨a, hp⟩ := hp
  exact h a m ⟨hh, hp, hk⟩

/-- Taking the fact of a callee's post. -/
theorem wpS_pure {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A C F : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ (C ∗ F)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ ((⌜φ⌝ ∗ C) ∗ F))) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := hm
  rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

omit [XHost] in
theorem lp_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Nat} (hd : (st.decodeE c).isSome) :
    (img.us.getD c 0#32 &&& 512#32 = 0#32) ↔ st.hasLP c = false := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  obtain ⟨⟨res, hh⟩, -⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  have hlp : (ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 = 1) = ((st.hdrD c).lp = true) := hh.lp
  have hlt := (img.us.getD c 0#32).isLt
  have hf : ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 = (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 := by
    show (BitVec.setWidth 64 (img.us.getD c 0#32)).toNat / 2 ^ 9 % 2 ^ 1 = _
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (img.us.getD c 0#32).toNat < 2 ^ 64 by omega)]
  have e : (img.us.getD c 0#32 &&& 512#32).toNat = (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 * 2 ^ 9 := by
    rw [BitVec.toNat_and, show (512#32).toNat = (2 ^ 1 - 1) <<< 9 by decide, and_mask]
  show _ ↔ (st.hdrD c).lp = false
  constructor
  · intro h0
    have h1 : (img.us.getD c 0#32).toNat / 2 ^ 9 % 2 ^ 1 = 0 := by
      have := congrArg BitVec.toNat h0
      rw [e] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    cases hb : (st.hdrD c).lp
    · rfl
    · have : ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 = 1 := by rw [hlp, hb]
      omega
  · intro h0
    have h1 : ConLecheX86.Prove.Store.fld ((img.us.getD c 0#32).setWidth 64) 9 1 ≠ 1 := fun h => by rw [hlp, h0] at h; cases h
    apply BitVec.eq_of_toNat_eq
    rw [e]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega

/-- A frame at a state whose kept registers, DF and `Kept` fields are those of a framed state. -/
theorem frame_mv {V : Tables2} {N n : Nat} {x : GXArgs V} {t s s' : MachineData} (hF : Frame V N x t n s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rbx = s.regs.rbx) (h3 : s'.regs.rbp = s.regs.rbp)
    (h4 : s'.regs.r12 = s.regs.r12) (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15)
    (h7 : s'.df = false) (h8 : X86WP.Mech.keptC 0 = 0) (h9 : X86WP.Mech.keptC 1 = 0)
    (h10 : X86WP.Mech.keptC 2 = 0) (h11 : X86WP.Mech.keptC 3 = 0) : Frame V N x t n s' := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, -, ⟨k1, k2, k3, k4⟩, hfa, hlim⟩ := hF
  exact ⟨by rw [h1]; exact hsp, h2.trans hbx, h3.trans hbp, h4.trans h12, h5.trans h14, h6.trans h15, h7,
    ⟨h8.trans k1, h9.trans k2, h10.trans k3, h11.trans k4⟩, hfa, hlim⟩

set_option maxHeartbeats 4000000 in
/-- **The recursive call** `callq inst_lparams_gx` from a state framed 56 bytes below the entry (`Frame`), with the
ghost state `ls` (`LS.OK`) and the memory `Mem7` at it, on a child `c` past the cutoff in `rdi`: the callee is the
walk at the bound `(rsp - 8 - lo) + 1 < N` (the induction hypothesis `H.go`) at the ghost value `LXArgs.at x ls`;
after its return the continuation gets the child's walk from the model state `LS.msX x ls` (`Child`: the model's
answer in `rax`, the new ghost state, the answer decodes; the growth by `gxGo_grows`), the store's growth
`Ext` and `Mem7` at the new ghost state; a give-up of the callee is the walk's (`go_exh`). -/
theorem go_call {V : Tables2} {dm N n : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {w0 w1 w2 w3 : BitVec 64} {c : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp}
    (H : Hyps V dm N)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "inst_lparams_gx").toBitVec)
    (hF : Frame V N x t 56 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hc32 : c < 2 ^ 32) (hd : (ls.st.decodeE c).isSome)
    (hlp : ls.st.hasLP c = true) (hP : P ⊢ Mem7 x R ra t ls w0 w1 w2 w3)
    (hret : ∀ (s' : MachineData) (ls' : LS V),
        Child x t.regs.r14.toBitVec c (LS.msX x ls) (afterCall s s').regs.rax.toBitVec.toNat ls' →
        Ext ls.st ls'.st →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem7 x R ra t ls' w0 w1 w2 w3))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, ⟨htdf, ⟨⟨hpx, hpairs, hsh, hmemo, hlxb, hrbx, hrbp, hr12, hdi32, hdec, hlp0,
    hfit⟩, hN⟩, ⟨⟨hsacc, hvacc, hlacc, hwacc, harea⟩, hlxacc⟩, hal⟩, hlim⟩ := hF
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 1048576 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hs56 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 64 := by
    rw [BitVec.toNat_sub, hs56]; simp only [BitVec.toNat_ofNat]; omega
  have hN' : (s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat + 1 < N := by omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) :=
    stackCells_split (by omega)
  have hlv : LvOK x.L.ksL x.L.vsL ls.st = true :=
    ConLecheX86.Prove.F5c.lvOK_ext hls.ext (ConLecheX86.F2.Prove.F5c.ILPGo.lvOK_of_OK hpx.2.2.1)
  refine wpS_callR' htgt (H.go _ hN') (x := LXArgs.at x ls)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ R) (D := 8) (by omega) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((LxTCells s.regs.r14.toBitVec x.lxb ls.lxws ∗ LPMem (LXArgs.at x ls).toLPArgs s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) ls.img ls.vi x.gen x.ws) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ R))
    rw [mem7_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    omega
  ·
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12⟩ := hpairs
    refine ⟨⟨⟨hls.img, hls.vok, ConLecheX86.F2.Prove.F5c.ILPGo.LPLists.OK.step hpx.2.2.1 hls.step.1 hls.ext,
      hpx.2.2.2.1, hpx.2.2.2.2.1, hpx.2.2.2.2.2⟩,
      ⟨hp1, hp2, hp3, viewLs_ext hls.ext hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12⟩, hls.shape, hls.dec, hlxb,
      ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hslack, by show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega⟩⟩, ?_⟩
    · show s.regs.rbx.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.ks
      rw [hbx, h15]; exact hrbx
    · show s.regs.rbp.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.vs
      rw [hbp, h15]; exact hrbp
    · show s.regs.r12.toBitVec = keyW x.us x.n
      rw [h12]; exact hr12
    · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
      rw [hdi]; exact hc32
    · show ∃ E, ls.st.decodeE s.regs.rdi.toBitVec.toNat = some E
      rw [hdi]; exact Option.isSome_iff_exists.1 hd
    · show ls.st.hasLP s.regs.rdi.toBitVec.toNat = true
      rw [hdi]; exact hlp
    · show (s.regs.rsp.toBitVec - 8#64).toNat < x.lo.toNat + ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat + 1)
      omega
  ·
    intro s' _
    refine wpS_open fun st' => wpS_open fun img' => wpS_open fun vi' => wpS_open fun ws' => wpS_pure ?_
    rintro ⟨hrun, hok', hvok', hvacc', hstep', hshp', hdecp'⟩
    have hrun' : goM x c (LS.msX x ls) =
        some ((afterCall s s').regs.rax.toBitVec.toNat, LS.msX x ⟨st', img', vi', ws'⟩) := by
      rw [← hdi]; exact hrun
    obtain ⟨-, hext, hdec', -⟩ := gxGo_grows _ _ _ _ hls.img.wf2 hlv hd hls.dec hrun'
    have hext' : Ext ls.st st' := hext
    have hdec'' : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome := hdec'
    have hvacc'' : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hvacc'
    have hOK := LS.OK.ofGo (ws' := ws') hls hext' hok' hvok' hvacc'' hstep' hshp' hdecp'
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec'').2.2
    have hch : Child x t.regs.r14.toBitVec c (LS.msX x ls) (afterCall s s').regs.rax.toBitVec.toNat
        ⟨st', img', vi', ws'⟩ := by
      refine ⟨?_, h32, hOK, hdec''⟩
      show gxEnter (slOf x.key) x.key x.L.ksL x.L.vsL c (LS.msX x ls) = _
      rw [gx_enter_go (s := LS.msX x ls) hlp]; exact hrun'
    refine wpS_ent ?_ (hret s' ⟨st', img', vi', ws'⟩ hch hext')
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((LxTCells s.regs.r14.toBitVec x.lxb ws' ∗
      LPMem (LXArgs.at x ls).toLPArgs s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) img' vi' x.gen x.ws) ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ R)) ⊢ _
    rw [mem7_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨hg, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hkept')
      (any_absorb (any_absorb hm'))))
  ·
    refine ⟨⟨?_, ?_, hlacc, hwacc, harea'⟩, ?_⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
      rw [h15, h14]; exact hsacc.of_grow hls.step.1
    · show V.acc s.regs.r14.toBitVec ls.vi
      rw [h14]; exact hls.vacc
    · show LxAcc s.regs.r14.toBitVec x.lxb
      rw [h14]; exact hlxacc
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)

omit [XHost] in
/-- The store to the frame's word 0 (`movq %reg, 0(%rsp)`), in the memory at an arm's cut. -/
theorem memA_wr0 {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} {addr : BitVec 64} (haddr : addr = r) (v : BitVec 64) :
    MemWr (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 v
      (SepProp.Satisfies (MemA x R ra t r B S ls v w1 w2 w3)) := by
  rw [haddr]
  refine ConLecheX86.Prove.Store.MemWr.weaken (MemWr.of_pts64 (old := w0) (F := ((r + 56#64) ↦₆₄ ra.toBitVec) ∗
    ((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    StackCells x.lo r ∗ X86WP.Heap.pointsToWords32 B ls.img.us ∗ LSRest x S ls ∗ R) ?_) ?_
  · unfold MemA; xent
  · intro m hm; refine SepProp.Satisfies.mono ?_ hm; unfold MemA; xent

omit [XHost] in
/-- The load of the frame's word 0 (`movq 0(%rsp), %reg`), in the memory at an arm's cut. -/
theorem memA_rd0 {V : Tables2} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {w0 w1 w2 w3 r B S : BitVec 64} {addr : BitVec 64} (haddr : addr = r) :
    MemRd (SepProp.Satisfies (MemA x R ra t r B S ls w0 w1 w2 w3)) addr .W64 w0 := by
  rw [haddr]
  refine MemRd.of_pts64 (F := ((r + 56#64) ↦₆₄ ra.toBitVec) ∗
    ((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxAddr x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗ ((r + 8#64) ↦₆₄ w1) ∗
    StackCells x.lo r ∗ X86WP.Heap.pointsToWords32 B ls.img.us ∗ LSRest x S ls ∗ R) ?_
  unfold MemA; xent

omit [XHost] in
theorem ofNat_toNat64 (v : BitVec 64) : BitVec.ofNat 64 v.toNat = v := by simp

set_option maxHeartbeats 4000000 in
/-- **A maker call** (`callq st_mk_app` / `st_mk_lam` / `st_mk_pi`, the contract `binC mk` with `mk` interning
`node c1 c2` by the store's find-first `internE2`) from a state framed 56 bytes below the entry, with the ghost state
`ls` and `Mem7` at it, the two children in `rdi`, `rsi`: after its return the continuation gets the maker's answer in
`rax`, the new ghost state (`LS.OK.ofMk`, the other tables kept by `hkeep`; a 12-byte node has no cache word,
`cacheWords2 = []`) and `Mem7` at it; a give-up of the maker is the walk's. -/
theorem mk_call {V : Tables2} {N n : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {w0 w1 w2 w3 : BitVec 64} {c1 c2 : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp}
    {mk : Store → Handle → Handle → Option (Handle × Store)} {node : Handle → Handle → NodeE} {e : Int64}
    (hc : (ConLecheX86.F2.Prove.Store.binC mk).Meets 0 e)
    (hmk : ∀ st f a, mk st f a = st.internE2 (node f a))
    (hcw : ∀ f a, cacheWords2 (.e (node f a)) = [])
    (hkids : ∀ (st : Store) f a, (st.decodeE f).isSome → (st.decodeE a).isSome → st.KidsOK (.e (node f a)))
    (hkeep : ∀ {st st' : Store} {img img' : StoreImg2} {vi : V.Img} {f a h : Handle},
      mk st f a = some (h, st') → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
      V.ok st img vi → V.ok st' img' vi)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hF : Frame V N x t 56 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hdi : s.regs.rdi.toBitVec.toNat = c1) (hsi : s.regs.rsi.toBitVec.toNat = c2)
    (hd1 : (ls.st.decodeE c1).isSome) (hd2 : (ls.st.decodeE c2).isSome)
    (hP : P ⊢ Mem7 x R ra t ls w0 w1 w2 w3)
    (hret : ∀ (s' : MachineData) (r : Nat) (st' : Store) (img' : StoreImg2),
        (afterCall s s').regs.rax.toBitVec.toNat = r → mk ls.st c1 c2 = some (r, st') → r < 2 ^ 32 →
        LS.OK x t.regs.r14.toBitVec ⟨st', img', ls.vi, ls.lxws⟩ →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem7 x R ra t ⟨st', img', ls.vi, ls.lxws⟩ w0 w1 w2 w3))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, -, -, -, h14, h15, hdf, hkept, ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, -, -, -, hfit⟩, -⟩,
    ⟨⟨hsacc, -, -, -, harea⟩, -⟩, hal⟩, hlim⟩ := hF
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 1048576 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hs56 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 64 := by
    rw [BitVec.toNat_sub, hs56]; simp only [BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) :=
    stackCells_split (by omega)
  have hm7 : ∀ ls' : LS V, Mem7 x R ra t ls' w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      Pushed x t w0 w1 w2 w3 ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls'.img ∗ V.cells t.regs.r14.toBitVec ls'.vi ∗
        x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls'.lxws) ∗ R) :=
    fun _ => rfl
  refine wpS_callR' htgt hc (x := ⟨ls.st, ls.img, c1, c2⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)) (D := 8) (by omega) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)))
    rw [hm7, ← hsp, hsplit, h15, h14]
    xent
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    omega
  · exact ⟨hls.img, hd1, hd2, hdi, hsi⟩
  ·
    intro s' _
    refine wpS_open fun st' => wpS_open fun img' => wpS_pure ?_
    rintro ⟨hrun, hok', hg⟩
    have hi : ls.st.intern2 (.e (node c1 c2)) = some ((afterCall s s').regs.rax.toBitVec.toNat, st') := by
      have := hrun; rw [hmk] at this; exact this
    have hvok' := hkeep hrun hls.img hok' hg hls.vok
    have hOK := LS.OK.ofMk hls (hkids _ _ _ hd1 hd2) hi hok' hvok' hls.vacc hg (by
      intro w hw; rw [hcw] at hw; exact absurd hw (List.not_mem_nil))
    have hsp2 := ConLecheX86.Link.intern2_spec hls.img.wf (hkids _ _ _ hd1 hd2) hi
    have hdr : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome :=
      ConLecheX86.Prove.Walk.decodeE_isSome_view hsp2.1
        (ConLecheX86.Prove.Walk.viewE_of_nodeE hsp2.2.2.1)
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdr).2.2
    refine wpS_ent ?_ (hret s' _ st' img' rfl hrun h32 hOK)
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R))) ⊢ _
    rw [hm7, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨ha, -, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh (by rw [ha]; exact GiveUp.exhausted) (h14'.trans h14) (h15'.trans h15) hdf'
      (kept_trans hkept hkept') (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
    rw [h15, h14]; exact hsacc.of_grow hls.step.1
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact harea'.guard (slack := 0) (by have := harea'.1; omega)

end ConLecheX86.Hand.Prove.F5c.ILPX.App

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX.App

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The region of `app`**: the first child `f` read from unit `h+1`, its cutoff test
on its header unit; cut off it is its own answer, else the recursive call; both reach `app_f` with the child's
answer in `rax` (`Child`). -/
theorem r_app {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.app f a w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hF, h13, hmiss⟩, hv, hfh, hah⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, ⟨⟨hpx, -, hsh, hmemo, -, -, -, -, -, -, -, -⟩, -⟩, ⟨⟨hsacc, hvacc, -, -, -⟩, -⟩, -⟩,
    -⟩ := hF
  refine wpS_ent (mem7_memA hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
  have hB : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := h15 ▸ hsacc.arena
  obtain ⟨-, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpx.1 hv
  have hspan' : hOf t + 3 ≤ x.img.us.length := hspan
  have hfld' : x.img.us.getD (hOf t + 1) 0#32 = BitVec.ofNat 32 f ∧
      x.img.us.getD (hOf t + 2) 0#32 = BitVec.ofNat 32 a := hfld
  have hr13 : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hf32 : f < 2 ^ 32 := Nat.lt_trans hfh hh32
  have r0 := memA_rd (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1) (w2 := w2)
    (w3 := w3) (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) (hOf t + 1)
    (by rw [ofArgs_img]; omega) (addr := s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64)
    (by rw [ix_addr _ _ _ _ hr13, show 4 * hOf t + 4 = 4 * (hOf t + 1) by omega]) (v := BitVec.ofNat 32 f)
    (by rw [ofArgs_img]; exact hfld'.1)
  have a0 : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64) 4 := arena_rd hB hr13 (by omega)
  obtain ⟨kf, -⟩ := kids_app hpx.1.wf hv
  have hfl := (ConLecheX86.Prove.Store.kid_facts2 hpx.1 kf).2.1
  have r1 := memA_rd (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x) (w0 := w0) (w1 := w1) (w2 := w2)
    (w3 := w3) (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) f
    (by rw [ofArgs_img]; omega)
    (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 f) * 4#64)
    (by rw [ix_addr0 _ _ f (zx_ofNat hf32)]) (v := x.img.us.getD f 0#32) rfl
  have a1 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 f) * 4#64) 4 :=
    arena_rd0 hB (zx_ofNat hf32) (by omega)
  have hOK0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpx hsh hmemo hvacc
  xrun hk
  ·
    rename_i hz
    have hcut : x.st.hasLP f = false := (lp_iff hpx.1 kf).1 hz
    xcut (.appF f a (LS.ofArgs x) w0 w1 w2 w3)
    · refine ⟨⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, h13, hmiss⟩, hv, hfh, hah, ?_, ?_, hOK0, ?_⟩
      · show enterM x f (LS.msX x (LS.ofArgs x)) =
          some ((BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat, LS.msX x (LS.ofArgs x))
        rw [zx_ofNat hf32]; exact gx_enter_cut (s := LS.msX x (LS.ofArgs x)) hcut
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat < 2 ^ 32
        rw [zx_ofNat hf32]; exact hf32
      · show ((LS.ofArgs x).st.decodeE (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat).isSome
        rw [zx_ofNat hf32]; exact kf
    · exact SepProp.Satisfies.mono (memA_mem7 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) hm
  ·
    rename_i hz
    have hne : ¬ (x.img.us.getD f 0#32 &&& 512#32 = 0#32) := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have hlpf : x.st.hasLP f = true := by
      cases hb : x.st.hasLP f
      · exact absurd ((lp_iff hpx.1 kf).2 hb) hne
      · rfl
    refine go_call (ls := LS.ofArgs x) H X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl)
      hOK0 (zx_ofNat hf32) hf32 kf hlpf
      (memA_mem7 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
    intro s' ls' hch _
    xrun hk
    xcut (.appF f a ls' w0 w1 w2 w3)
    · exact ⟨⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h13, hmiss⟩, hv, hfh, hah, hch⟩
    · exact hm

set_option maxHeartbeats 4000000 in
/-- **The region of `app_f`**: the first child's answer stored to word 0 of the
frame, the second child `a` read from unit `h+2`, its cutoff test; cut off it is its own answer, else the recursive
call; both reach `app_a`. -/
theorem r_appF {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appF f a ls w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hF, h13, hmiss⟩, hv, hfh, hah, ⟨hen, hr32, hls, hdr⟩⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, -, -, -, hfit⟩, -⟩, ⟨⟨hsacc, -, -, -, harea⟩, -⟩, -⟩,
    hlim⟩ := hF
  refine wpS_ent (mem7_memA hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 1048576 := rfl
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hrs, hws⟩ := StackArea.guard harea (slack := 56) hlo56
  rw [← hsp] at hrs hws
  have hB : WrOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by
    rw [h15]; exact (hsacc.of_grow hls.step.1).arena
  have hv' := hls.ext.viewE? hv
  obtain ⟨-, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hls.img hv'
  have hspan' : hOf t + 3 ≤ ls.img.us.length := hspan
  have hfld' : ls.img.us.getD (hOf t + 1) 0#32 = BitVec.ofNat 32 f ∧
      ls.img.us.getD (hOf t + 2) 0#32 = BitVec.ofNat 32 a := hfld
  have hr13 : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hf32 : f < 2 ^ 32 := Nat.lt_trans hfh hh32
  have ha32 : a < 2 ^ 32 := Nat.lt_trans hah hh32
  have wr0 := memA_wr0 (x := x) (R := R) (ra := ra) (t := t) (ls := ls) (w0 := w0) (w1 := w1) (w2 := w2)
    (w3 := w3) (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec) rfl s.regs.rax.toBitVec
  have r0 := memA_rd (x := x) (R := R) (ra := ra) (t := t) (ls := ls) (w0 := s.regs.rax.toBitVec) (w1 := w1)
    (w2 := w2) (w3 := w3) (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (hOf t + 2) (by omega) (addr := s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 8#64)
    (by rw [ix_addr _ _ _ _ hr13, show 4 * hOf t + 8 = 4 * (hOf t + 2) by omega]) (v := BitVec.ofNat 32 a)
    hfld'.2
  have a0 : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 8#64) 4 := arena_rd hB hr13 (by omega)
  obtain ⟨-, ka⟩ := kids_app hpx.1.wf hv
  have ka' := isSome_ext hls.ext ka
  have hal := (ConLecheX86.Prove.Store.kid_facts2 hls.img ka').2.1
  have r1 := memA_rd (x := x) (R := R) (ra := ra) (t := t) (ls := ls) (w0 := s.regs.rax.toBitVec) (w1 := w1)
    (w2 := w2) (w3 := w3) (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) a
    (by omega) (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 a) * 4#64)
    (by rw [ix_addr0 _ _ a (zx_ofNat ha32)]) (v := ls.img.us.getD a 0#32) rfl
  have a1 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 a) * 4#64) 4 :=
    arena_rd0 hB (zx_ofNat ha32) (by omega)
  have hg1 : GrowsTo x.st s.regs.rax.toBitVec.toNat ls.st := ⟨hls.img.wf, hls.ext, hdr⟩
  have e0 := ofNat_toNat64 s.regs.rax.toBitVec
  xrun hk
  ·
    rename_i hz
    have hcut : ls.st.hasLP a = false := (lp_iff hls.img ka').1 hz
    xcut (.appA f a s.regs.rax.toBitVec.toNat (LS.msX x ls) ls w1 w2 w3)
    · refine ⟨⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, h13, hmiss⟩, hv, hfh, hah, hen, hr32, hg1,
        ⟨?_, ?_, hls, ?_⟩, Ext.refl _⟩
      · show enterM x a (LS.msX x ls) = some ((BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat, LS.msX x ls)
        rw [zx_ofNat ha32]; exact gx_enter_cut (s := LS.msX x ls) hcut
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat < 2 ^ 32
        rw [zx_ofNat ha32]; exact ha32
      · show (ls.st.decodeE (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat).isSome
        rw [zx_ofNat ha32]; exact ka'
    · rw [e0]
      exact SepProp.Satisfies.mono (memA_mem7 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) hm
  ·
    rename_i hz
    have hne : ¬ (ls.img.us.getD a 0#32 &&& 512#32 = 0#32) := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have hlpa : ls.st.hasLP a = true := by
      cases hb : ls.st.hasLP a
      · exact absurd ((lp_iff hls.img ka').2 hb) hne
      · rfl
    refine go_call (ls := ls) H X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl)
      hls (zx_ofNat ha32) ha32 ka' hlpa
      (memA_mem7 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
    intro s' ls' hch hext
    xrun hk
    xcut (.appA f a s.regs.rax.toBitVec.toNat (LS.msX x ls) ls' w1 w2 w3)
    · exact ⟨⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h13, hmiss⟩, hv, hfh, hah, hen, hr32, hg1,
        hch, hext⟩
    · rw [e0]; exact hm

set_option maxHeartbeats 4000000 in
/-- **The region of `app_a`**: the two answers to `st_mk_app` (the first from word 0
of the frame), then the jump to `out` with the model's answer of the `app` arm (`gx_app_run`: the probe's miss, the
two children's walks, the maker's find-first intern, the slot write at `out`). -/
theorem r_appA {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k) (H : Hyps V dm N)
    (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (s1 : ILPX) (ls : LS V)
    (w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.appA f a f' s1 ls w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hF, h13, hmiss⟩, hv, hfh, hah, h1, hf'32, hg1, ⟨h2, ha'32, hls, hda'⟩, hext⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, -, -, -, hfit⟩, -⟩, ⟨⟨-, -, -, -, harea⟩, -⟩, -⟩,
    hlim⟩ := hF
  refine wpS_ent (mem7_memA hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 1048576 := rfl
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hrs, hws⟩ := StackArea.guard harea (slack := 56) hlo56
  rw [← hsp] at hrs hws
  have r0 := memA_rd0 (x := x) (R := R) (ra := ra) (t := t) (ls := ls) (w0 := BitVec.ofNat 64 f') (w1 := w1)
    (w2 := w2) (w3 := w3) (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (addr := s.regs.rsp.toBitVec) rfl
  have hd1 : (ls.st.decodeE f').isSome := isSome_ext hext hg1.2.2
  have hdi : (BitVec.ofNat 64 f').toNat = f' := by
    simp only [BitVec.toNat_ofNat]; omega
  have hsi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = s.regs.rax.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  xrun hk
  refine mk_call (mk := Store.mkApp2) (node := .app)
    (ConLecheX86.F2.Prove.Store.mkAppC_eq_binC ▸ H.callees.app)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) H.callees.keep.app X86WP.tgt_label
    (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hls hdi hsi hd1 hda'
    (memA_mem7 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
  intro s' r st' img' hr hrun h32 hOK
  xrun hk
  xcut (.out r ⟨st', img', ls.vi, ls.lxws⟩ (BitVec.ofNat 64 f') w1 w2 w3)
  · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      gx_app_run hmiss hv hfh hah h1 h2 (internX_of (s := LS.msX x ls) hrun), hr, h32, hOK⟩
  · exact hm

end ConLecheX86.Hand.Prove.F5c.ILPX

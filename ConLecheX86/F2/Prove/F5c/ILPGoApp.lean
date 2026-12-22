import ConLecheX86.F2.Prove.F5c.ILPGoCuts
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Hand.Prove.Walk.Key64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc kILP WalkCells StackCells StackFit LvOK)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split)

namespace ConLecheX86.F2.Prove.F5c.ILPGo.App

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo

/-! ## The memory at an arm's cut, in the arm's own registers -/

/-- The store's cells besides the arena (`StoreCells2` = the arena units ∗ these). -/
def StoreRest (S : BitVec 64) (img : StoreImg2) : SepProp :=
  ((S + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗ ((S + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((S + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
    HotCellsApp2 S img.tapp ∗
    HotCellsLam2 S img.tlam ∗
    HotCellsPi2 S img.tpi

variable [XHost]

/-- The ghost state's cells besides the arena. -/
def LSRest {V : Tables2} (x : LPArgs V) (S : BitVec 64) (ls : LS V) : SepProp :=
  StoreRest S ls.img ∗ V.cells S ls.vi ∗ x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S x.gen x.wbase ls.ws

omit [XHost] in
theorem ofArgs_img {V : Tables2} (x : LPArgs V) : (LS.ofArgs x).img = x.img := rfl

theorem wpS_ent {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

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
theorem mem7_eq' {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    Mem7 x R ra t ls w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R) := rfl

omit [XHost] in
/-- The callee's memory at the ghost value `LPArgs.at x ls`, written out. -/
theorem lpMem_at {V : Tables2} (x : LPArgs V) (ls : LS V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img)
    (gen : BitVec 32) (ws : List (BitVec 64)) :
    LPMem (LPArgs.at x ls) B S r img vi gen ws = StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗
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
theorem frame_mv {V : Tables2} {N n : Nat} {x : LPArgs V} {t s s' : MachineData} (hF : Frame V N x t n s)
    (h1 : s'.regs.rsp = s.regs.rsp) (h2 : s'.regs.rbx = s.regs.rbx) (h3 : s'.regs.rbp = s.regs.rbp)
    (h4 : s'.regs.r12 = s.regs.r12) (h5 : s'.regs.r14 = s.regs.r14) (h6 : s'.regs.r15 = s.regs.r15)
    (h7 : s'.df = false) (h8 : X86WP.Mech.keptC 0 = 0) (h9 : X86WP.Mech.keptC 1 = 0)
    (h10 : X86WP.Mech.keptC 2 = 0) (h11 : X86WP.Mech.keptC 3 = 0) : Frame V N x t n s' := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, -, ⟨k1, k2, k3, k4⟩, hfa, hlim⟩ := hF
  exact ⟨by rw [h1]; exact hsp, h2.trans hbx, h3.trans hbp, h4.trans h12, h5.trans h14, h6.trans h15, h7,
    ⟨h8.trans k1, h9.trans k2, h10.trans k3, h11.trans k4⟩, hfa, hlim⟩

set_option maxHeartbeats 4000000 in
/-- **The recursive call** `callq inst_lparams_go` from a state framed 56 bytes below the entry (`Frame`), with the
ghost state `ls` (`LS.OK`) and the memory `Mem7` at it, on a child `c` past the cutoff in `rdi`: the callee is the
walk at the bound `(rsp - 8 - lo) + 1 < N` (the induction hypothesis `H.go`) at the ghost value `LPArgs.at x ls`;
after its return the continuation gets the child's walk from the model state `LS.ms x ls` (`Child`: the model's
answer in `rax`, the new ghost state, the answer decodes; the growth by `instLPGoTF2_grows`), the store's growth
`Ext` and `Mem7` at the new ghost state; a give-up of the callee is the walk's (`go_exh`). -/
theorem go_call {V : Tables2} {dm N n : Nat} {x : LPArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {w0 w1 w2 w3 : BitVec 64} {c : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp}
    (H : Hyps V dm N)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "inst_lparams_go").toBitVec)
    (hF : Frame V N x t 56 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hc32 : c < 2 ^ 32) (hd : (ls.st.decodeE c).isSome)
    (hlp : ls.st.hasLP c = true) (hP : P ⊢ Mem7 x R ra t ls w0 w1 w2 w3)
    (hret : ∀ (s' : MachineData) (ls' : LS V),
        Child x t.regs.r14.toBitVec c (LS.ms x ls) (afterCall s s').regs.rax.toBitVec.toNat ls' →
        Ext ls.st ls'.st →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem7 x R ra t ls' w0 w1 w2 w3))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, ⟨htdf, ⟨⟨hpx, hmemo, hrbx, hrbp, hr12, hdi32, hdec, hlp0,
    hfit⟩, hN⟩, ⟨hsacc, hvacc, hlacc, hwacc, harea⟩, hal⟩, hlim⟩ := hF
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
    ConLecheX86.Prove.F5c.lvOK_ext hls.ext (lvOK_of_OK hpx.2.2.1)
  refine wpS_callR' htgt (H.go _ hN') (x := LPArgs.at x ls)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ R) (D := 8) (by omega) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (LPMem (LPArgs.at x ls) s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) ls.img ls.vi x.gen ls.ws ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ R))
    rw [mem7_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    omega
  ·
    refine ⟨⟨⟨hls.img, hls.vok, ConLecheX86.F2.Prove.F5c.ILPGo.LPLists.OK.step hpx.2.2.1 hls.step.1 hls.ext,
      hls.len, hpx.2.2.2.2.1, hls.stamps⟩, hls.tab, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hslack, by show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega⟩⟩, ?_⟩
    · show s.regs.rbx.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.ks
      rw [hbx, h15]; exact hrbx
    · show s.regs.rbp.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.vs
      rw [hbp, h15]; exact hrbp
    · show s.regs.r12.toBitVec.toNat = x.n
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
    rintro ⟨hrun, hok', hvok', hvacc', hstep', hlen', hsl', htab'⟩
    have hrun' : instLPGoTF2 x.L.ksL x.L.vsL c (LS.ms x ls) =
        some ((afterCall s s').regs.rax.toBitVec.toNat, LS.ms x ⟨st', img', vi', ws'⟩) := by
      rw [← hdi]; exact hrun
    obtain ⟨-, hext, hdec', -⟩ := instLPGoTF2_grows _ _ _ _ hls.img.wf2 hlv hd hls.tab hrun'
    have hext' : Ext ls.st st' := hext
    have hdec'' : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome := hdec'
    have hvacc'' : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hvacc'
    have hOK := LS.OK.ofGo (ws' := ws') hls hext' hok' hvok' hvacc'' hstep' hlen' hsl' htab'
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec'').2.2
    have hch : Child x t.regs.r14.toBitVec c (LS.ms x ls) (afterCall s s').regs.rax.toBitVec.toNat
        ⟨st', img', vi', ws'⟩ := by
      refine ⟨?_, h32, hOK, hdec''⟩
      show instLPEnterTF2 x.L.ksL x.L.vsL c (LS.ms x ls) = _
      rw [enter_go (s := LS.ms x ls) hlp]; exact hrun'
    refine wpS_ent ?_ (hret s' ⟨st', img', vi', ws'⟩ hch hext')
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (LPMem (LPArgs.at x ls) s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) img' vi' x.gen ws' ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗ R)) ⊢ _
    rw [mem7_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨hg, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hkept')
      (any_absorb (any_absorb hm'))))
  ·
    refine ⟨?_, ?_, hlacc, hwacc, harea'⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
      rw [h15, h14]; exact hsacc.of_grow hls.step.1
    · show V.acc s.regs.r14.toBitVec ls.vi
      rw [h14]; exact hls.vacc
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)

/-! ## The three-word frame of the app arm (`Mem3`, `rsp` 24 below the entry's) -/

/-- **The memory at a cut of the three-word frame** with the stack pointer `r` (= the entry's `- 24`), the arena base
`B`, the state block `S`: the return cell, the three pushed words, the stack area below `r`, the arena units, the
rest. -/
def MemA3 {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r B S : BitVec 64) (ls : LS V) :
    SepProp :=
  ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 8#64) ↦₆₄ slotAddr x t) ∗
    (r ↦₆₄ t.regs.r13.toBitVec) ∗ StackCells x.lo r ∗ X86WP.Heap.pointsToWords32 B ls.img.us ∗ LSRest x S ls ∗ R

omit [XHost] in
theorem mem3_eq {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    Mem3 x R ra t ls = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec)) ∗ StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗
      ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec ls.img.us ∗ StoreRest t.regs.r14.toBitVec ls.img) ∗
        V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R := rfl

omit [XHost] in
/-- `Mem3` with the ghost state's cells written out (the store's cells as one). -/
theorem mem3_eq' {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    Mem3 x R ra t ls = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R) := rfl

omit [XHost] in
/-- The three-word frame's addresses from the arm's stack pointer. -/
theorem fr3_addr {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 24) :
    t = r + 24#64 ∧ t - 8#64 = r + 16#64 ∧ t - 16#64 = r + 8#64 ∧ t - 24#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_omega

omit [XHost] in
theorem mem3_memA3 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 24)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    Mem3 x R ra t ls ⊢ MemA3 x R ra t r B S ls := by
  obtain ⟨e0, e1, e2, e3⟩ := fr3_addr hr
  rw [mem3_eq, e1, e2, e3, e0, ← hB, ← hS]
  show _ ⊢ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R
  xent

omit [XHost] in
theorem memA3_mem3 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {r B S : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 24)
    (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    MemA3 x R ra t r B S ls ⊢ Mem3 x R ra t ls := by
  obtain ⟨e0, e1, e2, e3⟩ := fr3_addr hr
  rw [mem3_eq, e1, e2, e3, e0, ← hB, ← hS]
  show _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ (_ ∗ _ ∗ _ ∗ _ ∗ _) ∗ R ⊢ _
  xent

omit [XHost] in
/-- **A 32-bit load of unit `j` of the arena** (`movl c(%r15,%idx,4)` / `testl $k, c(%r15,%idx,4)`), from the memory
at a cut of the three-word frame (the value `v`). -/
theorem memA3_rd {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {r B S : BitVec 64} (j : Nat) (hj : j < ls.img.us.length)
    {addr : BitVec 64} (haddr : addr = B + BitVec.ofNat 64 (4 * j)) {v : BitVec 32}
    (hv : ls.img.us.getD j 0#32 = v) :
    MemRd (SepProp.Satisfies (MemA3 x R ra t r B S ls)) addr .W32 v := by
  subst haddr hv
  have h : MemA3 x R ra t r B S ls ⊢ X86WP.Heap.pointsToWords32 B ls.img.us ∗
      (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 8#64) ↦₆₄ slotAddr x t) ∗
        (r ↦₆₄ t.regs.r13.toBitVec) ∗ StackCells x.lo r ∗ LSRest x S ls ∗ R) := by
    unfold MemA3; xent
  rw [X86WP.Heap.WordList.words32_cell B _ j hj, sepConj_assoc] at h
  exact X86WP.Heap.MemRd.of_pts32 h

set_option maxHeartbeats 4000000 in
/-- **The recursive call** `callq inst_lparams_go` from a state framed 24 bytes below the entry (`Frame`, the three
pushed words), with the ghost state `ls` (`LS.OK`) and the memory `Mem3` at it, on a child `c` past the cutoff in
`rdi`: the callee is the walk at the bound `(rsp - 8 - lo) + 1 < N` (the induction hypothesis `H.go`) at the ghost
value `LPArgs.at x ls`; after its return the continuation gets the child's walk from the model state `LS.ms x ls`
(`Child`), the store's growth `Ext` and `Mem3` at the new ghost state; a give-up of the callee is the walk's
(`go_exh`). -/
theorem go_call3 {V : Tables2} {dm N n : Nat} {x : LPArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {c : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp}
    (H : Hyps V dm N)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "inst_lparams_go").toBitVec)
    (hF : Frame V N x t 24 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hdi : s.regs.rdi.toBitVec.toNat = c) (hc32 : c < 2 ^ 32) (hd : (ls.st.decodeE c).isSome)
    (hlp : ls.st.hasLP c = true) (hP : P ⊢ Mem3 x R ra t ls)
    (hret : ∀ (s' : MachineData) (ls' : LS V),
        Child x t.regs.r14.toBitVec c (LS.ms x ls) (afterCall s s').regs.rax.toBitVec.toNat ls' →
        Ext ls.st ls'.st →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem3 x R ra t ls'))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, ⟨htdf, ⟨⟨hpx, hmemo, hrbx, hrbp, hr12, hdi32, hdec, hlp0,
    hfit⟩, hN⟩, ⟨hsacc, hvacc, hlacc, hwacc, harea⟩, hal⟩, hlim⟩ := hF
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 1048576 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    rw [BitVec.toNat_sub, hs24]; simp only [BitVec.toNat_ofNat]; omega
  have hN' : (s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat + 1 < N := by omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) :=
    stackCells_split (by omega)
  have hlv : LvOK x.L.ksL x.L.vsL ls.st = true :=
    ConLecheX86.Prove.F5c.lvOK_ext hls.ext (lvOK_of_OK hpx.2.2.1)
  refine wpS_callR' htgt (H.go _ hN') (x := LPArgs.at x ls)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ R) (D := 8) (by omega) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (LPMem (LPArgs.at x ls) s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) ls.img ls.vi x.gen ls.ws ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ R))
    rw [mem3_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    omega
  ·
    refine ⟨⟨⟨hls.img, hls.vok, ConLecheX86.F2.Prove.F5c.ILPGo.LPLists.OK.step hpx.2.2.1 hls.step.1 hls.ext,
      hls.len, hpx.2.2.2.2.1, hls.stamps⟩, hls.tab, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨hslack, by show x.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega⟩⟩, ?_⟩
    · show s.regs.rbx.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.ks
      rw [hbx, h15]; exact hrbx
    · show s.regs.rbp.toBitVec = ULoc.addr s.regs.r15.toBitVec x.L.xb x.L.vs
      rw [hbp, h15]; exact hrbp
    · show s.regs.r12.toBitVec.toNat = x.n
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
    rintro ⟨hrun, hok', hvok', hvacc', hstep', hlen', hsl', htab'⟩
    have hrun' : instLPGoTF2 x.L.ksL x.L.vsL c (LS.ms x ls) =
        some ((afterCall s s').regs.rax.toBitVec.toNat, LS.ms x ⟨st', img', vi', ws'⟩) := by
      rw [← hdi]; exact hrun
    obtain ⟨-, hext, hdec', -⟩ := instLPGoTF2_grows _ _ _ _ hls.img.wf2 hlv hd hls.tab hrun'
    have hext' : Ext ls.st st' := hext
    have hdec'' : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome := hdec'
    have hvacc'' : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hvacc'
    have hOK := LS.OK.ofGo (ws' := ws') hls hext' hok' hvok' hvacc'' hstep' hlen' hsl' htab'
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdec'').2.2
    have hch : Child x t.regs.r14.toBitVec c (LS.ms x ls) (afterCall s s').regs.rax.toBitVec.toNat
        ⟨st', img', vi', ws'⟩ := by
      refine ⟨?_, h32, hOK, hdec''⟩
      show instLPEnterTF2 x.L.ksL x.L.vsL c (LS.ms x ls) = _
      rw [enter_go (s := LS.ms x ls) hlp]; exact hrun'
    refine wpS_ent ?_ (hret s' ⟨st', img', vi', ws'⟩ hch hext')
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (LPMem (LPArgs.at x ls) s.regs.r15.toBitVec
      s.regs.r14.toBitVec (s.regs.rsp.toBitVec - 8#64) img' vi' x.gen ws' ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗ R)) ⊢ _
    rw [mem3_eq', lpMem_at, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨hg, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh hg (h14'.trans h14) (h15'.trans h15) hdf' (kept_trans hkept hkept')
      (any_absorb (any_absorb hm'))))
  ·
    refine ⟨?_, ?_, hlacc, hwacc, harea'⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
      rw [h15, h14]; exact hsacc.of_grow hls.step.1
    · show V.acc s.regs.r14.toBitVec ls.vi
      rw [h14]; exact hls.vacc
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea' (by have := harea'.1; omega)

set_option maxHeartbeats 4000000 in
/-- **A call of `st_mk_app_swk`** (`mkAppSwkC2`, the maker entered in the middle of T_APP's probe for `app c1 c2`)
from a state framed 24 bytes below the entry (the three pushed words), with the ghost state `ls`, `Mem3` at it and
the probe's registers (`SwkRegs` at the probe count `d`): after its return the continuation gets the maker's answer
in `rax`, the new ghost state (`LS.OK.ofMk`, the other tables kept by `hkeep`; a 12-byte node has no cache word,
`cacheWords2 = []`) and `Mem3` at it; a give-up of the maker is the walk's. -/
theorem swk_call3 {V : Tables2} {N n : Nat} {x : LPArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {c1 c2 d : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp} {e : Int64}
    (hc : ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2.Meets 0 e)
    (hkeep : ∀ {st st' : Store} {img img' : StoreImg2} {vi : V.Img} {f a h : Handle},
      Store.mkApp2 st f a = some (h, st') → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
      V.ok st img vi → V.ok st' img' vi)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hF : Frame V N x t 24 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hargs : ConLecheX86.F2.Prove.Store.MkApp.SwkRegs ⟨⟨ls.st, ls.img, c1, c2⟩, d⟩ s)
    (hP : P ⊢ Mem3 x R ra t ls)
    (hret : ∀ (s' : MachineData) (r : Nat) (st' : Store) (img' : StoreImg2),
        (afterCall s s').regs.rax.toBitVec.toNat = r → Store.mkApp2 ls.st c1 c2 = some (r, st') → r < 2 ^ 32 →
        LS.OK x t.regs.r14.toBitVec ⟨st', img', ls.vi, ls.ws⟩ →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem3 x R ra t ⟨st', img', ls.vi, ls.ws⟩))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCb V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, -, -, -, h14, h15, hdf, hkept, ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, hfit⟩, -⟩,
    ⟨hsacc, -, -, -, harea⟩, hal⟩, hlim⟩ := hF
  have hd1 : (ls.st.decodeE c1).isSome := hargs.2.1
  have hd2 : (ls.st.decodeE c2).isSome := hargs.2.2.1
  have hkids : ls.st.KidsOK (.e (.app c1 c2)) := ⟨hd1, hd2⟩
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 1048576 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hs24 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 32 := by
    rw [BitVec.toNat_sub, hs24]; simp only [BitVec.toNat_ofNat]; omega
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) :=
    stackCells_split (by omega)
  have hm3 : ∀ ls' : LS V, Mem3 x R ra t ls' = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      Pushed3 x t ∗ StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls'.img ∗ V.cells t.regs.r14.toBitVec ls'.vi ∗
        x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase ls'.ws) ∗ R) :=
    fun _ => rfl
  refine wpS_callR' htgt hc (x := ⟨⟨ls.st, ls.img, c1, c2⟩, d⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R)) (D := 8) (by omega) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R)))
    rw [hm3, ← hsp, hsplit, h15, h14]
    xent
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    omega
  · exact hargs
  ·
    intro s' _
    refine wpS_open fun st' => wpS_open fun img' => wpS_pure ?_
    rintro ⟨hrun, hok', hg⟩
    have hi : ls.st.intern2 (.e (.app c1 c2)) = some ((afterCall s s').regs.rax.toBitVec.toNat, st') := hrun
    have hvok' := hkeep hrun hls.img hok' hg hls.vok
    have hOK := LS.OK.ofMk hls hkids hi hok' hvok' hls.vacc hg (by
      intro w hw; exact absurd hw (List.not_mem_nil))
    have hsp2 := ConLecheX86.Link.intern2_spec hls.img.wf hkids hi
    have hdr : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome :=
      ConLecheX86.Prove.Walk.decodeE_isSome_view hsp2.1
        (ConLecheX86.Prove.Walk.viewE_of_nodeE hsp2.2.2.1)
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdr).2.2
    refine wpS_ent ?_ (hret s' _ st' img' rfl hrun h32 hOK)
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed3 x t ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase ls.ws) ∗ R))) ⊢ _
    rw [hm3, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨ha, -, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh (by rw [ha]; exact GiveUp.exhausted) (h14'.trans h14) (h15'.trans h15) hdf'
      (kept_trans hkept hkept') (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
    rw [h15, h14]; exact hsacc.of_grow hls.step.1
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact harea'.guard (slack := 0) (by have := harea'.1; omega)

end ConLecheX86.F2.Prove.F5c.ILPGo.App

namespace ConLecheX86.F2.Prove.F5c.ILPGo

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo.App

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_app {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.app f a) := by
  xenter hk
  obtain ⟨⟨hF, h13, hmiss⟩, hv, hfh, hah⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, ⟨⟨hpx, hmemo, -, -, -, -, -, -, -⟩, -⟩, ⟨hsacc, hvacc, -, -, -⟩, -⟩,
    -⟩ := hF
  refine wpS_ent (mem3_memA3 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
  have hB : WrOK s.regs.r15.toBitVec (4 * x.img.us.length) := h15 ▸ hsacc.arena
  obtain ⟨-, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hpx.1 hv
  have hspan' : hOf t + 3 ≤ x.img.us.length := hspan
  have hfld' : x.img.us.getD (hOf t + 1) 0#32 = BitVec.ofNat 32 f ∧
      x.img.us.getD (hOf t + 2) 0#32 = BitVec.ofNat 32 a := hfld
  have hr13 : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hf32 : f < 2 ^ 32 := Nat.lt_trans hfh hh32
  have r0 := memA3_rd (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x)
    (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) (hOf t + 1)
    (by rw [ofArgs_img]; omega) (addr := s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64)
    (by rw [ix_addr _ _ _ _ hr13, show 4 * hOf t + 4 = 4 * (hOf t + 1) by omega]) (v := BitVec.ofNat 32 f)
    (by rw [ofArgs_img]; exact hfld'.1)
  have a0 : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 4#64) 4 := arena_rd hB hr13 (by omega)
  obtain ⟨kf, -⟩ := kids_app hpx.1.wf hv
  have hfl := (ConLecheX86.Prove.Store.kid_facts2 hpx.1 kf).2.1
  have r1 := memA3_rd (x := x) (R := R) (ra := ra) (t := t) (ls := LS.ofArgs x)
    (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) f
    (by rw [ofArgs_img]; omega)
    (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 f) * 4#64)
    (by rw [ix_addr0 _ _ f (zx_ofNat hf32)]) (v := x.img.us.getD f 0#32) rfl
  have a1 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 f) * 4#64) 4 :=
    arena_rd0 hB (zx_ofNat hf32) (by omega)
  have hOK0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpx hmemo hvacc
  xrun hk
  ·
    rename_i hz
    have hne : ¬ (x.img.us.getD f 0#32 &&& 512#32 = 0#32) := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have hlpf : x.st.hasLP f = true := by
      cases hb : x.st.hasLP f
      · exact absurd ((lp_iff hpx.1 kf).2 hb) hne
      · rfl
    refine go_call3 (ls := LS.ofArgs x) H X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl)
      hOK0 (zx_ofNat hf32) hf32 kf hlpf
      (memA3_mem3 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
    intro s' ls' hch _
    xrun hk
    xcut (.appF f a ls')
    · exact ⟨⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h13, hmiss⟩, hv, hfh, hah, hch⟩
    · exact hm
  ·
    rename_i hz
    have hcut : x.st.hasLP f = false := (lp_iff hpx.1 kf).1 hz
    xcut (.appF f a (LS.ofArgs x))
    · refine ⟨⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, h13, hmiss⟩, hv, hfh, hah, ?_, ?_, hOK0, ?_⟩
      · show enterM x f (LS.ms x (LS.ofArgs x)) =
          some ((BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat, LS.ms x (LS.ofArgs x))
        rw [zx_ofNat hf32]; exact enter_cut (s := LS.ms x (LS.ofArgs x)) hcut
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat < 2 ^ 32
        rw [zx_ofNat hf32]; exact hf32
      · show ((LS.ofArgs x).st.decodeE (BitVec.setWidth 64 (BitVec.ofNat 32 f)).toNat).isSome
        rw [zx_ofNat hf32]; exact kf
    · exact SepProp.Satisfies.mono (memA3_mem3 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) hm

set_option maxHeartbeats 4000000 in
/-- **The region of `app_f`** (`inst_lparams_go__app_f`): the second child `a` read from unit `h+2` (through `r13`,
still the node), then the first child's answer `f'` to `r13d`; the cutoff test of `a`: cut off it is its own answer,
else the recursive call (which keeps `r13`); both reach `app_a` with `r13 = f'`. -/
theorem r_appF {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a : Nat) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.appF f a ls) := by
  xenter hk
  obtain ⟨⟨hF, h13, hmiss⟩, hv, hfh, hah, ⟨hen, hr32, hls, hdr⟩⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, -⟩, -⟩, ⟨hsacc, -, -, -, -⟩, -⟩,
    -⟩ := hF
  refine wpS_ent (mem3_memA3 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
  have hB : WrOK s.regs.r15.toBitVec (4 * ls.img.us.length) := by
    rw [h15]; exact (hsacc.of_grow hls.step.1).arena
  have hv' := hls.ext.viewE? hv
  obtain ⟨-, hfld, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hls.img hv'
  have hspan' : hOf t + 3 ≤ ls.img.us.length := hspan
  have hfld' : ls.img.us.getD (hOf t + 1) 0#32 = BitVec.ofNat 32 f ∧
      ls.img.us.getD (hOf t + 2) 0#32 = BitVec.ofNat 32 a := hfld
  have hr13 : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have ha32 : a < 2 ^ 32 := Nat.lt_trans hah hh32
  have r0 := memA3_rd (x := x) (R := R) (ra := ra) (t := t) (ls := ls)
    (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec)
    (hOf t + 2) (by omega) (addr := s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 8#64)
    (by rw [ix_addr _ _ _ _ hr13, show 4 * hOf t + 8 = 4 * (hOf t + 2) by omega]) (v := BitVec.ofNat 32 a)
    hfld'.2
  have a0 : RdOK (s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 + 8#64) 4 := arena_rd hB hr13 (by omega)
  obtain ⟨-, ka⟩ := kids_app hpx.1.wf hv
  have ka' := isSome_ext hls.ext ka
  have hal := (ConLecheX86.Prove.Store.kid_facts2 hls.img ka').2.1
  have r1 := memA3_rd (x := x) (R := R) (ra := ra) (t := t) (ls := ls)
    (r := s.regs.rsp.toBitVec) (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) a
    (by omega) (addr := s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 a) * 4#64)
    (by rw [ix_addr0 _ _ a (zx_ofNat ha32)]) (v := ls.img.us.getD a 0#32) rfl
  have a1 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (BitVec.ofNat 32 a) * 4#64) 4 :=
    arena_rd0 hB (zx_ofNat ha32) (by omega)
  have hg1 : GrowsTo x.st s.regs.rax.toBitVec.toNat ls.st := ⟨hls.img.wf, hls.ext, hdr⟩
  have h13' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = s.regs.rax.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  xrun hk
  ·
    rename_i hz
    have hcut : ls.st.hasLP a = false := (lp_iff hls.img ka').1 hz
    xcut (.appA f a s.regs.rax.toBitVec.toNat (LS.ms x ls) ls)
    · refine ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl, h13', hmiss, hv, hfh, hah, hen, hr32, hg1,
        ⟨?_, ?_, hls, ?_⟩, Ext.refl _⟩
      · show enterM x a (LS.ms x ls) = some ((BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat, LS.ms x ls)
        rw [zx_ofNat ha32]; exact enter_cut (s := LS.ms x ls) hcut
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat < 2 ^ 32
        rw [zx_ofNat ha32]; exact ha32
      · show (ls.st.decodeE (BitVec.setWidth 64 (BitVec.ofNat 32 a)).toNat).isSome
        rw [zx_ofNat ha32]; exact ka'
    · exact SepProp.Satisfies.mono (memA3_mem3 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) hm
  ·
    rename_i hz
    have hne : ¬ (ls.img.us.getD a 0#32 &&& 512#32 = 0#32) := by
      intro h; rw [h] at hz; exact absurd hz (by decide)
    have hlpa : ls.st.hasLP a = true := by
      cases hb : ls.st.hasLP a
      · exact absurd ((lp_iff hls.img ka').2 hb) hne
      · rfl
    refine go_call3 (ls := ls) H X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl)
      hls (zx_ofNat ha32) ha32 ka' hlpa
      (memA3_mem3 hsp (congrArg UInt64.toBitVec h15) (congrArg UInt64.toBitVec h14)) ?_
    intro s' ls' hch hext
    xrun hk
    xcut (.appA f a s.regs.rax.toBitVec.toNat (LS.ms x ls) ls')
    · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, h13', hmiss, hv, hfh, hah, hen, hr32, hg1,
        hch, hext⟩
    · exact hm

set_option maxHeartbeats 8000000 in
/-- **The region of `app_a`** (`inst_lparams_go__app_a`): the two answers `f'` (`r13`) and `a'` (`eax`) packed into
the key `pack f' a'` (`r9`), T_APP's home slot of the range key (the high half of `(HC * key) * limit`,
`HomeRange.home_rdx_limit`) probed inline by ONE 64-bit compare of the slot's units h+1, h+2 with the key
(`Key64.u64At_key_iff`). A hit is the node `app f' a'` itself (`MkApp.hit_facts`: `mkApp2` returns it, the
store unchanged; the empty slot reads units 1, 2, and unit 1 holds 0 while a decodable `f'` is at least 2), to `out`;
a miss enters `st_mk_app_swk` at probe 0 (`swk_call3`: no earlier probes, the slot reached is not `app f' a'` by the
failed compare, `Key64.notApp_of_ne64`), then the fall into `out`. Either way `out` gets the model's answer of the
`app` arm (`go_app_run`). -/
theorem r_appA {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' : Nat) (s1 : ILPS) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.appA f a f' s1 ls) := by
  xenter hk
  obtain ⟨hF, h13, hmiss, hv, hfh, hah, h1, hf'32, hg1, ⟨h2, ha'32, hls, hda'⟩, hext⟩ := hpre
  have hF0 := hF
  obtain ⟨hsp, -, -, -, h14, h15, hdf, -, ⟨-, -, ⟨hsacc, -, -, -, -⟩, -⟩, -⟩ := hF
  have hd1 : (ls.st.decodeE f').isSome := isSome_ext hext hg1.2.2
  have hsa2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img := by
    rw [h15, h14]; exact hsacc.of_grow hls.step.1
  obtain ⟨hS, hB, hT, -, -⟩ := id hsa2
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hls.img hd1
  have hsl3 := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hls.img (by omega)
  have hlen : ls.img.tapp.slots.length = ls.img.tapp.n := hls.img.tapp.len
  have hpow : ls.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hls.img.tapp.lg_le
  have hkey : s.regs.rax.toBitVec <<< 32 ||| s.regs.r13.toBitVec = pack f' s.regs.rax.toBitVec.toNat :=
    ConLecheX86.Prove.Store.key_regs h13 rfl hf'32 ha'32
  simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xrun hk
  generalize s.regs.rax.toBitVec <<< 32 ||| s.regs.r13.toBitVec = K at hkey ⊢
  have hhome : ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat)) < ls.img.tapp.n :=
    HotImg.home_lt _ _ hls.img.tapp.lg_pos hls.img.tapp.lg_le
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 ls.img.tapp.limit).unsigned) >>> 64)).toNat = ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat)) := by
    rw [hkey]; exact ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit ls.img.tapp _ (Nat.le_of_lt hls.img.tapp.limit_lt) hls.img.tapp.lg_le
  generalize BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 ls.img.tapp.limit).unsigned) >>> 64) = D at hdx ⊢
  have hidx : (D * 4#64).toNat / 4 = ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat)) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32).toNat + 3 ≤ ls.img.us.length := by
    rw [hidx]; exact hsl3 _ hhome
  have hb4 : (D * 4#64).toNat / 4 < ls.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : ls.img.tapp.slot (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) =
      (BitVec.setWidth 64 (ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32)).toNat := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat, hidx]; rfl
  generalize hvv : ls.img.tapp.slots.getD ((D * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  have hs0 : ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) 0 =
      ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat)) := by
    simp only [HotImg.walk, Nat.add_zero]; exact Nat.mod_eq_of_lt hhome
  xstep 1
  rw [hvv]
  have hb64 : (BitVec.setWidth 64 v).toNat + 1 + 1 < ls.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  have hb64' : (BitVec.setWidth 64 v).toNat + 2 < ls.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  xstep 2
  ·
    rename_i hz
    obtain ⟨hu1, hu2⟩ :=
      (ConLecheX86.Hand.Prove.Walk.Key64.u64At_key_iff (a := s.regs.rax.toBitVec.toNat) hf'32).1 (hz.trans hkey)
    clear hz
    rw [← hslot] at hu1 hu2
    have hmk := ConLecheX86.F2.Prove.Store.MkApp.hit_facts
      (x := ⟨ls.st, ls.img, f', s.regs.rax.toBitVec.toNat⟩) hls.img hhome hf2 hf'32 ha'32 hu1 hu2
    rw [hslot] at hmk
    xcut (.out (BitVec.setWidth 64 v).toNat ls)
    · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl,
        go_app_run hmiss hv hfh hah h1 h2 (internF2_of (s := LS.ms x ls) hmk), rfl,
        by rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; exact v.isLt, hls⟩
    · rw [h14, h15] at hm
      simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
  ·
    rename_i hne
    have hna : ConLecheX86.F2.Prove.Store.MkApp.NotApp ls.img.us
        (ls.img.tapp.slot (ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) 0)) f'
        s.regs.rax.toBitVec.toNat := by
      rw [hs0, hslot]; exact ConLecheX86.Hand.Prove.Walk.Key64.notApp_of_ne64 hkey hf'32 hne
    clear hne
    xrun hk
    refine App.swk_call3 (c1 := f') (c2 := s.regs.rax.toBitVec.toNat) (d := 0) H.callees.swk H.callees.keep.app
      X86WP.tgt_label (frame_mv hF0 rfl rfl rfl rfl rfl rfl hdf rfl rfl rfl rfl) hls ?_ ?_ ?_
    · refine ⟨hls.img, hd1, hda', hkey, rfl, ?_, ?_, ?_, fun _ => hna,
        fun e he => absurd he (Nat.not_lt_zero e)⟩
      · show D.toNat = ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) 0
        rw [hdx, hs0]
      · show 0 < ls.img.tapp.n
        omega
      · show (BitVec.setWidth 64 v).toNat =
          ls.img.tapp.slot (ls.img.tapp.walk (ls.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey ls.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) 0)
        rw [hs0, hslot]
    · rw [h14, h15]
      simp only [Mem3, LSCells, StoreCells2, HotCellsApp2, HotCells]
      xent
    · intro s' r st' img' hr hrun h32 hOK
      xrun hk
      xcut (.out r ⟨st', img', ls.vi, ls.ws⟩)
      · exact ⟨frame_mv hF0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
          go_app_run hmiss hv hfh hah h1 h2 (internF2_of (s := LS.ms x ls) hrun), hr, h32, hOK⟩
      · exact hm

end ConLecheX86.F2.Prove.F5c.ILPGo

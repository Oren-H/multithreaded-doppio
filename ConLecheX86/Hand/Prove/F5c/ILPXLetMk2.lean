import ConLecheX86.Hand.Prove.F5c.ILPXLetH2
import ConLecheX86.Prove.F5c.ILPGoLet

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.Prove.F5c (LPLists WalkCells StackCells)
open ConLecheX86.Prove.F5c.ILPGo (any_absorb stackCells_room)
open ConLecheX86.Prove.F5c.ILPGo.Let (open_post open_pure)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Let

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx

variable [XHost]

/-! ## A maker call -/

/-- The frame a maker call keeps (the return cell, the pushed words, the lists, the limit and walk words, the
caller's frame). -/
def FrM {V : Tables2} (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (S r : BitVec 64) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) : SepProp :=
  ((r + 56#64) ↦₆₄ ra.toBitVec) ∗ (((r + 48#64) ↦₆₄ keyOf t) ∗ ((r + 40#64) ↦₆₄ lxOff x (keyOf t)) ∗
    ((r + 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 24#64) ↦₆₄ w3) ∗ ((r + 16#64) ↦₆₄ w2) ∗
    ((r + 8#64) ↦₆₄ w1) ∗ (r ↦₆₄ w0)) ∗
    ((x.L.cells ∗ LimitCell S x.lim ∗ WalkCells S x.gen x.wbase x.ws ∗ LxTCells S x.lxb ls.lxws) ∗ R)

theorem mk_pre_at {V : Tables2} (need : Store → StoreImg2 → MachineData → Prop)
    (model : Store → MachineData → Option (Handle × Store)) (fw : List Nat) (y : MkArgs2 V) (s : MachineData) :
    (mkVC2 V need model fw).pre y (callEntry s 0).noMem =
      StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec y.img ∗ V.cells s.regs.r14.toBitVec y.vi ∗ emp := rfl

theorem mk_post_at {V : Tables2} (need : Store → StoreImg2 → MachineData → Prop)
    (model : Store → MachineData → Option (Handle × Store)) (fw : List Nat) (y : MkArgs2 V) (s s' : MachineData) :
    (mkVC2 V need model fw).post y (callEntry s 0).noMem (afterCall s s').noMem =
      (∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img,
        ⌜model y.st (callEntry s 0).noMem = some ((afterCall s s').regs.rax.toBitVec.toNat, st') ∧
          StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc s.regs.r14.toBitVec vi' ∧ Grow2 y.img img' ∧
          (∀ w ∈ fw, Fresh02 y.img img' (afterCall s s').regs.rax.toBitVec.toNat w) ∧
          (Store.PadsOK2 y.st y.img.us → Store.PadsOK2 st' img'.us)⌝ ∗
        (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗ V.cells s.regs.r14.toBitVec vi' ∗ emp)) := rfl

set_option maxHeartbeats 4000000 in
theorem mk_call {V : Tables2} {dm N : Nat} (H : Hyps V dm N) {need : Store → StoreImg2 → MachineData → Prop}
    {model : Store → MachineData → Option (Handle × Store)} {fw : List Nat} {e : Int64}
    (hc : (mkVC2 V need model fw).Meets dm e) {x : GXArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {ls : LS V} {B S r w0 w1 w2 w3 : BitVec 64}
    (htgt : ∀ m, SepProp.Satisfies (M7 x R ra t B S r ls w0 w1 w2 w3) m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hA : Frame V N x t 56 s) (hB : s.regs.r15.toBitVec = B) (hS : s.regs.r14.toBitVec = S)
    (hr : s.regs.rsp.toBitVec = r) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hneed : need ls.st ls.img (callEntry s 0).noMem)
    (hE : ∀ (a' : Int64) (s'' : MachineData), GiveUp a' → s''.regs.r14 = t.regs.r14 → s''.regs.r15 = t.regs.r15 →
      s''.df = false → Kept t s'' → s''.dmem ⊨ anyHeap ∗ R → E a' s'')
    (hret : ∀ (s' : MachineData) (st' : Store) (img' : StoreImg2) (vi' : V.Img),
      model ls.st (callEntry s 0).noMem = some ((afterCall s s').regs.rax.toBitVec.toNat, st') →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc t.regs.r14.toBitVec vi' → Grow2 ls.img img' →
      (∀ w ∈ fw, Fresh02 ls.img img' (afterCall s s').regs.rax.toBitVec.toNat w) →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (M7 x R ra t B S r ⟨st', img', vi', ls.lxws⟩ w0 w1 w2 w3))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s
      (SepProp.Satisfies (M7 x R ra t B S r ls w0 w1 w2 w3)) := by
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, ⟨tdf, ⟨hargs, hN⟩, hacc, hal⟩, hlim⟩ := hA
  obtain ⟨hpre, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec0, hlp0, hfit⟩ := hargs
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := hacc
  have hsl : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hdm := H.callees.dm_le
  have htl := t.regs.rsp.toBitVec.isLt
  have hlo := harea.1
  have hrn : r.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [← hr, hsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hr8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlor : x.lo.toNat ≤ r.toNat := by lia
  have harea' : StackArea x.lo (r - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = r - 8#64 by rw [← hr, hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrsp8 : s.regs.get64 .rsp - 8 = r - 8#64 := by rw [← hr]; rfl
  refine wpS_callR' htgt hc (x := (⟨ls.st, ls.img, ls.vi⟩ : MkArgs2 V)) (F := FrM x R ra t S r ls w0 w1 w2 w3)
    (D := r.toNat - x.lo.toNat) (by lia) (by lia) ?_ ?_ hdf ⟨hls.img, hls.vok, hneed⟩ ?_ ?_ ?_ ?_
  ·
    rw [mk_pre_at]
    simp only [M7, FrM, sc_eq]
    rw [hB, hS, show s.regs.get64 .rsp = r from hr, ← stackCells_room x.lo r hlor]
    xent
  ·
    rw [hr]; lia
  ·
    intro s' _ mm hmm
    rw [mk_post_at] at hmm
    obtain ⟨st', hmm⟩ := open_post hmm
    obtain ⟨img', hmm⟩ := open_post hmm
    obtain ⟨vi', hmm⟩ := open_post hmm
    obtain ⟨⟨hmod, hok', hvok', hvacc', hg', hfw', -⟩, hmm⟩ := open_pure hmm
    rw [h14] at hvacc'
    refine hret s' st' img' vi' hmod hok' hvok' hvacc' hg' hfw' mm ?_
    simp only [M7, FrM, sc_eq] at hmm ⊢
    rw [hB, hS, show s.regs.get64 .rsp = r from hr, ← stackCells_room x.lo r hlor] at hmm
    xsep hmm
  ·
    intro ra' a' s'' hg hm''
    obtain ⟨rfl, -, hg14, hg15, hgdf, hgk⟩ := hg
    refine hE _ s'' GiveUp.exhausted (hg14.trans h14) (hg15.trans h15) hgdf
      (ConLecheX86.Prove.Exit.kept_trans hkept (hgk : Kept s s'')) ?_
    exact any_absorb (any_absorb (any_absorb hm''))
  ·
    refine ⟨?_, ?_, trivial⟩
    · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
      rw [h15, h14]; exact hsacc.of_grow hls.step.1
    · show V.acc s.regs.r14.toBitVec ls.vi
      rw [h14]; exact hls.vacc
  ·
    rw [hrsp8]
    exact StackArea.guard (slack := dm) harea' (by lia)

/-! ## The ends and the made handles -/

/-- A give-up inside a region: the walk's give-up end. -/
theorem giveup_E {V : Tables2} {N : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {n : Nat}
    (a' : Int64) (s'' : MachineData) (hg : GiveUp a') (h14 : s''.regs.r14 = t.regs.r14)
    (h15 : s''.regs.r15 = t.regs.r15) (hdf : s''.df = false) (hk : Kept t s'') (hm : s''.dmem ⊨ anyHeap ∗ R) :
    Runs a' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n) :=
  Runs.done (Or.inl (go_exh hg h14 h15 hdf hk hm))

omit [XHost] in
/-- A made node's handle (the store's find-first `internE2`) is below `2^32`. -/
theorem internE_lt32 {st st' : Store} {v : NodeE} {r : Handle} (hwf : st.WF) (hwf' : st'.WF)
    (hi : st.internE2 v = some (r, st')) : r < 2 ^ 32 := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨-, -, -, rfl, rfl⟩
  · exact (handle_bounds hwf ((hwf.index _ r).mp hidx)).2
  · exact (handle_bounds hwf' (ConLecheX86.Link.addNode2_node_place _ _)).2

end ConLecheX86.Hand.Prove.F5c.ILPX.Let

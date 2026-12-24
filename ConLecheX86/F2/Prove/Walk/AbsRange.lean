import ConLecheX86.Prove.Walk.AbsRange
import ConLecheX86.F2.Prove.Walk.AbsSelf
import ConLecheX86.F2.Prove.Walk.AbsGoEnds
import ConLecheX86.F2.Prove.Walk.AbsGoHEnds
import ConLecheX86.Prove.Walk.Wrap
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Mech.Conseq
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.AbsRange
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsRange

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsCode

variable [XHost]

/-! ## The cut table -/

/-- The facts of the entry `t` (register-free in `s`). -/
def RangeEntry (V : Tables2) (m dd : Nat) (x : LooseArgs V) (t : MachineData) : Prop :=
  (walkAbsRangeC V m dd).args x t ∧ (walkAbsRangeC V m dd).acc x t ∧ StackOK (dd + 16) t ∧ dd + 16 < 2 ^ 64 ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at a cut: the return cell, the whole reservation, the walk's cells at the generation `g` and the
area `ws`, the caller's frame. -/
def RangeMem (V : Tables2) (dd : Nat) (x : LooseArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : BitVec 32) (ws : List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      LiftCells t.regs.r14.toBitVec x.lim g x.wbase ws) ∗ R)

def rangeCuts (V : Tables2) (m dd : Nat) (x : LooseArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts RangeCut where
  lab
    | .entry => "abs_range" | .run .. => "abs_range__run"
  pre
    | .entry => fun s => RangeRegs t s ∧ RangeEntry V m dd x t
    | .run g ws => fun s => RangeRegs t s ∧ RangeEntry V m dd x t ∧ t.regs.rdx.toBitVec.toNat ≠ 0 ∧
        absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false ∧
        t.regs.rsi.toBitVec.toNat < 2 ^ 28 ∧ t.regs.rdx.toBitVec.toNat < 2 ^ 28 ∧
        t.regs.rcx.toBitVec.toNat < absLim ∧ ws.length = aWords ∧
        MemoOK (AbsP t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.st) absWalkKind g ws ∧ StampsLe g ws ∧
        ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws g ws
  mem
    | .entry => fun _ => SepProp.Satisfies (RangeMem V dd x R ra t x.gen x.ws)
    | .run g ws => fun _ => SepProp.Satisfies (RangeMem V dd x R ra t g ws)
  meas
    | .entry => fun _ => 2 | .run .. => fun _ => 1

/-! ## The stack -/

/-! ## The two ways out -/

/-- **A give-up of `abs_range`**: the contract's end. -/
theorem rAbs_end {V : Tables2} {m dd : Nat} {x : LooseArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (walkAbsRangeC V m dd).Outcome (dd + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- **The post of `abs_range`** from the five ghost values, the facts and the cells. -/
theorem rAbs_post_of {V : Tables2} {m dd : Nat} {x : LooseArgs V} {t st : MachineData} (st' : Store)
    (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (hp : absRangeWF2 memoAlways x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat
        t.regs.rcx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws') ⊢ (walkAbsRangeC V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (SepProp.pure_intro hp)))))

/-- **A return of `abs_range`**: the return cell and the reservation back, the post beside `R`. -/
theorem rAbs_ret {V : Tables2} {m dd : Nat} {x : LooseArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd + 16 ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((walkAbsRangeC V m dd).post x t.noMem st.noMem ∗ R))) :
    (walkAbsRangeC V m dd).Outcome (dd + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## The model at the three tops -/

omit [XHost] in
/-- `k = 0`: the model returns `e` and the store. -/
theorem rAbs_zero {st : Store} {e d c : Nat} :
    absRangeWF2 memoAlways st e d 0 c = some (e, st) := by
  unfold absRangeWF2; rfl

omit [XHost] in
/-- The text's cutoff holds: the model returns `e` and the store. -/
theorem rAbs_tcut {st : Store} {e d k c : Nat} (hcut : absTCut st d e = true) :
    absRangeWF2 memoAlways st e d k c = some (e, st) := by
  unfold absRangeWF2
  by_cases h0 : k = 0
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_left (absCut_of_absTCut hcut)]

omit [XHost] in
theorem rAbs_walk {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome) {d k c : Nat}
    (h0 : k ≠ 0) (hc : c < absLim) (hd28 : d < 2 ^ 28) (hk28 : k < 2 ^ 28) {p : Handle × Store}
    (hrun : awr d k e c st = some p) : absRangeWF2 memoAlways st e d k c = some p :=
  ConLecheX86.F2.Prove.Walk.absRangeW_of_awr memoAlways hwf hd h0 hc hd28 hk28 hrun

omit [XHost] in
/-- Past the two tests, below the bound: the model's answer is the walk with the model's cut (`awrE`), on
every success of it (the cut: the node and the store; else `rAbs_walk`). -/
theorem rAbs_walkE {st : Store} (hwf : st.WF) {e : Handle} (hd : (st.decodeE e).isSome) {d k c : Nat}
    (h0 : k ≠ 0) (hc : c < absLim) (hd28 : d < 2 ^ 28) (hk28 : k < 2 ^ 28) {p : Handle × Store}
    (hrun : awrE d k e c st = some p) : absRangeWF2 memoAlways st e d k c = some p := by
  rw [awrE] at hrun
  by_cases hcut : absCut st d e = true
  · rw [if_pos hcut] at hrun
    rw [← hrun]
    unfold absRangeWF2
    rw [ite_eq_right h0, ite_eq_left hcut]
  · rw [if_neg hcut] at hrun
    exact rAbs_walk hwf hd h0 hc hd28 hk28 hrun

omit [XHost] in
/-- The F_FVAR test (mask `256`): the header UNIT and `256`. -/
theorem rAbs_fvb32 (u : BitVec 32) : (u &&& 256#32 = 0#32) ↔ ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 u) 8 1 = 0 := by
  have e : BitVec.setWidth 32 (BitVec.setWidth 64 u) = u := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; have := u.isLt; lia
  have := ConLecheX86.Prove.Walk.AbsRange.rAbs_fvb (BitVec.setWidth 64 u)
  rwa [e] at this

omit [XHost] in
/-- The F_FVAR bit of the header unit clear iff `fvCut`. -/
theorem rAbs_fv_iff {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (img.us.getD h 0#32 &&& 256#32 = 0#32) ↔ fvCut st h = true := by
  rw [rAbs_fvb32, AbsGo.cut_fv]
  have hfv : (ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 = 1) = (st.hasFV h = true) := AbsGo.fv_bit hok hv
  have hlt : ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 < 2 := by unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)
  cases hb : st.hasFV h
  · rw [hb] at hfv
    have : ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 ≠ 1 := fun e => by rw [e] at hfv; simp at hfv
    simp only [Bool.not_false, iff_true]
    lia
  · rw [hb] at hfv
    have : ConLecheX86.Prove.Store.fld (BitVec.setWidth 64 (img.us.getD h 0#32)) 8 1 = 1 := by rw [hfv]
    simp only [Bool.not_true, Bool.false_eq_true, iff_false]
    lia

omit [XHost] in
theorem rAbs_mask (r : BitVec 64) :
    BitVec.setWidth 32 (if r.ult 8#64 = false then 2048#64 else 256#64) = ConLecheX86.F2.Prove.Walk.AbsGoH.tmask r.toNat := by
  unfold ConLecheX86.F2.Prove.Walk.AbsGoH.tmask
  by_cases h : r.toNat < 8
  · have hu : r.ult 8#64 = true := by simp [BitVec.ult]; lia
    rw [hu, ite_eq_left h]; decide
  · have hu : r.ult 8#64 = false := by simp [BitVec.ult]; lia
    rw [hu, ite_eq_right h]; decide

omit [XHost] in
/-- The F_FVAR bit set: past the cutoff. -/
theorem rAbs_cutF {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) (hb : (img.us.getD h 0#32 &&& 256#32 == 0#32) = false) :
    fvCut st h = false := by
  have hn : ¬ (img.us.getD h 0#32 &&& 256#32 = 0#32) := fun h0 => by rw [h0] at hb; exact absurd hb (by decide)
  rw [rAbs_fv_iff hok hv] at hn
  exact Bool.eq_false_iff.mpr hn

/-! ## Opening a callee's post inside `wpS` -/

omit [XHost] in
theorem rAbs_lt28 {a : BitVec 64} (h : a >>> 28 = 0#64) : a.toNat < 2 ^ 28 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this
  have := a.isLt
  lia

omit [XHost] in
/-- The text's test `(d | k) >> 28 = 0`: both below `2^28`. -/
theorem rAbs_or28 {a b : BitVec 64} (h : (a ||| b) >>> 28 = 0#64) : a.toNat < 2 ^ 28 ∧ b.toNat < 2 ^ 28 := by
  rw [BitVec.ushiftRight_or_distrib, BitVec.or_eq_zero_iff] at h
  exact ⟨rAbs_lt28 h.1, rAbs_lt28 h.2⟩

/-! ## The regions -/

set_option maxHeartbeats 1000000 in
/-- **The region of the entry**: `k = 0` or the cutoff returns `e` with the store unchanged; `(d | k) >> 28 ≠ 0`
or the cursor at the bound give up; the bump without carry goes on to `abs_range__run` at `gen + 1`
(`memo_bump`); the carry calls `walk_wrap` and goes on at the generation 1 and the area `clearStamps ws`
(`memo_wrap`). -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (x : LooseArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr16, hstkb⟩, ⟨hacc, hvacc, hwA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some v := by rw [hdi]; exact hv
  have hdec' : (x.st.decodeE s.regs.rdi.toBitVec.toNat).isSome := by rw [hdi]; exact hdec
  have hk32 := kid_facts2 hiok hdec
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; lia
  have hrdi2 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hk32.2.2
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
    rw [hdi]; simp only [BitVec.toNat_setWidth]; lia
  simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact rAbs_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      xend
      exact rAbs_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      have hne : t.regs.rdx.toBitVec.toNat ≠ 0 := by rw [← hdx]; exact rAbs_ne0 ‹_›
      have hnz := ‹(x.img.us.getD _ 0#32 &&& _ == 0#32) = false›
      rw [rAbs_mask] at hnz
      have hcut : absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false := by
        rw [← hdi, ← hsi]; exact ConLecheX86.F2.Prove.Walk.AbsGoH.tcut_false hiok hv' hdec' _ hnz
      have hdk := rAbs_or28 (a := s.regs.rsi.toBitVec) (b := s.regs.rdx.toBitVec) ‹_›
      have h28d : t.regs.rsi.toBitVec.toNat < 2 ^ 28 := by rw [← hsi]; exact hdk.1
      have h28k : t.regs.rdx.toBitVec.toNat < 2 ^ 28 := by rw [← hdx]; exact hdk.2
      have hc : t.regs.rcx.toBitVec.toNat < absLim := by rw [← hcx]; exact absLim_ult ‹_›
      have hnc := rAbs_nc ‹_›
      have hb := memo_bump hsl hnc
      xcut (.run (x.gen + 1#32) x.ws)
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hne, hcut, h28d, h28k, hc, hlen,
          hb.1 _ _ (by decide), hb.2.1, fun k hk _ => LiveFrom.bump hk hsl hnc⟩
      · simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
        xsep hm
    ·
      have h0 : t.regs.rdx.toBitVec.toNat = 0 := by rw [← hdx]; exact rAbs_eq0 ‹_›
      xend
      refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rAbs_post_of x.st x.img x.vi x.gen x.ws
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax, h0]; exact rAbs_zero,
            hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm
    ·
      have hz := ‹x.img.us.getD _ 0#32 &&& _ = 0#32›
      rw [rAbs_mask] at hz
      have hcut : absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = true := by
        rw [← hdi, ← hsi]; exact (ConLecheX86.F2.Prove.Walk.AbsGoH.tcut_iff hiok hv' hdec' _).1 hz
      xend
      refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (rAbs_post_of x.st x.img x.vi x.gen x.ws
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax]; exact rAbs_tcut hcut,
            hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm
    ·
      have hne : t.regs.rdx.toBitVec.toNat ≠ 0 := by rw [← hdx]; exact rAbs_ne0 ‹_›
      have hnz := ‹(x.img.us.getD _ 0#32 &&& _ == 0#32) = false›
      rw [rAbs_mask] at hnz
      have hcut : absTCut x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat = false := by
        rw [← hdi, ← hsi]; exact ConLecheX86.F2.Prove.Walk.AbsGoH.tcut_false hiok hv' hdec' _ hnz
      have hdk := rAbs_or28 (a := s.regs.rsi.toBitVec) (b := s.regs.rdx.toBitVec) ‹_›
      have h28d : t.regs.rsi.toBitVec.toNat < 2 ^ 28 := by rw [← hsi]; exact hdk.1
      have h28k : t.regs.rdx.toBitVec.toNat < 2 ^ 28 := by rw [← hdx]; exact hdk.2
      have hc : t.regs.rcx.toBitVec.toNat < absLim := by rw [← hcx]; exact absLim_ult ‹_›
      have hwr := memo_wrap hlen
      xcallHe hwrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
      case Fw =>
        exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dd) dd ∗
          StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ R
      case hd => lia
      case hmem =>
        simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
          emp_sepConj, StoreCells2, HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs => exact ⟨hlen, hnw⟩
      case hacc => exact ⟨hwA, hwS.sub 532 4 (by lia), RdOK.of_wr (hwS.sub 928 8 (by lia))⟩
      case hstk =>
        show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rAbs_stk hstk (by lia)
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s' hres
        obtain ⟨-, hdi', hsi', hdx', hcx', -, -⟩ := hres
        simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
        xrun hk
        xcut (.run 1#32 (clearStamps x.ws))
        · exact ⟨⟨hsp, hsaved, rfl, hkept, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx, hcx'.trans hcx⟩, hE, hne,
            hcut, h28d, h28k, hc, (length_clearStamps _).trans hlen, hwr.1 _ _ (by decide), hwr.2.1,
            fun k hk _ => LiveFrom.wrap hk hlen⟩
        · simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
          simp only [StoreCells2, HotCellsApp2, HotCells] at hm
          xsep hm

omit [XHost] in
/-- `cmpl $8, %r13d` on `r13 = d | k << 32`, `jae` not taken: `d < 8`. -/
theorem rAbs_lt8 {r : BitVec 64} {d k : Nat} (hr : r.toNat = d + k * 2 ^ 32) (hd : d < 2 ^ 32)
    (h : (BitVec.setWidth 32 r).ult 8#32 = true) : d < 8 := by
  have hlow : (BitVec.setWidth 32 r).toNat = d := by
    simp only [BitVec.toNat_setWidth]; rw [hr]; lia
  simp [BitVec.ult, hlow] at h; lia

omit [XHost] in
/-- `cmpl $8, %r13d` on `r13 = d | k << 32`, `jae` taken: `8 ≤ d`. -/
theorem rAbs_ge8 {r : BitVec 64} {d k : Nat} (hr : r.toNat = d + k * 2 ^ 32) (hd : d < 2 ^ 32)
    (h : (BitVec.setWidth 32 r).ult 8#32 = false) : 8 ≤ d := by
  have hlow : (BitVec.setWidth 32 r).toNat = d := by
    simp only [BitVec.toNat_setWidth]; rw [hr]; lia
  simp [BitVec.ult, hlow] at h; lia

set_option maxHeartbeats 1000000 in
/-- **The region of `abs_range__run`**: `pushq %r13`, `r13` = `d | k << 32`, `rsi` = c, then `cmpl $8, %r13d`:
below `8` the call of `abs_go` (`absGoC`, whose entry clause `fvCut` is the text's cut below `8`,
`absTCut_lt`), from `8` the call of `abs_goh` at `abs_range__hi` (`absGoHC`, entry clause `absHCut`), each at the
reservation `dd` (the generation `g`, the area `ws`: every slot of kind 2 dead), `popq %r13`, the return with
the model's result (`rAbs_walk`). A give-up of either callee ends the region. -/
theorem r_run {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hgo : (absGoC V mk dd).Meets dd (Kraken.Labels.label! "abs_go"))
    (hgoh : (absGoHC V mk dd).Meets dd (Kraken.Labels.label! "abs_goh")) (x : LooseArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) :
    (rangeCuts V mk dd x R ra t).Region ((walkAbsRangeC V mk dd).Outcome (dd + 16) x R ra t) (.run g ws) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hcx⟩, hE, hne, hcut, h28d, h28k, hc, hwl, hmemo, hsg, hlive⟩ :=
    hpre
  have h32d : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by lia
  have h32k : t.regs.rdx.toBitVec.toNat < 2 ^ 32 := by lia
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr16, hstkb⟩, ⟨hacc, hvacc, hwA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  obtain ⟨hr8, hw8⟩ := AbsGo.stack_top hstk (n := 8) (by lia)
  rw [← hsp] at hr8 hw8
  have h13v : (s.regs.rsi.toBitVec ||| s.regs.rdx.toBitVec <<< 32).toNat =
      t.regs.rsi.toBitVec.toNat + t.regs.rdx.toBitVec.toNat * 2 ^ 32 := by
    rw [hsi, hdx]; exact rAbs_r13 h32d h32k
  simp only [RangeMem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
  as_aux_lemma =>
    xrun hk
    ·
      have hlt : t.regs.rsi.toBitVec.toNat < 8 := rAbs_lt8 h13v h32d ‹_›
      xcallHe hgo with
        (⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩ : AbsArgs V)
        (frame := F)
      case F =>
        exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [absGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2,
          HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [absGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hvok, h13v, h32d, h32k, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
          by rw [hcx]; exact hc,
          by rw [hdi, ← absTCut_lt (st := x.st) (h := t.regs.rdi.toBitVec.toNat) hlt]; exact hcut,
          hwl, hnw, hmemo, hsg, hlim, ?_⟩
        intro hl
        have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e] at hl ⊢
        have := hstkb (by lia)
        lia
      case hacc =>
        simp only [absGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hvacc, hwA⟩
      case hstk =>
        show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rAbs_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        simp only [absGoC, GiveUpAt, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
        obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
        exact Runs.done (Or.inl (rAbs_end ⟨hg, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm'
          (by xaf)))
      case hret =>
        intro s' _
        refine rAbs_openE fun st' => rAbs_openE fun img' => rAbs_openE fun vi' => rAbs_openE fun ws' =>
          rAbs_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hsg', hlive'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        rw [hdi, hcx] at hrun
        rw [h14] at hvacc'
        simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xend
        refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (rAbs_post_of st' img' vi' g ws'
            ⟨?_, hok', hvok', hvacc', hgr', hlen', hsg', fun k hk hn => (hlive k hk hn).trans (hlive' k hk hn)⟩)))) ?_
        · show _ = some (s'.regs.rax.toBitVec.toNat, st')
          exact rAbs_walk hiok.wf hdec hne hc h28d h28k hrun
        · simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
          xsep hm
    ·
      have hge : 8 ≤ t.regs.rsi.toBitVec.toNat := rAbs_ge8 h13v h32d ‹_›
      xcallHe hgoh with
        (⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, t.regs.rdx.toBitVec.toNat, ws, x.wbase, g, x.lim⟩ : AbsArgs V)
        (frame := Fh)
      case Fh =>
        exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
      case hd => lia
      case hmem =>
        simp only [absGoHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2,
          HotCellsApp2, HotCells]
        rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs =>
        simp only [absGoHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨hiok, hvok, h13v, h32d, h32k, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec,
          by rw [hcx]; exact hc, by rw [hdi]; exact absHCut_false hcut hge, hwl, hnw, hmemo, hsg, hlim, ?_⟩
        intro hl
        have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e] at hl ⊢
        have := hstkb (by lia)
        lia
      case hacc =>
        simp only [absGoHC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [h14, h15]
        exact ⟨hacc, hvacc, hwA⟩
      case hstk =>
        show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rAbs_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        simp only [absGoHC, GiveUpAt, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
        obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
        exact Runs.done (Or.inl (rAbs_end ⟨hg, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm'
          (by xaf)))
      case hret =>
        intro s' _
        refine rAbs_openE fun st' => rAbs_openE fun img' => rAbs_openE fun vi' => rAbs_openE fun ws' =>
          rAbs_pure fun hφ => ?_
        obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hsg', hlive'⟩ := hφ
        simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
        rw [hdi, hcx] at hrun
        rw [h14] at hvacc'
        simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
        xrun hk
        xend
        refine rAbs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
          (SepProp.sepConj_mono_left (rAbs_post_of st' img' vi' g ws'
            ⟨?_, hok', hvok', hvacc', hgr', hlen', hsg', fun k hk hn => (hlive k hk hn).trans (hlive' k hk hn)⟩)))) ?_
        · show _ = some (s'.regs.rax.toBitVec.toNat, st')
          exact rAbs_walkE hiok.wf hdec hne hc h28d h28k hrun
        · simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
          rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
          xsep hm

/-! ## The contract is met -/

theorem absRange_meets_code {k : Nat} (hk : XInfixAt AbsCode.code k) {V : Tables2} {m dd : Nat}
    (hgo : (absGoC V m dd).Meets dd (Kraken.Labels.label! "abs_go"))
    (hgoh : (absGoHC V m dd).Meets dd (Kraken.Labels.label! "abs_goh"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) :
    (walkAbsRangeC V m dd).Meets (dd + 16) (Kraken.Labels.label! "abs_range") := by
  rcases Nat.lt_or_ge (dd + 16) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (rangeCuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk V m dd hwrap x R ra t
      | .run g ws => r_run hk V m dd hgo hgoh x R ra t g ws) .entry rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk, hdd, hal⟩
      hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.AbsRange

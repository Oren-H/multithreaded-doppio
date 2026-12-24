import ConLecheX86.F2.Prove.Walk.LnEnds
import ConLecheX86.F2.Prove.Walk.LiftLoose
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.WkKept
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.F2.Prove.Walk.WkMarkDown
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.LnTop
open ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.LiftLoose ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.LiftLoose (rLoose_lbr2 rLoose_zero rLoose_cut rLoose_walk)
open ConLecheX86.F2.Prove.Walk.LnCode
open ConLecheX86.F2.Prove.Walk.Ln (LS LSCells LnWay LnLeft)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc numW setMark setMark_ok wpS_markDown)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says Memo bwClearC raise_lt raise_ge)

theorem numW_next (N : Nat) : numW N + 65536#32 = numW (N + 1) := by
  unfold numW
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

theorem run_split (r : BitVec 64) {dd : Nat} (h : 64 ≤ dd) (hd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 16)) (dd + 16) = memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 40#64) 8 ∗
      (memRegion (r - 48#64) 8 ∗ (memRegion (r - 56#64) 8 ∗ memRegion (r - 56#64 - BitVec.ofNat 64 (dd - 40)) (dd - 40))))))) := by
  have hr := r.isLt
  have top : ∀ (q : BitVec 64) (n : Nat), 8 ≤ n → n < 2 ^ 64 → memRegion (q - BitVec.ofNat 64 n) n = memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (n - 8)) (n - 8) := fun q n h1 h2 => by
    rw [memRegion_split_top (n := 8) h1 h2]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have e : ∀ a b c : Nat, a + b = c → r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := fun a b c hc => by rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat, hc]
  rw [top r (dd + 16) (by omega) hd, top _ (dd + 16 - 8) (by omega) (by omega), top _ (dd + 16 - 8 - 8) (by omega) (by omega), top _ (dd + 16 - 8 - 8 - 8) (by omega) (by omega),
    top _ (dd + 16 - 8 - 8 - 8 - 8) (by omega) (by omega), top _ (dd + 16 - 8 - 8 - 8 - 8 - 8) (by omega) (by omega), top _ (dd + 16 - 8 - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)]
  simp only [e 8 8 16 rfl, e 16 8 24 rfl, e 24 8 32 rfl, e 32 8 40 rfl, e 40 8 48 rfl, e 48 8 56 rfl]
  rw [show dd + 16 - 8 - 8 - 8 - 8 - 8 - 8 - 8 = dd - 40 by omega]

variable [XHost]

/-- The facts of the entry `t`. -/
def TopEntry (V : Tables2) (m dd : Nat) (x : LnTArgs V) (t : MachineData) : Prop :=
  (lnC V m dd).args x t ∧ (lnC V m dd).acc x t ∧ StackOK (dd + 16) t ∧ dd + 16 < 2 ^ 64 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

def Beside {V : Tables2} (x : LnTArgs V) (S : BitVec 64) : SepProp := LnOld S x.gen x.wbase x.ws ∗ memRegion (S + 3920#64) 8

def TopMem (V : Tables2) (dd : Nat) (x : LnTArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (c : NumSt) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗ LnCells t.regs.r14.toBitVec x.lim c ∗ Beside x t.regs.r14.toBitVec) ∗ R)

structure LeftOK {V : Tables2} (x : LnTArgs V) (t : MachineData) (ls : LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc t.regs.r14.toBitVec ls.vi
  grow : Grow2 x.img ls.img
  num : NumOK ls.nst
  mark : ls.nst.wk.mark = x.nst.wk.mark
  left : LnLeft t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat x.st ls.st

def LeftCells {V : Tables2} (x : LnTArgs V) (t : MachineData) (ls : LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ LnCells t.regs.r14.toBitVec x.lim ls.nst

def LeftAt {V : Tables2} (x : LnTArgs V) (t : MachineData) : SepProp := ∃∗ ls : LS V, ⌜LeftOK x t ls⌝ ∗ LeftCells x t ls

def FullMem {V : Tables2} (dd : Nat) (x : LnTArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    (((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (((t.regs.rsp.toBitVec - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (((t.regs.rsp.toBitVec - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 48#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (((t.regs.rsp.toBitVec - 56#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
        (memRegion (t.regs.rsp.toBitVec - 56#64 - BitVec.ofNat 64 (dd - 40)) (dd - 40) ∗
          ((LeftCells x t ls ∗ (LnOld t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64))) ∗ R)))))))))

inductive TCut (V : Tables2) | entry | go | run (c : NumSt) | full (ls : LS V)

def tcuts (V : Tables2) (m dd : Nat) (x : LnTArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (TCut V) where
  lab
    | .entry => "lift_ln__door" | .go => "lift_ln__go" | .run _ => "lift_ln__run" | .full _ => "lift_ln__full"
  pre
    | .entry => fun s => LooseRegs t s ∧ TopEntry V m dd x t
    | .go => fun s => LooseRegs t s ∧ TopEntry V m dd x t ∧ t.regs.rsi.toBitVec.toNat ≠ 0 ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false
    | .run c => fun s => LooseRegs t s ∧ TopEntry V m dd x t ∧ t.regs.rsi.toBitVec.toNat ≠ 0 ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false ∧
        t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ t.regs.rdx.toBitVec.toNat < satLbr ∧ LnMemo t.regs.rsi.toBitVec.toNat x.st c c ∧ c.wk.mark = x.nst.wk.mark
    | .full ls => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 56#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ TopEntry V m dd x t ∧
        t.regs.rsi.toBitVec.toNat ≠ 0 ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false ∧ t.regs.rdx.toBitVec.toNat < satLbr ∧ LeftOK x t ls
  mem
    | .entry | .go => fun _ => SepProp.Satisfies (TopMem V dd x R ra t x.nst)
    | .run c => fun _ => SepProp.Satisfies (TopMem V dd x R ra t c)
    | .full ls => fun _ => SepProp.Satisfies (FullMem dd x R ra t ls)
  meas
    | .entry => fun _ => 3 | .go => fun _ => 2 | .run _ => fun _ => 1 | .full _ => fun _ => 0

theorem top_end {V : Tables2} {m dd : Nat} {x : LnTArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (lnC V m dd).Outcome (dd + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

theorem top_post {V : Tables2} {m dd : Nat} {x : LnTArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2) (vi' : V.Img) (nst' : NumSt) (hE : (lnC V m dd).args x t.noMem)
    (hp : liftLBWF2 memoAlways x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧ NumOK nst' ∧ nst'.wk.mark = x.nst.wk.mark) :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ LnCells t.regs.r14.toBitVec x.lim nst' ∗ Beside x t.regs.r14.toBitVec) ⊢ (lnC V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right nst' (Entails.sepExists_right x.gen (Entails.sepExists_right x.ws (SepProp.pure_intro
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, Or.inl hp.2.2.2.2.2.2, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2.2⟩))))))

theorem top_ret {V : Tables2} {m dd : Nat} {x : LnTArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd + 16 ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗ ((lnC V m dd).post x t.noMem st.noMem ∗ R))) :
    (lnC V m dd).Outcome (dd + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem turn_split (r : BitVec 64) {dd : Nat} (h : 64 ≤ dd) (hd : dd + 16 < 2 ^ 64) :
    memRegion (r - 16#64 - BitVec.ofNat 64 dd) dd = memRegion (r - 16#64 - BitVec.ofNat 64 64) 64 ∗ memRegion (r - 16#64 - BitVec.ofNat 64 dd) (dd - 64) :=
  memRegion_split_top (n := 64) (d := dd) (r := r - 16#64) h (by lia)

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : LnTArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (tcuts V mk dd x R ra t).Region ((lnC V mk dd).Outcome (dd + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hnok, hlim, hstkb, hr16, h80, hlen, hwf, hstamp⟩, ⟨hacc, hvacc, hwA, hwW⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hlbr := LiftGo.range_half hiok hv
  obtain ⟨-, -, hk32, hk32'⟩ := LiftGo.node_words hiok hv
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    rw [hdi]; have := Node.units_pos (.e v); simp only [Handle] at hk32 ⊢; lia
  have hrdi2 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [hdi]; exact hk32'
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  have hL : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
      (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).toNat = x.st.lbr t.regs.rdi.toBitVec.toNat := by
    rw [rLoose_lbr2, hdi]; exact hlbr
  have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
    rw [hdi]; simp only [BitVec.toNat_setWidth]; lia
  simp only [TopMem, StoreCells2, HotCellsApp2, LnCells]
  rw [← h14, ← h15, ← hsp]
  as_aux_lemma =>
    xrun hk
    ·
      have hne : t.regs.rsi.toBitVec.toNat ≠ 0 := by rw [← hsi]; exact rLoose_ne0 ‹_›
      have hcut : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false :=
        rLoose_cut_sat hL ‹_›
      xcut .go
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut⟩
      · simp only [TopMem, StoreCells2, HotCellsApp2, LnCells]
        rw [← h14, ← h15, ← hsp]
        xsep hm
    ·
      have hne : t.regs.rsi.toBitVec.toNat ≠ 0 := by rw [← hsi]; exact rLoose_ne0 ‹_›
      have hcut : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false := by
        rw [← hdx]; exact rLoose_cut_gt hL ‹_›
      xcut .go
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut⟩
      · simp only [TopMem, StoreCells2, HotCellsApp2, LnCells]
        rw [← h14, ← h15, ← hsp]
        xsep hm
    ·
      have h0 : t.regs.rsi.toBitVec.toNat = 0 := by rw [← hsi]; exact rLoose_eq0 ‹_›
      xend
      refine top_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (top_post x.st x.img x.vi x.nst hE.1
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax, h0]; exact rLoose_zero,
            hiok, hvok, hvacc, Grow2.refl _, hnok, rfl⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, LnCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm
    ·
      have hcut : lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = true := by
        rw [← hdx]; exact rLoose_cut_le hL ‹_› ‹_›
      xend
      refine top_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (top_post x.st x.img x.vi x.nst hE.1
          ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
              rw [hrax]; exact rLoose_cut hcut,
            hiok, hvok, hvacc, Grow2.refl _, hnok, rfl⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, LnCells]
      rw [← h14, ← h15, ← hsp]
      xsep hm

set_option maxHeartbeats 2000000 in
theorem r_go {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) (x : LnTArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (tcuts V mk dd x R ra t).Region ((lnC V mk dd).Outcome (dd + 16) x R ra t) .go := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hnok, hlim, hstkb, hr16, h80, hlen, hwf, hstamp⟩, ⟨hacc, hvacc, hwA, hwW⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  obtain ⟨hwT, hng, hwW2⟩ := id hwA
  rw [← h14] at hwS hwT hng
  rw [← h15] at hwB
  have hS3640 : WrOK (s.regs.r14.toBitVec + 3640#64) 4 := hwS.sub 3640 4 (by decide)
  have hR3640 : RdOK (s.regs.r14.toBitVec + 3640#64) 4 := RdOK.of_wr hS3640
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  have h64 : 64 ≤ dd := by lia
  simp only [TopMem, StoreCells2, HotCellsApp2, LnCells, NumCells]
  rw [← h14, ← h15, ← hsp, rLoose_split _ hd64]
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact top_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      xend
      exact top_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
    ·
      have h32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [← hsi]; exact rLoose_lt32 ‹_›
      have hc : t.regs.rdx.toBitVec.toNat < satLbr := by rw [← hdx]; exact rLoose_sat ‹_›
      have hN := raise_lt hnok.num ‹_›
      have hmm : Memo (Says (2 ^ 32) 65535 (x.nst.num + 1) (LiftNP t.regs.rsi.toBitVec.toNat x.st)) (x.nst.num + 1) { x.nst with num := x.nst.num + 1 } :=
        Memo.start hnok hN fun k r h => Says.oldP (Nat.le_add_left _ _) hN (Nat.lt_succ_self _) k r h
      xcut (.run { x.nst with num := x.nst.num + 1 })
      · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut, h32, hc, ⟨hmm, rfl, rfl⟩, rfl⟩
      · simp only [TopMem, StoreCells2, HotCellsApp2, LnCells, NumCells]
        rw [← h14, ← h15, ← hsp, rLoose_split _ hd64, ← numW_next]
        xsep hm
    ·
      have h32 : t.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [← hsi]; exact rLoose_lt32 ‹_›
      have hc : t.regs.rdx.toBitVec.toNat < satLbr := by rw [← hdx]; exact rLoose_sat ‹_›
      rw [turn_split _ h64 hd64]
      have e16 : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      xcallHe hbw with ({ x.nst with num := x.nst.num + 1 } : NumSt) (frame := Fw)
      case hd => decide
      case hmem =>
        simp only [bwClearC, NumCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, StoreCells2, HotCellsApp2]
        rw [e16, ← numW_next]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => exact hdf
      case hargs => exact ⟨hnok.len, hng⟩
      case hacc => exact ⟨hwS, hwT⟩
      case hstk =>
        show StackAt 64 (s.regs.rsp.toBitVec - 8#64 - 8)
        rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact rLoose_stk hstk (by lia)
      case hend =>
        intro ra' a' s' hends hm'
        obtain ⟨ha, h14', h15', hdf', hk'⟩ := hends
        exact Runs.done (Or.inl (top_end ⟨ha ▸ GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', ConLecheX86.Prove.Exit.kept_trans hkept hk'⟩ hm' (by xaf)))
      case hret =>
        intro s' _
        simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
        obtain ⟨-, -, hdx', hdi', hsi', -, -, htn⟩ := hφ
        have hmm : Memo (Says (2 ^ 32) 65535 1 (LiftNP t.regs.rsi.toBitVec.toNat x.st)) 1 x.nst.cleared :=
          Memo.cleared hnok.wk htn fun k r h => Says.oldP (Nat.le_refl _) (by decide) (by decide) k r h
        xrun hk
        xcut (.run x.nst.cleared)
        · exact ⟨⟨hsp, hsaved, by first | rfl | assumption, Kept.intro, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx⟩, hE, hne, hcut, h32, hc, ⟨hmm, rfl, rfl⟩, rfl⟩
        · simp only [TopMem, StoreCells2, HotCellsApp2, LnCells]
          rw [← h14, ← h15, ← hsp, rLoose_split _ hd64, turn_split _ h64 hd64]
          rw [show ({ x.nst with num := x.nst.num + 1 } : NumSt).cleared = x.nst.cleared from rfl] at hm
          rw [show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
          xsep hm

omit [XHost] in
theorem sat_openL {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64} (hm : m ⊨ A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ (C a ∗ F) := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, ha, h3, h4, hd', rfl, ⟨a, hp⟩, hf⟩, hk⟩ := hm
  dsimp only at hp
  rw [pure_sepConj] at hp
  exact ⟨a, hp.1, _, ⟨h1, _, hd, rfl, ha, h3, h4, hd', rfl, hp.2, hf⟩, hk⟩

theorem wpS_openL {α : Type} {A F : SepProp} {φ : α → Prop} {C : α → SepProp} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ a, φ a → wpS p Q E s (Satisfies (A ∗ (C a ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, ha, hm'⟩ := sat_openL hm; h a ha m hm'

theorem wpS_openGo {V : Tables2} {m dd : Nat} {g : LnArgs V} {u v : MachineData} {A F : SepProp} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    (h : ∀ (st' : Store) (img' : StoreImg2) (vi' : V.Img) (nst' : NumSt), lw g.amount u.regs.rdi.toBitVec.toNat u.regs.rsi.toBitVec.toNat g.st = some (v.regs.rax.toBitVec.toNat, st') →
      StoreImgOK2 st' img' → V.ok st' img' vi' → V.acc u.regs.r14.toBitVec vi' → Grow2 g.img img' → LnMemo g.amount st' g.nst nst' →
      wpS p Q E s (Satisfies (A ∗ ((StoreCells2 u.regs.r15.toBitVec u.regs.r14.toBitVec img' ∗ V.cells u.regs.r14.toBitVec vi' ∗ LnCells u.regs.r14.toBitVec g.lim nst') ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((lnGoC V m dd).post g u v ∗ F))) := by
  intro mm hm
  obtain ⟨h0, ⟨h1, h2, hd, rfl, ha, h3, h4, hd', rfl, ⟨st', img', vi', nst', hp⟩, hf⟩, hk⟩ := hm
  dsimp only at hp
  rw [pure_sepConj] at hp
  obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, hp⟩ := hp
  exact h st' img' vi' nst' p1 p2 p3 p4 p5 p6 mm ⟨_, ⟨h1, _, hd, rfl, ha, h3, h4, hd', rfl, hp, hf⟩, hk⟩

set_option maxHeartbeats 4000000 in
theorem r_run {k : Nat} (hk : XInfixAt code k) {kl : Nat} (hleaf : XInfixAt Whole.leafCode kl) (V : Tables2) (mk dd : Nat)
    (hgo : Whole.MeetsW (lnGoC V mk (dd - 48)) (LnWay (dd - 48)) (dd - 48) (Kraken.Labels.label! "lift_gn")) (x : LnTArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (c : NumSt) :
    (tcuts V mk dd x R ra t).Region ((lnC V mk dd).Outcome (dd + 16) x R ra t) (.run c) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hne, hcut, h32, hc, hmemo, hmk⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hnok, hlim, hstkb, hr16, h80, hlen, hwf, hstamp⟩, ⟨hacc, hvacc, hwA, hwW⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  have h64 : 64 ≤ dd := by lia
  have hrs : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  obtain ⟨hr8, hw8⟩ := LiftGo.stack_top hstk (n := 8) (by lia)
  obtain ⟨hr16', hw16⟩ := LiftGo.stack_top hstk (n := 16) (by lia)
  obtain ⟨hr24, hw24⟩ := LiftGo.stack_top hstk (n := 24) (by lia)
  obtain ⟨hr32, hw32⟩ := LiftGo.stack_top hstk (n := 32) (by lia)
  obtain ⟨hr40, hw40⟩ := LiftGo.stack_top hstk (n := 40) (by lia)
  obtain ⟨hr48, hw48⟩ := LiftGo.stack_top hstk (n := 48) (by lia)
  obtain ⟨hr56, hw56⟩ := LiftGo.stack_top hstk (n := 56) (by lia)
  rw [hrs] at hr8 hw8 hr16' hw16 hr24 hw24 hr32 hw32 hr40 hw40 hr48 hw48 hr56 hw56
  have hS3920 : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hwS.sub 3920 8 (by decide)
  have hR3920 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr hS3920
  have hnz : s.regs.rsp.toBitVec - 64#64 ≠ 0#64 := by
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [← hrs] at h1
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h1
    omega
  simp only [TopMem, Beside, StoreCells2, HotCellsApp2, LnCells]
  rw [← h14, ← h15, hrs, run_split _ h64 hd64]
  as_aux_lemma =>
    xstep 10
    refine Wn.wpS_save (c := c) (F := ?Fs) (S := s.regs.r14.toBitVec) rfl hwS ?hFs ?_
    case hFs => xent
    refine Wn.wpS_entsZero (c := Wn.setKept c c.wk.ents) (F := ?Fz) (S := s.regs.r14.toBitVec) rfl hwS ?hFz ?_
    case hFz => xent
    xstep 2
    refine Whole.wpS_callDoor (D := dd - 40) (d := dd - 48) (W := LeftAt x t) (kl := kl) (by xtgt)
      (hgo.know fun _ u => u.regs.r14 = t.regs.r14 ∧ u.regs.r15 = t.regs.r15 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rdx)
      (x := (⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, Wn.setEnts (Wn.setKept c c.wk.ents) 0#32, .own 0, x.lim⟩ : LnArgs V))
      (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        (((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ (((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s.regs.rdi.toBitVec) ∗
          (((s.regs.rsp.toBitVec - 48#64) ↦₆₄ s.regs.rsi.toBitVec) ∗ (((s.regs.rsp.toBitVec - 56#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ (LnOld s.regs.r14.toBitVec x.gen x.wbase x.ws ∗ R)))))))))
      (by lia) (by lia) hleaf ?hX ?hcell ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
    case hX =>
      rintro R' ra' u st hu ⟨⟨h1, h2, h3, h4, ls, hok, hl, hm⟩, k14, k15, kdi, ksi⟩
      change u.regs.r14 = t.regs.r14 at k14
      change u.regs.r15 = t.regs.r15 at k15
      change u.regs.rdi = t.regs.rdi at kdi
      change u.regs.rsi = t.regs.rdx at ksi
      rw [k14] at hok
      change LnLeft _ u.regs.rdi.toBitVec.toNat u.regs.rsi.toBitVec.toNat _ _ at hl
      rw [kdi, ksi] at hl
      refine ⟨h1, h2, h3, h4, Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm⟩
      refine Entails.sepExists_right ls (entails_trans ?_ (SepProp.pure_intro ⟨hok.img, hok.vok, hok.vacc, hok.grow, hok.memo.1.ok, hok.memo.2.2.trans hmk, hl⟩))
      unfold LSCells LeftCells
      rw [k14, k15]
      exact entails_refl _
    case hcell => exact hS3920
    case hmem =>
      simp only [lnGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LnCells, StoreCells2, HotCellsApp2]
      rw [show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 by bv_omega]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 56#64).toNat % 16 = 0
      rw [← hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      refine ⟨?_, h14, h15, hdi, hdx⟩
      simp only [lnGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hiok, hvok, by rw [hsi], h32, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hdx]; exact hc,
        by rw [hdi, hdx]; exact hcut, (by decide : 0 < Wn.wnSlots), ⟨(hmemo.1.kept _).ents _, rfl, rfl⟩, hlim, ?_⟩
      intro hl
      have e : (s.regs.rsp.toBitVec - 56#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 64 := by rw [← hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e] at hl ⊢
      have := hstkb (by lia)
      lia
    case hacc =>
      simp only [lnGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hacc, hvacc, hwA⟩
    case hstk =>
      show StackAt (dd - 48) (s.regs.rsp.toBitVec - 56#64 - 8)
      rw [← hrs, show t.regs.rsp.toBitVec - 56#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 64 by bv_omega]
      exact rLoose_stk hstk (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (top_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hret =>
      intro s' _
      refine wpS_openGo (m := mk) (dd := dd - 48) fun st' img' vi' nst' hrun hok' hvok' hvacc' hgr' hmemo' => ?_
      simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun hvacc'
      rw [hdi, hdx] at hrun
      rw [h14] at hvacc'
      simp only [LnCells, StoreCells2, HotCellsApp2, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [show s.regs.rsp.toBitVec - 56#64 - 8#64 = s.regs.rsp.toBitVec - 64#64 by bv_omega]
      xstep 2
      ·
        exact absurd (by assumption) hnz
      refine Wn.wpS_giveBack (c := nst') (F := ?Fb) (S := s.regs.r14.toBitVec) rfl hwS ?hFb ?_
      case hFb => xent
      xrun hk
      xend
      refine top_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (top_post st' img' vi' (Wn.setEnts nst' nst'.wk.kept) hE.1
          ⟨?_, hok', hvok', hvacc', hgr', Wn.setEnts_ok hmemo'.1.ok _, hmemo'.2.2.trans hmk⟩)))) ?_
      · show _ = some (s'.regs.rax.toBitVec.toNat, st')
        rw [rLoose_walk hiok.wf hdec hne hcut hc]
        exact hrun
      · simp only [Beside, StoreCells2, HotCellsApp2, LnCells]
        rw [← h14, ← h15, hrs, run_split _ h64 hd64]
        xsep hm
    case hback =>
      intro s' hsp' h14' h15' hdf'
      refine wpS_openL fun ls hls => ?_
      change s'.regs.r14 = s.regs.r14 at h14'
      change s'.regs.r15 = s.regs.r15 at h15'
      have hsp2 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 := by rw [hsp']
      simp only [Reg64s.get64]
      rw [← h14']
      have hR' : RdOK (s'.regs.r14.toBitVec + 3920#64) 8 := by rw [h14']; exact hR3920
      xstep 2
      ·
        xcut (.full ls)
        · exact ⟨hsp2.trans (by rw [hrs]), h14'.trans h14, h15'.trans h15, hdf', hE, hne, hcut, hc, hls⟩
        · simp only [FullMem]
          rw [← h14, hrs, ← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx, ← h14']
          xsep hm

set_option maxHeartbeats 4000000 in
theorem r_full {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat)
    (loose : (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "lift_loose")) (x : LnTArgs V) (R : SepProp)
    (ra : Int64) (t : MachineData) (ls : LS V) :
    (tcuts V mk dd x R ra t).Region ((lnC V mk dd).Outcome (dd + 16) x R ra t) (.full ls) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hE, hne, hcut, hc, hls⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hnok, hlim, hstkb, hr16, h80, hlen, hwf, hstamp⟩, ⟨hacc, hvacc, hwA, hwW⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  have h64 : 64 ≤ dd := by lia
  have hrs : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  obtain ⟨hr8, -⟩ := LiftGo.stack_top hstk (n := 8) (by lia)
  obtain ⟨hr16', -⟩ := LiftGo.stack_top hstk (n := 16) (by lia)
  obtain ⟨hr24, -⟩ := LiftGo.stack_top hstk (n := 24) (by lia)
  obtain ⟨hr32, -⟩ := LiftGo.stack_top hstk (n := 32) (by lia)
  obtain ⟨hr40, -⟩ := LiftGo.stack_top hstk (n := 40) (by lia)
  obtain ⟨hr48, -⟩ := LiftGo.stack_top hstk (n := 48) (by lia)
  obtain ⟨hr56, -⟩ := LiftGo.stack_top hstk (n := 56) (by lia)
  have a8 : t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec + 48#64 := by rw [hrs]; bv_omega
  have a16 : t.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec + 40#64 := by rw [hrs]; bv_omega
  have a24 : t.regs.rsp.toBitVec - BitVec.ofNat 64 24 = s.regs.rsp.toBitVec + 32#64 := by rw [hrs]; bv_omega
  have a32 : t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; bv_omega
  have a40 : t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; bv_omega
  have a48 : t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; bv_omega
  have a56 : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [a8] at hr8; rw [a16] at hr16'; rw [a24] at hr24; rw [a32] at hr32; rw [a40] at hr40; rw [a48] at hr48; rw [a56] at hr56
  have hspt : (⟨s.regs.rsp.toBitVec + 56#64⟩ : UInt64) = t.regs.rsp := UInt64.toBitVec_inj.mp hrs.symm
  have hok3 := Wn.setEnts_ok hls.num ls.nst.wk.kept
  simp only [FullMem, LeftCells, LnCells]
  rw [show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 48#64 from a8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 40#64 from a16,
    show t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 32#64 from a24, show t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 24#64 from a32,
    show t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 16#64 from a40, show t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 8#64 from a48,
    show t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec from a56, ← h14, ← h15]
  as_aux_lemma =>
    xstep 1
    refine Wn.wpS_giveBack (c := ls.nst) (F := ?Fb) (S := s.regs.r14.toBitVec) rfl hwS ?hFb ?_
    case hFb => xent
    refine wpS_markDown (c := Wn.setEnts ls.nst ls.nst.wk.kept) (F := ?Fm) (S := s.regs.r14.toBitVec) rfl hwS ?hFm (fun f => ?_)
    case hFm => xent
    xrun hk
    refine exit_runs (fun m hm => ?_)
    refine jmp_tail loose (C := lnC V mk dd) (x := x) (R := R) (ra := ra) (t := t)
      (y := (⟨ls.st, ls.img, ls.vi, x.ws, x.wbase, x.gen, x.lim⟩ : LooseArgs V))
      (F := NumCells t.regs.r14.toBitVec (setMark (Wn.setEnts ls.nst ls.nst.wk.kept) (ls.nst.wk.mark - 1#64)) ∗ ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64))
      ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends (fun _ hst => Or.inl hst)
    case hsp => exact hspt
    case hsv => exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    case hkp => exact Kept.intro
    case hdf => exact hdf
    case hal => show (s.regs.rsp.toBitVec + 56#64).toNat % 16 = 8; rw [← hrs]; exact hal
    case hd => lia
    case hm =>
      show m ⊨ ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 56#64 - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗ V.cells s.regs.r14.toBitVec ls.vi ∗ LiftCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws) ∗ _)
      rw [← hrs, run_split _ h64 hd64, ← h14]
      rw [show t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 48#64 from a8, show t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 40#64 from a16,
        show t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 32#64 from a24, show t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 24#64 from a32,
        show t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 16#64 from a40, show t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 8#64 from a48,
        show t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec from a56]
      simp only [LiftCells, LnOld] at hm ⊢
      xsep hm
    case hargs =>
      obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hdec
      have hd2 : (ls.st.decodeE t.regs.rdi.toBitVec.toNat).isSome := by rw [ConLecheX86.Link.decodeE_ext hls.left.ext hE']; rfl
      refine ⟨⟨hls.img, hls.vok, hrdi, hd2, hlen, hwf, hstamp, hlim, ?_⟩, ?_⟩
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec + 56#64).toNat → (s.regs.rsp.toBitVec + 56#64).toNat + 32 + mk ≤ dd + x.lim.toNat
        rw [← hrs]; exact hstkb
      · show 16 ≤ (s.regs.rsp.toBitVec + 56#64).toNat
        rw [← hrs]; lia
    case hacc =>
      show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧ WrOK x.wbase (8 * aWords)
      rw [h14, h15]
      exact ⟨hacc.of_grow hls.grow, hls.vacc, hwW⟩
    case hstk =>
      show StackAt (dd + 16) (s.regs.rsp.toBitVec + 56#64)
      rw [← hrs]; exact hstk
    case hends => exact fun a u h => GiveUpAt.trans h h14 h15 Kept.intro
    case hpost =>
      intro u
      obtain ⟨E, hE'⟩ := Option.isSome_iff_exists.mp hdec
      have hd2 : (ls.st.decodeE t.regs.rdi.toBitVec.toNat).isSome := by rw [ConLecheX86.Link.decodeE_ext hls.left.ext hE']; rfl
      have hcut2 : lbrCut ls.st t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat = false := by rw [ConLecheX86.F2.Prove.Walk.lbrCut_ext hls.left.ext hE']; exact hcut
      have hback : liftLBWF2 memoAlways ls.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat =
          liftLBWF2 memoAlways x.st t.regs.rsi.toBitVec.toNat t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat := by
        rw [rLoose_walk hls.left.wf hd2 hne hcut2 hc, rLoose_walk hiok.wf hdec hne hcut hc]; exact hls.left.run
      simp only [ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC, MachineData.noMem]
      simp only [sepExists_sepConj]
      refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' => ?_
      rw [sepConj_assoc]
      refine Entails.pure_left fun hp => ?_
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, -, -⟩ := hp
      refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right (setMark (Wn.setEnts ls.nst ls.nst.wk.kept) (ls.nst.wk.mark - 1#64))
        (Entails.sepExists_right gen' (Entails.sepExists_right ws' (entails_trans ?_ (SepProp.pure_intro
          ⟨hback ▸ p1, p2, p3, by rw [← h14]; exact p4, ConLecheX86.Prove.Store.Grow2.comp hls.grow p5, setMark_ok hok3 _, Or.inr (by show ls.nst.wk.mark - 1#64 = _; rw [hls.mark]), p6, p7⟩)))))))
      rw [h14, h15]
      simp only [LiftCells, LnCells, LnOld]
      refine entails_trans (sepConj_mono_right (sepConj_mono_right (pointsTo64_memRegion _ _))) (Entails.of_eq ?_)
      ac_rfl

theorem lnTop_meets_code {k : Nat} (hk : XInfixAt code k) {kl : Nat} (hleaf : XInfixAt Whole.leafCode kl) {V : Tables2} {m dd : Nat}
    (hgo : Whole.MeetsW (lnGoC V m (dd - 48)) (LnWay (dd - 48)) (dd - 48) (Kraken.Labels.label! "lift_gn"))
    (hbw : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (loose : (ConLecheX86.F2.Prove.Walk.LiftLoose.liftLooseKC V m dd).Meets (dd + 16) (Kraken.Labels.label! "lift_loose")) :
    (lnC V m dd).Meets (dd + 16) (Kraken.Labels.label! "lift_ln__door") := by
  rcases Nat.lt_or_ge (dd + 16) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (tcuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk V m dd x R ra t
      | .go => r_go hk V m dd hbw x R ra t
      | .run c => r_run hk hleaf V m dd hgo x R ra t c
      | .full ls => r_full hk V m dd loose x R ra t ls) .entry rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hargs, hacc, hstk, hdd, hal⟩
      hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.LnTop

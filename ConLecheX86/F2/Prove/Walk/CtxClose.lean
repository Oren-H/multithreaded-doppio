import ConLecheX86.F2.Prove.Walk.CtxCloseC
import ConLecheX86.F2.Prove.Walk.AbsRange

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxClose
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsRange

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode ConLecheX86.F2.Prove.Walk.CtxGo

/-! ## The model -/

theorem close_none {d : Nat} {vs : List Handle} {e : Handle} {c : Nat} {st : Store} (h : vs.length = 0) : closeWF2 d vs e c st = some (e, st) := by
  unfold closeWF2; rw [ite_eq_left h]

theorem close_some {d : Nat} {vs : List Handle} {e : Handle} {c : Nat} {st : Store} (h : vs.length ≠ 0) :
    closeWF2 d vs e c st = clEnterF2 d vs e c st := by
  unfold closeWF2; rw [ite_eq_right h]

/-! ## The least handle of the nest, in the entry of its last variable -/

/-- `277872636(%r14, %r8)` with `r8 = 16 (d + n)`: the fourth unit of the entry `d + n - 1`. The two literals are variables here: a proof on them would count to 277,872,636. -/
theorem min_at (S a b : BitVec 64) {c c' : Nat} (hc : c + 4 = c') (h1 : 1 ≤ b.toNat) (hb : a.toNat + b.toNat < 2 ^ 64) :
    S + (a + b) <<< 4 + BitVec.ofNat 64 c = S + BitVec.ofNat 64 c' + BitVec.ofNat 64 (4 * (4 * (a.toNat + b.toNat - 1) + 3)) := by
  subst hc
  have e : (a + b) <<< 4 = BitVec.ofNat 64 (16 * (a.toNat + b.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, Nat.mul_comm]
  rw [e, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  congr 2
  lia

theorem rd_unit {P F : SepProp} {A ea : BitVec 64} {cw : List (BitVec 32)} {j : Nat} (he : ea = A + BitVec.ofNat 64 (4 * j)) (h : P ⊢ (X86WP.Heap.pointsToWords32 A cw) ∗ F) (hj : j < cw.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (cw.getD j 0#32) := by
  subst he
  rw [WordList.words32_cell A cw j hj, sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-- `cmpl %r8d, %edi`, taken: the term is older. -/
theorem older_of {r : BitVec 64} {w : BitVec 32} (h : (BitVec.setWidth 32 r).ult w = true) (hr : r.toNat < 2 ^ 32) : r.toNat < w.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth] at h
  lia

theorem le_of_not_ult {a b : BitVec 64} (h : (65536#64).ult (a + b) = false) (hb : a.toNat + b.toNat < 2 ^ 64) : a.toNat + b.toNat ≤ 65536 := by
  simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  lia

variable [XHost]

/-- A load that the proof states itself. -/
theorem rd_in {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : X86WP.MemRd (Satisfies P) a w v) (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-! ## The cut table -/

/-- The cuts. -/
inductive CloseCut
  | entry
  | low (lw l : BitVec 32)
  | run (g : BitVec 32) (ws : List (BitVec 64)) (lw l : BitVec 32)

/-- The registers that every cut keeps. -/
def CloseRegs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

/-- The facts of the entry `t`. -/
def CloseEntry (V : Tables2) (m dd : Nat) (x : CloseArgs V) (t : MachineData) : Prop :=
  (ctxCloseC V m dd).args x t ∧ (ctxCloseC V m dd).acc x t ∧ StackOK (dd + 16) t ∧ dd + 16 < 2 ^ 64 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at a cut: the return cell, the whole reservation, the walk's cells at the number `g`, the area `ws` and the cut's word `lw`, the caller's frame. -/
def CloseMem (V : Tables2) (dd : Nat) (x : CloseArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) (lw l : BitVec 32) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      CxCells t.regs.r14.toBitVec x.lim g x.wbase ws lw x.cw { x.pw with left := l }) ∗ R)

/-- What the walk needs of the call: a nest, a term with a variable, both numbers in 32 bits, a word that the cut may use. -/
def Goes {V : Tables2} (x : CloseArgs V) (t : MachineData) (lw : BitVec 32) : Prop :=
  x.vs.length ≠ 0 ∧ fvCut x.st t.regs.rdi.toBitVec.toNat = false ∧ t.regs.rsi.toBitVec.toNat < 2 ^ 32 ∧ x.vs.length < 2 ^ 32 ∧
    LowOK t.regs.rsi.toBitVec.toNat x.vs lw.toNat

def closeCuts (V : Tables2) (m dd : Nat) (x : CloseArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts CloseCut where
  lab
    | .entry => "ctx_close" | .low .. => "ctx_close__low" | .run .. => "ctx_close__run"
  pre
    | .entry => fun s => CloseRegs t s ∧ CloseEntry V m dd x t
    | .low lw _ => fun s => CloseRegs t s ∧ CloseEntry V m dd x t ∧ Goes x t lw ∧ BitVec.setWidth 32 s.regs.r8.toBitVec = lw
    | .run g ws lw _ => fun s => CloseRegs t s ∧ CloseEntry V m dd x t ∧ Goes x t lw ∧ ws.length = aWords ∧
        MemoOK (ClP t.regs.rsi.toBitVec.toNat x.vs x.st) absWalkKind g ws ∧ StampsLe g ws ∧ ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws g ws
  mem
    | .entry => fun _ => SepProp.Satisfies (CloseMem V dd x R ra t x.gen x.ws x.low x.pw.left)
    | .low _ l => fun _ => SepProp.Satisfies (CloseMem V dd x R ra t x.gen x.ws x.low l)
    | .run g ws lw l => fun _ => SepProp.Satisfies (CloseMem V dd x R ra t g ws lw l)
  meas
    | .entry => fun _ => 3 | .low .. => fun _ => 2 | .run .. => fun _ => 1

/-! ## The two ways out -/

/-- A give-up. -/
theorem close_end {V : Tables2} {m dd : Nat} {x : CloseArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (h : GiveUpAt t a st) {P : SepProp}
    (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) : (ctxCloseC V m dd).Outcome (dd + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

/-- The post from the ghost values, the facts and the cells. -/
theorem close_post {V : Tables2} {m dd : Nat} {x : CloseArgs V} {t st : MachineData} (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64))
    (low' : BitVec 32) (pw' : PW) (hp : closeWF2 t.regs.rsi.toBitVec.toNat x.vs t.regs.rdi.toBitVec.toNat 0 x.st = some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ pw'.top = x.pw.top ∧ PwOK st' x.opened pw') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗ CxCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' low' x.cw pw') ⊢
      (ctxCloseC V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws'
    (Entails.sepExists_right low' (Entails.sepExists_right pw' (SepProp.pure_intro hp)))))))

/-- A return: the return cell and the reservation back, the post beside `R`. -/
theorem close_ret {V : Tables2} {m dd : Nat} {x : CloseArgs V} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd + 16 ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
      ((ctxCloseC V m dd).post x t.noMem st.noMem ∗ R))) : (ctxCloseC V m dd).Outcome (dd + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## The regions -/

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (x : CloseArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (closeCuts V mk dd x R ra t).Region ((ctxCloseC V mk dd).Outcome (dd + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hn, hC, hPW, hlen, hnw, hsl, hlim, hr16, hstkb⟩, ⟨hacc, hvacc, hwA, hPA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  rw [← h15] at hwB
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hv' : x.st.viewE? s.regs.rdi.toBitVec.toNat = some v := by rw [hdi]; exact hv
  have hk32 := kid_facts2 hiok hdec
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hiok.arena.len]; exact hiok.wf2.cap_le
  have hrdi' : s.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi]; lia
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  have hrax : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = t.regs.rdi.toBitVec.toNat := by
    rw [hdi]; simp only [BitVec.toNat_setWidth]; lia
  simp only [CloseMem, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, PwCells, ConLecheX86.F2.Prove.Ctx.PlaceCells]
  rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
  xrun hk
  ·
    rename_i h0 _ hb hle _ _
    have hne : x.vs.length ≠ 0 := by rw [← hn, ← hdx]; exact rAbs_ne0 h0
    have hbn : s.regs.rsi.toBitVec.toNat + s.regs.rdx.toBitVec.toNat < 2 ^ 64 := by rw [hsi, hdx, hn]; exact hC.bnd
    have hd := le_of_not_ult hle hbn
    have hcut : fvCut x.st t.regs.rdi.toBitVec.toNat = false := by rw [← hdi]; exact AbsRange.rAbs_cutF hiok hv' hb
    have h1 : 1 ≤ s.regs.rdx.toBitVec.toNat := by rw [hdx, hn]; lia
    have hat := min_at s.regs.r14.toBitVec s.regs.rsi.toBitVec s.regs.rdx.toBitVec (show 277872636 + 4 = 277872640 from rfl) h1 hbn
    have hj : 4 * (s.regs.rsi.toBitVec.toNat + s.regs.rdx.toBitVec.toNat - 1) + 3 < x.cw.length := by rw [hC.len]; unfold ctxN; lia
    have hro : RdOK (s.regs.r14.toBitVec + (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec) <<< 4 + 277872636#64) 4 := by
      rw [hat, h14]
      refine hC.rd.within ?_
      rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
      unfold ctxN; lia
    have hlow : ∀ w ∈ x.vs, (x.cw.getD (4 * (s.regs.rsi.toBitVec.toNat + s.regs.rdx.toBitVec.toNat - 1) + 3) 0#32).toNat ≤ w := by
      intro w hw
      have := hC.low (by lia) (by rw [← hsi, ← hn, ← hdx]; exact hd) w hw
      rwa [← hsi, ← hn, ← hdx] at this
    refine rd_in (rd_unit hat (by xent) hj) fun hrd => ?_
    clear hat
    xstep 1
    clear hrd hro
    have hok : LowOK t.regs.rsi.toBitVec.toNat x.vs (x.cw.getD (4 * (s.regs.rsi.toBitVec.toNat + s.regs.rdx.toBitVec.toNat - 1) + 3) 0#32).toNat :=
      .inl ⟨by rw [← hsi, ← hn, ← hdx]; exact hd, hlow⟩
    xrun hk
    ·
      xcut (.low (x.cw.getD (4 * (s.regs.rsi.toBitVec.toNat + s.regs.rdx.toBitVec.toNat - 1) + 3) 0#32) x.pw.first)
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, ⟨hne, hcut, by rw [← hsi]; lia, by rw [← hn, ← hdx]; lia, hok⟩, ?_⟩
        first | trivial | (apply BitVec.eq_of_toNat_eq; simp)
      · simp only [CloseMem, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, PwCells, ConLecheX86.F2.Prove.Ctx.PlaceCells]
        rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
        xsep hm
    ·
      rename_i hold
      have hold' := older_of hold (by rw [hdi]; exact hrdi)
      rw [hdi] at hold'
      xend
      refine close_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (close_post x.st x.img x.vi x.gen x.ws x.low x.pw
        ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
            rw [hrax]; exact ((close_some hne).trans (clE_old hok hold')),
          hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hPW⟩)))) ?_
      simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, PwCells, ConLecheX86.F2.Prove.Ctx.PlaceCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm
  ·
    rename_i h0
    have h0' : x.vs.length = 0 := by rw [← hn, ← hdx]; exact rAbs_eq0 h0
    xend
    refine close_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (close_post x.st x.img x.vi x.gen x.ws x.low x.pw
      ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
          rw [hrax]; exact close_none h0',
        hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hPW⟩)))) ?_
    simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, PwCells, ConLecheX86.F2.Prove.Ctx.PlaceCells]
    rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
    xsep hm
  ·
    rename_i h0 _ hb
    have hne : x.vs.length ≠ 0 := by rw [← hn, ← hdx]; exact rAbs_ne0 h0
    have hcut : fvCut x.st t.regs.rdi.toBitVec.toNat = true := by rw [← hdi]; exact (AbsRange.rAbs_fv_iff hiok hv').1 hb
    xend
    refine close_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (close_post x.st x.img x.vi x.gen x.ws x.low x.pw
      ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
          rw [hrax]; exact ((close_some hne).trans (clE_cut hcut)),
        hiok, hvok, hvacc, Grow2.refl _, hlen, hsl, fun k _ _ => LiveFrom.refl k x.gen x.ws, rfl, hPW⟩)))) ?_
    simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, PwCells, ConLecheX86.F2.Prove.Ctx.PlaceCells]
    rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
    xsep hm
  ·
    xend
    exact close_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
  ·
    rename_i h0 _ hb _ _ _ _ hor _
    have hne : x.vs.length ≠ 0 := by rw [← hn, ← hdx]; exact rAbs_ne0 h0
    have hcut : fvCut x.st t.regs.rdi.toBitVec.toNat = false := by rw [← hdi]; exact AbsRange.rAbs_cutF hiok hv' hb
    have h32 := rAbs_or32 hor
    xcut (.low 0#32 4294967295#32)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, ⟨hne, hcut, by rw [← hsi]; exact h32.1, by rw [← hn, ← hdx]; exact h32.2, .inr rfl⟩, trivial⟩
    · simp only [CloseMem, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells, PwCells, ConLecheX86.F2.Prove.Ctx.PlaceCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm

set_option maxHeartbeats 1000000 in
/-- `ctx_close__low`: the word is written, the number raised; at the carry `walk_wrap` clears the stamps. -/
theorem r_low {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (x : CloseArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) (lw l : BitVec 32) :
    (closeCuts V mk dd x R ra t).Region ((ctxCloseC V mk dd).Outcome (dd + 16) x R ra t) (.low lw l) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hG, hr8⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hn, hC, hPW, hlen, hnw, hsl, hlim, hr16, hstkb⟩, ⟨hacc, hvacc, hwA, hPA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hwS, -, -, -, -⟩ := id hacc
  rw [← h14] at hwS
  simp only [CloseMem, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
  subst hr8
  xrun hk
  ·
    rename_i hc
    have hnc := rAbs_nc hc
    have hb := memo_bump hsl hnc
    xcut (.run (x.gen + 1#32) x.ws (BitVec.setWidth 32 s.regs.r8.toBitVec) l)
    · exact ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hG, hlen, hb.1 _ _ (by decide), hb.2.1, fun k hk _ => LiveFrom.bump hk hsl hnc⟩
    · simp only [CloseMem, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm
  ·
    have hwr := memo_wrap hlen
    xcallHe hwrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
    case Fw =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dd) dd ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
        ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ BitVec.setWidth 32 s.regs.r8.toBitVec) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) x.cw ∗ PwCells s.regs.r14.toBitVec { x.pw with left := l } ∗ R
    case hd => lia
    case hmem =>
      simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero, emp_sepConj, StoreCells2, HotCellsApp2, HotCells]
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
      obtain ⟨-, hdi', hsi', hdx', -, -, -⟩ := hres
      simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
      xrun hk
      xcut (.run 1#32 (clearStamps x.ws) (BitVec.setWidth 32 s.regs.r8.toBitVec) l)
      · exact ⟨⟨hsp, hsaved, rfl, hkept, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx⟩, hE, hG, (length_clearStamps _).trans hlen,
          hwr.1 _ _ (by decide), hwr.2.1, fun k hk _ => LiveFrom.wrap hk hlen⟩
      · simp only [CloseMem, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells]
        rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
        simp only [StoreCells2, HotCellsApp2, HotCells] at hm
        xsep hm

set_option maxHeartbeats 1000000 in
/-- `ctx_close__run`: `r13 = d | n << 32`, no binder passed, the walk. -/
theorem r_run {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hgo : (ctxGoC V mk dd).Meets dd (Kraken.Labels.label! "ctx_go")) (x : CloseArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) (g : BitVec 32) (ws : List (BitVec 64)) (lw l : BitVec 32) :
    (closeCuts V mk dd x R ra t).Region ((ctxCloseC V mk dd).Outcome (dd + 16) x R ra t) (.run g ws lw l) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE, hG, hwl, hmemo, hsg, hlive⟩ := hpre
  obtain ⟨hne, hcut, h32d, h32n, hlow⟩ := id hG
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hn, hC, hPW, hlen, hnw, hsl, hlim, hr16, hstkb⟩, ⟨hacc, hvacc, hwA, hPA⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  obtain ⟨hr8, hw8⟩ := AbsGo.stack_top hstk (n := 8) (by lia)
  rw [← hsp] at hr8 hw8
  have h13v : (s.regs.rsi.toBitVec ||| s.regs.rdx.toBitVec <<< 32).toNat = t.regs.rsi.toBitVec.toNat + x.vs.length * 2 ^ 32 := by
    rw [hsi, hdx, rAbs_r13 h32d (by rw [hn]; exact h32n), hn]
  simp only [CloseMem, StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells]
  rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
  xrun hk
  xcallHe hgo with (⟨x.st, x.img, x.vi, t.regs.rsi.toBitVec.toNat, x.vs, ws, x.wbase, g, x.lim, x.st, x.img, lw, x.cw, x.opened, x.lows, { x.pw with left := l }⟩ : CtxArgs V) (frame := F)
  case F => exact ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R
  case hd => lia
  case hmem =>
    simp only [ctxGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [ctxGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hiok, hvok, h13v, h32d, ⟨h32n, ?_⟩, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by decide, by rw [hdi]; exact hcut, hwl, hnw, hmemo, hsg, hlim, ?_⟩
    · exact ⟨hiok, Ext.refl _, Grow2.refl _, by rw [hdi]; exact hdec, hlow, hC.len, by rw [h14]; exact hC.rd, hC.places,
        by rw [hdi]; show 3 * 0 + _ < _; lia, hC.ctab, hC.cpl, hC.opn, hPW, by rw [h14]; exact hPA⟩
    · intro hl
      have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e] at hl ⊢
      have := hstkb (by lia)
      lia
  case hacc =>
    simp only [ctxGoC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨hacc, hvacc, hwA⟩
  case hstk =>
    show StackAt dd (s.regs.rsp.toBitVec - 8#64 - 8)
    rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact rAbs_stk hstk (by lia)
  case hend =>
    intro ra' a' s' hends hm'
    simp only [ctxGoC, GiveUpAt, Kept, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hends
    obtain ⟨hg, h14', h15', hdf', hk'⟩ := hends
    exact X86WP.Runs.done (Or.inl (close_end ⟨hg, h14'.trans h14, h15'.trans h15, hdf', kept_trans hkept hk'⟩ hm' (by xaf)))
  case hret =>
    intro s' _
    refine rAbs_openE fun st' => rAbs_openE fun img' => rAbs_openE fun vi' => rAbs_openE fun ws' => rAbs_openE fun pw' => rAbs_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', -, hsg', hlive', htop', hPW'⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
    rw [hdi, show (0#64 : BitVec 64).toNat = 0 from rfl] at hrun
    rw [h14] at hvacc'
    simp only [CxCells, LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
    xrun hk
    xend
    refine close_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left (close_post st' img' vi' g ws' lw pw'
      ⟨?_, hok', hvok', hvacc', hgr', hlen', hsg', fun k hk hn => (hlive k hk hn).trans (hlive' k hk hn), htop', hPW'⟩)))) ?_
    · show _ = some (s'.regs.rax.toBitVec.toNat, st')
      exact (close_some hne).trans (clE_go hcut hiok.wf hdec hrun)
    · simp only [StoreCells2, HotCellsApp2, HotCells, CxCells, LiftCells]
      rw [← h14, ← h15, ← hsp, rAbs_split _ hd64]
      xsep hm

/-! ## The contract is met -/

/-- **`ctx_close` meets its contract** at the reservation `dd + 16`, for every `dd`, on every host that holds its code at `k`, when `ctx_go` meets its own at `dd` and `walk_wrap` at 0. -/
theorem ctxClose_meets {k : Nat} (hk : XInfixAt code k) {V : Tables2} {m dd : Nat} (hgo : (ctxGoC V m dd).Meets dd (Kraken.Labels.label! "ctx_go"))
    (hwrap : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) : (ctxCloseC V m dd).Meets (dd + 16) (Kraken.Labels.label! "ctx_close") := by
  rcases Nat.lt_or_ge (dd + 16) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (closeCuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk V m dd x R ra t
      | .low lw l => r_low hk V m dd hwrap x R ra t lw l
      | .run g ws lw l => r_run hk V m dd hgo x R ra t g ws lw l) .entry rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hargs, hacc, hstk, hdd, hal⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.CtxClose

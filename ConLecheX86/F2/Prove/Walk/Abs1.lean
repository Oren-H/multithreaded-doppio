import ConLecheX86.Prove.Walk.Abs1
import ConLecheX86.F2.Prove.Walk.AbsModel
import ConLecheX86.F2.Prove.Walk.AbsC
import ConLecheX86.F2.Prove.Walk.AbsCode
import ConLecheX86.Prove.Walk.LiftGoEnds
import X86WP.Mech.Conseq
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.Abs1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.Abs1

open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.AbsCode

/-! ## The model: `abstract1` is `abstractRange` with `k = 1` -/

/-- The memo-free walks: `aw1 d` is `awr d 1` (every handle, cursor and store). -/
theorem aw1_eq_awr (d : Nat) : ∀ (h : Handle) (c : Nat) (st : Store), aw1 d h c st = awr d 1 h c st := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (c : Nat) (st : Store), aw1E d x c st = awrE d 1 x c st := by
    intro x hx c st
    rw [aw1E, awrE]
    split
    · rfl
    · exact ih x hx c st
  intro c st
  rw [aw1, awr]
  cases hv : st.viewE? h with
  | none => rfl
  | some v =>
    cases v with
    | fvar idx _ =>
      simp only
      by_cases hi : idx = d
      · subst hi
        rw [ite_eq_left rfl, ite_eq_left ⟨Nat.le_refl _, Nat.lt_succ_self _⟩,
          show c + (idx + 1 - 1 - idx) = c by lia]
      · rw [ite_eq_right hi, ite_eq_right (by lia)]
    | bvar _ => rfl
    | sort _ => rfl
    | const _ _ => rfl
    | natLit _ => rfl
    | strLit _ => rfl
    | app f a =>
      simp only
      by_cases hf : f < h
      · rw [dite_eq_left hf, dite_eq_left hf]
        by_cases ha : a < h
        · rw [dite_eq_left ha, dite_eq_left ha]
          simp only [henter f hf, henter a ha]
        · rw [dite_eq_right ha, dite_eq_right ha]
      · rw [dite_eq_right hf, dite_eq_right hf]
    | lam t b =>
      simp only
      by_cases ht : t < h
      · rw [dite_eq_left ht, dite_eq_left ht]
        by_cases hb : b < h
        · rw [dite_eq_left hb, dite_eq_left hb]
          by_cases hs : c + 1 < absLim
          · rw [ite_eq_left hs, ite_eq_left hs]
            simp only [henter t ht, henter b hb]
          · rw [ite_eq_right hs, ite_eq_right hs]
        · rw [dite_eq_right hb, dite_eq_right hb]
      · rw [dite_eq_right ht, dite_eq_right ht]
    | forallE t b =>
      simp only
      by_cases ht : t < h
      · rw [dite_eq_left ht, dite_eq_left ht]
        by_cases hb : b < h
        · rw [dite_eq_left hb, dite_eq_left hb]
          by_cases hs : c + 1 < absLim
          · rw [ite_eq_left hs, ite_eq_left hs]
            simp only [henter t ht, henter b hb]
          · rw [ite_eq_right hs, ite_eq_right hs]
        · rw [dite_eq_right hb, dite_eq_right hb]
      · rw [dite_eq_right ht, dite_eq_right ht]
    | letE t x b =>
      simp only
      by_cases ht : t < h
      · rw [dite_eq_left ht, dite_eq_left ht]
        by_cases hx : x < h
        · rw [dite_eq_left hx, dite_eq_left hx]
          by_cases hb : b < h
          · rw [dite_eq_left hb, dite_eq_left hb]
            by_cases hs : c + 1 < absLim
            · rw [ite_eq_left hs, ite_eq_left hs]
              simp only [henter t ht, henter x hx, henter b hb]
            · rw [ite_eq_right hs, ite_eq_right hs]
          · rw [dite_eq_right hb, dite_eq_right hb]
        · rw [dite_eq_right hx, dite_eq_right hx]
      · rw [dite_eq_right ht, dite_eq_right ht]
    | proj sn i e =>
      simp only
      by_cases he : e < h
      · rw [dite_eq_left he, dite_eq_left he]
        simp only [henter e he]
      · rw [dite_eq_right he, dite_eq_right he]

/-- **`abstract1` is `abstractRange` with `k = 1`** (M3a's top levels, every memo policy): from a well-formed
store and a decodable handle, `abs1WF2 p st e d c = absRangeWF2 p st e d 1 c`, handle AND store. -/
theorem abs1W_eq_absRangeW (p : MemoPolicy) {st : Store} (hwf : st.WF) {e : Handle}
    (hd : (st.decodeE e).isSome) (d c : Nat) :
    abs1WF2 p st e d c = absRangeWF2 p st e d 1 c := by
  rw [abs1W_eq p hwf hd, absRangeW_eq p hwf hd, ite_eq_right Nat.one_ne_zero, aw1_eq_awr,
    show (if c < absLim ∧ d < 2 ^ 28 ∧ 1 < 2 ^ 28 then awr d 1 e c st else none) = (if c < absLim ∧ d < 2 ^ 28 then awr d 1 e c st else none) by
      by_cases h : c < absLim ∧ d < 2 ^ 28
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, by decide⟩]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]]

/-! ## The machine: the cut table (one cut) -/

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc)

variable [XHost]

/-- The facts of the entry `t` (register-free in `s`). -/
def abs1Entry (V : Tables2) (m dd : Nat) (x : AbdArgs V) (t : MachineData) : Prop :=
  (walkAbs1C V m dd).args x t ∧ (walkAbs1C V m dd).acc x t ∧ StackOK (dd + 32) t ∧ dd + 32 < 2 ^ 64 ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at the entry: the return cell, the whole reservation, the walk's cells, the caller's frame. -/
def abs1Mem (V : Tables2) (dd : Nat) (x : AbdArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 32)) (dd + 32) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
      LiftCells t.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ NumCells t.regs.r14.toBitVec x.nst ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8) ∗ R)

/-- The cut table of `abs1`. -/
def abs1Cuts (V : Tables2) (m dd : Nat) (x : AbdArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Abs1Cut where
  lab | .entry => "abs1"
  pre | .entry => fun s => abs1Regs t s ∧ abs1Entry V m dd x t
  mem | .entry => fun _ => SepProp.Satisfies (abs1Mem V dd x R ra t)
  meas | .entry => fun _ => 1

/-! ## The stack -/

/-! ## The two ways out -/

/-- **A give-up of `abs1`**: the contract's end. -/
theorem abs1_end {V : Tables2} {m dd : Nat} {x : AbdArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {a : Int64} (h : GiveUpAt t a st) {P : SepProp} (hm : st.dmem ⊨ P) (hP : P ⊢ anyHeap ∗ R) :
    (walkAbs1C V m dd).Outcome (dd + 32) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, SepProp.Satisfies.mono hP hm⟩

theorem abs1_post_of {V : Tables2} {m dd : Nat} {x : AbdArgs V} {t st : MachineData} (st' : Store)
    (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (nst' : NumSt)
    (hp : abs1WF2 memoAlways x.st t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat t.regs.rdx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧
      (∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen' ws') ∧ NumOK nst') :
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      LiftCells t.regs.r14.toBitVec x.lim gen' x.wbase ws' ∗ NumCells t.regs.r14.toBitVec nst' ∗ memRegion (t.regs.r14.toBitVec + 3920#64) 8) ⊢ (walkAbs1C V m dd).post x t.noMem st.noMem :=
  Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right nst' (SepProp.pure_intro hp))))))

/-- **A return of `abs1`**: the return cell and the reservation back, the post beside `R`. -/
theorem abs1_ret {V : Tables2} {m dd : Nat} {x : AbdArgs V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hdd : dd + 32 ≤ 2 ^ 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 32)) (dd + 32) ∗
        ((walkAbs1C V m dd).post x t.noMem st.noMem ∗ R))) :
    (walkAbs1C V m dd).Outcome (dd + 32) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem hdd
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## Opening the callee's post inside `wpS` -/

/-! ## The region and the contract -/

set_option maxHeartbeats 1000000 in
/-- **The region of `abs1`**: `rcx` = c, `rdx` = 1, `subq $8, %rsp`, the call of `abs_range` at the reservation
`dd + 16`, `addq $8, %rsp`, the return with the model's result (`abs1W_eq_absRangeW`). A give-up of `abs_range`
ends the region. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (m dd : Nat)
    (hr : (walkAbsRangeC V m dd).Meets (dd + 16) (Kraken.Labels.label! "abs_range")) (x : AbdArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (abs1Cuts V m dd x R ra t).Region ((walkAbs1C V m dd).Outcome (dd + 32) x R ra t) .entry := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx⟩, hE⟩ := hpre
  obtain ⟨⟨hiok, hvok, hrdi, hdec, hlen, hnw, hsl, hlim, hr32, hstkb, hno, h96⟩, ⟨hacc, hvacc, hwA, hwN⟩, hstk, hd64, hal⟩ := id hE
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hrS : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact StackOK.ret hstk (by lia)
  simp only [abs1Mem, StoreCells2, HotCellsApp2, HotCells, LiftCells]
  rw [← h14, ← h15, ← hsp, abs1_split _ hd64]
  as_aux_lemma =>
    xrun hk
    xcallHe hr with x (frame := F)
    case F =>
      exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R
    case hd => lia
    case hmem =>
      simp only [walkAbsRangeC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LiftCells, StoreCells2,
        HotCellsApp2, HotCells]
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs =>
      simp only [walkAbsRangeC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      have e : (s.regs.rsp.toBitVec - 8#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 16 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      refine ⟨hiok, hvok, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, hlen, hnw, hsl, hlim, ?_, ?_, hno, by lia⟩
      · rw [e]; lia
      · intro hl
        rw [e] at hl ⊢
        have := hstkb (by lia)
        lia
    case hacc =>
      simp only [walkAbsRangeC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [h14, h15]
      exact ⟨hacc, hvacc, hwA, hwN⟩
    case hstk =>
      show StackAt (dd + 16) (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp, show t.regs.rsp.toBitVec - 8#64 - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact abs1_stk hstk (by lia)
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (abs1_end (GiveUpAt.trans hends h14 h15 hkept) hm' (by xaf)))
    case hret =>
      intro s' _
      refine abs1_openE fun st' => abs1_openE fun img' => abs1_openE fun vi' => abs1_openE fun gen' =>
        abs1_openE fun ws' => abs1_openE fun nst' => abs1_pure fun hφ => ?_
      obtain ⟨hrun, hok', hvok', hvacc', hgr', hlen', hsg', hlive', hno'⟩ := hφ
      simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc'
      rw [hdi, hsi, hdx, show (1#64).toNat = 1 from rfl] at hrun
      rw [h14] at hvacc'
      simp only [LiftCells, StoreCells2, HotCellsApp2, HotCells, callEntry, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      refine abs1_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept (by lia) ?_
      refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
        (SepProp.sepConj_mono_left (abs1_post_of st' img' vi' gen' ws' nst'
          ⟨?_, hok', hvok', hvacc', hgr', hlen', hsg', hlive', hno'⟩)))) ?_
      · show _ = some (s'.regs.rax.toBitVec.toNat, st')
        rw [abs1W_eq_absRangeW memoAlways hiok.wf hdec]
        exact hrun
      · simp only [StoreCells2, HotCellsApp2, HotCells, LiftCells]
        rw [← h14, ← h15, ← hsp, abs1_split _ hd64]
        xsep hm

theorem abs1_meets_code {k : Nat} (hk : XInfixAt AbsCode.code k) {V : Tables2} {m dd : Nat}
    (hr : (walkAbsRangeC V m dd).Meets (dd + 16) (Kraken.Labels.label! "abs_range")) :
    (walkAbs1C V m dd).Meets (dd + 32) (Kraken.Labels.label! "abs1") := by
  rcases Nat.lt_or_ge (dd + 32) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (abs1Cuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk V m dd hr x R ra t) .entry rfl
      ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hargs, hacc, hstk, hdd, hal⟩
      hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.Abs1

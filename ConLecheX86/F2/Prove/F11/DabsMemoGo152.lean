import ConLecheX86.F2.Prove.F11.DabsGo152Ends
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.F11.DabsGo152Cuts
import ConLecheX86.F2.Prove.Walk.KeyRule
import ConLecheX86.F2.Prove.Walk.KeyLook
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.Prove.F11.DabsTac
import ConLecheX86.F2.Prove.F11.Code.IbTargetAbs
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Link
open ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F11.TargetAbs.MemoGo152
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.TargetAbs

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.TargetAbs
open ConLecheX86.F2.Prove.F11.TargetAbs.Go152
open ConLecheX86.F2.Prove.F11.Code.IbTargetAbs (code)

variable [XHost]

omit [XHost] in
theorem tagOf_lt (v : NodeE) : ConLecheX86.Prove.Store.tagOf (.e v) < 256 := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

omit [XHost] in
theorem setWidth8_of (w : BitVec 32) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

omit [XHost] in
theorem widen8 {c : Nat} (hc : c < 256) : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 c)) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

open ConLecheX86.F2.Prove.Walk.Wn (numCells_ents NumSt NumCells Place IsPlace keyP keyP_of nKey nRes wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (KLookRuns Says wpS_ask0 wpS_lookK)
open ConLecheX86.Hand.Kept.WkTab (WkSt)

abbrev at' {V : Tables2} (x : GoArgs V) (w : WkSt) (i : Place) : GoArgs V := { x with nst := { x.nst with wk := w }, pl := i }

theorem outcome_at {V : Tables2} {dm : Nat} {x : GoArgs V} {w : WkSt} (hw : w.mark = x.nst.wk.mark) {i : Place} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState}
    (h : AbsOut V dm (at' x w i) R ra t st) : AbsOut V dm x R ra t st := by
  have hp : ∀ u, (goC V dm).post (at' x w i) t.noMem u = (goC V dm).post x t.noMem u := fun u => by
    simp only [goC, hw]
    rfl
  have hf : ∀ B S rsp e, AbsWhole (at' x w i) B S rsp e = AbsWhole x B S rsp e := fun B S rsp e => by
    simp only [AbsWhole, AfterW, hw]
    rfl
  rcases h with h | h
  · refine Or.inl ?_
    unfold Contract.Outcome at h ⊢
    rw [hp] at h
    exact h
  · refine Or.inr ?_
    unfold AbsFull at h ⊢
    rw [hf] at h
    exact h

abbrev MissRuns (V : Tables2) (dm n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Prop :=
  ∀ (y : GoArgs V) (s : MachineData), (cuts V dm n y R ra t).pre .miss s → (cuts V dm n y R ra t).mem .miss s s.dmem →
    Runs (Kraken.Labels.label! "ib_target_abs_go__miss") s (AbsOut V dm y R ra t)

set_option maxHeartbeats 4000000 in
theorem r_memo {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm n : Nat) (look : KLookRuns)
    (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (hmiss : MissRuns V dm n x R ra t) :
    (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) .memo := by
  xenter hk
  obtain ⟨hE, hlim, htag, v, hv, hcomp, hrax⟩ := hpre
  obtain ⟨hsp, hrdi, hsaved, hdf, hkept, hal, hargs, hacc, hrR, hn⟩ := id hE
  obtain ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, hm0, hpl, hslack⟩ := id hargs
  obtain ⟨hsa, hva, hW, hrc, hrm, hrh, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  have hN1 := hm0.pos
  have hN := hm0.lt
  have hkey := keyP_of h32 (Nat.zero_le 65535) hN1 hN
  obtain ⟨hwN, -, hwK⟩ := hW
  obtain ⟨hwS, hwB, -, -, -⟩ := id hsa
  rw [← h14] at hwN hwK hwS
  rw [← h15] at hwB
  have hspB : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := congrArg (·.toBitVec) hsp
  have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by rw [← hspB]; omega
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by rw [hspB]; exact h24t
  have hst16 : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    obtain ⟨h1, h2⟩ := hSA.guard (slack := 24) h24t
    rw [← hspB] at h1 h2
    have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 24 := by bv_omega
    exact ⟨by rw [e]; exact h1.within (by rw [BitVec.sub_self]; decide), by rw [e]; exact h2.within (by rw [BitVec.sub_self]; decide)⟩
  have hspan := viewE_span hio.wf2 hio.arena hv
  have hix : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    have h1 := hspan.2
    have h2 := Node.units_pos (Node.e v)
    rw [hrdi]
    replace h1 : @HAdd.hAdd Nat Nat Nat instHAdd t.regs.rdi.toBitVec.toNat (Node.e v).units ≤ x.img.us.length := h1
    omega
  have hhead := viewE_tag hio.arena hv
  have hback : ∀ (s' : MachineData) (r : BitVec 32) (w : WkSt), s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → s'.df = false → Kraken.X64.SysV.SavedRegs t s' → Kept t s' →
      s'.regs.rax.toBitVec = r.setWidth 64 → Says (2 ^ 32) 65535 x.num (AbsP x.names x.lvls x.holes x.st) (keyA x t) r → AbsM x.names x.lvls x.holes x.st x.num { x.nst with wk := w } →
      w.mark = x.nst.wk.mark →
      (s'.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        KWalkCells t.regs.r14.toBitVec x.lim { x.nst with wk := w } ∗ x.ctxCells ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) →
      AbsOut V dm x R ra t ⟨s', ra⟩ := by
    intro s' r w h1 h2 h3 h4 h5 h6 h7 h8 hm
    have hP : AbsP x.names x.lvls x.holes x.st t.regs.rdi.toBitVec.toNat 0 r := h6.get h32 (Nat.zero_le _)
    have hr : s'.regs.rax.toBitVec.toNat = r.toNat := by rw [h5, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))]
    refine go_ret x.st x.img x.vi { x.nst with wk := w } h1 h2 h3 h4 ?_ hio hvok hva (Grow2.refl _) ⟨h7, rfl, h8⟩ (by rw [hr]; exact r.isLt) hm
    rw [hr]; exact hP
  have hgo : ∀ (s' : MachineData) (w : WkSt) (i : Place), AbsM x.names x.lvls x.holes x.st x.num { x.nst with wk := w } → w.mark = x.nst.wk.mark → IsPlace i → s'.regs.rsp = t.regs.rsp →
      s'.regs.rdi = t.regs.rdi → Kraken.X64.SysV.SavedRegs t s' → s'.df = false → Kept t s' → s'.regs.rax.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.Store.tagOf (.e v)) → s'.regs.rdx.toBitVec = keyA x t →
      s'.regs.rcx.toBitVec = i.off →
      (s'.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
        KWalkCells t.regs.r14.toBitVec x.lim { x.nst with wk := w } ∗ x.ctxCells ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)) →
      Runs (Kraken.Labels.label! "ib_target_abs_go__miss") s' (AbsOut V dm x R ra t) := by
    intro s' w i h1 h2 hi h3 h4 h5 h6 h7 h8 h9 h10 hm
    refine runs_trans (hmiss (at' x w i) s' ?_ ?_) fun st h => Runs.done (outcome_at h2 h)
    · rw [cuts_pre_miss]
      exact ⟨⟨h3, h4, h5, h6, h7, by rw [h3, ← hsp]; exact hal, ⟨h13, hio, hvok, h32, hdec, hmsn, hk32, hl32, hhl, hhd, h1, hi, hslack⟩, hacc, by rw [h3, ← hsp]; exact hrR, hn⟩,
        by rw [h3, ← hsp]; exact hlim, ⟨v, hv, hcomp, h8⟩, h9, h10⟩
    · rw [cuts_mem_miss, memRegion_zero, emp_sepConj, h3]
      exact hm
  have F := fun (_ : Unit) => And.intro hback (And.intro hgo hE)
  clear hback hgo hmiss
  simp only [goC, KWalkCells, StoreCells2, HotCells]
  rw [← h14, ← h15, ← hspB]
  xstep 1
  refine wpS_ask0 (c := x.nst) (e := t.regs.rdi.toBitVec.toNat) (F := ?F) (S := s.regs.r14.toBitVec) rfl hm0.ok (by rw [hm0.num]; exact hN1) (by rw [hrdi]) h32 (RdOK.of_wr (hwS.sub 3640 4 (by omega)))
    hwN ?hF fun j hj => ?_
  case hF => xent
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyP t.regs.rdi.toBitVec.toNat 0 x.nst.num := ⟨_, rfl⟩
  have hKk : K = keyA x t := by rw [hK, hm0.num]
  rw [← hK]
  xstep 1
  ·
    refine exit_runs (fun m1 hm1 => ?_)
    obtain ⟨-, hgo, -⟩ := F ()
    refine runs_trans (hgo _ x.nst.wk (.own j) hm0 rfl hj hsp hrdi hsaved hdf hkept hrax hKk rfl ?_) fun st h => Runs.done (Or.inl h)
    simp only [KWalkCells, StoreCells2, HotCells]
    rw [← h14, ← h15, ← hspB]
    xsep hm1
  xstep 1
  ·
    refine exit_runs (fun m0 hm0' => ?_)
    xgoto hk hm0'
    xstep 1
    refine wpS_lookK (N := x.num) (k := K) (c := x.nst) (i := .own j) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ x.ctxCells) ∗ R)
      look hm0 (by rw [hKk]; exact hkey.1) rfl hj rfl hwS hwK hdf hst16 ?_ ?_
    · rw [memRegion_split_below (n := 24) h24, show s.regs.rsp.toBitVec.toNat - 24 = (s.regs.rsp.toBitVec - 24#64).toNat by have := s.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
      simp only [StoreCells2, HotCells]
      show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec x.nst ∗ _)
      generalize NumCells s.regs.r14.toBitVec x.nst = N0
      exact Entails.of_eq (by ac_rfl)
    intro jj hjj s' w hM hmk hsp' hsv' hdf' hdi' hdx' hor hm'
    obtain ⟨gbx, gbp, g12, g13, g14, g15⟩ := id hsv'
    have hsaved' : Kraken.X64.SysV.SavedRegs t s' := ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13', g14.trans h14, g15.trans h15⟩
    have hrsp' : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp']
    have hdx2 : s'.regs.rdx.toBitVec = K := by rw [hdx']
    have hdi2 : s'.regs.rdi = s.regs.rdi := hdi'
    have hm2 : s'.dmem ⊨ (s'.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((StoreCells2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∗ V.cells s'.regs.r14.toBitVec x.vi ∗
        KWalkCells s'.regs.r14.toBitVec x.lim { x.nst with wk := w } ∗ x.ctxCells ∗ memRegion x.lo (s'.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
      rw [hrsp', g14, g15]
      refine SepProp.Satisfies.mono (Entails.of_eq ?_) hm'
      rw [memRegion_split_below (n := 24) h24, show s.regs.rsp.toBitVec.toNat - 24 = (s.regs.rsp.toBitVec - 24#64).toNat by have := s.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
      show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.nst with wk := w } ∗ _) = _
      unfold KWalkCells
      generalize NumCells s.regs.r14.toBitVec { x.nst with wk := w } = N0
      ac_rfl
    have hrs' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hrsp']; exact hrR
    have hwB' : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [g15]; exact hwB
    have hix' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi2]; exact hix
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hjj hm2 ?_
    xstep 1
    xstep 1
    ·
      have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
      obtain ⟨-, i', hi', hcx⟩ : s'.regs.rax.toBitVec = 0#64 ∧ ∃ i' : Place, IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
        obtain ⟨r, hr, hr0, -⟩ | h := hor
        · rw [hr] at hb
          exact absurd (by rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq] at hb; exact hb) hr0
        · exact h
      refine exit_runs (fun m1 hm1 => ?_)
      obtain ⟨Z, eZ, -⟩ := numCells_ents s'.regs.r14.toBitVec { x.nst with wk := w }
      have hwE : RdOK (s'.regs.r14.toBitVec + 3908#64) 4 := by rw [g14]; exact RdOK.of_wr (hwS.sub 3908 4 (by omega))
      simp only [StoreCells2, HotCells, KWalkCells] at hm1
      rw [eZ] at hm1
      xgoto hk hm1
      xrun hk
      ·
        refine exit_runs (fun m2 hm2 => Runs.done (Or.inl (Or.inr (abs_left (st1 := x.st) (img1 := x.img) (vi1 := x.vi) (ws1 := { x.nst with wk := w }) rfl hsaved'.2.2.2.2.1 hsaved'.2.2.2.2.2 hdf'
          (AbsLeft.refl hio.wf) hio hvok hva (Grow2.refl _) ⟨hM, rfl, hmk⟩ ?_))))
        simp only [StoreCells2, HotCells, KWalkCells]
        rw [← h14, ← h15, ← hspB, ← hrsp', ← g14, ← g15, eZ]
        xsep hm2
      refine exit_runs (fun m2 hm2 => ?_)
      obtain ⟨-, hgo, -⟩ := F ()
      refine runs_trans (hgo _ w i' hM hmk hi' (hsp'.trans hsp) (hdi2.trans hrdi) hsaved' hdf' Kept.intro ?_ (hdx2.trans hKk) hcx ?_) fun st h => Runs.done (Or.inl h)
      · show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32))) = _
        rw [hdi2, hrdi, setWidth8_of, show (0#32 : BitVec 32) = 0 from rfl, hhead]
        exact widen8 (tagOf_lt v)
      · simp only [StoreCells2, HotCells, KWalkCells]
        rw [← h14, ← h15, ← hspB, ← hrsp', ← g14, ← g15, eZ]
        xsep hm2
    ·
      have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
      obtain ⟨r, hr, -, hQ⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ Says (2 ^ 32) 65535 x.num (AbsP x.names x.lvls x.holes x.st) K r := by
        obtain h | ⟨h, -⟩ := hor
        · exact h
        · rw [h] at hb; exact absurd hb (by decide)
      xstep 1
      refine exit_runs (fun m1 hm1 => ?_)
      obtain ⟨hback, -, -⟩ := F ()
      refine Runs.done (Or.inl (hback _ r w (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hrsp', hspB]) hdf' hsaved' Kept.intro hr (hKk ▸ hQ) hM hmk ?_))
      rw [← h14, ← h15, ← hspB, ← hrsp', ← g14, ← g15]
      xsep hm1
  ·
    have hKj : nKey x.nst.wn j = K := by
      have h1 : (nKey x.nst.wn j).ult K = false := by assumption
      have h2 : K.ult (nKey x.nst.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    have hQ := hm0.hit hj hKj
    refine wpS_nload (c := x.nst) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hm0.ok.len hj rfl hwN ?hF ?_
    case hF => xent
    generalize nRes x.nst.wn j = r at hQ ⊢
    xstep 1
    refine exit_runs (fun m1 hm1 => ?_)
    obtain ⟨hback, -, -⟩ := F ()
    refine Runs.done (Or.inl (hback _ r x.nst.wk (by dsimp only; rw [hspB]) hdf hsaved hkept rfl (hKk ▸ hQ) hm0 rfl ?_))
    simp only [KWalkCells, StoreCells2, HotCells]
    rw [← h14, ← h15, ← hspB]
    xsep hm1

theorem hmemo_of {k : Nat} (hk : XInfixAt code k) (V : Tables2) (dm : Nat) (look : KLookRuns) :
    ∀ (n : Nat) (x : GoArgs V) (R : SepProp) (ra : Int64) (t : MachineData), MissRuns V dm n x R ra t →
      (cuts V dm n x R ra t).Region (AbsOut V dm x R ra t) .memo :=
  fun n x R ra t h => r_memo hk V dm n look x R ra t h

end ConLecheX86.F2.Prove.F11.TargetAbs.MemoGo152

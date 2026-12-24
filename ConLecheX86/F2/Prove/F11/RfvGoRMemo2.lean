import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.F11.RfvGoSlot
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv
open ConLecheX86.F2.Prove.Walk.Wn (numCells_ents NumSt NumCells Place IsPlace keyP keyP_of nKey nRes wpS_nload)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says wpS_lookK)

variable [XHost]

theorem EF.answer {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} (hE : EF V dm dd x t) {r : BitVec 32} (h : Says (2 ^ 32) 65535 x.nst.num (RfvP x.F x.st) (keyOf x t) r) :
    ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (hOf t) x.st = some (r.toNat, x.st) := by
  have hP : RfvP x.F x.st (hOf t) (dpOf t) r := h (hOf t) (dpOf t) rfl hE.h32 (by unfold dpOf; omega)
  unfold RfvP at hP
  rw [show 65534 - dpOf t = lvOf t by have := hE.r12; unfold dpOf; omega] at hP
  exact hP

set_option maxHeartbeats 4000000 in
theorem r_memo {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat) (hc : RfvCallees V dm)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (v : NodeE) :
    (cuts V dm dd x R ra t).Region (GoOut V dm dd x R ra t) (.memo v) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hrax, hv, hcomp⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hd64 := hE.dd64
  have hroom := hE.room hge
  have hl48 := hE.lim48
  have hm0 := hE.memo
  have hN1 := hm0.pos
  have hN := hm0.lt
  have hdp : dpOf t ≤ 65535 := by unfold dpOf; omega
  have hkey := keyP_of hE.h32 hdp hN1 hN
  obtain ⟨hwN, -, hwK⟩ := hE.nacc
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [← h14] at hwN hwK hwS
  rw [← h15] at hwB
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hE.stk.ret hE.dd64
  have hst16 : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    obtain ⟨h1, h2⟩ := stack_top hE.stk (n := 24) (by omega)
    exact stack_kid (dd := 24) (j := 8) (r0 := t.regs.rsp.toBitVec) ⟨h1, h2⟩ (by decide) (by decide) (by rw [hsp])
  have hix : s.regs.rdi.toBitVec.toNat < x.img.us.length := by
    have := (MkApp.kid_facts2 hE.iok hE.hdec).2.1; rw [hdi]; simp only [hOf] at this; omega
  have hback : ∀ (s' : MachineData) (r : BitVec 32) (c : NumSt), s'.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → s'.df = false → Kraken.X64.SysV.SavedRegs t s' → Kept t s' →
      s'.regs.rax.toBitVec = r.setWidth 64 → Says (2 ^ 32) 65535 x.nst.num (RfvP x.F x.st) (keyOf x t) r → GS.OK x t.regs.r14.toBitVec (GS.ofN x c) →
      (s'.dmem ⊨ Mem0 dd x R ra t (GS.ofN x c)) → GoOut V dm dd x R ra t ⟨s', ra⟩ := by
    intro s' r c h1 h2 h3 h4 h5 h6 h7 hm
    refine go_ret' (GS.ofN x c) h1 h2 h3 h4 (by omega) ?_ h7 hm
    rw [h5, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))]
    exact hE.answer h6
  simp only [Mem0, GCells, RCells, NWalk, GS.ofA]
  rw [← hsp, ← h14, ← h15, ← hbx]
  xstep 1
  refine wpS_askL (c := x.nst) (e := hOf t) (l := lvOf t) (F := ?F) (S := s.regs.r14.toBitVec) rfl hm0.ok hN1 hE.r12 (by rw [hdi]) hE.h32 (by rw [h12]) (RdOK.of_wr (hwS.sub 3640 4 (by omega)))
    hwN ?hF fun j hj => ?_
  case hF => xent
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyP (hOf t) (65534 - lvOf t) x.nst.num := ⟨_, rfl⟩
  have hKk : K = keyOf x t := hK
  rw [← hK]
  xstep 1
  ·
    xcut (.miss v (.own j) x.nst)
    · exact ⟨⟨hsp, hdi, hsaved, hdf, hkept, hE, hge⟩, hrax, rfl, hKk, hv, hcomp, hj, hE.gs⟩
    · simp only [Mem0, GCells, RCells, NWalk]
      rw [← hsp, ← h14, ← h15, ← hbx]
      xsep hm
  xstep 1
  ·
    refine exit_runs (fun m0 hm0' => ?_)
    xgoto hk hm0'
    xstep 1
    refine wpS_lookK (N := x.nst.num) (k := K) (c := x.nst) (i := .own j) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ FvRO s.regs.rbx.toBitVec x.F) ∗ R)
      hc.look hm0 (by rw [hKk]; exact hkey.1) rfl hj rfl hwS hwK hdf hst16 ?_ ?_
    · rw [memRegion_split_top (n := 24) (by omega) hd64]
      xent
    intro jj hjj s' w hM hmk hsp' hsv' hdf' hdi' hdx' hor hm'
    obtain ⟨gbx, gbp, g12, g13, g14, g15⟩ := id hsv'
    have hsaved' : Kraken.X64.SysV.SavedRegs t s' := ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13, g14.trans h14, g15.trans h15⟩
    have hrsp' : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp']
    have hdx2 : s'.regs.rdx.toBitVec = K := by rw [hdx']
    have hdi2 : s'.regs.rdi = s.regs.rdi := hdi'
    have hgs : GS.OK x t.regs.r14.toBitVec (GS.ofN x { x.nst with wk := w }) := ⟨hE.iok, hE.vok, hE.vacc, Grow2.refl _, Ext.refl _, hM, hmk⟩
    have hm2 : s'.dmem ⊨ (s'.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s'.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((StoreCells2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∗ V.cells s'.regs.r14.toBitVec x.vi ∗
          (((s'.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ NumCells s'.regs.r14.toBitVec { x.nst with wk := w }) ∗ FvRO s'.regs.rbx.toBitVec x.F) ∗ R) := by
      rw [hrsp', g14, g15, gbx]
      refine SepProp.Satisfies.mono (Entails.of_eq ?_) hm'
      rw [memRegion_split_top (n := 24) (d := dd) (by omega) hd64]
      show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.nst with wk := w } ∗ _) = _
      generalize NumCells s.regs.r14.toBitVec { x.nst with wk := w } = N0
      ac_rfl
    have hrs' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hrsp']; exact hrs0
    obtain ⟨Z, eZ, -⟩ := numCells_ents s'.regs.r14.toBitVec { x.nst with wk := w }
    have hwS' : RdOK (s'.regs.r14.toBitVec + 3908#64) 4 := by rw [g14]; exact RdOK.of_wr (hwS.sub 3908 4 (by omega))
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
      have hwB' : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [g15]; exact hwB
      have hix' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi2]; exact hix
      refine exit_runs (fun m1 hm1 => ?_)
      simp only [StoreCells2, HotCells] at hm1
      rw [eZ] at hm1
      xgoto hk hm1
      xrun hk
      ·
        refine exit_runs (fun m2 hm2 => Runs.done (Or.inl (Or.inr (RBack.exit hsaved'.2.2.2.2.1 hsaved'.2.2.2.2.2 hdf' Kept.intro (ConLecheX86.F2.Prove.F11.Replace.Left.refl hE.iok.wf2) hgs.after ?_))))
        simp only [RCells, NWalk, StoreCells2, HotCells]
        rw [← hsp, ← h14, ← h15, ← hbx, ← hrsp', ← g14, ← g15, ← gbx, eZ]
        xsep hm2
      xcut (.miss v i' { x.nst with wk := w })
      · exact ⟨⟨hsp'.trans hsp, hdi2.trans hdi, hsaved', hdf', Kept.intro, hE, hge⟩, by show BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32) = _; rw [hdi2, hdi], hcx, hdx2.trans hKk, hv, hcomp, hi', hgs⟩
      · simp only [Mem0, GCells, RCells, NWalk, StoreCells2, HotCells]
        rw [← hsp, ← h14, ← h15, ← hbx, ← hrsp', ← g14, ← g15, ← gbx, eZ]
        xsep hm
    ·
      have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
      obtain ⟨r, hr, -, hQ⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ Says (2 ^ 32) 65535 x.nst.num (RfvP x.F x.st) K r := by
        obtain h | ⟨h, -⟩ := hor
        · exact h
        · rw [h] at hb; exact absurd hb (by decide)
      xstep 1
      refine exit_runs (fun m1 hm1 => Runs.done (Or.inl (hback _ r { x.nst with wk := w } (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hrsp', hsp]) hdf' hsaved' Kept.intro hr (hKk ▸ hQ) hgs ?_)))
      simp only [Mem0, GCells, RCells, NWalk]
      rw [← hsp, ← h14, ← h15, ← hbx, ← hrsp', ← g14, ← g15, ← gbx]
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
    refine exit_runs (fun m1 hm1 => Runs.done (Or.inl ?_))
    refine hback _ r x.nst (by dsimp only; rw [hsp]) hdf hsaved hkept rfl (hKk ▸ hQ) hE.gs ?_
    simp only [Mem0, GCells, RCells, NWalk]
    rw [← hsp, ← h14, ← h15, ← hbx]
    xsep hm1

end ConLecheX86.F2.Prove.F11.Rfv.GoM

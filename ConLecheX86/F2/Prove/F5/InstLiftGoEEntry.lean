import ConLecheX86.F2.Prove.F5.InstLiftGoELook
import ConLecheX86.F2.Prove.F7.InstSpine

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Hand.Kept.WkTab (WkSt WkAcc)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F5.InstLift.Go.E

open ConLecheX86.Prove.Walk ConLecheX86.Prove.F5.InstLift ConLecheX86.Prove.F5.InstLift.Go

variable [XHost]

seal eKey in
set_option maxHeartbeats 4000000 in
theorem front (look : Walk.Wn.Key.KLookRuns) {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) {V : Tables2} {mk dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64}
    {t : MachineData} (hC : Call mk dd x t) (hdf : t.df = false) (hm : t.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ (LSCells x t (LS.ofArgs x) ∗ R))
    (hbvar : ∀ s, (cuts V mk dd x 0#64 R ra t).pre .bvar s → (cuts V mk dd x 0#64 R ra t).mem .bvar s s.dmem →
      Runs (Kraken.Labels.label! "inst_lift_go_e__bvar") s (OutE V mk dd x R ra t))
    (hmiss : ∀ (x' : GoArgs V) (pl : BitVec 64), PlOK pl → Call mk dd x' t → ∀ s, (cuts V mk dd x' pl R ra t).pre .miss s → (cuts V mk dd x' pl R ra t).mem .miss s s.dmem →
      Runs (Kraken.Labels.label! "inst_lift_go_e__miss") s (OutE V mk dd x' R ra t)) :
    Runs (Kraken.Labels.label! "inst_lift_go_e") t (OutE V mk dd x R ra t) := by
  obtain ⟨hal, hargs, hacc0, hstk, hdd⟩ := id hC
  obtain ⟨hok, hvok, hrdi, hdec, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr, h32⟩ := id hargs
  obtain ⟨hacc, hvacc, ⟨hwacc, hnacc⟩, hracc⟩ := id hacc0
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf2.cap_le
  obtain ⟨-, hdiw, -⟩ := kid_facts2 hok hdec
  have hw1 : t.regs.rdi.toBitVec.toNat < x.img.us.length := by
    have : t.regs.rdi.toBitVec.toNat + 3 ≤ x.img.us.length := hdiw
    lia
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hrR := il_ret_rd hstk
  simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, Walk.Wn.NumCells] at hm
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = eKey x t := ⟨_, rfl⟩
  have hk0 : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.e0 k := XInfixAt.append_left hk
  refine region_enter (s := t) (m := t.dmem) (M := Satisfies _) hk0 (label_addr (j := 0) hk0 rfl) hm ?_
  unfold ConLecheX86.F2.Prove.F5.InstLiftCode.e0
  refine wpS_label ?_
  xstep 2
  ·
    have ht : BitVec.setWidth 8 (x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32) = 1#8 := by assumption
    obtain ⟨j, rfl⟩ := il_tag1 hok hv ht
    refine exit_runs (fun m hm => hbvar _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hC, j, hv⟩ ?_)
    simp only [cuts, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2, Walk.Wn.NumCells]
    xsep hm
  have ht : (BitVec.setWidth 8 (x.img.us.getD t.regs.rdi.toBitVec.toNat 0#32) == 1#8) = false := by assumption
  have hne1 := il_tag_ne1 hok hv ht
  xstep 4
  rw [key_eq hmo hrdi, ← hK]
  refine Walk.Wn.Key.wpS_ask (c := x.gen.nst) (F := ?F) (S := t.regs.r14.toBitVec) rfl hmo.1.ok.len hnacc.1 ?hF fun j hj => ?_
  case hF => unfold Walk.Wn.NumCells; xent
  have hpl : Walk.Wn.IsPlace (.own j) := hj
  xstep 1
  ·
    refine exit_runs (fun m hm => hmiss x _ ⟨_, hpl, rfl⟩ hC _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hC, hK, rfl, v, hv, hne1⟩ ?_)
    simp only [cuts, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2]
    xsep hm
  xstep 1
  ·
    have hk1 : XInfixAt (ConLecheX86.F2.Prove.F5.InstLiftCode.e0 ++ ConLecheX86.F2.Prove.F5.InstLiftCode.e1 ++ ConLecheX86.F2.Prove.F5.InstLiftCode.e2 ++ ConLecheX86.F2.Prove.F5.InstLiftCode.e3 ++
        (ConLecheX86.F2.Prove.F5.InstLiftCode.e15 ++ ConLecheX86.F2.Prove.F5.InstLiftCode.e16)) k := by
      rw [← List.append_assoc]
      unfold ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e at hk
      iterate 11 replace hk := XInfixAt.append_left hk
      exact hk
    refine exit_runs (fun m hm => over_runs look (XInfixAt.append_right hk1) hC ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩ hK ⟨_, hpl, rfl⟩ hv hne1 ?_
      (fun w pl h1 h2 => hmiss _ pl h1 h2))
    simp only [cuts, LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2]
    xsep hm
  ·
    have hke : Walk.Wn.nKey x.gen.nst.wn j = K := by
      have h1 : (Walk.Wn.nKey x.gen.nst.wn j).ult K = false := by assumption
      have h2 : K.ult (Walk.Wn.nKey x.gen.nst.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    have hst : IStable x.vs x.st (hOf t) satLbr (Walk.Wn.nRes x.gen.nst.wn j).toNat := e_hit hrdi (Walk.Wn.Key.Memo.hit hmo.1 hj (hke.trans hK))
    refine Walk.Wn.wpS_nload (c := x.gen.nst) (j := j) (F := ?F) (S := t.regs.r14.toBitVec) rfl hmo.1.ok.len hj rfl hnacc.1 ?hF ?_
    case hF => xent
    obtain ⟨W, hW⟩ : ∃ W : BitVec 32, W = Walk.Wn.nRes x.gen.nst.wn j := ⟨_, rfl⟩
    rw [← hW] at hst ⊢
    have hres : (BitVec.setWidth 64 W).toNat = W.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans W.isLt (by decide))
    xstep 1
    refine exit_runs (fun m hm => Runs.done ?_)
    refine go_ret (by simp) hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ (by lia) ?_
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of (ls := LS.ofArgs x) (by
        show ilw _ _ _ _ = some ((BitVec.setWidth 64 W).toNat, _)
        rw [hres]; exact hst) (LS.OK.ofArgs hok hvok hvacc hwl hmo hsl))))) ?_
    simp only [LSCells, LS.ofArgs, ILCells, ILRange, StoreCells2, HotCellsApp2]
    xsep hm

/-- **The outcome of `inst_lift_go` at the depth `satLbr`** is `inst_lift_go_e`'s, for a machine `s` that keeps the entry's
stack pointer, callee-saved registers and argument handle. -/
theorem out_bvar {V : Tables2} {mk dd : Nat} {x : GoArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {st : MachineState} (hsp : s.regs.rsp = t.regs.rsp) (hdi : s.regs.rdi = t.regs.rdi)
    (hsi : s.regs.rsi.toBitVec.toNat = satLbr) (hsv : Kraken.X64.SysV.SavedRegs t s) (hk : Kept t s)
    (h : OutW V mk dd x R ra s st) : OutE V mk dd x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsv
  have hpost : (instLiftGoC V mk dd).post x s.noMem st.data.noMem = (instLiftGoEC V mk dd).post x t.noMem st.data.noMem := by
    simp only [instLiftGoC, instLiftGoEC, MachineData.noMem]
    rw [hdi, hsi, h14, h15]
  rcases h with (⟨hpc, ⟨hrsp, hdf, ⟨hbx', hbp', h12', h13', h14', h15'⟩, hm⟩, hk', hres⟩ | ⟨hend, hm⟩) | ⟨h1, h2, h3, h4, h5, ls, hls, hr, hm⟩
  · refine Or.inl (Or.inl ⟨hpc, ⟨?_, hdf, ⟨hbx'.trans hbx, hbp'.trans hbp, h12'.trans h12, h13'.trans h13,
      h14'.trans h14, h15'.trans h15⟩, ?_⟩, ConLecheX86.Prove.Exit.kept_trans hk hk', trivial⟩)
    · rw [hrsp, hsp]
    · rw [hsp, hpost] at hm
      exact hm
  · exact Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend h14 h15 hk, hm⟩)
  · rw [h14] at hls
    rw [show cOf s = satLbr from hsi, show hOf s = hOf t by unfold hOf; rw [hdi]] at hr
    refine Or.inr ⟨h1, h2.trans h14, h3.trans h15, h4, ConLecheX86.Prove.Exit.kept_trans hk h5, ls, hls, hr, ?_⟩
    rw [hsp, show LSCells x s ls = LSCells x t ls by unfold LSCells; rw [h14, h15]] at hm
    exact hm

theorem exitS_tailW {α : Type} {c : Contract α} {X : α → SepProp → Int64 → MachineData → MachineState → Prop} {d : Nat} {e : Int64} (hc : ConLecheX86.F2.Prove.Walk.Whole.MeetsW c X d e) {x : α}
    {R : SepProp} {ra : Int64} {s : MachineData} {P : SepProp} {T : MachineState → Prop} (hd : d ≤ 2 ^ 64)
    (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ (c.pre x s.noMem ∗ R))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false) (hargs : c.args x s.noMem) (hacc : c.acc x s.noMem) (hstk : StackOK d s)
    (hout : ∀ m st, P.Satisfies m → ConLecheX86.F2.Prove.Walk.Whole.OutcomeW c X d x R ra { s with dmem := m } st → T st) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) e s P.Satisfies := by
  intro m hm
  have hcall : Kraken.X64.SysV.Call d (SepProp.Satisfies (c.pre x s.noMem ∗ R)) ra { s with dmem := m } := by
    refine ⟨hal, hdf, ?_⟩
    have h2 := sat_split_retCell (SepProp.Satisfies.mono hmem hm)
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region hd h) h2
  exact Runs.mono (hc x R ra { s with dmem := m } hcall hargs hacc hstk) fun st hst => hout m st hm hst

set_option maxHeartbeats 1000000 in
theorem r_bvar {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_go_e k) (V : Tables2) (mk dd : Nat)
    (x : GoArgs V) (pl : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
    (hgo : MetGo V mk dd) :
    (cuts V mk dd x pl R ra t).Region (OutE V mk dd x R ra t) .bvar := by
  xenter hk
  obtain ⟨⟨hrsp, hdi, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hal, hargs, hacc0, hstk, hdd⟩, j, hj⟩ := hpre
  obtain ⟨hok, hvok, hrdi, hdec, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr, -⟩ := id hargs
  obtain ⟨hacc, hvacc, hwacc, hracc⟩ := id hacc0
  xrun hk
  refine exitS_tailW hgo (x := x) (R := R) (ra := ra) (by lia) ?_ ?_ hdf ?_ ?_ ?_ ?_
  · show _ ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
        ILCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws ∗ ILRange s.regs.r14.toBitVec x.top x.cs) ∗ R)
    rw [hrsp, h14, h15]
    exact SepProp.entails_refl _
  · show s.regs.rsp.toBitVec.toNat % 16 = 8
    rw [hrsp]; exact hal
  · simp only [instLiftGoC, MachineData.noMem]
    rw [hdi, hrsp]
    exact ⟨hok, hvok, hrdi, hdec, Or.inr ⟨by decide, j, hj⟩, hcut, htop, hcs, hwl, hwb, hmo, hsl, hlim48, hlimr⟩
  · simp only [instLiftGoC, MachineData.noMem]
    rw [h14, h15]
    exact ⟨hacc, hvacc, hwacc, hracc⟩
  · show StackAt dd s.regs.rsp.toBitVec
    rw [hrsp]; exact hstk
  · intro mm st _ hout
    refine Or.inl (out_bvar ?_ ?_ ?_ ?_ ?_ hout)
    · exact hrsp
    · exact hdi
    · show (65535#64 : BitVec 64).toNat = satLbr
      decide
    · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
    · exact hkept

end ConLecheX86.F2.Prove.F5.InstLift.Go.E

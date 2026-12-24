import ConLecheX86.F2.Prove.Walk.WkOwnAt
import ConLecheX86.F2.Prove.Walk.KeyMemo
import ConLecheX86.F2.Prove.Walk.WkZero
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.RappGoRPut
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.RappC
import ConLecheX86.F2.Prove.F11.RappGoCuts
import ConLecheX86.F2.Prove.F11.RappPolicy
import ConLecheX86.F2.Prove.F11.RappsCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Store.MakerTail2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rapp.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rapp ConLecheX86.Prove.F11.Rapp.GoM

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rapp

open Lean Elab Tactic Meta in
/-- (debug) print the last `n` hypotheses of the goal. -/
elab "xlast" n:num : tactic => withMainContext do
  let lctx ← getLCtx
  let decls := (lctx.decls.toList.filterMap id).reverse.take n.getNat
  for d in decls do logInfo m!"{d.userName} : {d.type}"

/-- Close a branch whose taken condition (the last or the second last hypothesis) contradicts the tag fact `hal`. -/
macro "xtagno" hal:ident : tactic =>
  `(tactic| first
    | (rename_i hx; rw [$hal:ident] at hx; exact absurd hx (by decide))
    | (rename_i hx _; rw [$hal:ident] at hx; exact absurd hx (by decide)))

open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells Place IsPlace wnWords wnSlots oWn numW)
open ConLecheX86.F2.Prove.Walk.Wn (keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (putK)
open ConLecheX86.Hand.Kept.WkTab (WkAcc WkSt WkOK)

variable [XHost]

omit [XHost] in
theorem Base.far [XHost] {V : Tables2} {dm dd : Nat} {x : PA V} {t : MachineData} (h : Base dm dd x t) {w : WkSt} {i : Place} (hi : IsPlace i)
    (hm : RappM x.names x.us x.n x.st x.num { x.nst with wk := w }) (hk : w.mark = x.mark) : Base dm dd (x.far w i) t := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, -, -, -, a11, a12⟩, b2, b3, b4, b5, b6, b7, b8⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, hm, hk, hi, a11, a12⟩, b2, b3, b4, b5, b6, b7, b8⟩

set_option maxHeartbeats 4000000 in
theorem r_memo {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE)
    (hvisit : ∀ (w : WkSt) (i : Place), IsPlace i → RappM x.names x.us x.n x.st x.num { x.nst with wk := w } → w.mark = x.mark → ∀ s,
      (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd (x.far w i) R ra t).pre (.miss v) s → (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd (x.far w i) R ra t).mem (.miss v) s s.dmem →
      X86WP.Runs (Kraken.Labels.label! "ib_replace_apps_go__miss") s (RappOut V dm dd x R ra t)) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region (RappOut V dm dd x R ra t) (.memo v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, hv, hcomp, hal⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hmemo, hmk, hpl, hlim48, hres⟩ := hB.entry
  obtain ⟨hwS, hvacc, hr56, hwT, hwK⟩ := hB.acc
  obtain ⟨hwS1, hwS2, -, -, -⟩ := id (hwS : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img)
  have hgd := hB.guard
  have hdd48 : 48 ≤ dd := by have := hres hgd; omega
  have hd64 := hB.dd64
  have hh32 := hB.h32
  have hN1 := hmemo.pos
  have hN := hmemo.lt
  have hnum := hmemo.num
  have hkof := ConLecheX86.F2.Prove.Walk.Wn.keyP_of (d := 0) hh32 (Nat.zero_le _) hN1 hN
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have hhd : (x.st.decodeE (hOf t)).isSome := hB.hd
  obtain ⟨-, hhl3, -⟩ := MkApp.kid_facts2 hiok hhd
  have hhl : hOf t < x.img.us.length := by omega
  rw [← hrdi] at hhl
  have htag := tag_hdr hiok hv
  rw [← hrdi] at htag
  rw [← h14] at hwS1 hwT hwK
  rw [← h15] at hwS2
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]; simp
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := by
    have := (stack_top hB.stk (n := 0) (Nat.zero_le _)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, ht] at this
    exact this
  have hst16 : StackAt 16 (s.regs.rsp.toBitVec - 8#64) := by
    have h := stk_below hB.stk (D := 16) (f := 8) (by omega)
    rw [ht] at h; exact h
  have hback : ∀ (s' : MachineData) (r : BitVec 32) (c : NumSt), s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64 → s'.df = false → Kraken.X64.SysV.SavedRegs t s' →
      s'.regs.rax.toBitVec = r.setWidth 64 → RappP x.names x.us x.n x.st (hOf t) 0 r → RappM x.names x.us x.n x.st x.num c → c.old = x.nst.old → c.wk.mark = x.mark →
      (s'.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (PCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x x.img x.vi c ∗ R)) → RappOut V dm dd x R ra t ⟨s', ra⟩ := by
    intro s' r c h1 h2 h3 h4 h5 h6 h7 h8 hm
    refine go_ret (by rw [h1, ht]) h2 h3 Kept.intro (by omega) (SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (post_of x.st x.img x.vi c ⟨?_, hiok, hvok, hvacc, Grow2.refl _, h6, h7, h8⟩)))) hm)
    show rapp x.names x.us 0 x.n (hOf t) x.st = some (s'.regs.rax.toBitVec.toNat, x.st)
    rw [h4, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))]
    exact h5
  simp only [Mem0, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [ht, ← h14, ← h15, ← hbx]
  xstep 1
  refine ConLecheX86.F2.Prove.Walk.Wn.Key.wpS_ask0 (c := x.nst) (e := hOf t) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmemo.ok (by rw [hnum]; exact hN1) hrdi hh32
    (RdOK.of_wr (hwS1.sub 3640 4 (by omega))) hwT ?hF fun j hj => ?_
  case hF => xent
  rw [hnum]
  obtain ⟨K, hK⟩ : ∃ K : BitVec 64, K = keyP (hOf t) 0 x.num := ⟨_, rfl⟩
  rw [← hK]
  xstep 1
  ·
    refine exit_runs (fun m hm => X86WP.Runs.mono (hvisit x.nst.wk (.own j) hj hmemo hmk _
      ⟨⟨hsp, hsaved, hdf, hkept, hB.far (i := .own j) hj hmemo hmk⟩, hdi, hv, hcomp, hal, rfl, hK⟩ ?_) (fun _ h => Or.inl h))
    simp only [cuts, Mem0, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, PA.far]
    rw [ht, ← h14, ← h15, ← hbx]
    xsep hm
  xstep 1
  ·
    refine exit_runs (fun m0 hm0 => ?_)
    xgoto hk hm0
    xstep 1
    refine ConLecheX86.F2.Prove.Walk.Wn.Key.wpS_lookK (i := .own j) (k := K) (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 24) ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ HsRO s.regs.rbx.toBitVec x.names) ∗ R)
      look hmemo (hK ▸ hkof.1) rfl hj rfl hwS1 hwK hdf hst16 ?_ ?_
    · rw [memRegion_split_top (n := 24) (by omega) hd64]
      xent
    intro j' hj' s' v' hm' hmk' hsp' hsv' hdf' hdi' hdx' hor hmem'
    obtain ⟨gbx, gbp, g12, g13, g14, g15⟩ := id hsv'
    have hsaved' : Kraken.X64.SysV.SavedRegs t s' := ⟨gbx.trans hbx, gbp.trans hbp, g12.trans h12, g13.trans h13, g14.trans h14, g15.trans h15⟩
    have hrsp' : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp']
    have hdx2 : s'.regs.rdx.toBitVec = K := by rw [hdx']
    have hdi2 : s'.regs.rdi = s.regs.rdi := hdi'
    have hmem2 : s'.dmem ⊨ (s'.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s'.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (StoreCells2 s'.regs.r15.toBitVec s'.regs.r14.toBitVec x.img ∗ V.cells s'.regs.r14.toBitVec x.vi ∗
          (((s'.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ NumCells s'.regs.r14.toBitVec { x.nst with wk := v' }) ∗ HsRO s'.regs.rbx.toBitVec x.names) ∗ R := by
      rw [hrsp', g14, g15, gbx]
      refine SepProp.Satisfies.mono (Entails.of_eq ?_) hmem'
      rw [memRegion_split_top (n := 24) (d := dd) (by omega) hd64]
      show memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 24) 24 ∗ (NumCells s.regs.r14.toBitVec { x.nst with wk := v' } ∗ _) = _
      generalize NumCells s.regs.r14.toBitVec { x.nst with wk := v' } = N0
      ac_rfl
    have hrs0' : RdOK s'.regs.rsp.toBitVec 8 := by rw [hrsp']; exact hrs0
    refine runs_of_wpS_cont (s := s') (m := s'.dmem) (M := Satisfies _) hj' hmem2 ?_
    xstep 1
    xstep 1
    ·
      have hb : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by assumption
      obtain ⟨-, i', hi', hci⟩ : s'.regs.rax.toBitVec = 0#64 ∧ ∃ i', IsPlace i' ∧ s'.regs.rcx.toBitVec = i'.off := by
        obtain ⟨r, hr, hr0, -⟩ | h := hor
        · rw [hr] at hb
          exact absurd (by rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq] at hb; exact hb) hr0
        · exact h
      have hwB : RdOK s'.regs.r15.toBitVec (4 * x.img.us.length) := by rw [g15]; exact hwS2
      have hhl' : s'.regs.rdi.toBitVec.toNat < x.img.us.length := by rw [hdi2]; exact hhl
      refine exit_runs (fun m1 hm1 => ?_)
      xgoto hk hm1
      xstep 1
      refine ConLecheX86.F2.Prove.Walk.Wn.wpS_fullAt (c := { x.nst with wk := v' }) (F := ?F) (S := s'.regs.r14.toBitVec) rfl (by rw [g14]; exact hwS1) ?hF (fun f => ?_) (fun f => ?_)
      case hF => xent
      ·
        refine exit_runs (fun m hm => X86WP.Runs.done (Or.inl (Or.inr ⟨rfl, hsaved'.2.2.2.2.1, hsaved'.2.2.2.2.2, hdf', x.st, x.img, x.vi, { x.nst with wk := v' },
          ⟨hiok, hvok, hvacc, Grow2.refl _, hm', rfl, hmk'.trans hmk⟩, RappLeft.refl hiok.wf, ?_⟩)))
        simp only [PCells, RCells]
        rw [ht, ← h14, ← h15, ← hbx, ← hrsp', ← g14, ← g15, ← gbx]
        xsep hm
      simp only [StoreCells2, HotCells]
      xstep 2
      refine exit_runs (fun m hm => X86WP.Runs.mono (hvisit v' i' hi' hm' (hmk'.trans hmk) _
        ⟨⟨by show s'.regs.rsp.toBitVec = _; rw [hrsp', ← ht]; simp, hsaved', hdf', Kept.intro, hB.far hi' hm' (hmk'.trans hmk)⟩, hdi2.trans hdi, hv, hcomp, ?_, hci, hdx2.trans hK⟩ ?_) (fun _ h => Or.inl h))
      · show BitVec.setWidth 8 (BitVec.setWidth 64 (x.img.us.getD s'.regs.rdi.toBitVec.toNat 0#32)) = _
        rw [BitVec.setWidth_setWidth_of_le _ (by omega), hdi2]; exact htag
      · simp only [cuts, Mem0, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA, PA.far, StoreCells2, HotCells]
        rw [ht, ← h14, ← h15, ← hbx, ← hrsp', ← g14, ← g15, ← gbx]
        xsep hm
    ·
      have hb : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
      obtain ⟨r, hr, -, hs⟩ : ∃ r : BitVec 32, s'.regs.rax.toBitVec = r.setWidth 64 ∧ r ≠ 0#32 ∧ ConLecheX86.F2.Prove.Walk.Wn.Key.Says (2 ^ 32) 65535 x.num (RappP x.names x.us x.n x.st) K r := by
        obtain h | ⟨h, -⟩ := hor
        · exact h
        · rw [h] at hb; exact absurd hb (by decide)
      xstep 1
      refine exit_runs (fun m hm => X86WP.Runs.done (Or.inl (hback _ r { x.nst with wk := v' } (by show s'.regs.rsp.toBitVec + 8#64 = _; rw [hrsp']) hdf' hsaved' hr
        (hs (hOf t) 0 hK hh32 (Nat.zero_le _)) hm' rfl (hmk'.trans hmk) ?_)))
      simp only [PCells, RCells]
      rw [ht, ← h14, ← h15, ← hbx, ← hrsp', ← g14, ← g15, ← gbx]
      xsep hm
  ·
    have hke : ConLecheX86.F2.Prove.Walk.Wn.nKey x.nst.wn j = K := by
      have h1 : (ConLecheX86.F2.Prove.Walk.Wn.nKey x.nst.wn j).ult K = false := by assumption
      have h2 : K.ult (ConLecheX86.F2.Prove.Walk.Wn.nKey x.nst.wn j) = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm h2 h1)
    refine ConLecheX86.F2.Prove.Walk.Wn.wpS_nload (c := x.nst) (j := j) (F := ?F) (S := s.regs.r14.toBitVec) rfl hmemo.ok.len hj rfl hwT ?hF ?_
    case hF => xent
    xstep 1
    refine exit_runs (fun m hm => X86WP.Runs.done (Or.inl (hback _ (ConLecheX86.F2.Prove.Walk.Wn.nRes x.nst.wn j) x.nst rfl hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ rfl
      ((hmemo.hit hj hke) (hOf t) 0 hK hh32 (Nat.zero_le _)) hmemo rfl hmk ?_)))
    simp only [PCells, RCells]
    rw [ht, ← h14, ← h15, ← hbx]
    xsep hm

omit [XHost] in
theorem tag_app (a b : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.app a b)) = 5 := rfl
omit [XHost] in
theorem tag_lam (a b : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.lam a b)) = 6 := rfl
omit [XHost] in
theorem tag_pi (a b : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.forallE a b)) = 7 := rfl
omit [XHost] in
theorem tag_let (a b c : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.letE a b c)) = 8 := rfl
omit [XHost] in
theorem tag_proj (sn : Handle) (i : Nat) (e : Handle) : ConLecheX86.Prove.Store.tagOf (.e (.proj sn i e)) = 11 := rfl

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RappsCode.code k) (V : Tables2) (dm dd : Nat) (x : PA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (v : NodeE) :
    (ConLecheX86.F2.Prove.F11.Rapp.GoM.cuts V dm dd x R ra t).Region (RappOut V dm dd x R ra t) (.miss v) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hB⟩, hdi, hv, hcomp, hal, hrcx, hrdx⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  obtain ⟨hiok, hvok, hrbp, hr12, hus, hr13, hnl, hmemo, hmk, hpl, hlim48, hres⟩ := hB.entry
  have hgd := hB.guard
  have hdd48 : 48 ≤ dd := by have := hres hgd; omega
  have hdd32 : 32 ≤ dd := by omega
  have hd64 := hB.dd64
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]; simp
  obtain ⟨hrs, hws⟩ := stack_top hB.stk (n := 16) (by omega)
  rw [ht] at hrs hws
  have hOK := ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.OK.ofA hB.entry hB.acc
  simp only [Mem0, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
  rw [ht, frame3 _ hdd32 hd64, ← h14, ← h15, ← hbx]
  xnormt
  have hF : Frame dm dd x t 24 { s with regs := { s.regs with rsp := ⟨s.regs.rsp.toBitVec - 24#64⟩ } } :=
    ⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [ht], ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hB⟩
  rcases v with _ | _ | _ | ⟨c, u⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | _ | _ | ⟨sn, i, e⟩ <;>
    try exact hcomp.elim
  · rw [tag_app] at hal
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.app a b)
      · exact ⟨hF, hdi, hv⟩
      · simp only [Mem3, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hrdx, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_lam] at hal
    have ha := kid_lt hiok.wf hv (c := a) (by simp [Node.kids])
    have hb := kid_lt hiok.wf hv (c := b) (by simp [Node.kids])
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.bin 6 a b (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x))
      · exact ⟨hF, hdi, ⟨rfl, ha, hb, Or.inr (Or.inl rfl), hv,
          fun stp _ hx => by rw [rapp_lam_d x.names x.us 0 x.n (hx.viewE? hv), if_pos ha, if_pos hb]; rfl⟩, hOK⟩
      · simp only [Mem3, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hrdx, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_pi] at hal
    have ha := kid_lt hiok.wf hv (c := a) (by simp [Node.kids])
    have hb := kid_lt hiok.wf hv (c := b) (by simp [Node.kids])
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.bin 7 a b (ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA x))
      · exact ⟨hF, hdi, ⟨rfl, ha, hb, Or.inr (Or.inr rfl), hv,
          fun stp _ hx => by rw [rapp_pi_d x.names x.us 0 x.n (hx.viewE? hv), if_pos ha, if_pos hb]; rfl⟩, hOK⟩
      · simp only [Mem3, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hrdx, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_let] at hal
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.lett a b c)
      · exact ⟨hF, hdi, hv⟩
      · simp only [Mem3, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hrdx, ← h14, ← h15, ← hbx]
        xsep hm
  · rw [tag_proj] at hal
    as_aux_lemma =>
      xrun hk
      all_goals first | xtagno hal | skip
      xcut (.proj sn i e)
      · exact ⟨hF, hdi, hv⟩
      · simp only [Mem3, GCells, PCells, RCells, ConLecheX86.F2.Prove.F11.Rapp.GoM.GS.ofA]
        rw [ht, ← hrcx, ← hrdx, ← h14, ← h15, ← hbx]
        xsep hm

end ConLecheX86.F2.Prove.F11.Rapp.GoM

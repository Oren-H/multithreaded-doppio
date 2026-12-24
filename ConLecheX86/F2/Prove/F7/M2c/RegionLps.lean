import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.MajorC
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.F7.M2c.Cuts
import ConLecheX86.F2.Prove.F7.M2c.LpsNext
import ConLecheX86.F2.Prove.F7.M2c.LpsStuck
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.Prove.F7.FnzBase
import ConLecheX86.Prove.F5.Spine
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.M3a.Iota
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.G7aSpec
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.M2c.Code
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.M2c
open_if_ns ConLecheX86.F2.Prove.F7.M2c

namespace ConLecheX86.F2.Prove.F7.M2c.RegionLps
open_if_ns ConLecheX86.Prove

/-! ## Pure facts: when the eta rescue's table is found, and when it is not -/

/-- The two level lists are equal once every index below their common length has been compared. -/
theorem lps_eq_of_all {l1 l2 : List Handle} (hlen : l1.length = l2.length) {j : Nat}
    (hj : j = l1.length) (h : ∀ i, i < j → l1[i]? = l2[i]?) : l1 = l2 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < j
  · exact h i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- `etaRescueTableH` answers the table found for `T` when the eta capability holds, the table's constructor is
the rule's and every level matches. -/
theorem eta_some {tbl : ProjTableH} {ctor : Handle} {cvj cvT : CValH} {caps : IndCapsH}
    (heta : caps.eta = true) (htc : tbl.ctor = ctor) (hl : cvj.lps = cvT.lps) :
    etaRescueTableH (some tbl) ctor cvj cvT caps = some tbl := by
  simp [etaRescueTableH, heta, htc, hl]

theorem etaOr_eta (fe : EnvV) (eager : Bool) (kn : KnotH) (d : Nat) (major : Handle) {tbl : ProjTableH}
    {rlc T : Handle} {cvj cvT : CValH} {cnP : Nat}
    {caps : IndCapsH} (h : etaRescueTableH (some tbl) rlc cvj cvT caps = some tbl) :
    etaOr fe kn d major rlc cvj T cvT caps (some tbl)
      = tailAt fe eager kn d major 1 rlc cvj cnP T cvT (some tbl) := by
  rw [etaOr, h]
  rfl

/-! ## The level list in the environment's words -/

/-- **Where a level-parameter list lies**: `LpsAt` puts it in ENV (`eb`, `ews`, `et`) or in the overlay record
area (`rb`, `rws`, `rt`); the register the text indexes from is that area's base. -/
theorem lps_where {e : EnvImg} {C b : BitVec 64} {ol : Nat} {lps : List Handle}
    (h : LpsAt e C b ol lps) :
    (b = e.eb ∧ ListAt e.ews e.et ol lps) ∨ (b = e.rb ∧ ListAt e.rws e.rt ol lps) := by
  obtain ⟨o, ⟨-, hb, -, hl⟩ | ⟨-, hb, -, hl⟩⟩ := h
  · exact Or.inl ⟨hb, hl⟩
  · exact Or.inr ⟨hb, hl⟩

/-- **The environment's cells with the two CREC areas first.** The text indexes a level list by a 4-byte scale
(`4(%rsi,%rdx,4)`), which the heap layer steps on a list of 32-bit cells; the areas are stored as 64-bit words.
`Halves.words_halves` turns each area into that view; it is applied at
the use site so that the two notations for a u32 cell list do not have to be named here. -/
theorem envCells_areas (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = FnzBase.EnvState S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.rb ↦₆₄* e.rws) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) := by
  unfold EnvCells FnzBase.EnvState
  ac_rfl

/-- **One area's words re-based at the register that points at a list's count word.** The stepper resolves a
scaled read only when the block's base is the register the address is built from (every worked read has that shape), so the area is cut at the list's word offset. -/
theorem area_split {b r : BitVec 64} {ws : List (BitVec 64)} {ol : Nat} (hol : ol ≤ ws.length)
    (hr : r = b + BitVec.ofNat 64 (8 * ol)) :
    (b ↦₆₄* ws) = (b ↦₆₄* ws.take ol) ∗ (r ↦₆₄* ws.drop ol) := by
  rw [show (b ↦₆₄* ws) = (b ↦₆₄* (ws.take ol ++ ws.drop ol)) from by rw [List.take_append_drop],
    WordList.words_append, List.length_take, show min ol ws.length = ol from by omega, hr]

/-- **An area's words with one counted list's elements as a block based at `r + 4`**, `r` the register that
points at the list's header word: the area cut at word `ol` (`area_split`), read as halves
(`Halves.words_halves`), the header cell peeled off (`pointsToWords32_cons`).

This is the shape `MemRd.of_words32_in` resolves. That rule takes `off := (ea - a).toNat` and then asks for
`off / 4 < vs.length`, so the block's base must carry the SAME displacement as the address: `4(%r,%i,4)`
against a block at `r + 4` leaves `ea - a = i * 4`. A block based at `r` instead leaves `i * 4 + 4` and the
stepper makes no progress at all. -/
theorem list_block {b r : BitVec 64} {ws : List (BitVec 64)} {ol : Nat} {w0 : BitVec 64}
    {rest0 : List (BitVec 64)} (hol : ol ≤ ws.length) (hr : r = b + BitVec.ofNat 64 (8 * ol))
    (hw0 : ws.drop ol = w0 :: rest0) :
    (b ↦₆₄* ws) = (b ↦₆₄* ws.take ol) ∗ (r ↦₃₂ w0.extractLsb' 0 32) ∗
      X86WP.Heap.pointsToWords32 (r + 4#64) (w0.extractLsb' 32 32 :: Halves.halves rest0) := by
  rw [area_split hol hr, Halves.words_halves r, hw0, Halves.halves,
    X86WP.Heap.pointsToWords32_cons]

/-- The slot index `MemRd.of_words32_in` leaves for `4(%r,%i,4)` against a block based at `r + 4`
(`BiInit.idx4_eq` with the displacement 4 instead of 8192). -/
theorem idx4_at (S i : BitVec 64) (h : i.toNat < 2 ^ 62) :
    (S + i * 4#64 + 4#64 - (S + 4#64)).toNat / 4 = i.toNat := by
  have e : S + i * 4#64 + 4#64 - (S + 4#64) = i * 4#64 := by
    rw [BitVec.add_assoc, BitVec.add_comm (i * 4#64), ← BitVec.add_assoc, X86WP.bv_add_sub_cancel_left]
  rw [e, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- An area holding a counted list at word `ol` is not empty from `ol` on. -/
theorem drop_cons {ws : List (BitVec 64)} {lim ol : Nat} {lps : List Handle} (h : ListAt ws lim ol lps)
    (hlim : lim ≤ ws.length) : ∃ w rest, ws.drop ol = w :: rest := by
  rcases hd : ws.drop ol with _ | ⟨w, rest⟩
  · exfalso
    have hl := congrArg List.length hd
    rw [List.length_drop] at hl
    have := h.1; unfold listWords at this; simp at hl; omega
  · exact ⟨w, rest, rfl⟩

open Lean Meta Elab Tactic in
open X86WP.Loop.Tac in
elab "xenter_at " hk:term:max lab:str hm:ident : tactic => withMainContext do
  let hkE ← Term.elabTerm hk none
  let bs ← blocksOf hkE
  let l ← normLabel (mkStrLit lab.getString)
  let some j := bs.byLabel[l]? |
    throwError "xenter_at: no block of the function starts with the label {lab.getString}"
  let bl := bs.arr[j]!
  let hb ← Term.exprToSyntax bl.hb
  let he ← Term.exprToSyntax bl.hend
  let g ← getMainGoal
  let g ← g.withContext do
    let some d := (← getLCtx).findFromUserName? hm.getId | throwError "xenter_at: no hypothesis {hm.getId}"
    let ctx ← X86WP.Tac.mkNormCtx
    let (ty', p?) ← X86WP.Tac.normExpr ctx (← instantiateMVars d.type)
    match ← applySimpResultToLocalDecl g d.fvarId { expr := ty', proof? := p? } (mayCloseGoal := false) with
    | some (_, g') => return g'
    | none => return g
  replaceMainGoal [g]
  withMainContext do
    evalTactic (← `(tactic| show X86WP.Runs (Kraken.Labels.label! $lab) _ _))
    evalTactic (← `(tactic|
      refine X86WP.Loop.region_enter_at $hb (X86WP.Loop.label_head $hb rfl) $he $hm ?_))

/-! ## The region -/

section Regions

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

local notation "VW" => ConLecheX86.F2.Prove.F7.KView.withEnv W

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem r_lps {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.M2c.Code.code_major_to_ctor k) (n : Nat)
    (y : KArgs VW MTA) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ : RState) (x : KImg VW) (φ : Nat) (g : G1) (tbl : ProjTableH) (oj oT j : Nat) :
    (cuts W K n y R ra t).Region ((majorToCtorC W K n).Outcome 0 y R ra t)
      (.lps σ x φ g tbl oj oT j) := by
  intro s hpre m hmem
  have hpre0 := hpre
  have hmem0 := hmem
  simp only [cuts] at hpre hmem
  obtain ⟨l, hla, hlr, hl104, hm⟩ := hmem
  obtain ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15, hdf,
    hkept, hmod, hrep, hgeo, hext, hφ, hext_pk⟩, hg1, hsp, hisK, hft, htab, heta, htc, hlenEq, hjle, hjeq,
    hlpsj, hlpsT, hrsi, hrdi, hrcx, hrdx⟩ := hpre
  have hacc : KAcc VW y.S y.B x := hacc0.of_geom hgeo
  have hS : y.S = s.regs.r14.toBitVec := by rw [h14, h14t]
  have hB : y.B = s.regs.r15.toBitVec := by rw [h15, h15t]
  have hl168 : y.lo.toNat + 168 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlolim; omega
  have hfb : (fb t).toNat = t.regs.rsp.toBitVec.toNat - 168 := by
    simp only [fb, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hfr, hfw⟩ : StackAt 168 t.regs.rsp.toBitVec := hareat.guard (by omega)
  have e168 : t.regs.rsp.toBitVec - BitVec.ofNat 64 168 = s.regs.rbp.toBitVec := by rw [hbp]; rfl
  rw [e168] at hfr hfw
  simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells,
    show VW.envCells y.S y.B x.env = EnvCells y.S x.env from rfl, EnvCells, StoreCells2] at hm
  rw [← hbp, hS, hB] at hm
  xenter_at hk "major_to_ctor__lps" hm
  xrunH hk
  ·
    rename_i hne
    have hnee : s.regs.rdx.toBitVec ≠ s.regs.rcx.toBitVec := by simpa using hne
    have hjlt : j < g.cvj.lps.length := by
      rcases Nat.lt_or_ge j g.cvj.lps.length with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hrdx, hrcx]; omega)) hnee
    have henvx : x.env = y.x.env := hgeo.2.2.1
    have hEA : EnvAcc x.env := hacc.2.2.1
    have hRe : RdOK x.env.eb (4 * (Halves.halves x.env.ews).length) := by
      rw [Halves.length_halves, show 4 * (2 * x.env.ews.length) = 8 * x.env.ews.length from by omega]
      exact RdOK.of_wr hEA.1
    have hRr : RdOK x.env.rb (4 * (Halves.halves x.env.rws).length) := by
      rw [Halves.length_halves, show 4 * (2 * x.env.rws.length) = 8 * x.env.rws.length from by omega]
      exact RdOK.of_wr hEA.2.2.2
    have hEnv : (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.env
        = FnzBase.EnvState s.regs.r14.toBitVec x.env ∗ (x.env.eb ↦₆₄* x.env.ews) ∗
          (x.env.rb ↦₆₄* x.env.rws) ∗ (x.env.ob ↦₆₄* x.env.ows) ∗ (x.env.mb ↦₆₄* x.env.mws) :=
      envCells_areas _ _
    have hER : EnvRep σ.store y.fe x.img x.env := hrep.2.2.1.1
    have hetle : x.env.et ≤ x.env.ews.length := hER.et_le
    have hrtle : x.env.rt ≤ x.env.rws.length := hER.rt_le
    have hlpsj' : LpsAt x.env g.Cj g.bj oj g.cvj.lps := by rw [henvx]; exact hlpsj
    have hlpsT' : LpsAt x.env g.CT g.bT oT g.cvT.lps := by rw [henvx]; exact hlpsT
    rcases lps_where hlpsj' with ⟨hbj, hlj⟩ | ⟨hbj, hlj⟩
    · have hojle : oj ≤ x.env.ews.length := by have := hlj.1; unfold listWords at this; omega
      have hrsi' : s.regs.rsi.toBitVec = x.env.eb + BitVec.ofNat 64 (8 * oj) := by rw [hrsi, hbj]
      obtain ⟨w0, rest0, hw0⟩ := drop_cons hlj hetle
      have hlen0 : x.env.ews.length - oj = rest0.length + 1 := by
        have hl := congrArg List.length hw0
        rw [List.length_drop, List.length_cons] at hl; omega
      have hbndj : s.regs.rdx.toBitVec.toNat
          < (w0.extractLsb' 32 32 :: Halves.halves rest0).length := by
        rw [List.length_cons, Halves.length_halves, hrdx]
        have := hlj.1; unfold listWords at this; omega
      have hRj : RdOK (s.regs.rsi.toBitVec + 4#64)
          (4 * (w0.extractLsb' 32 32 :: Halves.halves rest0).length) := by
        rw [List.length_cons, Halves.length_halves, hrsi',
          show x.env.eb + BitVec.ofNat 64 (8 * oj) + 4#64
            = x.env.eb + BitVec.ofNat 64 (8 * oj + 4) from by
              rw [BitVec.add_assoc]; congr 1
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]]
        exact (RdOK.of_wr hEA.1).sub (8 * oj + 4) (4 * (2 * rest0.length + 1)) (by omega)
      rw [hEnv, list_block hojle hrsi' hw0, Halves.words_halves x.env.rb]
      bv_hiddenK (xstep 1)
      all_goals bv_pruneK
      rcases lps_where hlpsT' with ⟨hbT, hlT⟩ | ⟨hbT, hlT⟩
      · have hoTle : oT ≤ x.env.ews.length := by have := hlT.1; unfold listWords at this; omega
        have hrdi' : s.regs.rdi.toBitVec = x.env.eb + BitVec.ofNat 64 (8 * oT) := by rw [hrdi, hbT]
        obtain ⟨w1, rest1, hw1⟩ := drop_cons hlT hetle
        have hlen1 : x.env.ews.length - oT = rest1.length + 1 := by
          have hl := congrArg List.length hw1
          rw [List.length_drop, List.length_cons] at hl; omega
        have hbndT : s.regs.rdx.toBitVec.toNat
            < (w1.extractLsb' 32 32 :: Halves.halves rest1).length := by
          rw [List.length_cons, Halves.length_halves, hrdx]
          have := hlT.1; unfold listWords at this; omega
        have hRT : RdOK (s.regs.rdi.toBitVec + 4#64)
            (4 * (w1.extractLsb' 32 32 :: Halves.halves rest1).length) := by
          rw [List.length_cons, Halves.length_halves, hrdi',
            show x.env.eb + BitVec.ofNat 64 (8 * oT) + 4#64
              = x.env.eb + BitVec.ofNat 64 (8 * oT + 4) from by
                rw [BitVec.add_assoc]; congr 1
                rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]]
          exact (RdOK.of_wr hEA.1).sub (8 * oT + 4) (4 * (2 * rest1.length + 1)) (by omega)
        rw [← list_block hojle hrsi' hw0, list_block hoTle hrdi' hw1]
        have hj62 : s.regs.rdx.toBitVec.toNat < 2 ^ 62 := by
          have hgeb := hER.eb_geom.2
          have hw := hlj.1
          unfold listWords at hw
          omega
        have ecell0 : (Halves.halves (x.env.ews.drop oj)).getD (j + 1) 0
            = (w0.extractLsb' 32 32 :: Halves.halves rest0).getD j 0 := by
          rw [hw0, Halves.halves, List.getD_cons_succ]
        have ecell1 : (Halves.halves (x.env.ews.drop oT)).getD (j + 1) 0
            = (w1.extractLsb' 32 32 :: Halves.halves rest1).getD j 0 := by
          rw [hw1, Halves.halves, List.getD_cons_succ]
        xrunH hk
        ·
          rename_i hnec
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at hnec
          have hne : (Halves.halves (x.env.ews.drop oj)).getD (j + 1) 0
              ≠ (Halves.halves (x.env.ews.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; simpa using hnec
          xcut (.stuck σ x φ)
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.pre_stuck W K hpre0 (ConLecheX86.F2.Prove.F7.M2c.LpsStuck.differ_of_cells hlj hlT hlenEq hjlt hne)
              rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← Halves.words_halves x.env.rb, ← hEnv] at hm
            refine ⟨l, hla.2.2.1, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.meas_stuck
        ·
          rename_i heqc
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at heqc
          have heq : (Halves.halves (x.env.ews.drop oj)).getD (j + 1) 0
              = (Halves.halves (x.env.ews.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; exact heqc
          xcut (.lps σ x φ g tbl oj oT (j + 1))
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.pre_next W K hpre0 hjlt
              (ConLecheX86.F2.Prove.F7.M2c.LpsNext.agree_of_cells hlj hlT hlenEq hjlt heq)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← Halves.words_halves x.env.rb, ← hEnv] at hm
            refine ⟨l, hla, hlr, hl104, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.meas_next hjlt
      ·
        have hoTle : oT ≤ x.env.rws.length := by have := hlT.1; unfold listWords at this; omega
        have hrdi' : s.regs.rdi.toBitVec = x.env.rb + BitVec.ofNat 64 (8 * oT) := by rw [hrdi, hbT]
        obtain ⟨w1, rest1, hw1⟩ := drop_cons hlT hrtle
        have hlen1 : x.env.rws.length - oT = rest1.length + 1 := by
          have hl := congrArg List.length hw1
          rw [List.length_drop, List.length_cons] at hl; omega
        have hbndT : s.regs.rdx.toBitVec.toNat
            < (w1.extractLsb' 32 32 :: Halves.halves rest1).length := by
          rw [List.length_cons, Halves.length_halves, hrdx]
          have := hlT.1; unfold listWords at this; omega
        have hRT : RdOK (s.regs.rdi.toBitVec + 4#64)
            (4 * (w1.extractLsb' 32 32 :: Halves.halves rest1).length) := by
          rw [List.length_cons, Halves.length_halves, hrdi',
            show x.env.rb + BitVec.ofNat 64 (8 * oT) + 4#64
              = x.env.rb + BitVec.ofNat 64 (8 * oT + 4) from by
                rw [BitVec.add_assoc]; congr 1
                rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]]
          exact (RdOK.of_wr hEA.2.2.2).sub (8 * oT + 4) (4 * (2 * rest1.length + 1)) (by omega)
        rw [← Halves.words_halves x.env.rb, list_block hoTle hrdi' hw1]
        have hj62 : s.regs.rdx.toBitVec.toNat < 2 ^ 62 := by
          have hgeb := hER.eb_geom.2
          have hw := hlj.1
          unfold listWords at hw
          omega
        have ecell0 : (Halves.halves (x.env.ews.drop oj)).getD (j + 1) 0
            = (w0.extractLsb' 32 32 :: Halves.halves rest0).getD j 0 := by
          rw [hw0, Halves.halves, List.getD_cons_succ]
        have ecell1 : (Halves.halves (x.env.rws.drop oT)).getD (j + 1) 0
            = (w1.extractLsb' 32 32 :: Halves.halves rest1).getD j 0 := by
          rw [hw1, Halves.halves, List.getD_cons_succ]
        xrunH hk
        ·
          rename_i hnec
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at hnec
          have hne : (Halves.halves (x.env.ews.drop oj)).getD (j + 1) 0
              ≠ (Halves.halves (x.env.rws.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; simpa using hnec
          xcut (.stuck σ x φ)
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.pre_stuck W K hpre0 (ConLecheX86.F2.Prove.F7.M2c.LpsStuck.differ_of_cells hlj hlT hlenEq hjlt hne)
              rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← list_block hojle hrsi' hw0, ← hEnv] at hm
            refine ⟨l, hla.2.2.1, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.meas_stuck
        ·
          rename_i heqc
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at heqc
          have heq : (Halves.halves (x.env.ews.drop oj)).getD (j + 1) 0
              = (Halves.halves (x.env.rws.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; exact heqc
          xcut (.lps σ x φ g tbl oj oT (j + 1))
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.pre_next W K hpre0 hjlt
              (ConLecheX86.F2.Prove.F7.M2c.LpsNext.agree_of_cells hlj hlT hlenEq hjlt heq)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← list_block hojle hrsi' hw0, ← hEnv] at hm
            refine ⟨l, hla, hlr, hl104, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.meas_next hjlt
    ·
      have hojle : oj ≤ x.env.rws.length := by have := hlj.1; unfold listWords at this; omega
      have hrsi' : s.regs.rsi.toBitVec = x.env.rb + BitVec.ofNat 64 (8 * oj) := by rw [hrsi, hbj]
      obtain ⟨w0, rest0, hw0⟩ := drop_cons hlj hrtle
      have hlen0 : x.env.rws.length - oj = rest0.length + 1 := by
        have hl := congrArg List.length hw0
        rw [List.length_drop, List.length_cons] at hl; omega
      have hbndj : s.regs.rdx.toBitVec.toNat
          < (w0.extractLsb' 32 32 :: Halves.halves rest0).length := by
        rw [List.length_cons, Halves.length_halves, hrdx]
        have := hlj.1; unfold listWords at this; omega
      have hRj : RdOK (s.regs.rsi.toBitVec + 4#64)
          (4 * (w0.extractLsb' 32 32 :: Halves.halves rest0).length) := by
        rw [List.length_cons, Halves.length_halves, hrsi',
          show x.env.rb + BitVec.ofNat 64 (8 * oj) + 4#64
            = x.env.rb + BitVec.ofNat 64 (8 * oj + 4) from by
              rw [BitVec.add_assoc]; congr 1
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]]
        exact (RdOK.of_wr hEA.2.2.2).sub (8 * oj + 4) (4 * (2 * rest0.length + 1)) (by omega)
      rw [hEnv, list_block hojle hrsi' hw0]
      bv_hiddenK (xstep 1)
      all_goals bv_pruneK
      have hj62 : s.regs.rdx.toBitVec.toNat < 2 ^ 62 := by
        have hgrb := hER.rb_geom.2
        have hw := hlj.1
        unfold listWords at hw
        omega
      have ecell0 : (Halves.halves (x.env.rws.drop oj)).getD (j + 1) 0
          = (w0.extractLsb' 32 32 :: Halves.halves rest0).getD j 0 := by
        rw [hw0, Halves.halves, List.getD_cons_succ]
      rcases lps_where hlpsT' with ⟨hbT, hlT⟩ | ⟨hbT, hlT⟩
      ·
        have hoTle : oT ≤ x.env.ews.length := by have := hlT.1; unfold listWords at this; omega
        have hrdi' : s.regs.rdi.toBitVec = x.env.eb + BitVec.ofNat 64 (8 * oT) := by rw [hrdi, hbT]
        obtain ⟨w1, rest1, hw1⟩ := drop_cons hlT hetle
        have hlen1 : x.env.ews.length - oT = rest1.length + 1 := by
          have hl := congrArg List.length hw1
          rw [List.length_drop, List.length_cons] at hl; omega
        have hbndT : s.regs.rdx.toBitVec.toNat
            < (w1.extractLsb' 32 32 :: Halves.halves rest1).length := by
          rw [List.length_cons, Halves.length_halves, hrdx]
          have := hlT.1; unfold listWords at this; omega
        have hRT : RdOK (s.regs.rdi.toBitVec + 4#64)
            (4 * (w1.extractLsb' 32 32 :: Halves.halves rest1).length) := by
          rw [List.length_cons, Halves.length_halves, hrdi',
            show x.env.eb + BitVec.ofNat 64 (8 * oT) + 4#64
              = x.env.eb + BitVec.ofNat 64 (8 * oT + 4) from by
                rw [BitVec.add_assoc]; congr 1
                rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]]
          exact (RdOK.of_wr hEA.1).sub (8 * oT + 4) (4 * (2 * rest1.length + 1)) (by omega)
        rw [list_block hoTle hrdi' hw1]
        have ecell1 : (Halves.halves (x.env.ews.drop oT)).getD (j + 1) 0
            = (w1.extractLsb' 32 32 :: Halves.halves rest1).getD j 0 := by
          rw [hw1, Halves.halves, List.getD_cons_succ]
        xrunH hk
        · rename_i hnec
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at hnec
          have hne : (Halves.halves (x.env.rws.drop oj)).getD (j + 1) 0
              ≠ (Halves.halves (x.env.ews.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; simpa using hnec
          xcut (.stuck σ x φ)
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.pre_stuck W K hpre0 (ConLecheX86.F2.Prove.F7.M2c.LpsStuck.differ_of_cells hlj hlT hlenEq hjlt hne)
              rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← list_block hojle hrsi' hw0, ← hEnv] at hm
            refine ⟨l, hla.2.2.1, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.meas_stuck
        · rename_i heqc
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at heqc
          have heq : (Halves.halves (x.env.rws.drop oj)).getD (j + 1) 0
              = (Halves.halves (x.env.ews.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; exact heqc
          xcut (.lps σ x φ g tbl oj oT (j + 1))
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.pre_next W K hpre0 hjlt
              (ConLecheX86.F2.Prove.F7.M2c.LpsNext.agree_of_cells hlj hlT hlenEq hjlt heq)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← list_block hojle hrsi' hw0, ← hEnv] at hm
            refine ⟨l, hla, hlr, hl104, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.meas_next hjlt
      ·
        have hoTle : oT ≤ x.env.rws.length := by have := hlT.1; unfold listWords at this; omega
        have hrdi' : s.regs.rdi.toBitVec = x.env.rb + BitVec.ofNat 64 (8 * oT) := by rw [hrdi, hbT]
        obtain ⟨w1, rest1, hw1⟩ := drop_cons hlT hrtle
        have hlen1 : x.env.rws.length - oT = rest1.length + 1 := by
          have hl := congrArg List.length hw1
          rw [List.length_drop, List.length_cons] at hl; omega
        have hbndT : s.regs.rdx.toBitVec.toNat
            < (w1.extractLsb' 32 32 :: Halves.halves rest1).length := by
          rw [List.length_cons, Halves.length_halves, hrdx]
          have := hlT.1; unfold listWords at this; omega
        have hRT : RdOK (s.regs.rdi.toBitVec + 4#64)
            (4 * (w1.extractLsb' 32 32 :: Halves.halves rest1).length) := by
          rw [List.length_cons, Halves.length_halves, hrdi',
            show x.env.rb + BitVec.ofNat 64 (8 * oT) + 4#64
              = x.env.rb + BitVec.ofNat 64 (8 * oT + 4) from by
                rw [BitVec.add_assoc]; congr 1
                rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]]
          exact (RdOK.of_wr hEA.2.2.2).sub (8 * oT + 4) (4 * (2 * rest1.length + 1)) (by omega)
        rw [← list_block hojle hrsi' hw0, list_block hoTle hrdi' hw1]
        have ecell1 : (Halves.halves (x.env.rws.drop oT)).getD (j + 1) 0
            = (w1.extractLsb' 32 32 :: Halves.halves rest1).getD j 0 := by
          rw [hw1, Halves.halves, List.getD_cons_succ]
        xrunH hk
        · rename_i hnec
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at hnec
          have hne : (Halves.halves (x.env.rws.drop oj)).getD (j + 1) 0
              ≠ (Halves.halves (x.env.rws.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; simpa using hnec
          xcut (.stuck σ x φ)
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.pre_stuck W K hpre0 (ConLecheX86.F2.Prove.F7.M2c.LpsStuck.differ_of_cells hlj hlT hlenEq hjlt hne)
              rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← hEnv] at hm
            refine ⟨l, hla.2.2.1, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsStuck.meas_stuck
        · rename_i heqc
          rw [idx4_at _ _ hj62, idx4_at _ _ hj62, hrdx] at heqc
          have heq : (Halves.halves (x.env.rws.drop oj)).getD (j + 1) 0
              = (Halves.halves (x.env.rws.drop oT)).getD (j + 1) 0 := by
            rw [ecell0, ecell1]; exact heqc
          xcut (.lps σ x φ g tbl oj oT (j + 1))
          case pre =>
            exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.pre_next W K hpre0 hjlt
              (ConLecheX86.F2.Prove.F7.M2c.LpsNext.agree_of_cells hlj hlT hlenEq hjlt heq)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
          case mem =>
            rw [← list_block hoTle hrdi' hw1, ← hEnv] at hm
            refine ⟨l, hla, hlr, hl104, ?_⟩
            refine SepProp.Satisfies.mono ?_ hm
            simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
            rw [← hbp, hS, hB]
            xent
          case meas => exact ConLecheX86.F2.Prove.F7.M2c.LpsNext.meas_next hjlt
  ·
    rename_i heqr
    have hjeqlen : j = g.cvj.lps.length := by
      have e : s.regs.rdx.toBitVec.toNat = s.regs.rcx.toBitVec.toNat := by rw [heqr]
      omega
    have hlpseq : g.cvj.lps = g.cvT.lps := lps_eq_of_all hlenEq hjeqlen hjeq
    have hmode1 : ModeOK W y g 1 (some tbl) := Or.inr ⟨rfl, hisK, tbl, rfl, htab, htc⟩
    xcut (.tmaj σ x φ g 1 (some tbl))
    case pre =>
      refine ⟨⟨h14t, h15t, halt, hareat, hlolim, hlimt, hφn, hφt, hregs0, hxi0, hrep0, hacc0, hbp, h14, h15,
        hdf, hkept, ?_, hrep, hgeo, hext, hφ, hext_pk⟩, hg1, hsp, hmode1⟩
      rw [hmod, etaOr_eta _ y.e _ _ _ (cnP := g.cnP) (eta_some heta htc hlpseq)]
    case mem =>
      refine ⟨{ l with w104 := 1#64 }, hla, hlr, rfl, ?_⟩
      refine SepProp.Satisfies.mono ?_ hm
      simp only [MemF, Fr, Saved, LocCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, KCells, StoreCells2]
      rw [← hbp, hS, hB]
      xent
    case meas =>
      show 2 ^ 33 + 1 < 2 ^ 33 + 2 + (g.cvj.lps.length - j)
      omega

end Regions

end ConLecheX86.F2.Prove.F7.M2c.RegionLps

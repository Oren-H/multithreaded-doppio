import ConLecheX86.F2.Prove.Walk.CtxGnC
import ConLecheX86.F2.Prove.Walk.CtxGnCode
import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Walk.CtxGn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxGnCode
open ConLecheX86.F2.Prove.Walk.GoM (wpS_open2')
open ConLecheX86.F2.Prove.Walk.Wn (NumOK NumCells NumCellsW OldMem OldMemW oldP OkDead OArgs numW numW_inj)

def OldSays (d : Nat) (vs : List Handle) (st : Store) (y : OArgs) (gen : BitVec 32) (ws : List (BitVec 64)) : Prop :=
  MemoOK (ClP d vs st) absWalkKind gen ws ∧ ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k y.gen y.ws gen ws

theorem oldSays_dead (d : Nat) (vs : List Handle) (st : Store) : OkDead (OldSays d vs st) := fun _ _ _ h =>
  ⟨h _ _ (by decide), fun k hk _ i hi hg => (h (fun _ _ => False) k hk i hi hg).elim⟩

def PW.taken (pw : PW) : PW := { pw with nst := { pw.nst with old := pw.nst.num } }

theorem PW.taken_ok {st : Store} {opened : List Handle} {pw : PW} (h : PwOK st opened pw) : PwOK st opened (PW.taken pw) :=
  ⟨h.tab, ⟨h.num.num, Nat.le_refl _, h.num.len, h.num.fresh, h.num.wk⟩, h.pos, h.inv⟩

variable [XHost]

def toGo {V : Tables2} (x : GnArgs V) (gen : BitVec 32) (ws : List (BitVec 64)) : CtxArgs V :=
  { x.toCtxArgs with gen := gen, ws := ws, pw := PW.taken x.pw }

theorem nest_toGo {V : Tables2} {x : GnArgs V} {S : BitVec 64} {h c : Nat} (hn : Nest x.toCtxArgs S h c) (gen : BitVec 32) (ws : List (BitVec 64)) : Nest (toGo x gen ws) S h c :=
  ⟨hn.bok, hn.ext, hn.grow, hn.dec, hn.low, hn.len, hn.rd, hn.places, hn.deep, hn.ctab, hn.cpl, hn.opn, PW.taken_ok hn.plc, hn.pacc, hn.wacc⟩

/-- The one cut: the entry. -/
def ocuts (V : Tables2) (m dd : Nat) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "ctx_gn_old"
  pre _ s := s = t
  mem _ _ := Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGnOldC V m dd).pre x t.noMem ∗ R))
  meas _ _ := 0

@[reducible] def afterOld (s s' : MachineData) : MachineData :=
  { regs := { rax := s'.regs.rax, rbx := s.regs.rbx, rcx := s'.regs.rcx, rdx := s'.regs.rdx, rsi := s'.regs.rsi, rdi := s'.regs.rdi, rsp := s.regs.rsp,
              rbp := s.regs.rbp, r8 := s'.regs.r8, r9 := s'.regs.r9, r10 := s'.regs.r10, r11 := s'.regs.r11, r12 := s.regs.r12, r13 := s'.regs.r13,
              r14 := s.regs.r14, r15 := s.regs.r15 }
    zmms := s'.zmms, status := s'.status, df := false, dmem := s'.dmem }

theorem post_of_go {V : Tables2} {m dd : Nat} {x : GnArgs V} {t q u : MachineData} {gen : BitVec 32} {ws : List (BitVec 64)} {c' : BitVec 64}
    (hok : StoreImgOK2 x.st x.img) (hhd : (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome) (hg : GnMemo x.st x.d x.vs x.opened x.pw x.gen x.ws)
    (hlive : ∀ k, k < 16 → k ≠ absWalkKind → LiveFrom k x.gen x.ws gen ws) (hdi : q.regs.rdi = t.regs.rdi) (hsi : q.regs.rsi = t.regs.rsi) (h14 : q.regs.r14 = t.regs.r14)
    (h15 : q.regs.r15 = t.regs.r15) :
    ((ctxGoC V m dd).post (toGo x gen ws) q u ∗ ((t.regs.r14.toBitVec + 3840#64) ↦₆₄ c')) ⊢ (ctxGnOldC V m dd).post x t u := by
  simp only [ctxGoC, sepExists_sepConj_left]
  refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun ws' => Entails.sepExists_elim fun pw' => ?_
  simp only [sepConj_assoc]
  refine Entails.pure_left fun ⟨hrun, hok', hvok', hvacc', hgr, hlen', hmemo', hst', hlive', hfix, hplc'⟩ => ?_
  rw [hdi, hsi] at hrun
  rw [h14] at hvacc'
  have hgrows := cl_grows x.d x.vs _ _ x.st _ st' hok.wf hhd hrun
  have hf : pw'.fix = (PW.taken x.pw).fix := hfix
  have e1 : pw'.nst.num = x.pw.nst.num := by have := PW.numN (PW.fixN_of hf); exact this
  have e2 : pw'.nst.wn = x.pw.nst.wn := by simp only [PW.fix, PW.taken, Prod.mk.injEq] at hf; exact hf.2.2.2.2.2.1
  have e3 : pw'.d = x.pw.d := by simp only [PW.fix, PW.taken, Prod.mk.injEq] at hf; exact hf.2.1
  have e4 : pw'.vs = x.pw.vs := by simp only [PW.fix, PW.taken, Prod.mk.injEq] at hf; exact hf.2.2.1
  refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen (Entails.sepExists_right ws' (Entails.sepExists_right pw'
    (Entails.sepExists_right c' ?_))))))
  refine entails_trans ?_ (pure_intro ⟨hrun, hok', hvok', hvacc', hgr, hlen',
    ⟨e3.trans hg.d_, e4.trans hg.vs_, by rw [e1, e2]; exact hg.first.mono (ClQ.ext hok.wf hok'.wf hgrows.2.1), fun _ => hmemo'⟩, hst',
    fun k hk hne => (hlive k hk hne).trans (hlive' k hk hne), (PW.fixN_of hf).trans rfl, hplc'⟩)
  rw [h14, h15]
  exact entails_refl _

set_option maxHeartbeats 4000000 in
theorem r_old {k ko : Nat} (hk : XInfixAt code_gn_old k) (hko : XInfixAt WnCode.code_inst_rev_n_old ko) (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) {V : Tables2}
    {mk dd : Nat} (hgo : (ctxGoC V mk dd).Meets dd (Kraken.Labels.label! "ctx_go")) (hdd : dd < 2 ^ 64) (x : GnArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (ctxGnOldC V mk dd).args x t.noMem) (hacc : (ctxGnOldC V mk dd).acc x t.noMem) (hdf : t.df = false) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackOK dd t) (i : Unit) :
    (ocuts V mk dd x R ra t).Region ((ctxGnOldC V mk dd).Outcome dd x R ra t) i := by
  xenter hk
  subst hpre
  obtain ⟨hok, hvok, h13, hd32, ⟨hk32, hnest⟩, hh32, hhd, hc0, hcut, hlen, hnw, hgm, hst, ⟨hlim, hm32, h32⟩, hrsp⟩ := id hargs
  obtain ⟨hsa, hva, hwA, hwN⟩ := id hacc
  simp only at h13 hnest hh32 hhd hc0 hcut hrsp hsa hva
  have hold := hnest.plc.num
  obtain ⟨hrs, hws⟩ := stack_top hstk (n := 8) (by lia)
  have hB : (ctxGnOldC V mk dd).pre x s.noMem = (((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* x.ws) ∗
      ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ NumCells s.regs.r14.toBitVec x.pw.nst ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗
        X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) x.cw ∗ ((s.regs.r14.toBitVec + 3672#64) ↦₆₄ x.pw.top) ∗
        ConLecheX86.F2.Prove.Ctx.PlaceFl s.regs.r14.toBitVec x.lim x.pw.first x.pw.left x.pw.ser x.pw.sers x.pw.tab) := by
    show StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
      CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw x.pw ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48) = _
    simp only [CxCells, LiftCells, PwCells]
    ac_rfl
  rw [hB, top8 (q := s.regs.rsp.toBitVec) (D := dd) (by lia) hdd]
  generalize hF : (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
    ((s.regs.r14.toBitVec + 3680#64) ↦₃₂ x.low) ∗ X86WP.Heap.pointsToWords32 (s.regs.r14.toBitVec + 277872640#64) x.cw ∗ ((s.regs.r14.toBitVec + 3672#64) ↦₆₄ x.pw.top) ∗
    ConLecheX86.F2.Prove.Ctx.PlaceFl s.regs.r14.toBitVec x.lim x.pw.first x.pw.left x.pw.ser x.pw.sers x.pw.tab) = Fr
  xstep 3
  refine Pin.wpS_callPin (c := oldP (OldSays x.d x.vs x.st)) (d := 16)
    (x := ((⟨#[], 0, x.st, x.gen, x.wbase, x.ws, x.c48, x.pw.nst⟩, numW x.pw.nst.old) : OArgs × BitVec 32)) (D := dd - 8)
    (F := Fr ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)
    (by xtgt) (Wn.oldP_meets (oldSays_dead _ _ _) hko hw) (by lia) (by lia) ?_ ?_ hdf ⟨hlen, hnw, hst, fun h => ⟨?_, fun k _ _ => LiveFrom.refl k x.gen x.ws⟩⟩ ?_ ?_ ?_ ?_
  · show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗ (((((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
      (x.wbase ↦₆₄* x.ws) ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c48)) ∗ NumCells s.regs.r14.toBitVec x.pw.nst) ∗ _)
    exact Entails.of_eq (by ac_rfl)
  · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · exact hgm.old (numW_inj (Nat.lt_of_le_of_lt hold.old hold.num) hold.num h)
  · intro s1
    refine wpS_open2' (fun gen' ws' hφ => ?_)
    obtain ⟨-, hdi, hsi, hl, hsl, hsay⟩ := hφ
    replace hdi : s1.regs.rdi = s.regs.rdi := hdi
    replace hsi : s1.regs.rsi = s.regs.rsi := hsi
    generalize hc48 : kd48 _ _ = c48
    show wpS _ _ _ (afterOld { s with regs := { s.regs with rsp := ⟨s.regs.rsp.toBitVec - 8#64⟩ } } s1) (Satisfies (memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗
      ((((s.regs.r14.toBitVec + 532#64) ↦₃₂ gen') ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws') ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ c48)) ∗
        NumCells s.regs.r14.toBitVec { x.pw.nst with old := x.pw.nst.num }) ∗ (Fr ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)))
    xrun hk
    refine exit_runs (fun m' hm' => ?_)
    refine jmp_tail (c := ctxGoC V mk dd) (C := ctxGnOldC V mk dd) hgo (y := toGo x gen' ws') (x := x) (F := (s.regs.r14.toBitVec + 3840#64) ↦₆₄ c48) (R := R) (ra := ra) (t := s)
      ?_ ?_ Kept.intro ?_ ?_ (Nat.le_of_lt hdd) ?_ ?_ ?_ ?_ (fun u => ?_) (fun _ _ => trivial) (fun _ _ h => ?_) (fun _ h => Or.inl h)
    · rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rfl
    · exact hal
    · show m' ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ CxCells s.regs.r14.toBitVec x.lim gen' x.wbase ws' x.low x.cw (PW.taken x.pw)) ∗
          (((s.regs.r14.toBitVec + 3840#64) ↦₆₄ c48) ∗ R))
      rw [top8 (q := s.regs.rsp.toBitVec) (D := dd) (by lia) hdd]
      rw [← hF] at hm'
      simp only [CxCells, LiftCells, PwCells, PW.taken]
      xsep hm'
    · refine ⟨hok, hvok, h13, hd32, ⟨hk32, ?_⟩, ?_, ?_, ?_, ?_, hl, hnw, hsay.1, hsl, hlim, hrsp⟩
      · show Nest (toGo x gen' ws') s.regs.r14.toBitVec s1.regs.rdi.toBitVec.toNat s1.regs.rsi.toBitVec.toNat
        rw [hdi, hsi]; exact nest_toGo hnest gen' ws'
      · show s1.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdi]; exact hh32
      · show (x.st.decodeE s1.regs.rdi.toBitVec.toNat).isSome
        rw [hdi]; exact hhd
      · show s1.regs.rsi.toBitVec.toNat < absLim
        rw [hsi]; exact hc0
      · show fvCut x.st s1.regs.rdi.toBitVec.toNat = false
        rw [hdi]; exact hcut
    · exact ⟨hsa, hva, hwA⟩
    · exact hstk
    · exact post_of_go hok hhd hgm hsay.2 hdi hsi rfl rfl
    · exact GiveUpAt.trans h rfl rfl Kept.intro
  · intro _ _ _ he _
    exact he.elim
  · exact ⟨hsa.state, hwA⟩
  · obtain ⟨hr32, hw32⟩ := stack_top hstk (n := 32) h32
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8)
    exact ⟨hr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hw32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩

theorem ctxGnOld_meets {k ko : Nat} (hk : XInfixAt code_gn_old k) (hko : XInfixAt WnCode.code_inst_rev_n_old ko) (hw : Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap"))
    {V : Tables2} {mk : Nat} (hgo : ∀ dd, (ctxGoC V mk dd).Meets dd (Kraken.Labels.label! "ctx_go")) (dd : Nat) :
    (ctxGnOldC V mk dd).Meets dd (Kraken.Labels.label! "ctx_gn_old") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (ocuts V mk dd x R ra t).runs_label (fun i => r_old hk hko hw (hgo dd) hdd x R ra t hargs hacc hdf hal hstk i) () rfl rfl hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Walk.CtxGn

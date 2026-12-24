import ConLecheX86.F2.Prove.Walk.CtxGoCuts
import ConLecheX86.F2.Prove.Walk.CtxGoC
import ConLecheX86.F2.Prove.Walk.ClNone
import ConLecheX86.F2.Prove.Walk.CtxGoStep
import ConLecheX86.F2.Prove.Walk.CtxGoEnds
import ConLecheX86.F2.Prove.Walk.CtxGoRMiss
import ConLecheX86.F2.Prove.Walk.WkFull
import ConLecheX86.F2.Prove.Ctx.PlaceC
import ConLecheX86.F2.Prove.Ctx.CtxNest
import ConLecheX86.F2.Prove.Ctx.OpenModel
import ConLecheX86.F2.Prove.Ctx.CtxSteps
import ConLecheX86.F2.Prove.Lvl.Nf.Call
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Walk.CtxGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk ConLecheX86.Prove.Walk.AbsGo
open ConLecheX86.F2.Prove.Walk.AbsGo (node_words fv_bit grow_tr)
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.CtxCode
open ConLecheX86.F2.Prove.Ctx (PlaceFl PlaceArgs PlaceRes ctxPlaceP CtxCells CtxPlaces)
open ConLecheX86.F2.Prove.Lvl.Nf (wpS_callP afterP)

/-- The ghost values with other words of the largest places. -/
def CtxArgs.withPw {V : Tables2} (x : CtxArgs V) (pw : PW) : CtxArgs V := { x with pw := pw }

variable [XHost]

theorem Nest.withPw {V : Tables2} {x : CtxArgs V} {S : BitVec 64} {h c : Nat} {pw : PW} (hn : Nest x S h c) (ht : pw.fix = x.pw.fix) (hp : PwOK x.st x.opened pw) :
    Nest (CtxArgs.withPw x pw) S h c :=
  ⟨hn.bok, hn.ext, hn.grow, hn.dec, hn.low, hn.len, hn.rd, hn.places, hn.deep, by
    show ConLecheX86.F2.Prove.Ctx.CtxTab x.b x.opened x.lows pw.top x.cw
    rw [PW.top_of ht]; exact hn.ctab, hn.cpl, hn.opn, hp, hn.pacc, hn.wacc⟩

/-- The arguments and the access facts at the other words. -/
theorem args_withPw {V : Tables2} {mk dd : Nat} {x : CtxArgs V} {s : MachineData} {pw : PW} (ht : pw.fix = x.pw.fix) (hp : PwOK x.st x.opened pw) (h : (ctxGoC V mk dd).args x s) :
    (ctxGoC V mk dd).args (CtxArgs.withPw x pw) s := by
  obtain ⟨a1, a2, a3, a4, ⟨a5, a6⟩, a7⟩ := h
  exact ⟨a1, a2, a3, a4, ⟨a5, Nest.withPw a6 ht hp⟩, a7⟩

/-- **An outcome at the other words is one at the first ones**: the contract's post names no more of them than the number of entries. -/
theorem outcome_withPw {V : Tables2} {mk dd : Nat} {x : CtxArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {pw : PW} (ht : pw.fix = x.pw.fix) {st : MachineState}
    (h : (ctxGoC V mk dd).Outcome dd (CtxArgs.withPw x pw) R ra t st) : (ctxGoC V mk dd).Outcome dd x R ra t st := by
  have e : (ctxGoC V mk dd).post (CtxArgs.withPw x pw) = (ctxGoC V mk dd).post x := by
    funext a b
    simp only [ctxGoC, CtxArgs.withPw, ht]
  unfold Contract.Outcome at h ⊢
  rw [e] at h
  exact h

omit [XHost] in
/-- The reservation around the question: `lim - 64` is the area's lowest byte, four words are pushed. -/
theorem ask_split (r lim : BitVec 64) {dd : Nat} (h48 : 64 ≤ lim.toNat) (hl : lim.toNat ≤ r.toNat) (hd : r.toNat + 64 ≤ dd + lim.toNat) (hd64 : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - BitVec.ofNat 64 dd) (dd - (r.toNat - lim.toNat + 64)) ∗ (memRegion (lim - 64#64) ((r - 32#64).toNat - (lim - 64#64).toNat) ∗
        (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8)))) := by
  have hr := r.isLt
  have e1 : (r - 32#64).toNat - (lim - 64#64).toNat = r.toNat - lim.toNat + 32 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have ea : r - BitVec.ofNat 64 dd + BitVec.ofNat 64 (dd - (r.toNat - lim.toNat + 64)) = lim - 64#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have eb : lim - 64#64 + BitVec.ofNat 64 (r.toNat - lim.toNat + 32) = r - 32#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  conv => lhs; rw [show dd = (dd - (r.toNat - lim.toNat + 64)) + ((r.toNat - lim.toNat + 32) + 32) by lia]
  rw [show BitVec.ofNat 64 (dd - (r.toNat - lim.toNat + 64) + (r.toNat - lim.toNat + 32 + 32)) = BitVec.ofNat 64 dd by congr 1; lia,
    memRegion_split _ _ _ (by lia), ea, memRegion_split (lim - 64#64) _ 32 (by lia), eb, e1, show (32 : Nat) = 8 + 24 from rfl, memRegion_split (r - 32#64) 8 24 (by decide),
    show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (24 : Nat) = 8 + 16 from rfl, memRegion_split (r - 24#64) 8 16 (by decide),
    show r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show (16 : Nat) = 8 + 8 from rfl, memRegion_split (r - 16#64) 8 8 (by decide),
    show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
/-- `leal -1(%r13), %r8d; cmpl $65535, %r8d`, below: the nest begins at a named place that is not the first one. -/
theorem ask_dep {r : BitVec 64} {d n : Nat} (h : r.toNat = d + n * 2 ^ 32) (hd : d < 2 ^ 32) {u : BitVec 32} (hu : u = BitVec.setWidth 32 (r - 1#64)) (hc : u.ult 65535#32 = true) :
    1 ≤ d ∧ d ≤ 65535 := by
  subst hu
  have := r.isLt
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h] at hc
  lia

set_option maxHeartbeats 4000000 in
/-- **The region of `ctx_go__miss`**: the count, the question, the two ways on. -/
theorem r_ask {k : Nat} (hk : XInfixAt code k) (V : Tables2) (mk dd : Nat) (hd64 : dd < 2 ^ 64) (hmk : 16 ≤ mk) (hplace : ctxPlaceP.Meets (Kraken.Labels.label! "ctx_place")) (x : CtxArgs V)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (hwalk : ∀ (pw : PW) (s : MachineData) (m : DataMem), ((cuts V mk dd (CtxArgs.withPw x pw) R ra t).pre .miss) s → (((cuts V mk dd (CtxArgs.withPw x pw) R ra t).mem .miss) s) m →
      Runs (Kraken.Labels.label! "ctx_go__walk") { s with dmem := m } ((ctxGoC V mk dd).Outcome dd (CtxArgs.withPw x pw) R ra t)) :
    (fcuts V mk dd x R ra t).Region ((ctxGoC V mk dd).Outcome dd x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hal, hargs, hacc0, hstk, hrdx, hrcx, hal8, hnf⟩ := hpre
  obtain ⟨hok, hvok, h13, hd32, hk32, hh32, hhd, hc0, hcut, hlen, hnw, hmemo, hst, hlim, hdd⟩ := id hargs
  obtain ⟨hacc, hvacc, hwA⟩ := id hacc0
  obtain ⟨hbx, hbp, h12, h13', h14, h15⟩ := id hsaved
  obtain ⟨hwS, hwB, -, -, -⟩ := id (hacc : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hrdi : s.regs.rdi.toBitVec.toNat = hOf t := by rw [hdi]
  have go : ∀ (pw : PW) (q : MachineData) (m : DataMem) (n : Nat), pw.fix = x.pw.fix → PwOK x.st x.opened pw → q.regs.rsp = s.regs.rsp → q.regs.rbx = s.regs.rbx → q.regs.rbp = s.regs.rbp →
      q.regs.r12 = s.regs.r12 → q.regs.r13 = s.regs.r13 → q.regs.r14 = s.regs.r14 → q.regs.r15 = s.regs.r15 → q.df = false → Kept s q → q.regs.rdi = s.regs.rdi → q.regs.rsi = s.regs.rsi →
      q.regs.rdx = s.regs.rdx → q.regs.rcx = s.regs.rcx → q.regs.rax.toBitVec.setWidth 8 = (x.img.us.getD (hOf t) 0#32).setWidth 8 →
      (m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ CxCells s.regs.r14.toBitVec x.lim x.gen x.wbase x.ws x.low x.cw pw) ∗ R)) →
      Runs (Kraken.Labels.label! "ctx_go__walk") { q with dmem := m } ((fcuts V mk dd x R ra t).Tgt ((ctxGoC V mk dd).Outcome dd x R ra t) n) := by
    intro pw q m n ht hp e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 hm
    refine Runs.mono (hwalk pw q m ⟨e1.trans hsp, ⟨e2.trans hbx, e3.trans hbp, e4.trans h12, e5.trans h13', e6.trans h14, e7.trans h15⟩, e8, kept_trans hkept e9, e10.trans hdi, e11.trans hsi,
      by rw [e1]; exact hal, ?_, ?_, ?_, ?_, ?_, e14, hnf⟩ ?_) (fun st h => Or.inl (outcome_withPw ht h))
    · refine args_withPw ht hp ?_
      simp only [ctxGoC] at hargs ⊢
      rw [e1, e5, e6, e10, e11]
      exact hargs
    · simp only [ctxGoC, CtxArgs.withPw] at hacc0 ⊢
      rw [e6, e7]; exact hacc0
    · show StackAt dd q.regs.rsp.toBitVec
      rw [e1]; exact hstk
    · rw [e12]; exact hrdx
    · rw [e13]; exact hrcx
    · show m ⊨ (q.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (q.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((ctxGoC V mk dd).pre (CtxArgs.withPw x pw) t.noMem ∗ R)
      rw [ctxGoC_pre, e1, ← h14, ← h15]
      exact hm
  rw [ctxGoC_pre]
  simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
  rw [← h14, ← h15]
  xnormt
  xrun hk stops ["ctx_go__walk"]
  ·
    refine exit_runs (fun m hm => ?_)
    refine go { x.pw with first := x.pw.first, left := x.pw.left - 1#32 } _ m _ rfl (hk32.2.plc.asks _ _) rfl rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hal8 ?_
    simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
    xsep hm
  ·
    refine exit_runs (fun m hm => ?_)
    refine go { x.pw with first := x.pw.first, left := x.pw.left - 1#32 } _ m _ rfl (hk32.2.plc.asks _ _) rfl rfl rfl rfl rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hal8 ?_
    simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl]
    xsep hm
  ·
    xend
    exact go_end ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ hm (by xaf)
  ·
    rename_i hdep hroom
    have hd1 := ask_dep h13 hd32 rfl (by assumption)
    have hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not] at h1; lia
    have hdd' := hdd hge
    have hrl := s.regs.rsp.toBitVec.isLt
    have hll := x.lim.isLt
    have h48 : 64 ≤ x.lim.toNat := by lia
    rw [ask_split _ x.lim h48 hge (by lia) hd64]
    obtain ⟨hrs, hws⟩ := stack_top hstk (n := 40) (by lia)
    have hL : (x.lim - 64#64).toNat = x.lim.toNat - 64 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hR32 : (s.regs.rsp.toBitVec - 32#64).toNat = s.regs.rsp.toBitVec.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hR40 : (s.regs.rsp.toBitVec - 32#64 - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have har : StackArea (x.lim - 64#64) (s.regs.rsp.toBitVec - 32#64 - 8#64) := by
      refine ⟨by lia, by lia, ?_⟩
      have hw := (stack_top hstk (n := s.regs.rsp.toBitVec.toNat - x.lim.toNat + 64) (by lia)).2
      rw [show s.regs.rsp.toBitVec - BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - x.lim.toNat + 64) = x.lim - 64#64 by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at hw
      rw [hR40, hL]
      exact fun j hj => hw j (by lia)
    xstep 4
    have hsr : ∀ st : MachineData, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 32#64 → st.regs.rsp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat - 32 := fun st e => by rw [e]; exact hR32
    refine wpS_callP hplace (⟨s.regs.rdi.toBitVec.toNat, s.regs.r14.toBitVec, s.regs.r15.toBitVec, x.st, x.img, x.opened, x.lows, x.pw.top, x.low, x.cw, x.pw.first, 0#32, x.pw.ser, x.pw.sers,
        x.pw.tab, x.lim, s.regs.rsp.toBitVec.toNat + 24 - x.lim.toNat, x.pw.nst, ClQ x.pw.d x.pw.vs x.opened x.st x.pw.nst.num⟩ : PlaceArgs) (x.lim - 64#64)
      (F := ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.rcx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.rdx.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
        ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - (s.regs.rsp.toBitVec.toNat - x.lim.toNat + 64)) ∗
        (((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.img.top) ∗ ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 x.img.limit) ∗
          ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (x.img.limit - 3)) ∗ HotCellsApp2 s.regs.r14.toBitVec x.img.tapp ∗ HotCellsLam2 s.regs.r14.toBitVec x.img.tlam ∗
          HotCellsPi2 s.regs.r14.toBitVec x.img.tpi) ∗ V.cells s.regs.r14.toBitVec x.vi ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* x.ws) ∗ R) ?_ hdf har ?_ ?_ ?_
    · simp only [ctxPlaceP, CtxCells, PlaceFl]
      xent
    · show (x.lim - 64#64).toNat + (s.regs.rsp.toBitVec.toNat + 24 - x.lim.toNat) + 8 ≤ (s.regs.rsp.toBitVec - 32#64).toNat
      lia
    · have hn := hk32.2
      refine ⟨rfl, rfl, rfl, hok, hhd, hcut, hn.ctab.ext hn.ext, hn.cpl.grow hn.ctab hn.bok hn.grow, ⟨hn.plc.tab, hn.plc.num.wk, hn.plc.inv, rfl⟩, hwS, hwB, hn.rd, hn.pacc, hn.wacc,
        hn.plc.num, hn.plc.pos, fun e r he => ClQ.place hn.plc.pos hn.plc.num.num he, by show 24 ≤ s.regs.rsp.toBitVec.toNat + 24 - x.lim.toNat; lia, fun _ => ?_⟩
      show (s.regs.rsp.toBitVec - 32#64 - 8#64).toNat + 56 ≤ s.regs.rsp.toBitVec.toNat + 24 - x.lim.toNat + x.lim.toNat
      lia
    · intro y s' hres
      obtain ⟨hplc', g12, g13, hans⟩ := hres
      have g12 : s'.regs.r12 = s.regs.r12 := g12
      have g13 : s'.regs.r13 = s.regs.r13 := g13
      have hans : s'.regs.rax.toBitVec.toNat = 4294967295 ∨ s'.regs.rax.toBitVec.toNat < 65536 ∧
        (s'.regs.rax.toBitVec.toNat < x.opened.length → ConLecheX86.F2.Prove.Ctx.Stands x.st x.opened s.regs.rdi.toBitVec.toNat s'.regs.rax.toBitVec.toNat) := hans
      have hplc : ∀ a b, PwOK x.st x.opened ⟨x.pw.top, a, b, y.ser, y.sers, y.tab, Wn.Look.setWk x.pw.nst y.w, x.pw.d, x.pw.vs⟩ := hk32.2.plc.asked hplc'.tab hplc'.ok hplc'.inv
      have hfix : ∀ a b, PW.fix ⟨x.pw.top, a, b, y.ser, y.sers, y.tab, Wn.Look.setWk x.pw.nst y.w, x.pw.d, x.pw.vs⟩ = x.pw.fix := PW.fix_asked hplc'.mark
      have hrdl : s.regs.rdi.toBitVec.toNat < x.img.us.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) (kid_facts2 hok hhd).2.1
      have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
      unfold afterP
      simp only [ctxPlaceP, CtxCells, PlaceFl]
      have rE : RdOK (s.regs.r14.toBitVec + 3908#64) 4 := RdOK.of_wr (hwS.sub 3908 4 (by decide))
      obtain ⟨ZE, hZE, -⟩ := Wn.numCells_ents s.regs.r14.toBitVec (Wn.Look.setWk x.pw.nst y.w)
      rw [hZE]
      xrun hk stops ["ctx_go__walk"]
      ·
        xend
        exact go_end ⟨GiveUp.exhausted, h14, h15, rfl, hkept⟩ hm (by xaf)
      ·
        rename_i hlt
        have h13d : (BitVec.setWidth 32 s'.regs.r13.toBitVec).toNat = x.d := by rw [g13, BitVec.toNat_setWidth, h13]; lia
        have hq : s'.regs.rax.toBitVec.toNat < x.d := by
          have h1 : s'.regs.rax.toBitVec.toNat < 2 ^ 32 := by rcases hans with h | ⟨h, -⟩ <;> lia
          simp only [BitVec.ult, decide_eq_true_eq, h13d, BitVec.toNat_setWidth] at hlt
          lia
        have hrun : clGoF2 x.d x.vs (hOf t) (cOf t) x.st = some (hOf t, x.st) := by
          have := go_none (q := s'.regs.rax.toBitVec.toNat) hok.wf2 hk32.2 (by lia) hq (hans.resolve_left (by lia)).2
          rw [hdi, hsi] at this; exact this
        have hvacc' : V.acc t.regs.r14.toBitVec x.vi := by rw [← h14]; exact hvacc
        xend
        refine go_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl ⟨hbx, hbp, by rw [g12]; exact h12, by rw [g13]; exact h13', h14, h15⟩ hkept (by lia) ?_
        refine SepProp.Satisfies.mono (SepProp.sepConj_mono_right (SepProp.sepConj_mono_right (SepProp.sepConj_mono_left
          (post_of x.st x.img x.vi x.ws ⟨x.pw.top, 8#32, 0#32, y.ser, y.sers, y.tab, Wn.Look.setWk x.pw.nst y.w, x.pw.d, x.pw.vs⟩
            ⟨by show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, _)
                rw [show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = hOf t by rw [← hrdi]; simp only [BitVec.toNat_setWidth]; lia]
                exact hrun,
              hok, hvok, hvacc', Grow2.refl _, hlen, hmemo, hst, fun k _ _ => LiveFrom.refl k x.gen x.ws, hfix _ _, hplc _ _⟩)))) ?_
        rw [← hsp, ← h14, ← h15, ask_split _ x.lim h48 hge (by lia) hd64]
        simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl, hZE]
        xsep hm
      ·
        refine exit_runs (fun m hm => ?_)
        refine go ⟨x.pw.top, 48#32, 0#32, y.ser, y.sers, y.tab, Wn.Look.setWk x.pw.nst y.w, x.pw.d, x.pw.vs⟩ _ m _ (hfix _ _) (hplc _ _) rfl rfl rfl g12 g13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_ ?_
        · show BitVec.setWidth 8 (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = _
          rw [hrdi]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth]
          lia
        · rw [ask_split _ x.lim h48 hge (by lia) hd64]
          simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl, hZE]
          xsep hm
      ·
        refine exit_runs (fun m hm => ?_)
        refine go ⟨x.pw.top, 48#32, 4294967295#32, y.ser, y.sers, y.tab, Wn.Look.setWk x.pw.nst y.w, x.pw.d, x.pw.vs⟩ _ m _ (hfix _ _) (hplc _ _) rfl rfl rfl g12 g13 rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl ?_ ?_
        · show BitVec.setWidth 8 (BitVec.setWidth 64 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = _
          rw [hrdi]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth]
          lia
        · rw [ask_split _ x.lim h48 hge (by lia) hd64]
          simp only [CxCells, LiftCells, StoreCells2, PwCells, PlaceFl, hZE]
          xsep hm

end ConLecheX86.F2.Prove.Walk.CtxGo

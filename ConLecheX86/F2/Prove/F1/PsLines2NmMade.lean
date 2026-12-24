import ConLecheX86.F2.Prove.F1.PsLines2Keep
import ConLecheX86.F2.Prove.F1.PsLines2Masks
import ConLecheX86.F2.Prove.F1.PsLines2NmStop
import ConLecheX86.F2.Prove.F1.PsLinesBytes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.PsStr (FastOk)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- What `ps_lines` asks of `W`'s own part: a name line keeps it. -/
def NameKeep (W : RestView) : Prop :=
  ∀ {p p' : PState} {i : Nat} {r : NameRec} {wi : W.Img}, W.ok p wi → nameEntryMkF2 p i r = .ok p' → W.ok p' wi

/-- A run from the loop's head at the next line reaches `T`. -/
def NextN (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (T : MachineState → Prop) : Prop :=
  ∀ (p : PState) (q : PImg V (withTab W)) (g : Rd) (s : MachineData), LoopRegs LG room dc x t (j + 1) p q g s →
    LoopCnt x (j + 1) q g → Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__next") s T

/-- The image with the made name in the map of names. -/
abbrev nmPush (q : PImg V (withTab W)) (img' : StoreImg2) (vi' : V.Img) (v : BitVec 32) : PImg V (withTab W) :=
  { q with img := img', vi := vi',
           ids := { q.ids with nm := ⟨q.ids.nm.base, q.ids.nm.cells.set q.ids.nn v⟩, nn := q.ids.nn + 1 } }

/-- **The state behind a name line**, for every pair of images that is right for the next id. -/
theorem NmMade.core {LG : LGT} (hLG : LGKeep LG) (hWN : NameKeep W) {room : Room} {dc : Nat}
    {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} {r : NameRec}
    {h : Handle} {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hC : LoopCore LG room dc x t j p q (gNorm g) s) (hj : j < x.ls.length) (hnc : q.ids.nn < q.ids.cap)
    (hM : NmMade room x t.regs.r14.toBitVec j p q r h st' img' vi') {v : BitVec 32} (hv : v.toNat = h)
    {a b : BitVec 64} {o : BitVec 32} (hN : NameSt (p.names.size + 1) a b o) :
    LoopCore LG room dc x t (j + 1) { p with st := st', names := p.names.push h } (nmPush q img' vi' v)
      { g with nimg := a, pimg := b, noff := o, pnam := v } s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hC
  have hsz := h10.1.nm.size
  have hlen := h10.1.nm.len
  have hstep := hM.step hj
  have e : (gNorm g).kn = g.kn ∧ (gNorm g).vn = g.vn ∧ (gNorm g).km = g.km ∧ (gNorm g).vm = g.vm ∧ (gNorm g).kl = g.kl ∧
      (gNorm g).vl = g.vl ∧ (gNorm g).lim = g.lim ∧ (gNorm g).ie = g.ie ∧ (gNorm g).mn = g.mn ∧ (gNorm g).ml = g.ml := by
    unfold gNorm; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := e
  have k1 := h20.num; have k2 := h20.nam; have k3 := h20.lst; have k4 := h20.lim; have k5 := h20.bare
  rw [e1, e2, e9] at k1; rw [e3, e4] at k2; rw [e5, e6, e10] at k3; rw [e7] at k4; rw [e7, e1, e3, e5] at k5
  refine ⟨h1, h2, h3, h4, h5, h6, by rw [e8] at h7; exact h7, hj, ConLecheX86.F2.Prove.F1.PsLines.linesM_take_succ hj h9 hstep,
    ⟨ImgOK.pushN h10.1 hM.ext hM.img hM.dec hnc hv (masks_grow h10.1 hM.ext), hM.vok, hWN h10.2.2 hM.entry⟩,
    ⟨StoreAcc2.of_grow h11.1 hM.grow, hM.vacc, h11.2.2.1, h11.2.2.2⟩, h12.trans hM.grow, h13, ?_, h15, h16, h17, h18, h19, ?_⟩
  · exact ConLecheX86.Prove.Twin.IdKeepW.trans' h14 (ConLecheX86.Prove.Twin.IdKeep.wide ⟨rfl, rfl, rfl, rfl, .refl _, rfl⟩)
  · refine ⟨by rw [Array.size_push]; exact hN, fun _ => ⟨by rw [Array.size_push]; lia, ?_⟩, ?_, ?_, ?_, k4, k5⟩
    · show v = (q.ids.nm.cells.set q.ids.nn v).getD ((p.names.push h).size - 1) 0#32
      rw [Array.size_push, Nat.add_sub_cancel, ← hsz, List.getD_eq_getElem?_getD, List.getElem?_set_self (by lia)]
      rfl
    · exact k1.mono fun t' v' n' k' hg => NumMk.grow (p' := { p with st := st', names := p.names.push h }) hg hM.ext (POK.inv h10).wf (ConLecheX86.Prove.Twin.IdKeep.wide ⟨rfl, rfl, rfl, rfl, .refl _, rfl⟩) h10.1.ex h10.1.exDec
        (Nat.le_refl _) fun _ _ => rfl
    · refine k2.mono fun t' v' n' hg => hg.mono (by rw [Array.size_push]; lia) ?_
      intro i hi
      show (q.ids.nm.cells.set q.ids.nn v).getD i 0#32 = q.ids.nm.cells.getD i 0#32
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), ← List.getD_eq_getElem?_getD]
    · exact k3.mono fun t' v' n' k' hg => hLG (POK.inv h10) hstep (.refl _) _ _ _ _ hg

/-- The state at the loop's head behind a name line, from the registers one by one. -/
theorem NmMade.regs {LG : LGT} (hLG : LGKeep LG) (hWN : NameKeep W) {room : Room} {dc : Nat}
    {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData} {r : NameRec}
    {h : Handle} {st' : Store} {img' : StoreImg2} {vi' : V.Img}
    (hC : LoopCore LG room dc x t j p q (gNorm g) s) (hj : j < x.ls.length) (hnc : q.ids.nn < q.ids.cap)
    (hM : NmMade room x t.regs.r14.toBitVec j p q r h st' img' vi') {v : BitVec 32} (hv : v.toNat = h)
    (hpred : PredSt p.exprs.size s.regs.r12.toBitVec s.regs.r13.toBitVec g.off g.ie g.fn)
    (hbx : s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)))
    (hr11 : s.regs.r12.toBitVec ≠ 0#64 → 0 < p.exprs.size ∧ g.last = exAt q.ids (p.exprs.size - 1))
    {a b : BitVec 64} {o : BitVec 32} (hN : NameSt (p.names.size + 1) a b o)
    (e1 : s'.regs.rsp = s.regs.rsp) (e2 : s'.regs.r14 = s.regs.r14) (e3 : s'.regs.r15 = s.regs.r15) (e4 : s'.df = s.df) (e5 : Kept s s')
    (e6 : s'.regs.rbp = s.regs.rbp) (e7 : s'.regs.rbx = s.regs.rbx) (e8 : s'.regs.r12 = s.regs.r12) (e9 : s'.regs.r13 = s.regs.r13)
    (e10 : s'.regs.r11.toBitVec = BitVec.setWidth 64 g.last) :
    LoopRegs LG room dc x t (j + 1) { p with st := st', names := p.names.push h } (nmPush q img' vi' v)
      { g with nimg := a, pimg := b, noff := o, pnam := v } s' := by
  refine ⟨NmMade.core hLG hWN (LoopCore.same hC e1 e2 e3 e4 e5 e6) hj hnc hM hv hN, by rw [e7]; exact hbx, ?_, by rw [e8, e9]; exact hpred⟩
  intro h0
  rw [e8] at h0
  exact ⟨(hr11 h0).1, by rw [e10, (hr11 h0).2]⟩

omit [XHost] in
/-- The test for one nine: the last digit but one lies between `0` and `8`. -/
theorem carry_test (r : BitVec 64) : (BitVec.setWidth 32 (r >>> 48) - 48#32 &&& 255#32).ult 9#32 =
    decide (48 ≤ byteAt r 6 ∧ byteAt r 6 < 57) := by
  have h1 : (BitVec.setWidth 32 (r >>> 48)).toNat = r.toNat / 2 ^ 48 := by
    have := r.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia
  have h2 : (BitVec.setWidth 32 (r >>> 48) - 48#32 &&& 255#32).toNat = (2 ^ 32 - 48 + r.toNat / 2 ^ 48) % 2 ^ 32 % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_sub, h1]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have h3 : byteAt r 6 = r.toNat / 2 ^ 48 % 256 := by unfold byteAt; rw [show 8 * 6 = 48 from rfl]
  have h4 : (9#32).toNat = 9 := by decide
  have h5 : r.toNat / 2 ^ 48 < 65536 := by have := r.isLt; lia
  rw [h3, BitVec.ult_eq_decide, h2, h4]
  generalize r.toNat / 2 ^ 48 = a at h5
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  lia

set_option maxHeartbeats 4000000 in
theorem nr_made {k : Nat} (hk : XInfixAt code k) (LG : LGT) (hLG : LGKeep LG)
    (hWN : NameKeep W) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hnext : NextN LG room dc x R ra t j T)
    (g : Rd) (r : NameRec) (h : Handle) (st' : Store) (img' : StoreImg2) (vi' : V.Img) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.made g r h st' img' vi') := by
  xenter hk
  obtain ⟨hC, hj, hpred, hbx, hr11, hnc, hnx, hM, hrax, hcn⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  have hsz := hok.1.nm.size
  have hlen := hok.1.nm.len
  have hcap := hok.1.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have hNm := hacc.2.2.1.1
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact PAcc_tab hacc
  have t0 : WrOK (s.regs.r14.toBitVec + 2424848#64) 4 := rdTab_wr hwT 2424848 4 (by decide) (by decide)
  have t1 : RdOK (s.regs.r14.toBitVec + 2424852#64) 4 := rdTab_rd hwT 2424852 4 (by decide) (by decide)
  have t2 : WrOK (s.regs.r14.toBitVec + 2424832#64) 8 := rdTab_wr hwT 2424832 8 (by decide) (by decide)
  have t3 : WrOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_wr hwT 2424840 8 (by decide) (by decide)
  have t4 : WrOK (s.regs.r14.toBitVec + 2424856#64) 4 := rdTab_wr hwT 2424856 4 (by decide) (by decide)
  clear hwT
  simp only [LoopMem, PCells, IdCells, RdCells, toW]
  rw [← h14, ← h15]
  xstep 3
  have hix : (q.ids.nm.base + BitVec.ofNat 64 q.ids.nn * 4#64 - q.ids.nm.base).toNat = 4 * q.ids.nn := by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  have k1 : WrOK (q.ids.nm.base + BitVec.ofNat 64 q.ids.nn * 4#64) 4 := hNm.within (by rw [hix]; lia)
  have hv : (BitVec.setWidth 32 s.regs.rax.toBitVec).toNat = h := by
    have h32 := ConLecheX86.F2.Prove.F1.Apply.lt32_of_decodeN hM.img hM.dec
    rw [BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt h32]
  xrun hk stops ["ps_lines__next"]
  all_goals
    have i4 : (BitVec.ofNat 64 q.ids.nn * 4#64).toNat / 4 = q.ids.nn := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
    have i1 : BitVec.ofNat 64 q.ids.nn + 1#64 = BitVec.ofNat 64 (q.ids.nn + 1) := by rw [BitVec.ofNat_add]
  ·
    have c1 : g.nimg.ult cNine = true := by assumption
    rw [BitVec.ult_eq_decide, decide_eq_true_eq] at c1
    have hn := hnx (g.nimg + cOne) (by unfold nextName; rw [ite_eq_left c1])
    generalize g.nimg + 72057594037927936#64 = A at hn ⊢
    generalize Flags.add (72057594037927936#64) g.nimg = Fl
    generalize (72057594037927936#64 : BitVec 64) = c
    as_aux_lemma =>
      refine exit_end fun m hm => ?_
      refine hnext { p with st := st', names := p.names.push h } (nmPush q img' vi' (BitVec.setWidth 32 s.regs.rax.toBitVec))
        { g with nimg := A, pimg := g.nimg, noff := g.noff, pnam := BitVec.setWidth 32 s.regs.rax.toBitVec } _ ?_ hcn ?_
      · exact NmMade.regs hLG hWN hC0 hj hnc hM hv hpred hbx hr11 hn rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
      simp only [LoopMem, PCells, IdCells, RdCells, toW]; rw [← h14, ← h15]
      rw [i4, i1] at hm
      xsep hm
  ·
    have c1 : g.nimg.ult cNine = false := by assumption
    have c2 : (BitVec.setWidth 32 (g.nimg >>> 48) - 48#32 &&& 255#32).ult 9#32 = true := by assumption
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not] at c1
    rw [carry_test, decide_eq_true_eq] at c2
    have hn := hnx (g.nimg + cSum1) (by unfold nextName; rw [ite_eq_right c1, ite_eq_left c2])
    refine exit_end fun m hm => ?_
    refine hnext { p with st := st', names := p.names.push h } (nmPush q img' vi' (BitVec.setWidth 32 s.regs.rax.toBitVec))
      { g with nimg := g.nimg + cSum1, pimg := g.nimg, noff := g.noff, pnam := BitVec.setWidth 32 s.regs.rax.toBitVec } _ ?_ hcn ?_
    · exact NmMade.regs hLG hWN hC0 hj hnc hM hv hpred hbx hr11 hn rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
    simp only [LoopMem, PCells, IdCells, RdCells, toW]; rw [← h14, ← h15]
    rw [i4, i1, show g.nimg - 648236871364640768#64 = g.nimg + cSum1 by unfold cSum1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
    xsep hm
  ·
    refine exit_end fun m hm => ?_
    refine hnext { p with st := st', names := p.names.push h } (nmPush q img' vi' (BitVec.setWidth 32 s.regs.rax.toBitVec))
      { g with nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6), pnam := BitVec.setWidth 32 s.regs.rax.toBitVec } _ ?_ hcn ?_
    · exact NmMade.regs hLG hWN hC0 hj hnc hM hv hpred hbx hr11 (NameSt.reset _) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
    simp only [LoopMem, PCells, IdCells, RdCells, toW]; rw [← h14, ← h15]
    rw [i4, i1, show (4294967290#32) = BitVec.ofInt 32 (-6) by decide] at hm
    xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2

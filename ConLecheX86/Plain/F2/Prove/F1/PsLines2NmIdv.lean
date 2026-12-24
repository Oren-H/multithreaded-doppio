import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmId

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.PsStr (FastOk)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- The id just read at `o` with 3 to 8 digits: the window that ends at its last digit is its image. -/
theorem Due.of_num {L : List (BitVec 8)} {o n v : Nat} (h : NumAt (L.drop o) n v) (h3 : 3 ≤ n) (h8 : n ≤ 8) (ho : 5 ≤ o)
    (hL : o + 9 ≤ L.length) : Due n v (win L (o + n - 8)) := by
  have hv1 : 10 ^ (n - 1) ≤ v := h.lead.resolve_left (by lia)
  have hT : (L.drop o).take n = (ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n v).map UInt8.toBitVec := by
    rw [← h.bytes, ConLecheX86.Hand.Prove.F1.PsLinesPred2.map_toBitVec_bytesU]
  refine .img (bytesU ((L.drop (o + n - 8)).take (8 - n))) (by simp [bytesU]; lia) hv1 h.lt ?_
  have hw : ConLecheX86.Hand.Prove.F1.PsLinesPred2.win8 (bytesU ((L.drop (o + n - 8)).take (8 - n))) n v =
      bytesU ((L.drop (o + n - 8)).take (8 - n)) ++ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n v := by
    unfold ConLecheX86.Hand.Prove.F1.PsLinesPred2.win8
    rw [show (bytesU ((L.drop (o + n - 8)).take (8 - n))).length + n - 8 = 0 by simp [bytesU]; lia, List.drop_zero]
  have ht := List.take_add (l := L.drop (o + n - 8)) (i := 8 - n) (j := n)
  rw [show 8 - n + n = 8 by lia, List.drop_drop, show o + n - 8 + (8 - n) = o by lia] at ht
  rw [win, imgW, hw, List.map_append, ConLecheX86.Hand.Prove.F1.PsLinesPred2.map_toBitVec_bytesU, ← hT, ht]

omit [XHost] in
/-- The length of a number less 8, as the code tests it: `rdx - rdi - 8 + 5` at most 5 says 3 to 8 digits. -/
theorem len_test {n : Nat} (hn : n < 2 ^ 64) : (5#64).ult (BitVec.ofNat 64 n - 3#64) = !decide (3 ≤ n ∧ n ≤ 8) := by
  have h : (BitVec.ofNat 64 n - 3#64).toNat = (2 ^ 64 - 3 + n) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ult, h, BitVec.toNat_ofNat, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  lia

omit [XHost] in
theorem low_off {n : Nat} (h3 : 3 ≤ n) (h8 : n ≤ 8) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n - 8#64) = BitVec.ofInt 32 ((n : Int) - 8) := by
  have h : ∀ n : Nat, n < 9 → 3 ≤ n → BitVec.setWidth 32 (BitVec.ofNat 64 n - 8#64) = BitVec.ofInt 32 ((n : Int) - 8) := by
    decide
  exact h n (by lia) h3

/-- The state between two lines with another pair of images of names and no image of the last one. -/
theorem LoopRegs.half {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopRegs LG room dc x t k p q g s) (a : BitVec 64) (o : BitVec 32) :
    LoopRegs LG room dc x t k p q (gNorm { g with nimg := a, pimg := 0#64, noff := o }) s := by
  have e : gNorm { g with nimg := a, pimg := 0#64, noff := o } = { g with nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6) } := by
    unfold gNorm; rw [ite_eq_left rfl]
  rw [e]
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩, hb, hr, hP⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨NameSt.reset _, fun h0 => absurd rfl h0, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩, hb, hr, hP⟩

set_option maxHeartbeats 4000000 in
theorem nr_rdv {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) (hcn : LoopCnt x j q g) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T) :
    (ncuts LG room dc x R ra t j p q g).Region (fun st => Runs st.pc st.data T) .rdv := by
  xenter hk
  obtain ⟨hL, hj, wK, hN, hdi⟩ := hpre
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  obtain ⟨n, v, sI, g1, g2, g3, g4, hv19, hax, hdx⟩ := wK.nat hLA hj hN
  have hroom' := g1.room hLA hj
  have hS := hacc.1.state
  rw [← h14] at hS
  have hsz := hok.1.nm.size
  have hle := hok.1.nm.le
  have hcap := hok.1.cap
  have hcx : s.regs.rdx.toBitVec - s.regs.rdi.toBitVec = BitVec.ofNat 64 n := by
    rw [hdx, hdi]
    show x.base + BitVec.ofNat 64 (off x.ls j + (6 + n)) - (x.base + BitVec.ofNat 64 (off x.ls j + 6)) = _
    rw [← Nat.add_assoc, ← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (off x.ls j + 6) = a; generalize BitVec.ofNat 64 n = b; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have t1 : WrOK (s.regs.r14.toBitVec + 2424848#64) 4 := rdTab_wr hwT 2424848 4 (by decide) (by decide)
  have t2 : WrOK (s.regs.r14.toBitVec + 2424832#64) 8 := rdTab_wr hwT 2424832 8 (by decide) (by decide)
  have t3 : WrOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_wr hwT 2424840 8 (by decide) (by decide)
  clear hwT
  have rw' : 3 ≤ n ∧ n ≤ 8 → X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec))
      (s.regs.rdi.toBitVec + (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec - 8#64)) .W64
      (wordOfBytes .W64 ((x.L.drop (off x.ls j + (6 + n - 8))).take Width.W64.bytes)) ∧
      RdOK (s.regs.rdi.toBitVec + (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec - 8#64)) 8 := by
    intro hn
    have hA : s.regs.rdi.toBitVec + (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec - 8#64) =
        x.base + BitVec.ofNat 64 (off x.ls j + (6 + n - 8)) := by
      rw [hcx, adr_win (o := off x.ls j + 6) (a := x.base) hdi (by lia) hn.2 (by lia)]
      congr 2; lia
    exact ⟨rd_cur2 hLA hj (6 + n - 8) .W64 (by simp only [Width.bytes]; lia) hA, rdok_cur2 hLA hj hrL (6 + n - 8) 8 (by lia) hA⟩
  simp only [LoopMem, RdCells, PCells, IdCells] at rw' ⊢
  rw [← h14] at rw' ⊢
  xstep 3
  ·
    exact exit_end fun m hm => hgen g _ (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl).norm hj
      (by simp only [LoopMem, RdCells, PCells, IdCells]; rw [← h14]; exact hm)
  · have hv : v = p.names.size := by
      have h := congrArg BitVec.toNat (by assumption : s.regs.rax.toBitVec = BitVec.ofNat 64 (toW q).ids.nn)
      rw [hax, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      have h1 : (toW q).ids.nn = q.ids.nn := rfl
      rw [h1] at h
      lia
    subst hv
    have hrdx : ∀ b : BitVec 64, b = s.regs.rdx.toBitVec → b = x.base + BitVec.ofNat 64 (off x.ls j + (6 + n)) := fun b hb => hb.trans hdx
    have hn63 : n < 2 ^ 64 := by lia
    have ht := len_test hn63
    rw [← hcx] at ht
    xstep 6
    ·
      xrun hk stops ["ps_plain__gen"]
      xcut (.known { g with nimg := 0#64, pimg := 0#64, noff := BitVec.ofInt 32 (-6) } (-6#64) (6 + n) sI)
      · exact ⟨⟨LoopRegs.half (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) _ _, hj, g3, NmCtx.long, rfl, hcn⟩, g1, hdx⟩
      · simp only [LoopMem, RdCells, PCells, IdCells]; rw [← h14]
        xsep hm
    ·
      have hn : 3 ≤ n ∧ n ≤ 8 := by
        have h1 : (5#64).ult (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec - 3#64) = false := by assumption
        rw [ht] at h1
        simpa using h1
      obtain ⟨r1, k1⟩ := rw' hn
      xrun hk stops ["ps_plain__gen"]
      xcut (.known { g with nimg := win x.L (off x.ls j + 6 + n - 8), pimg := 0#64, noff := BitVec.ofInt 32 ((n : Int) - 8) } (-6#64)
        (6 + n) sI)
      · exact ⟨⟨LoopRegs.half (LoopRegs.same hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl) _ _, hj, g3,
          NmCtx.learn hn.1 hn.2 (Due.of_num g4 hn.1 hn.2 (by lia) (by lia)), rfl, hcn⟩, g1, hdx⟩
      · simp only [LoopMem, RdCells, PCells, IdCells]; rw [← h14]
        rw [hcx, low_off hn.1 hn.2, show off x.ls j + (6 + n - 8) = off x.ls j + 6 + n - 8 by lia] at hm
        xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

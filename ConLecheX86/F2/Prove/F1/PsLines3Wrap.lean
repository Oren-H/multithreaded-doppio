import ConLecheX86.F2.Prove.F1.PsLines3Entry
import ConLecheX86.F2.Prove.F1.PsLines3Tail
import ConLecheX86.F2.Prove.F1.PsLines3ExitZ

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-- The sum in the top byte leaves the byte below. -/
theorem byte6_one (r : BitVec 64) : byteAt (r + cOne) 6 = byteAt r 6 := by
  have hr := r.isLt
  unfold byteAt
  rw [BitVec.toNat_add, show (cOne).toNat = 72057594037927936 from rfl, show 2 ^ (8 * 6) = 281474976710656 from rfl]
  generalize r.toNat = N at *
  omega

/-- The next image behind one nine, as the loop makes it. -/
theorem nextImg_wrap {r : BitVec 64} (h7 : byteAt r 7 = 57) (h6 : byteAt r 6 ≠ 57) :
    nextImg r = some (r + cOne - 720294465402568704#64) := by
  have hu : r.ult 4107282860161892352#64 = false := by
    cases hc : r.ult 4107282860161892352#64 with
    | false => rfl
    | true => have := byte7_lt hc; omega
  rw [nextImg_nine hu, ite_eq_left h6]
  exact congrArg some (by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg _ (by decide))

theorem LiveN.next {n N : Nat} {r r' : BitVec 64} {g : Rd} (h : LiveN n N r g) (h3 : 3 ≤ n) (hr : nextImg r = some r') : LiveN n (N + 1) r' g := by
  obtain ⟨d1, d2, a1, a2, a3, a4, a5, a6, a7⟩ := h
  exact ⟨d1, d2, a1, a2, a3, a4, fun h => by have := a5 h; omega, a6.next h3 hr, fun hn => by subst hn; rw [a7 rfl]; exact (first9_congr (a6.first_nine hr)).symm⟩

theorem LiveN.pred {n N : Nat} {r12 r13 : BitVec 64} {g : Rd} (h : LiveN n N r13 g) (h3 : 3 ≤ n) (h9 : n ≤ 9) (hN : 1 ≤ N) (hl : LiveN n (N - 1) r12 g) :
    PredSt N r12 r13 g.off g.ie g.fn := by
  obtain ⟨d1, d2, a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨e1, e2, b1, b2, b3, b4, b5, b6, b7⟩ := hl
  exact .live n d1 d2 h3 h9 a1 a2 a3 a6 a7 hN b6 fun hn => by rw [ieW_inj (a2.symm.trans b2)]; exact b7 hn

variable {V : Tables2} {W : RestView} [XHost]

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
  {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}

/-- The state does not name the counter. -/
theorem LoopCore.cnt (h : LoopCore LG room dc x t j p q g s) (c : BitVec 64) (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) :
    LoopCore LG room dc x t j p q { g with cnt := c } s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := h.same hrsp h14 h15 hdf hk hbp
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    ⟨a20.name, a20.pnam, a20.num, a20.nam, a20.lst, a20.lim, a20.bare⟩⟩

/-- **Ten lines set aside: the loop's state.** -/
theorem LpSt.enter (hC : LoopCore LG room dc x t j p q { g with cnt := g.cnt - 10#64 } s) (hj : j < x.ls.length) (hw : Win (bytesU x.L) (off x.ls j) kApp0)
    (hbx : s.regs.rbx.toBitVec = lpAt x j 0) (h8 : s.regs.r8.toBitVec = q.ids.ex.base) (h9 : s.regs.r9.toBitVec = BitVec.ofNat 64 p.exprs.size)
    (h10 : s.regs.r10.toBitVec = g.off.signExtend 64) (h11 : 0 < p.exprs.size ∧ s.regs.r11.toBitVec = (exAt q.ids (p.exprs.size - 1)).setWidth 64)
    (hd : LiveN n p.exprs.size s.regs.r13.toBitVec g) (hl : Due n (p.exprs.size - 1) s.regs.r12.toBitVec)
    (hl9 : n = 9 → ∃ d1, g.ie = ieW d1 ∧ d1 = first9 (p.exprs.size - 1)) (hcn : LoopCnt x j q g) (h0 : 10 ≤ g.cnt.toInt) :
    LpSt LG room dc x t n j p q { g with cnt := g.cnt - 10#64 } s := by
  have hlt := g.cnt.toInt_lt
  have e : (g.cnt - 10#64).toInt = g.cnt.toInt - 10 := by
    rw [BitVec.toInt_sub, show (10#64 : BitVec 64).toInt = 10 from rfl, Int.bmod_eq_of_le] <;> omega
  refine { core := hC, lt := hj, win := hw, rbx := hbx, r8 := h8, r9 := h9, r10 := h10, r11 := h11, due := hd, last := ⟨hl, hl9⟩,
           low := ⟨by show 0 ≤ (g.cnt - 10#64).toInt; omega, by show (g.cnt - 10#64).toInt + 10 < _; omega⟩, cnt := ?_ }
  have h1 := lpCnt_toInt (g := { g with cnt := g.cnt - 10#64 }) (N := p.exprs.size) (by show 0 ≤ (g.cnt - 10#64).toInt; omega)
    (by show (g.cnt - 10#64).toInt + 10 < _; omega)
  have h2 : (lpCnt { g with cnt := g.cnt - 10#64 } p.exprs.size).toInt = g.cnt.toInt - 10 + ((10 - p.exprs.size % 10 : Nat) : Int) := by rw [h1]; show (g.cnt - 10#64).toInt + _ = _; omega
  exact CntOK.less hcn (by omega) (by omega)

end

set_option maxHeartbeats 4000000 in
theorem x_wrap {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hLP : WrOK (t.regs.r14.toBitVec + 2425088#64) 152) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.wrap j p q g c0) := by
  xenter hk
  obtain ⟨⟨hcore, hj, hw, hbx, hr8, hr9, hr10, hpos, hr11⟩, hlive, h13, h57, hl0, hl1, hcnt⟩ := hpre
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := id hcore
  have hsz := hok.1.ex.size
  have hS := hacc.1.state
  rw [← h14] at hS hLP
  have h9 := hr9
  rw [← hsz] at h9
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have k1 : WrOK (s.regs.r14.toBitVec + 2425112#64) 8 := lp_wr hLP 2425112 8 (by decide) (by decide)
  have h6b := byte6_one s.regs.r12.toBitVec
  rw [← h13] at h6b
  obtain ⟨N, hN⟩ : ∃ N, p.exprs.size = N + 1 := ⟨p.exprs.size - 1, by omega⟩
  clear hLP hacc
  simp only [LoopMem, PCells, IdCells, toW, LpWords]
  rw [← h14, ← h15]
  xrun hk
  ·
    xcut (.carry j p q g c0)
    · exact ⟨⟨hcore.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hj, hw, hbx, hr8, hr9, hr10, hpos, hr11⟩, hlive, h13, h57, hcnt⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords]
      rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    have h10 : 10 ≤ g.cnt.toInt := by
      have h : ¬ g.cnt.toInt < (10#64 : BitVec 64).toInt := by
        intro hc; rw [BitVec.slt_iff_toInt_lt.2 hc] at c2; exact Bool.noConfusion c2
      rw [show (10#64 : BitVec 64).toInt = 10 from rfl] at h; omega
    xcut (.on j p q { g with cnt := g.cnt - 10#64 } c0)
    · refine LpSt.enter (hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hj hw hbx hr8 hr9 hr10 ⟨hpos, hr11⟩ ?_ ?_ ?_ hcnt h10
      · exact hlv
      · obtain ⟨d1, d2, -, -, -, -, -, h, -⟩ := hlive; exact h
      · obtain ⟨d1, d2, -, h, -, -, -, -, h'⟩ := hlive; exact fun hn => ⟨d1, h, h' hn⟩
    · simp only [LoopMem, PCells, IdCells, toW, LpWords, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _
  ·
    rename_i c1 c2
    have h6' : byteAt s.regs.r12.toBitVec 6 ≠ 57 := by rw [← h6b]; exact byte_ne57 (k := 6) rfl c1
    have hlv := hlive.next (by omega) (nextImg_wrap h57 h6')
    rw [← h13, Nat.sub_add_cancel hpos] at hlv
    xcut (.noroom j p q { g with cnt := g.cnt - 10#64 })
    · exact ⟨⟨hcore.cnt _ rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hbx, fun _ => ⟨hpos, hr11⟩, hlv.pred (by omega) (by omega) hpos hlive⟩, hj, hw, hr10⟩
    · rw [h9] at hm
      simp only [LoopMem, PCells, IdCells, toW, LpWords, rdCells_loc]
      rw [← h14, ← h15]; xsep hm
    · exact Nat.add_lt_add_left (by decide) _

end ConLecheX86.F2.Prove.F1.PsLines2

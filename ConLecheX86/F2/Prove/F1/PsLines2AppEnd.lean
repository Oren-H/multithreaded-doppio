import ConLecheX86.F2.Prove.F1.PsLines2AppStep

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_lt Win win_cmp win_app')
open ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The addresses behind the due id's first digits: `rdx + r10 + c` is `n + c - 8` bytes behind the function's id. -/
theorem Ln.idAdr {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P : List UInt8} {s : MachineData} {n : Nat} (hF : Ln LG room dc x t j p q g P s)
    (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hoff : g.off = BitVec.ofInt 32 ((n : Int) - 8))
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)) {c : Nat} (hc : 8 ≤ c) :
    s.regs.rdx.toBitVec + s.regs.r10.toBitVec + BitVec.ofNat 64 c = x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n + c - 8)) := by
  have h10 := hF.r10
  obtain ⟨c', rfl⟩ : ∃ c', c = 8 + c' := ⟨c - 8, by lia⟩
  have e0 : BitVec.ofNat 64 (8 + c') = 8#64 + BitVec.ofNat 64 c' := by rw [BitVec.ofNat_add]
  have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) + (8#64 + BitVec.ofNat 64 c') = y + (BitVec.ofNat 64 n + BitVec.ofNat 64 c') := by
    intro y; generalize BitVec.ofNat 64 n = N; generalize BitVec.ofNat 64 c' = C; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [h10, hoff, sext_off hn3 hn9, hdx, e0, e1, BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2; lia

/-- The state with another counter that is right for the line. -/
theorem AHit.setCnt {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P : List UInt8} {a f n : Nat} {s : MachineData}
    (h : AHit LG room dc x t j p q g P a f n s) {c : BitVec 64} (hc : LoopCnt x j q { g with cnt := c }) :
    AHit LG room dc x t j p q { g with cnt := c } P a f n s := by
  obtain ⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩, hb, hr, hP⟩, k2, k3, k4, k5, -⟩, hrest⟩, hn⟩ := h
  exact ⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩, hb, hr, hP⟩, k2, k3, k4, k5, hc⟩, hrest⟩, hn⟩

omit [XHost] in
/-- The counter as the text computes it: the least of the four rooms, less 8, is right for line `k`. -/
theorem CntOK.anew {ls : List (List UInt8)} {k top limit room ne cap xl A B C D D' : Nat} {r : BitVec 64} (hk : off ls k + 64 * A ≤ (enc ls).length)
    (hE : (enc ls).length < 2 ^ 64) (hB : 0 < B → top + 4 * B ≤ limit) (hC : C ≤ room) (hD : 0 < D → ne + D ≤ cap)
    (hD' : 0 < D' → ne + D' ≤ xl) (hx : xl ≤ 268435456)
    (hr : r.toNat = min (min (min (min A B) C) D) D') : CntOK ls k top limit room ne (min cap xl) (r - 8#64) := by
  generalize hM : min (min (min (min A B) C) D) D' = M at hr
  have h1 : M ≤ A := by lia
  have h2 : M ≤ B := by lia
  have h3 : M ≤ C := by lia
  have h4 : M ≤ D := by lia
  have h5 : M ≤ D' := by lia
  have hrI : r.toInt = M := by rw [BitVec.toInt_eq_toNat_of_lt (by lia), hr]
  have e : (r - 8#64).toInt = (M : Int) - 8 := by
    have := toInt_sub (c := r) (n := 8) (by decide) (by lia)
    rw [this, hrI]; rfl
  refine ⟨by lia, ?_, ?_, ?_, ?_⟩ <;> intro h0 <;> rw [e] at h0 ⊢
  · lia
  · have := hB (by lia); lia
  · lia
  · have := hD (by lia); have := hD' (by lia); lia

omit [XHost] in
/-- `cmpq; cmova` leave the smaller of the two. -/
theorem min_ult (a b : BitVec 64) : (if b.ult a = true then b else a).toNat = min a.toNat b.toNat := by
  split
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; lia
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; lia

omit [XHost] in
/-- `subq; cmovb` leave the difference, 0 for a negative one. -/
theorem sub_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = true then 0#64 else BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = a - b := by
  split
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
    simp only [BitVec.toNat_ofNat]; lia
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia

section
variable {k : Nat} (hk : XInfixAt code k) (LG : LGT) (room : Room) (dc : Nat)
  (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
  {T : MachineState → Prop}
include hk

set_option maxHeartbeats 4000000 in
/-- **The line's end.** -/
theorem ai_fin (hgen : GenH LG room dc x R ra t j p q T) (hmk : AppMkH LG room dc x R ra t j p q T) (g : Rd) (P : List UInt8) (a f n : Nat) :
    (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.fin g P a f n) := by
  xenter hk
  obtain ⟨⟨hF, hT, hv1, hv3, hsi, hdi, hcv, hdx⟩, hn3, hn9, hoff, sI, hl, hI, hwI⟩ := hpre
  have hrm := hF.inb (c := 64) (by lia)
  have hS15 := hF.idAdr hn3 hn9 hoff hdx (c := 15) (by lia)
  have hS17 := hF.idAdr hn3 hn9 hoff hdx (c := 17) (by lia)
  have r2 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec (n + 15 - 8) .W16 (by simp only [Width.bytes]; lia) hS15
  have k2 := hF.rdok (n + 15 - 8) 2 (by lia) hS15
  obtain ⟨-, -, -, -, -, -, -, -, -, hok, -, -, -, -, -, -, -, -, -, -⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hPI : off x.ls j + (P ++ kIe ++ sI).length = off x.ls j + P.length + (n + 15 - 8) := by
    rw [List.length_append, List.length_append, hl, show kIe.length = 7 from rfl]; lia
  xrun hk stops ["ps_lines__gen", "ps_lines__app_mk"]
  · exact exit_end fun m hm => hgen g _ (hF.same).regs hm
  · rename_i h3
    have hw2 : Win (bytesU x.L) (off x.ls j + (P ++ kIe ++ sI).length) (kEnd1 ++ [10]) := by
      rw [hPI]; exact win_cmp (w := .W16) (n := 2) (by lia) rfl rfl h3 (by decide)
    have hwE : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ sI ++ kEnd1) ++ [10]) := by
      rw [List.append_assoc (P ++ kIe ++ sI)]; exact win_app' hwI hw2 rfl
    obtain ⟨hst, hoffn, hl12, hl192, -⟩ := appStep (room := room) hF.lines hF.lt hT hF.nlf (by lia) (by lia) hI hwE
    refine exit_end fun m hm => hmk g a f _ (hF.regs.1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hF.lt hst ⟨hl12, hl192⟩ hv1 hv3 hsi hdi hcv ?_ hF.regs.2.2.2.mid hF.cnt hm
    show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 17#64 = _
    rw [show (17#64 : BitVec 64) = BitVec.ofNat 64 17 from rfl, hS17, hoffn, hl]
    congr 2; lia

set_option maxHeartbeats 4000000 in
/-- **The counter made anew.** -/
theorem ai_cnt (hdone : DoneH LG room dc x R ra t j p q T) (g : Rd) (c : BitVec 64) (P : List UInt8) (a f n : Nat) :
    (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.cnt g c P a f n) := by
  xenter hk
  have hH : AHit LG room dc x t j p q g P a f n s := hpre
  have hF := hH.1.1
  have hbx := hF.regs.2.1
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, -, -, hstk, -, -⟩ := hF.regs.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hcap := hio.cap
  have hl := hio.st.tapp.limit_lt
  have hlg : q.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hio.st.tapp.lg_le
  have hE := off_lt hF.lt
  have hE64 : (enc x.ls).length < 2 ^ 64 := by have := hLA.2.2.1; have := hLA.2.2.2; lia
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hS := hsa.state
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hxl := xlen2 hio
  simp only [LoopMem, PCells, IdCells, MaskCells, toW, StoreCells2, HotCellsApp2, HotCells]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__app_end", "ps_lines__done"]
  ·
    rename_i hno
    have hno' : q.ids.xl ≤ q.ids.ne := by
      have hxl2 := hxl.2
      have hle0 := hio.ex.le
      simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hno
      lia
    refine exit_end fun m hm => hdone { g with cnt := c } _ ((hF.regs.1.setCnt c).same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hbx (fun _ => hno') ?_
    simp only [rdCells_loc] at hm
    simp only [LoopMem, PCells, IdCells, MaskCells, toW, StoreCells2, HotCellsApp2, HotCells, rdCells_loc]; rw [← h14, ← h15]; xsep hm
  rename_i hyes
  have hyes' : q.ids.ne < q.ids.xl := by
    have hxl2 := hxl.2
    have hle0 := hio.ex.le
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hyes
    lia
  have hsub : (BitVec.ofNat 64 q.ids.xl - BitVec.ofNat 64 q.ids.ne).toNat = q.ids.xl - q.ids.ne := by
    have hxl2 := hxl.2
    have hle0 := hio.ex.le
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlimw : q.img.limit = q.img.us.length := hio.st.limit.trans hio.st.arena.len.symm
  have hws : q.img.us.length ≤ 2 ^ 32 := hio.st.arena.len ▸ hio.st.wf2.cap_le
  have htop : q.img.top ≤ 2 ^ 32 := by have h1 := hio.st.top; have h2 := hio.st.wf2.top_le; have h3 := hio.st.wf2.cap_le; lia
  have hle := hio.ex.le
  have hA : ((x.base + BitVec.ofNat 64 (enc x.ls).length - s.regs.rbx.toBitVec) >>> 6).toNat = ((enc x.ls).length - off x.ls j) / 64 := by
    have e : ∀ b u v : BitVec 64, b + u - (b + v) = u - v := by intro b u v; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hbx, e, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    lia
  have hcnt : LoopCnt x j q { g with cnt := v - 8#64 } := by
    show CntOK x.ls j q.img.top q.img.limit (q.img.tapp.limit - q.img.tapp.count) q.ids.ne (min q.ids.cap q.ids.xl) (v - 8#64)
    refine CntOK.anew (A := ((enc x.ls).length - off x.ls j) / 64) (B := (q.img.limit - 3 - q.img.top) / 4)
      (C := q.img.tapp.limit - q.img.tapp.count) (D := q.ids.cap - q.ids.ne) (D' := q.ids.xl - q.ids.ne)
      (by lia) hE64 (by lia) (Nat.le_refl _) (by lia) (by lia) hxl.2 ?_
    rw [← hv, min_ult, min_ult, min_ult, min_ult, hA, BitVec.toNat_ushiftRight, sub_ult (by lia) (by lia), sub_ult (by lia) (by lia), hsub,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : q.img.tapp.limit - q.img.tapp.count < 2 ^ 64), Nat.shiftRight_eq_div_pow]
  obtain ⟨⟨hF1, b1, b2, b3, b4, b5, b6, b7⟩, hrest⟩ := hH.setCnt hcnt
  xcut (.fin { g with cnt := v - 8#64 } P a f n)
  · exact ⟨⟨hF1.same, b1, b2, b3, b4, b5, b6, b7⟩, hrest⟩
  · simp only [rdCells_loc] at hm
    simp only [LoopMem, PCells, IdCells, MaskCells, toW, StoreCells2, HotCellsApp2, HotCells, rdCells_loc]; rw [← h14, ← h15]; xsep hm

end

end ConLecheX86.F2.Prove.F1.PsLines2

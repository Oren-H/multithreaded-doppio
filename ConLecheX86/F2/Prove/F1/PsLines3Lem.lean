import ConLecheX86.F2.Prove.F1.PsLines3Cuts
import ConLecheX86.F2.Prove.F1.PsLines3Code

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem lp_invw {S : BitVec 64} {w : BitVec 32} {v : BitVec 64} (h : LpSet w v) : LpWords S w v ⊢ LpInv S := by
  refine entails_trans ?_ (sepExists_intro (P := fun w => ∃∗ v : BitVec 64, ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧
    w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v) w)
  refine entails_trans ?_ (sepExists_intro (P := fun v => ⌜w = 99#32 ∨ ∃ n : Nat, 6 ≤ n ∧ n ≤ 8 ∧
    w = BitVec.ofInt 32 ((n : Int) - 8) ∧ v = tailW n⌝ ∗ LpWords S w v) v)
  exact pure_intro h

/-- The kept first digit at `15(%rsp)`. -/
theorem lp_first {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {d1 : BitVec 8} (h : g.ie = ieW d1) : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (r + 15#64) .W8 d1 := by
  exact MemRd.of_pts8 (by simp only [LoopMem, h, ie_cells8]; xent)

/-- A word of the loop may be read. -/
theorem lp_rd {S : BitVec 64} (h : WrOK (S + 2425088#64) 152) (o n : Nat) (h1 : 2425088 ≤ o) (h2 : o + n ≤ 2425240) :
    RdOK (S + BitVec.ofNat 64 o) n := by
  refine RdOK.of_wr (h.within ?_)
  have e : (S + BitVec.ofNat 64 o - (S + 2425088#64)).toNat = o - 2425088 := by
    rw [show S + BitVec.ofNat 64 o - (S + 2425088#64) = BitVec.ofNat 64 o - 2425088#64 by generalize BitVec.ofNat 64 o = y; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  rw [e]; lia

theorem lpAt_eq {x : LsArgs V (withTab W)} {j a b : Nat} (h : a = b) : lpAt x j a = lpAt x j b := by rw [h]

/-- Byte `i` of the line behind a register that holds the line's byte `a`. -/
theorem lpAt_add {x : LsArgs V (withTab W)} {j a c : Nat} {r : BitVec 64} (h : r = lpAt x j a) : r + BitVec.ofNat 64 c = lpAt x j (a + c) := by
  rw [h]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]

theorem lpAt_r10 {x : LsArgs V (withTab W)} {j a c n : Nat} {r r10 : BitVec 64} (h : r = lpAt x j a) (h10 : r10 = BitVec.ofNat 64 n - 8#64)
    (hc : 8 ≤ n + c) : r + r10 + BitVec.ofNat 64 c = lpAt x j (a + (n + c - 8)) := by
  have e : BitVec.ofNat 64 n - 8#64 + BitVec.ofNat 64 c = BitVec.ofNat 64 (n + c - 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [BitVec.add_assoc, h10, e, h]; simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]

theorem LpStW.r10n {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h9 : n ≤ 9) : s.regs.r10.toBitVec = BitVec.ofNat 64 n - 8#64 := by
  obtain ⟨d1, d2, h1, -⟩ := h.due
  rw [h.r10, h1, sext_off h3 h9]

theorem LpStW.same {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (hrsp : s'.regs.rsp = s.regs.rsp := by rfl) (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl)
    (hdf : s'.df = s.df := by rfl) (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl)
    (hbx : s'.regs.rbx = s.regs.rbx := by rfl) (h8 : s'.regs.r8 = s.regs.r8 := by rfl) (h9 : s'.regs.r9 = s.regs.r9 := by rfl)
    (h10 : s'.regs.r10 = s.regs.r10 := by rfl) (h11 : s'.regs.r11 = s.regs.r11 := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) : LpStW kw LG room dc x t n j p q g s' :=
  ⟨h.core.same hrsp h14 h15 hdf hk hbp, h.lt, h.win, by rw [hbx]; exact h.rbx, by rw [h8]; exact h.r8, by rw [h9]; exact h.r9, by rw [h10]; exact h.r10,
    by rw [h11]; exact h.r11, by rw [h11]; exact h.top, by rw [h13]; exact h.due, by rw [h12]; exact h.last, h.low, h.cnt⟩

/-- **The last id by its image**: the window that ends where a number of `n` digits at byte `a` of the line would is `r12`. -/
theorem LpStW.last_hit {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h8 : n ≤ 8) {o : Nat} (ho : 5 ≤ o) (hL : o + 9 ≤ x.L.length) (hc : x.L[o - 1]'(by lia) = 0x3A#8)
    (hw : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (o + n - 8) = s.regs.r12.toBitVec) : NumAt (x.L.drop o) n (p.exprs.size - 1) :=
  (h.last.1.hit h3 (by lia) ho hL hc hw (fun h9 => by lia)).numAt

omit [XHost] in
/-- The bytes before the function's number are the end of `,"fn":`. -/
theorem pre_fn {L : List (BitVec 8)} {o n : Nat} (h2 : 2 ≤ n) (h8 : n ≤ 8) (hL : o + 6 ≤ L.length) (h : Win (bytesU L) o kApp1) :
    (L.drop (o + 6 + n - 8)).take (8 - n) = preB n := by
  have e6 : (L.drop o).take 6 = bFn := by
    unfold Win at h
    rw [← ConLecheX86.Prove.F1.PsLines.bytesU_drop] at h
    have h' : bytesU ((L.drop o).take 6) = kApp1 := by rw [bytesU, List.map_take]; exact h
    have h2 := congrArg (List.map UInt8.toBitVec) h'
    rw [ConLecheX86.Hand.Prove.F1.PsLinesPred2.map_toBitVec_bytesU] at h2
    exact h2
  rw [preB, ← e6, List.drop_take, List.drop_drop, show o + 6 + n - 8 = o + (n - 2) by lia, show 8 - n = 6 - (n - 2) by lia]

/-- The loop's words and the kept text `,"fn":` as they are read: one closed fact, so that the search for an assumption does not meet nine reads at once. -/
@[irreducible] def LpW (Q : DataMem → Prop) (S r fw : BitVec 64) (n : Nat) : Prop :=
  X86WP.MemRd Q r .W64 fw ∧ X86WP.MemRd Q (S + 2425120#64) .W64 (tailW n) ∧
    X86WP.MemRd Q (S + 2425128#64) .W64 8536140394893047414#64 ∧ X86WP.MemRd Q (S + 2425136#64) .W64 9259542123273814144#64 ∧
    X86WP.MemRd Q (S + 2425144#64) .W64 71777214294589695#64 ∧ X86WP.MemRd Q (S + 2425152#64) .W64 281470681808895#64 ∧
    X86WP.MemRd Q (S + 2425160#64) .W64 42949672960001#64 ∧ X86WP.MemRd Q (S + 2425168#64) .W64 2481606957173770877#64 ∧
    X86WP.MemRd Q (S + 2425176#64) .W64 4189024344361564986#64

section
unseal LpW
variable {Q : DataMem → Prop} {S r fw : BitVec 64} {n : Nat}
omit [XHost] in theorem LpW.fn (h : LpW Q S r fw n) : X86WP.MemRd Q r .W64 fw := h.1
omit [XHost] in theorem LpW.tail (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425120#64) .W64 (tailW n) := h.2.1
omit [XHost] in theorem LpW.w76 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425128#64) .W64 8536140394893047414#64 := h.2.2.1
omit [XHost] in theorem LpW.w80 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425136#64) .W64 9259542123273814144#64 := h.2.2.2.1
omit [XHost] in theorem LpW.m1 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425144#64) .W64 71777214294589695#64 := h.2.2.2.2.1
omit [XHost] in theorem LpW.m2 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425152#64) .W64 281470681808895#64 := h.2.2.2.2.2.1
omit [XHost] in theorem LpW.m3 (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425160#64) .W64 42949672960001#64 := h.2.2.2.2.2.2.1
omit [XHost] in theorem LpW.app (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425168#64) .W64 2481606957173770877#64 := h.2.2.2.2.2.2.2.1
omit [XHost] in theorem LpW.arg (h : LpW Q S r fw n) : X86WP.MemRd Q (S + 2425176#64) .W64 4189024344361564986#64 := h.2.2.2.2.2.2.2.2

theorem lp_reads {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r : BitVec 64} {n : Nat} {S : BitVec 64} (hS : S = t.regs.r14.toBitVec) :
    LpW (Satisfies (LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t q g r)) S r g.fn n := by
  subst hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact MemRd.of_pts64 (by simp only [LoopMem, LpCells, LpWords]; xent)
end

omit [XHost] in
theorem map_off (b : BitVec 64) {v : Nat} (hv : v < 2 ^ 32) : (b + BitVec.ofNat 64 v * 4#64 - b).toNat = 4 * v := by
  rw [show b + BitVec.ofNat 64 v * 4#64 - b = BitVec.ofNat 64 v * 4#64 by generalize BitVec.ofNat 64 v * 4#64 = z; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-- The map read at a number below its length. -/
theorem lp_map {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {r r8 : BitVec 64} {v : Nat} (h8 : r8 = q.ids.ex.base) (hv : v < q.ids.ex.cells.length) (hv' : v < 2 ^ 32) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (r8 + BitVec.ofNat 64 v * 4#64) .W32 (exAt q.ids v) := by
  subst h8
  have h := MemRd.of_words32_in (P := LoopMem dc x R ra t q g r) (a := q.ids.ex.base) (vs := q.ids.ex.cells)
    (by dsimp only [LoopMem, PCells, IdCells, toW]; xent) (map_off q.ids.ex.base hv') (by lia) (by lia)
  rwa [show 4 * v / 4 = v by lia] at h

/-- And its access. -/
theorem lp_mapok {b r8 : BitVec 64} {c v : Nat} (h : WrOK b (4 * c)) (h8 : r8 = b) (hv : v < c) (hv' : v < 2 ^ 32) :
    RdOK (r8 + BitVec.ofNat 64 v * 4#64) 4 := by
  subst h8
  exact RdOK.of_wr (h.within (by rw [map_off r8 hv']; lia))

omit [XHost] in
/-- A byte that is not `b` as the compare says it. -/
theorem byte_ne {L : List (BitVec 8)} {o a i : Nat} {b : BitVec 8} (e : a = o + i) (h : o + i < L.length)
    (hb : (wordOfBytes .W8 ((L.drop a).take 1) == b) = false) : (L.drop o)[i]'(by rw [List.length_drop]; lia) ≠ b := by
  subst e
  have h1 := ConLecheX86.Prove.F1.wob8_at h
  rw [List.getElem_drop]
  intro e
  rw [e] at h1
  rw [BitVec.eq_of_toNat_eq h1] at hb
  simp at hb

/-- **The line up to the end of the function's number.** -/
theorem lp_fnok {L : List (BitVec 8)} {o m a f : Nat} {P : List UInt8} (hA : ArgOK P a) (hW : Win (bytesU L) o P)
    (hK : Win (bytesU L) (o + P.length) kApp1) (hN : NumAt (L.drop (o + P.length + 6)) m f) (hm : m ≤ (L.drop (o + P.length + 6)).length)
    (h19 : m ≤ 19) :
    ∃ P', FnOK P' a f ∧ Win (bytesU L) o P' ∧ P'.length = P.length + 6 + m := by
  obtain ⟨sA, rfl, hsA⟩ := hA
  refine ⟨kApp0 ++ sA ++ kApp1 ++ bytesU ((L.drop (o + (kApp0 ++ sA).length + 6)).take m), ⟨sA, _, rfl, hsA, hN.text hm h19⟩,
    win_app' (win_app' hW hK rfl) (win_lend hm) (by rw [List.length_append (as := kApp0 ++ sA) (bs := kApp1), show kApp1.length = 6 from rfl]; lia), ?_⟩
  rw [List.length_append (as := kApp0 ++ sA ++ kApp1), List.length_append (as := kApp0 ++ sA) (bs := kApp1), bytesU_take_length hm, show kApp1.length = 6 from rfl]

end ConLecheX86.F2.Prove.F1.PsLines2

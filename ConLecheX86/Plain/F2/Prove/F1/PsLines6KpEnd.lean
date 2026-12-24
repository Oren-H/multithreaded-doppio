import ConLecheX86.Plain.F2.Prove.F1.PsLines6Line
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Read
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmCnt

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)
open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_prefix win_lend win_app' bytesU_take_length nlf_bytesU rd_at_off)
open _root_.ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable {kw : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
  {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}

/-- **The due id stands at a line's end**: the two compares. -/
theorem LpStW.due_at (h : LpStW kw LG room dc x t n j p q g s) (h3 : 3 ≤ n) (h9 : n ≤ 9) {o : Nat} (hrm : o + 64 ≤ x.L.length)
    (h1 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L o = g.ie) (h2 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (o + (n - 1)) = s.regs.r13.toBitVec) :
    Win (bytesU x.L) o (kIe ++ digitsN n p.exprs.size) := by
  obtain ⟨d1, d2, -, hie, -, -, -, hdue, hd9⟩ := h.due
  obtain ⟨hw7, hd1⟩ := kIe_of8 (L := x.L) (o := o) (by omega) (h1.trans hie)
  have hcol : x.L[o + 7 - 1]'(by omega) = 0x3A#8 := win_byte (i := 6) hw7 (by decide) (by omega)
  have hN := (hdue.hit h3 h9 (o := o + 7) (by omega) (by omega) hcol (by rw [show o + 7 + n - 8 = o + (n - 1) by omega]; exact h2)
    (fun hn => by rw [hd1]; exact hd9 hn)).numAtPlain
  have hDl : n ≤ (x.L.drop (o + 7)).length := by rw [List.length_drop]; omega
  rw [← hN.bytes]
  exact win_app' hw7 (win_lend hDl) rfl

/-- The due id's bounds. -/
theorem LpStW.id_lt (h : LpStW kw LG room dc x t n j p q g s) (h4 : 4 ≤ n) : 10 ^ (n - 1) ≤ p.exprs.size ∧ p.exprs.size < 10 ^ n := by
  obtain ⟨d1, d2, -, -, -, -, -, hdue, -⟩ := h.due
  cases hdue with
  | img _ _ h1 h2 _ => exact ⟨h1, h2⟩
  | dead h => omega

/-- **A line shorter than two counts is not the last one.** -/
theorem LpStW.goes_on (h : LpStW kw LG room dc x t n j p q g s) {l : Nat} (hoff : off x.ls (j + 1) = off x.ls j + l) (hl : l < 128) : j + 1 < x.ls.length := by
  have hc1 : 2 ≤ (lpCnt g p.exprs.size).toInt := by rw [lpCnt_toInt h.low.1 h.low.2]; have := h.low.1; omega
  have c1 := h.cnt.bytes (by omega)
  rcases Nat.lt_or_ge (j + 1) x.ls.length with h' | h'
  · exact h'
  · exfalso
    have e : j + 1 = x.ls.length := by have := h.lt; omega
    have := ConLecheX86.Prove.F1.PsLines.off_full x.ls
    rw [← e] at this; omega

/-- **An arrow line read to its end**: con-leche's arrow of the next id over the line before. `P`: the line up to the end of the type's number. -/
theorem pi_whole (h0 : LpStW kPiW LG room dc x t n j p q g s) (h4 : 4 ≤ n) (h9 : n ≤ 9) {P : List UInt8} {bi : BinderInfoRec} {v3 : Nat}
    (hT : TypeOK HdPi P bi (p.exprs.size - 1) v3) (hnl : (10 : UInt8) ∉ P) (hwP : Win (bytesU x.L) (off x.ls j) P)
    (hwD : Win (bytesU x.L) (off x.ls j + P.length) (kIe ++ digitsN n p.exprs.size))
    (hwE : Win (bytesU x.L) (off x.ls j + P.length + 7 + n) (kEnd1 ++ [10])) (hv3 : v3 < p.exprs.size) :
    off x.ls (j + 1) = off x.ls j + (P.length + n + 9) ∧ P.length + n + 9 < 128 ∧ ∃ nm, ∀ s' : MachineData,
      s'.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 → s'.regs.rbx.toBitVec = lpAt x j (P.length + n + 9) →
      s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → Kept s s' → s'.regs.rbp = s.regs.rbp →
      s'.regs.r8 = s.regs.r8 → s'.regs.r9 = s.regs.r9 → s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 → s'.regs.r13 = s.regs.r13 →
      LmLine (.forallE nm bi v3 (p.exprs.size - 1)) LG room dc x t n j p q g v3 s' := by
  have hLA : LinesAt x.ls x.L := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hlo, hhi⟩ := h0.id_lt h4
  have hl := digitsN_length n p.exprs.size
  have h10 : (10 : Nat) ^ n ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) h9
  have hI : NumTx (digitsN n p.exprs.size) p.exprs.size := by
    have hb : bytesU (((digitsN n p.exprs.size).map UInt8.toBitVec).take n) = digitsN n p.exprs.size := by
      rw [List.take_of_length_le (by rw [List.length_map, hl]; exact Nat.le_refl _), bytesU, List.map_map]
      exact List.map_id _
    have h : NumAt ((digitsN n p.exprs.size).map UInt8.toBitVec) n p.exprs.size := ⟨by omega, hb, hhi, Or.inr hlo⟩
    have h' := h.text (by rw [List.length_map, hl]; exact Nat.le_refl _) (by omega)
    rwa [hb] at h'
  have hwF : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ digitsN n p.exprs.size ++ kEnd1) ++ [10]) := by
    have h1 : Win (bytesU x.L) (off x.ls j) (P ++ (kIe ++ digitsN n p.exprs.size)) := win_app' hwP hwD rfl
    have h2 := win_app' h1 hwE (by rw [List.length_append, List.length_append, hl, show kIe.length = 7 from rfl]; omega)
    simpa only [List.append_assoc] using h2
  obtain ⟨⟨nm, hst⟩, hoff, hj, hlen1, -⟩ := piStep (room := room) hLA h0.lt hT hnl hI hwF
  have hPl : P.length ≤ 104 := by
    obtain ⟨P2, sT, ⟨P1, sN, v2, ⟨P0, sB, hP0, rfl, hB⟩, rfl, hN⟩, rfl, hTT⟩ := hT
    have l1 := number_len hB.2.1 (k := 9) (by omega) (by decide)
    have l2 := hN.2.2
    have l3 := number_len hTT.2.1 (k := 9) (by omega) (by decide)
    have hbi : (biText bi).length ≤ 14 := by cases bi <;> decide
    have hP0' : P0.length = 26 + ((biText bi).length + 1) := by
      rw [hP0, List.length_append, List.length_append]; rfl
    simp only [List.length_append, hP0', show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl, show kType.length = 8 from rfl]
    omega
  rw [hl] at hoff
  have hoff' : off x.ls (j + 1) = off x.ls j + (P.length + n + 9) := by omega
  have hs1 := off_succ h0.lt
  refine ⟨hoff', by omega, nm, fun s' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 => ?_⟩
  exact { core := h0.core.same e3 e4 e5 e6 e7 e8, step := hst, len := ⟨h0.lt, by omega, by omega⟩, ty_lt := hv3, rdi := e1
          rbx := by rw [e2]; show x.base + BitVec.ofNat 64 _ = x.base + BitVec.ofNat 64 (off x.ls (j + 1)); rw [hoff']
          r8 := by rw [e9]; exact h0.r8, r9 := by rw [e10]; exact h0.r9, r10 := by rw [e11]; exact h0.r10, r11 := by rw [e12]; exact h0.r11
          top := by rw [e12]; exact h0.top, due := by rw [e13]; exact h0.due, low := h0.low, cnt := h0.cnt }

/-- The places behind the type's number: `rdx` stands 24 bytes before its end. -/
theorem end_adr {a c : Nat} {r r10 : BitVec 64} (h : r + BitVec.ofNat 64 24 = lpAt x j a) (h10 : r10 = BitVec.ofNat 64 n - 8#64) (hc : 32 ≤ n + c) :
    r + r10 + BitVec.ofNat 64 c = lpAt x j (a + (n + c - 32)) := by
  have e : BitVec.ofNat 64 n - 8#64 + BitVec.ofNat 64 c = BitVec.ofNat 64 24 + BitVec.ofNat 64 (n + c - 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [BitVec.add_assoc, h10, e, ← BitVec.add_assoc, h]
  simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]

end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

import ConLecheX86.Plain.F2.Prove.F1.PsLines6Line
import ConLecheX86.Plain.F2.Prove.F1.PsLines2LamEnd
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
open ConLecheX86.Prove.F1.PsLines (off Win lamPre lamPre_length_ie off_succ off_full win_line win_app' lamLine_eq_lb)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

section
variable {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {n j : Nat}
  {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}

/-- **A lambda line read to its end.** `rbx` goes on to the next line, `rdi` holds the type. -/
theorem LpStW.lam_line (h : LpStW kLamW LG room dc x t n j p q g s) {P : List UInt8} {bi : BinderInfoRec} {v3 : Nat}
    (hT : TypeOK (HdLam p) P bi (p.exprs.size - 1) v3) (hW : Win (bytesU x.L) (off x.ls j) P) (hnl : (10 : UInt8) ∉ P) (hv3 : v3 < p.exprs.size)
    (hE : Win (bytesU x.L) (off x.ls j + P.length) (kEnd2 ++ [10])) {s' : MachineData} (hdi : s'.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64)
    (hbx : s'.regs.rbx.toBitVec = lpAt x j (P.length + 3)) (hrsp : s'.regs.rsp = s.regs.rsp := by rfl)
    (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl) (hdf : s'.df = s.df := by rfl)
    (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl) (h8 : s'.regs.r8 = s.regs.r8 := by rfl)
    (h9 : s'.regs.r9 = s.regs.r9 := by rfl) (h10 : s'.regs.r10 = s.regs.r10 := by rfl) (h11 : s'.regs.r11 = s.regs.r11 := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) :
    (∃ nm, LmLine (.lam nm bi v3 (p.exprs.size - 1)) LG room dc x t n j p q g v3 s') ∧
      off x.ls (j + 1) = off x.ls j + (P.length + 3) ∧ j + 1 < x.ls.length := by
  have hLA : LinesAt x.ls x.L := h.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hio := h.core.2.2.2.2.2.2.2.2.2.1.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hwL : Win (bytesU x.L) (off x.ls j) ((P ++ kEnd2) ++ [10]) := by rw [List.append_assoc]; exact win_app' hW hE rfl
  have hnL : (10 : UInt8) ∉ P ++ kEnd2 := by simp only [List.mem_append, not_or]; exact ⟨hnl, by decide⟩
  have hline := win_line hLA h.lt hnL hwL
  have hoff : off x.ls (j + 1) = off x.ls j + (P.length + 3) := by
    rw [off_succ h.lt, hline, List.length_append, show kEnd2.length = 2 from rfl]; omega
  have hgo : (x.ls[j]'h.lt).length + 1 < 128 → j + 1 < x.ls.length := fun hl => by
    have e := lpCnt_toInt (N := p.exprs.size) h.low.1 h.low.2
    have hc : 2 ≤ (lpCnt g p.exprs.size).toInt := by rw [e]; have := h.low.1; omega
    have c1 := h.cnt.bytes (by omega)
    have hlen1 := off_succ h.lt
    rcases Nat.lt_or_ge (j + 1) x.ls.length with h' | h'
    · exact h'
    · exfalso
      have e : j + 1 = x.ls.length := by have := h.lt; omega
      have := off_full x.ls
      rw [← e] at this
      omega
  obtain ⟨P2, sT, ⟨P1, sN, v2, ⟨P0, sB, ⟨sI, rfl, hI⟩, rfl, hB⟩, rfl, hN⟩, rfl, hTT⟩ := hT
  have hst : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.lam v2 bi v3 (p.exprs.size - 1)) := by
    intro hj
    rw [hline, ← lamLine_eq_lb]
    exact ConLecheX86.F2.Prove.F1.PsLines.lineStep_expr (lamLine_record hI.2.1 hB.2.1 hN.2.1 hTT.2.1 bi)
  have hlen : 12 ≤ (x.ls[j]'h.lt).length + 1 ∧ (x.ls[j]'h.lt).length + 1 < 128 := by
    have h1 := number_len hI.2.1 (k := 10) (by omega) (by decide)
    have h2 := number_len hB.2.1 (k := 10) (by omega) (by decide)
    have h3 := hN.2.2
    have h4 := number_len hTT.2.1 (k := 10) (by omega) (by decide)
    have hbi : 7 ≤ (biText bi).length ∧ (biText bi).length ≤ 14 := by cases bi <;> decide
    rw [hline]
    simp only [List.length_append, lamPre_length_ie, show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl,
      show kType.length = 8 from rfl, show kEnd2.length = 2 from rfl]
    omega
  exact ⟨⟨v2, {
    core := h.core.same hrsp h14 h15 hdf hk hbp
    step := hst
    len := ⟨h.lt, hlen.1, Nat.le_of_lt hlen.2⟩
    ty_lt := hv3
    rdi := hdi
    rbx := by rw [hbx]; unfold lpAt; rw [hoff]; rfl
    r8 := by rw [h8]; exact h.r8
    r9 := by rw [h9]; exact h.r9
    r10 := by rw [h10]; exact h.r10
    r11 := by rw [h11]; exact h.r11
    top := by rw [h11]; exact h.top
    due := by rw [h13]; exact h.due
    low := h.low
    cnt := h.cnt }⟩, hoff, hgo hlen.2⟩

end

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

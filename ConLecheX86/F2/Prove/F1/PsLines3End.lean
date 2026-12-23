import ConLecheX86.F2.Prove.F1.PsLines3Ie
import ConLecheX86.F2.Prove.F1.PsLines2AppMk
import ConLecheX86.F2.Prove.F1.PsLines2AppStep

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
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length lf_not_mem_digitsN intText_digitsN)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The `n` digits of the due id are a number text. -/
theorem digitsN_tx {n v : Nat} (h1 : 1 ≤ n) (h9 : n ≤ 9) (hlo : 10 ^ (n - 1) ≤ v) (hhi : v < 10 ^ n) : NumTx (digitsN n v) v := by
  have hl := digitsN_length n v
  have hb : bytesU (((digitsN n v).map UInt8.toBitVec).take n) = digitsN n v := by
    rw [List.take_of_length_le (by rw [List.length_map, hl]; exact Nat.le_refl _), bytesU, List.map_map]
    exact List.map_id _
  have h : NumAt ((digitsN n v).map UInt8.toBitVec) n v := ⟨h1, hb, hhi, Or.inr hlo⟩
  have h' := h.text (by rw [List.length_map, hl]; exact Nat.le_refl _) (by omega)
  rwa [hb] at h'

set_option maxHeartbeats 4000000 in
/-- **The line's end.** -/
theorem x_end {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    {T : MachineState → Prop}
    (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (c0 : Nat) (P : List UInt8) (a f : Nat)
    (hmk : AppMkH LG room dc x (LpInv t.regs.r14.toBitVec ∗ R) ra t j p q T) :
    (xcuts LG room dc x R ra t n).Region (fun st => Runs st.pc st.data T) (.fin j p q g c0 P a f) := by
  xenter hk
  obtain ⟨h0, ⟨hFn, hwP, hav, hfv, hsi, hdi, hdx⟩, hwD⟩ := hpre
  obtain ⟨-, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, hLA, hrL, -, -, -, -⟩ := h0.core
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have h9 := h0.r9
  rw [← hsz] at h9
  have h10 := h0.r10n (by omega) (by omega)
  have hln := h0.ln (by omega) (by omega) hwP hFn.nlf
  obtain ⟨d1, d2, -, -, -, -, -, hdue, -⟩ := h0.due
  have hlow : 10 ^ (n - 1) ≤ p.exprs.size ∧ p.exprs.size < 10 ^ n := by
    cases hdue with
    | img _ _ h1 h2 _ => exact ⟨h1, h2⟩
    | dead h => omega
  have hI := digitsN_tx (n := n) (v := p.exprs.size) (by omega) (by omega) hlow.1 hlow.2
  have hl := digitsN_length n p.exprs.size
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt hFn.nlf hwP) (show 64 ≤ 64 by omega)
  have hA : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 29#64 = lpAt x j (P.length + (n + 29 - 22)) := ie_adr (c := 29) hdx h10 (by omega) (by omega)
  have hB : s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = lpAt x j (P.length + (n + 31 - 22)) := ie_adr (c := 31) hdx h10 (by omega) (by omega)
  have rA := rd_at (Q := LoopMem dc x (LpCells t.regs.r14.toBitVec n ∗ R) ra t (qNe q c0) g s.regs.rsp.toBitVec)
    (off x.ls j + (P.length + (n + 29 - 22))) .W16 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hA
  have kA := rd_at_off (n := 2) hrL (o := off x.ls j + (P.length + (n + 29 - 22))) (by omega) hLA.2.2.2 hA
  xstep 2
  clear rA kA
  xstep 1
  ·
    xcut (.out j p q g c0 P a f)
    · exact ⟨h0.same, hFn, hwP, hav, hfv, hsi, hdi, hdx⟩
    · exact hm
    · exact Nat.add_lt_add_left (by decide) _
  rename_i h3
  have hwI : Win (bytesU x.L) (off x.ls j) (P ++ kIe ++ digitsN n p.exprs.size) := by
    rw [List.append_assoc]; exact win_app' hwP hwD rfl
  have hPl : (P ++ kIe ++ digitsN n p.exprs.size).length = P.length + (n + 29 - 22) := by
    rw [List.length_append, List.length_append, hl, show kIe.length = 7 from rfl]; omega
  have hw2 : Win (bytesU x.L) (off x.ls j + (P ++ kIe ++ digitsN n p.exprs.size).length) (kEnd1 ++ [10]) := by
    rw [hPl]; exact win_cmp (w := .W16) (n := 2) (by omega) rfl rfl h3 (by decide)
  have hwE : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ digitsN n p.exprs.size ++ kEnd1) ++ [10]) := by
    rw [List.append_assoc (P ++ kIe ++ digitsN n p.exprs.size)]; exact win_app' hwI hw2 rfl
  obtain ⟨hst, hoffn, hl12, hl192, -⟩ := appStep (room := room) hLA h0.lt hFn hFn.nlf (by omega) (by omega) hI hwE
  simp only [LoopMem, PCells, IdCells, toW]
  rw [← h14, ← h15]
  xrun hk stops ["ps_lines__app_mk"]
  refine exit_end fun m hm => hmk g a f _ (h0.core.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) h0.lt hst ⟨hl12, hl192⟩ hav hfv hsi hdi ?_ hln.regs.2.2.2.mid
    h0.cnt0 (lp_mem h6 h8 (by simp only [LoopMem, PCells, IdCells, toW]; rw [← h14, ← h15]; rw [h9] at hm; xsep hm))
  show s.regs.rdx.toBitVec + s.regs.r10.toBitVec * 2#64 + 31#64 = _
  rw [hB, lpAt, hoffn, hl]
  congr 2; omega

end ConLecheX86.F2.Prove.F1.PsLines2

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
open ConLecheX86.Prove.F1.Swar (Ord scanMark scanMark_first scanMark_zero ord_first)
open ConLeche.Json (NumberText)
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem nr_pre_ns {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T)
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI sP : List UInt8) (P : Nat) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.pre none g r10 J sI sP P) := by
  xenter hk
  obtain ⟨hI, -, wK, hsP, hP, hdx, h8⟩ := hpre
  have hj := hI.2.1
  have hLA := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64
      (wordOfBytes .W64 ((x.L.drop (off x.ls j + J)).take Width.W64.bytes)) :=
    rd_at (off x.ls j + J) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx
  have k0 : RdOK s.regs.rdx.toBitVec 8 := RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  xrun hk stops ["ps_plain__gen", "ps_plain__ns_scan"]
  · exact exit_end fun m hm => hgen g _ (NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj hm
  · rename_i c1
    have w1 : Win (bytesU x.L) (off x.ls j + J) kStrStr := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl c1 (by decide)
    have g1 := wK.add w1 (by decide)
    xcut (.scan g r10 (J + 8) sI sP P 0)
    · exact ⟨NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, g1, hsP, hP, h8, adr hdx 8, adr hdx 8,
        ConLecheX86.Prove.F1.PsStr.fastOk_zero _, ⟨hj, g1.le hLA hj⟩, by simp⟩
    · exact hm
    · show 1 + (x.L.length - 0) < 2 ^ 64 + 1
      omega

set_option maxHeartbeats 4000000 in
theorem nr_scan {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI sP : List UInt8) (P m0 : Nat) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.scan g r10 J sI sP P m0) := by
  xenter hk
  obtain ⟨hI, wK, hsP, hP, h8, hdi, hdx, hfast, ⟨hj0, hle⟩, hnl⟩ := hpre
  have hj := hI.2.1
  have hLA := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  have hroom := in_bytes hLA hj hle (Nat.le_refl 64)
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64
      (wordOfBytes .W64 ((x.L.drop (off x.ls j + (J + m0))).take Width.W64.bytes)) :=
    rd_at (off x.ls j + (J + m0)) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx
  have k0 : RdOK s.regs.rdx.toBitVec 8 := RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  xrun hk stops ["ps_plain__gen", "ps_plain__ns_stop"]
  all_goals rename_i c1
  all_goals
    rw [← scanMark] at c1
    try rw [← scanMark]
  all_goals
    have hbl : ((x.L.drop (off x.ls j + (J + m0))).take 8).length = 8 := by simp; omega
    have hbi : ∀ i (hi : i < 8), ((x.L.drop (off x.ls j + (J + m0))).take 8)[i]'(by omega) =
        (x.L.drop (off x.ls j + J))[m0 + i]'(by simp; omega) := by
      intro i hi
      rw [List.getElem_take, List.getElem_drop, List.getElem_drop]
      congr 1; omega
  ·
    have hex := (ord_first hbl).resolve_left (fun hall => by
      have hz := scanMark_zero hbl (by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        exact hall i (by omega))
      rw [hz] at c1
      exact absurd c1 (by decide))
    obtain ⟨n, hn, ho, hs⟩ := hex
    obtain ⟨B, hB⟩ := scanMark_first hbl hn ho hs
    have hlen2 : m0 + n ≤ (x.L.drop (off x.ls j + J)).length := by simp; omega
    have ho' : ∀ i (hi : i < n), Ord ((x.L.drop (off x.ls j + J))[m0 + i]'(by omega)).toNat := by
      intro i hi; rw [← hbi i (by omega)]; exact ho i hi
    have hf2 := fast_ord hfast n hlen2 ho'
    have hnl2 := nolf_ord hnl hlen2 ho'
    obtain ⟨sS, y, g1, -, -, -, -⟩ := wK.fast hf2 (by omega) hnl2
    xcut (.strEnd g r10 J sI sP P m0 n)
    · exact ⟨NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, wK, hsP, hP, h8, hdi, hdx, hf2,
        ⟨hj, g1.le hLA hj⟩, hnl2, hn, B, hB⟩
    · exact hm
    · show 1 < 1 + (x.L.length - m0)
      omega
  ·
    have ho := (ord_first hbl).resolve_right (fun hex => by
      obtain ⟨n, hn, ho, hs⟩ := hex
      obtain ⟨B, hB⟩ := scanMark_first hbl hn ho hs
      rw [c1] at hB
      have := Nat.two_pow_pos (8 * n)
      have h2 : 0 < 2 ^ (8 * n) * (128 + 256 * B) := Nat.mul_pos this (by omega)
      rw [← hB] at h2
      exact absurd h2 (by decide))
    have hlen2 : m0 + 8 ≤ (x.L.drop (off x.ls j + J)).length := by simp; omega
    have ho' : ∀ i (hi : i < 8), Ord ((x.L.drop (off x.ls j + J))[m0 + i]'(by omega)).toNat := by
      intro i hi; rw [← hbi i hi]; exact ho i hi
    have hf2 := fast_ord hfast 8 hlen2 ho'
    have hnl2 := nolf_ord hnl hlen2 ho'
    obtain ⟨sS, y, g1, -, -, -, -⟩ := wK.fast hf2 (by omega) hnl2
    xcut (.scan g r10 J sI sP P (m0 + 8))
    · refine ⟨NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, wK, hsP, hP, h8, hdi, ?_, hf2,
        ⟨hj, g1.le hLA hj⟩, hnl2⟩
      show s.regs.rdx.toBitVec + 8#64 = _
      rw [adr hdx 8]; congr 2
    · exact hm
    · show 1 + (x.L.length - (m0 + 8)) < 1 + (x.L.length - m0)
      omega

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

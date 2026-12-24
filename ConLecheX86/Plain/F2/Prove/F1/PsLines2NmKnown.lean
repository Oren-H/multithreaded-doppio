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

set_option maxHeartbeats 4000000 in
theorem nr_known {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T)
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.known g r10 J sI) := by
  xenter hk
  obtain ⟨hI, wK, hdx⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, hsI, hN, h10, hcn⟩ := hI
  have h14 := hL.1.2.2.1
  have hacc := hL.1.2.2.2.2.2.2.2.2.2.2.1
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  obtain ⟨n, hn2, hn8, hr10, hlast⟩ := hN.last
  have hJle := wK.le hLA hj
  have hat : ∀ o : Nat, s.regs.rdx.toBitVec + BitVec.ofNat 64 o = x.base + BitVec.ofNat 64 (off x.ls j + (J + o)) := fun o => by
    rw [← Nat.add_assoc]; exact adr hdx o
  have hin : ∀ o n : Nat, o + n ≤ 64 → off x.ls j + (J + o) + n ≤ x.L.length := fun o n h => by omega
  have rd : ∀ (o : Nat) (w : Width) (addr : BitVec 64), o + w.bytes ≤ 64 → addr = x.base + BitVec.ofNat 64 (off x.ls j + (J + o)) →
      X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) addr w
        (wordOfBytes w ((x.L.drop (off x.ls j + (J + o))).take w.bytes)) := fun o w addr h ha =>
    rd_at (off x.ls j + (J + o)) w (by simp only [LoopMem]; xent) (hin o _ h) ha
  have rk : ∀ (o n : Nat) (addr : BitVec 64), o + n ≤ 64 → addr = x.base + BitVec.ofNat 64 (off x.ls j + (J + o)) →
      RdOK addr n := fun o n addr h ha => RdOK.within hrL (by rw [ha, off_toNat (by omega)]; omega)
  have r0 := rd 0 .W64 s.regs.rdx.toBitVec (by decide) (by rw [hdx]; rfl)
  have k0 := rk 0 8 s.regs.rdx.toBitVec (by decide) (by rw [hdx]; rfl)
  have r6 := rd 6 .W64 (s.regs.rdx.toBitVec + 6#64) (by decide) (hat 6)
  have k6 := rk 6 8 (s.regs.rdx.toBitVec + 6#64) (by decide) (hat 6)
  have hA : s.regs.rdx.toBitVec + 14#64 + s.regs.r10.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (J + (14 + n - 8))) := by
    rw [h10, hr10, adr_win (o := off x.ls j + (J + 14)) (a := x.base) (hat 14) (by omega) hn8 (by omega)]
    congr 2; omega
  have rw' := rd (14 + n - 8) .W64 _ (by simp only [Width.bytes]; omega) hA
  have kw := rk (14 + n - 8) 8 _ (by omega) hA
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have t1 : RdOK (s.regs.r14.toBitVec + 2424856#64) 4 := rdTab_rd hwT 2424856 4 (by decide) (by decide)
  have t3 : RdOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_rd hwT 2424840 8 (by decide) (by decide)
  clear hwT rd rk
  simp only [LoopMem, RdCells] at r0 r6 rw' ⊢
  rw [← h14] at r0 r6 rw' ⊢
  xrun hk stops ["ps_plain__gen", "ps_plain__ns_tab", "ps_plain__ns_pre"]
  ·
    xcut (.num g r10 J sI)
    · exact ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, wK, hdx, rfl⟩
    · simp only [LoopMem, RdCells]; rw [← h14]; exact hm
  · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
      (by simp only [LoopMem, RdCells]; rw [← h14]; exact hm)
  ·
    rename_i c1 c2 _
    have wP : Win (bytesU x.L) (off x.ls j + J) kStrPre := win_two (m := 14) kStrPre rfl (by decide) (by decide) (by omega) c1 c2 (by decide) (by decide)
    have g1 := wK.add wP (by decide)
    xcut (.tab none g r10 (J + 14) sI)
    · exact ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, trivial, g1, hat 14⟩
    · simp only [LoopMem, RdCells]; rw [← h14]; exact hm
  ·
    rename_i c1 c2 c3
    have wP : Win (bytesU x.L) (off x.ls j + J) kStrPre := win_two (m := 14) kStrPre rfl (by decide) (by decide) (by omega) c1 c2 (by decide) (by decide)
    have g1 := wK.add wP (by decide)
    have hc : x.L[off x.ls j + J + 14 - 1]'(by omega) = 0x3A#8 := win_byte (i := 13) wP (by decide) (by omega)
    have hz : x.L[off x.ls j + J + 14 - 6]'(by omega) ≠ 0#8 := by
      have := win_byte (i := 8) wP (by decide) (by omega)
      rw [show x.L[off x.ls j + J + 14 - 6]'(by omega) = x.L[off x.ls j + J + 8]'(by omega) by congr 1, this]; decide
    obtain ⟨hM, hhit, hpn⟩ := hlast (off x.ls j + J + 14) (by omega) (by omega) hc hz (by
      rw [show off x.ls j + J + 14 + n - 8 = off x.ls j + (J + (14 + n - 8)) by omega]; exact c3)
    obtain ⟨sP, g2, g3, g4⟩ := Pre.num (J := J + 14) g1 (n := n) (v := p.names.size - 1) (by
      rw [← Nat.add_assoc]; exact hhit.numAtPlain) (by omega)
    xcut (.pre none g r10 (J + 14 + n) sI sP (p.names.size - 1))
    · refine ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, trivial, g2, g4, by omega, ?_, ?_⟩
      · show s.regs.rdx.toBitVec + 14#64 + s.regs.r10.toBitVec + 8#64 = _
        rw [hA]
        refine (adr rfl 8).trans ?_
        congr 2; omega
      · show BitVec.setWidth 64 g.pnam = _
        rw [hpn]
    · simp only [LoopMem, RdCells]; rw [← h14]; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

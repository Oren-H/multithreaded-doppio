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
theorem nr_num {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T)
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.num g r10 J sI) := by
  obtain ⟨k', hk'⟩ := nn_i_at hk
  xenter hk
  obtain ⟨hI, wK, hdx, hax⟩ := hpre
  have hj := hI.2.1
  have hLA := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  have r8 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + 8#64) .W32
      (wordOfBytes .W32 ((x.L.drop (off x.ls j + J + 8)).take Width.W32.bytes)) :=
    rd_at (off x.ls j + J + 8) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (adr hdx 8)
  have k8 : RdOK (s.regs.rdx.toBitVec + 8#64) 4 := RdOK.within hrL (by rw [adr hdx 8, off_toNat (by omega)]; omega)
  xstep 4
  · exact exit_end fun m hm => hgen g _ (NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj hm
  · rename_i c1
    xstep 2
    · exact exit_end fun m hm => hgen g _ (NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj hm
    · rename_i c2
      rw [hax] at c1
      have w1 : Win (bytesU x.L) (off x.ls j + J) (kNumI.take 8) := win_cmp (w := .W64) (n := 8) (by omega) rfl rfl c1 (by decide)
      have w2 : Win (bytesU x.L) (off x.ls j + J + 8) (kNumI.drop 8) := win_cmp (w := .W32) (n := 4) (by omega) rfl rfl c2 (by decide)
      have g1 : Pre x j (J + 12) (kIn ++ sI ++ kNumI) := wK.add (win_join kNumI 8 (by decide) w1 w2) (by decide)
      have h6 := g1.le hLA hj
      have hb := in_bytes hLA hj h6 (show 8 ≤ 64 by omega)
      have hinv : LineInv (fldA x j (J + 12)).L := lineInv_in hLA hj h6
      have hrA : X86WP.RdOK (fldA x j (J + 12)).p (fldA x j (J + 12)).L.length := rd_sub hrL (by omega) hLlt
      have hdi : s.regs.rdx.toBitVec + 12#64 = (fldA x j (J + 12)).p := (adr hdx 12).trans (by rw [Nat.add_assoc]; rfl)
      have H : ReadH (.of "nn_i") (fldA x j (J + 12)) (fun s => NmIn LG room dc x t j p q g r10 sI s) (LoopMem dc x R ra t q g)
          ((ncuts LG room dc x R ra t j p q g0).Tgt (fun st => Runs st.pc st.data T) (2 ^ 64 + 6)) :=
        { fr := fun s s' h hf => h.fr hf
          rd := fun r i w addr hi ha => rd_fld r i w hi ha
          ret := fun s h hN hm => runs_cut (C := ncuts LG room dc x R ra t j p q g0) (NCut.ival g r10 (J + 12) sI) rfl
            ⟨h, g1, hN⟩ hm (by show 2 ^ 64 + 5 < 2 ^ 64 + 6; decide)
          gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1 hj hm)) }
      have hC := read_runs (.of "nn_i") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
      xstep 1
      refine read_head (rest := []) (.of "nn_i") (fldA x j (J + 12)) H hC
        (NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl) hdi hinv hrA ?_
      intro s' hf hB hN
      xrun hk stops ["ps_plain__gen"]
      xcut (.ival g r10 (J + 12) sI)
      · exact ⟨hB, g1, hN⟩
      · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
        rw [hf.2.1]; exact hm

set_option maxHeartbeats 4000000 in
theorem nr_ival {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T)
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.ival g r10 J sI) := by
  xenter hk
  obtain ⟨hI, wK0, hN0⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, hsI, hN, h10, hcn⟩ := hI
  have h14 := hL.1.2.2.1
  have hacc := hL.1.2.2.2.2.2.2.2.2.2.2.1
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  obtain ⟨n1, K, sK, wK, -, hsK, -, hK19, hax, hdx⟩ := wK0.nat hLA hj hN0
  generalize J + n1 = J at wK hdx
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
  have r0 := rd 0 .W32 s.regs.rdx.toBitVec (by decide) (by rw [hdx]; rfl)
  have k0 := rk 0 4 s.regs.rdx.toBitVec (by decide) (by rw [hdx]; rfl)
  have r6 := rd 3 .W32 (s.regs.rdx.toBitVec + 3#64) (by decide) (hat 3)
  have k6 := rk 3 4 (s.regs.rdx.toBitVec + 3#64) (by decide) (hat 3)
  have hA : s.regs.rdx.toBitVec + 7#64 + s.regs.r10.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (J + (7 + n - 8))) := by
    rw [h10, hr10, adr_win (o := off x.ls j + (J + 7)) (a := x.base) (hat 7) (by omega) hn8 (by omega)]
    congr 2; omega
  have rw' := rd (7 + n - 8) .W64 _ (by simp only [Width.bytes]; omega) hA
  have kw := rk (7 + n - 8) 8 _ (by omega) hA
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have t1 : RdOK (s.regs.r14.toBitVec + 2424856#64) 4 := rdTab_rd hwT 2424856 4 (by decide) (by decide)
  have t3 : RdOK (s.regs.r14.toBitVec + 2424840#64) 8 := rdTab_rd hwT 2424840 8 (by decide) (by decide)
  clear hwT rd rk
  simp only [LoopMem, RdCells] at r0 r6 rw' ⊢
  rw [← h14] at r0 r6 rw' ⊢
  xrun hk stops ["ps_plain__gen", "ps_plain__nn_tab", "ps_plain__nn_pre"]
  · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
      (by simp only [LoopMem, RdCells]; rw [← h14]; exact hm)
  · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
      (by simp only [LoopMem, RdCells]; rw [← h14]; exact hm)
  ·
    rename_i c1 c2 _
    have wP : Win (bytesU x.L) (off x.ls j + J) kPre := win_two32 (m := 7) kPre rfl (by decide) (by decide) (by omega) c1 c2 (by decide) (by decide)
    have g1 := wK.add wP (by decide)
    xcut (.tab (some (sK, K)) g r10 (J + 7) sI)
    · exact ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, ⟨hsK, hK19, hax⟩, g1, hat 7⟩
    · simp only [LoopMem, RdCells]; rw [← h14]; exact hm
  ·
    rename_i c1 c2 c3
    have wP : Win (bytesU x.L) (off x.ls j + J) kPre := win_two32 (m := 7) kPre rfl (by decide) (by decide) (by omega) c1 c2 (by decide) (by decide)
    have g1 := wK.add wP (by decide)
    have hc : x.L[off x.ls j + J + 7 - 1]'(by omega) = 0x3A#8 := win_byte (i := 6) wP (by decide) (by omega)
    have hz : x.L[off x.ls j + J + 7 - 6]'(by omega) ≠ 0#8 := by
      have := win_byte (i := 1) wP (by decide) (by omega)
      rw [show x.L[off x.ls j + J + 7 - 6]'(by omega) = x.L[off x.ls j + J + 1]'(by omega) by congr 1, this]; decide
    obtain ⟨hM, hhit, hpn⟩ := hlast (off x.ls j + J + 7) (by omega) (by omega) hc hz (by
      rw [show off x.ls j + J + 7 + n - 8 = off x.ls j + (J + (7 + n - 8)) by omega]; exact c3)
    obtain ⟨sP, g2, g3, g4⟩ := Pre.num (J := J + 7) g1 (n := n) (v := p.names.size - 1) (by
      rw [← Nat.add_assoc]; exact hhit.numAtPlain) (by omega)
    xcut (.pre (some (sK, K)) g r10 (J + 7 + n) sI sP (p.names.size - 1))
    · refine ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, ⟨hsK, hK19, hax⟩, g2, g4, by omega, ?_, ?_⟩
      · show s.regs.rdx.toBitVec + 7#64 + s.regs.r10.toBitVec + 8#64 = _
        rw [hA]
        refine (adr rfl 8).trans ?_
        congr 2; omega
      · show BitVec.setWidth 64 g.pnam = _
        rw [hpn]
    · simp only [LoopMem, RdCells]; rw [← h14]; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

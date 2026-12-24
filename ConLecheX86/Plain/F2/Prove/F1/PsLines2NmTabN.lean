import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmId
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmTables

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
theorem nr_tab_nn {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8) (z : List UInt8 × Nat) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.tab (some z) g r10 J sI) := by
  xenter hk
  obtain ⟨hI, hK, wK, hdi⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, hsI, hN, h10, hcn⟩ := hI
  have h14 := hL.1.2.2.1
  have hacc := hL.1.2.2.2.2.2.2.2.2.2.2.1
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  have hdi' : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) := hdi
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdi.toBitVec .W64
      (win x.L (off x.ls j + J)) := rd_at (off x.ls j + J) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdi'
  have k0 : RdOK s.regs.rdi.toBitVec 8 := RdOK.within hrL (by rw [hdi', off_toNat (by omega)]; omega)
  obtain ⟨hnam, hlim⟩ : Tab (NumGood p.names.size (nmAt q.ids)) 10 g.km g.vm ∧ (g.lim = 0#64 ∨ g.lim = 8#64) := by
    have := hst; unfold gNorm at this; split at this <;> exact ⟨this.nam, this.lim⟩
  have hlk : g.km.length = 1024 := hnam.lk
  have hlv : g.vm.length = 2048 := hnam.lv
  have hsl := slot_lt (k := 10) (by decide) (win x.L (off x.ls j + J))
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  generalize hw : win x.L (off x.ls j + J) = w at r0 hsl ⊢
  have hI1 : ((11400714819323198485#64 * w) >>> 54).toNat = slot 10 w := slot10_toNat w
  have a1 : RdOK (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2162688#64) 8 := by
    rw [tab_adr hI1 8 2162688 (by omega) (by decide)]; exact rdTab_rd hwT _ 8 (by omega) (by omega)
  have a2 : RdOK (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2195460#64) 4 := by
    rw [tab_adr hI1 8 2195460 (by omega) (by decide)]; exact rdTab_rd hwT _ 4 (by omega) (by omega)
  have a3 : RdOK (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2195456#64) 4 := by
    rw [tab_adr hI1 8 2195456 (by omega) (by decide)]; exact rdTab_rd hwT _ 4 (by omega) (by omega)
  have b1 : PLift (X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2162688#64) .W64 (g.km.getD (slot 10 w) 0#64)) := ⟨
    rd64_place (a := t.regs.r14.toBitVec + 2162688#64) (by simp only [LoopMem, RdCells]; xent)
      (by rw [← h14]; exact tab_place hI1 8 2162688 2162688 _ (by omega) (by decide) (by omega)) (by omega)⟩
  have b2 : PLift (X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2195460#64) .W32 (g.vm.getD (2 * slot 10 w + 1) 0#32)) := ⟨
    rd32_place (a := t.regs.r14.toBitVec + 2195456#64) (by simp only [LoopMem, RdCells]; xent)
      (by rw [← h14]; exact tab_place hI1 8 2195460 2195456 _ (by omega) (by decide) (by omega)) (by omega) (by omega)⟩
  have b3 : PLift (X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec))
      (s.regs.r14.toBitVec + (11400714819323198485#64 * w) >>> 54 * 8#64 + 2195456#64) .W32 (g.vm.getD (2 * slot 10 w) 0#32)) := ⟨
    rd32_place (a := t.regs.r14.toBitVec + 2195456#64) (by simp only [LoopMem, RdCells]; xent)
      (by rw [← h14]; exact tab_place hI1 8 2195456 2195456 _ (by omega) (by decide) (by omega)) (by omega) (by omega)⟩
  clear hwT
  simp only [LoopMem] at r0 b1 b2 b3 ⊢
  xstep 5
  have b1' := b1.down
  xstep 2
  ·
    clear b1 b1' b2 b3
    xcut (.miss (some z) g r10 J sI)
    · refine ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, hK, wK, hdi, ?_⟩
      show (11400714819323198485#64 * w) >>> 54 = _
      rw [hw]
      apply BitVec.eq_of_toNat_eq
      rw [hI1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · exact hm
  · clear b1 b1'
    have b2' := b2.down
    xstep 1
    clear b2 b2'
    have b3' := b3.down
    xrun hk stops ["ps_plain__nn_pre"]
    rename_i hkey
    have hlk' : slot 10 w < g.km.length := by omega
    have hgood := hnam.look (t := w) (v := g.vm.getD (2 * slot 10 w) 0#32) (n := g.vm.getD (2 * slot 10 w + 1) 0#32)
      (by rw [List.getElem?_eq_getElem hlk']; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlk'] at hkey
          exact congrArg some hkey.symm)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
    rw [← hw] at hgood
    obtain ⟨d, i, hd, hn, hnum, hi, hv⟩ := hgood.at (by omega)
    obtain ⟨sP, g2, g3, g4⟩ := wK.num hnum (by omega)
    xcut (.pre (some z) g r10 (J + d) sI sP i)
    · refine ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, hK, g2, g4, hi, ?_, ?_⟩
      · show s.regs.rdi.toBitVec + BitVec.setWidth 64 (g.vm.getD (2 * slot 10 w + 1) 0#32) = _
        rw [hw] at hn
        rw [hn, hdi', show BitVec.setWidth 64 (BitVec.ofNat 32 d) = BitVec.ofNat 64 d by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega, BitVec.add_assoc,
          BitVec.ofNat_add_ofNat, Nat.add_assoc]
      · show BitVec.setWidth 64 (g.vm.getD (2 * slot 10 w) 0#32) = _
        rw [hw] at hv
        rw [hv]
    · exact hm

/-- What `miss` hands to the reader of the number. -/
abbrev TabB_nn (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8) (z : List UInt8 × Nat)
    (s : MachineData) : Prop :=
  NmIn LG room dc x t j p q g r10 sI s ∧ KdOK s (some z) ∧ s.regs.rdi.toBitVec = (fldA x j J).p ∧
    s.regs.r9.toBitVec = BitVec.ofNat 64 (slot 10 (win x.L (off x.ls j + J)))

set_option maxHeartbeats 4000000 in
theorem nr_miss_nn {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T)
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8) (z : List UInt8 × Nat) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.miss (some z) g r10 J sI) := by
  obtain ⟨k', hk'⟩ := nn_rd_at hk
  xenter hk
  obtain ⟨hI, hK, wK, hdi, h9⟩ := hpre
  have hj := hI.2.1
  have hLA := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hI.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLlt := hLA.2.2.2
  have h6 := wK.le hLA hj
  have hb := in_bytes hLA hj h6 (show 8 ≤ 64 by omega)
  have hinv : LineInv (fldA x j J).L := lineInv_in hLA hj h6
  have hrA : X86WP.RdOK (fldA x j J).p (fldA x j J).L.length := rd_sub hrL (by omega) hLlt
  have H : ReadH (.of "nn_rd") (fldA x j J) (TabB_nn LG room dc x t j p q g r10 J sI z)
      (LoopMem dc x R ra t q g)
      ((ncuts LG room dc x R ra t j p q g0).Tgt (fun st => Runs st.pc st.data T) (2 ^ 64 + 3)) :=
    { fr := fun s s' h hf => ⟨h.1.fr hf, KdOK.fr h.2.1 hf.2.2.2.1, by rw [hf.2.2.2.2.1]; exact h.2.2.1, by rw [hf.2.2.2.2.2.2.1]; exact h.2.2.2⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := ncuts LG room dc x R ra t j p q g0) (NCut.pval (some z) g r10 J sI) rfl
        ⟨h.1, h.2.1, wK, h.2.2.1, h.2.2.2, hN⟩ hm (by show 2 ^ 64 + 2 < 2 ^ 64 + 3; decide)
      gen := fun s h hm => Runs.done (Or.inl (hgen g s h.1.1 hj hm)) }
  have hC := read_runs (.of "nn_rd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  xstep 1
  refine read_head (rest := []) (.of "nn_rd") (fldA x j J) H hC ⟨NmIn.same hI rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, hK, hdi, h9⟩
    hdi hinv hrA ?_
  intro s' hf hB hN
  xrun hk stops ["ps_plain__gen", "ps_plain__nn_rd_val"]
  xcut (.pval (some z) g r10 J sI)
  · exact ⟨hB.1, hB.2.1, wK, hB.2.2.1, hB.2.2.2, hN⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

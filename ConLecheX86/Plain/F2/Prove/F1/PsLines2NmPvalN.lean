import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmId
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmTables
import ConLecheX86.Prove.F1.PaConst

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
theorem nr_pval_nn {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T)
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI : List UInt8) (z : List UInt8 × Nat) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.pval (some z) g r10 J sI) := by
  xenter hk
  obtain ⟨hI, hK, wK, hdi, h9, hN⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, hsI, hN', h10, hcn⟩ := hI
  have h14 := hL.1.2.2.1
  have hok := hL.1.2.2.2.2.2.2.2.2.2.1
  have hacc := hL.1.2.2.2.2.2.2.2.2.2.2.1
  have hLA := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hst := hL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  obtain ⟨n, v, sP, g1, g2, g3, g4, hv19, hax, hdx⟩ := wK.nat hLA hj hN
  have hroom2 := g1.room hLA hj
  have hdi' : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) := hdi
  have hsz := hok.1.nm.size
  have hle := hok.1.nm.le
  have hlen := hok.1.nm.len
  have hcap := hok.1.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have hNm := hacc.2.2.1.1
  have hcx : s.regs.rdx.toBitVec - s.regs.rdi.toBitVec = BitVec.ofNat 64 n := by
    rw [hdx, hdi', ← Nat.add_assoc, ← BitVec.ofNat_add_ofNat]
    generalize BitVec.ofNat 64 (off x.ls j + J) = a; generalize BitVec.ofNat 64 n = b; bv_omega
  obtain ⟨hnam, hlim⟩ : Tab (NumGood p.names.size (nmAt q.ids)) 10 g.km g.vm ∧ (g.lim = 0#64 ∨ g.lim = 8#64) := by
    have := hst; unfold gNorm at this; split at this <;> exact ⟨this.nam, this.lim⟩
  have hlk : g.km.length = 1024 := hnam.lk
  have hlv : g.vm.length = 2048 := hnam.lv
  have hsl := slot_lt (k := 10) (by decide) (win x.L (off x.ls j + J))
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have a0 : RdOK (s.regs.r14.toBitVec + 2424888#64) 8 := rdTab_rd hwT 2424888 8 (by decide) (by decide)
  have k0 : RdOK s.regs.rdi.toBitVec 8 := RdOK.within hrL (by rw [hdi', off_toNat (by omega)]; omega)
  have h9n : s.regs.r9.toBitVec.toNat = slot 10 (win x.L (off x.ls j + J)) := by
    rw [h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have a1 : WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2162688#64) 8 := by
    rw [tab_adr h9n 8 2162688 (by omega) (by decide)]; exact rdTab_wr hwT _ 8 (by omega) (by omega)
  have a2 : WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2195460#64) 4 := by
    rw [tab_adr h9n 8 2195460 (by omega) (by decide)]; exact rdTab_wr hwT _ 4 (by omega) (by omega)
  have a3 : WrOK (s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2195456#64) 4 := by
    rw [tab_adr h9n 8 2195456 (by omega) (by decide)]; exact rdTab_wr hwT _ 4 (by omega) (by omega)
  clear hwT
  simp only [LoopMem, PCells, IdCells, RdCells]
  rw [← h14]
  xstep 3
  ·
    exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
      (by simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]; exact hm)
  · have hvn : v < p.names.size := by
      have h := (by assumption : s.regs.rax.toBitVec.ult (BitVec.ofNat 64 (toW q).ids.nn) = true)
      have h1 : (toW q).ids.nn = q.ids.nn := rfl
      rw [hax, h1] at h
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
      omega
    xstep 1
    have hix : ((toW q).ids.nm.base + s.regs.rax.toBitVec * 4#64 - (toW q).ids.nm.base).toNat = 4 * v := by
      rw [X86WP.bv_add_sub_cancel_left, hax, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have k1 : RdOK ((toW q).ids.nm.base + s.regs.rax.toBitVec * 4#64) 4 := (RdOK.of_wr hNm).within (by
      rw [show q.ids.nm.base = (toW q).ids.nm.base from rfl, hix]; omega)
    refine wpS_rd2 (ConLecheX86.Prove.F1.PaConst.rd32_at (vs := (toW q).ids.nm.cells) (j := v) (by xent) hix
      (by show v < q.ids.nm.cells.length; omega)) (fun r1 => ?_)
    xstep 6
    ·
      xrun hk stops ["ps_plain__gen", "ps_plain__nn_pre"]
      xcut (.pre (some z) g r10 (J + n) sI sP v)
      · exact ⟨NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl, hK, g1, g3, hvn, hdx, rfl⟩
      · simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]; exact hm
    ·
      have hln : g.lim = 8#64 ∧ n ≤ 8 := by
        have h := (by assumption : g.lim.ult (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec) = false)
        rw [hcx] at h
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
        have hp := g4.pos
        rcases hlim with h0 | h0 <;> rw [h0] at h <;> simp only [BitVec.toNat_ofNat] at h
        · omega
        · exact ⟨h0, by omega⟩
      obtain ⟨hgood, hne0⟩ := NumAt.good (c := p.names.size) (m := nmAt q.ids) (L := x.L) (o := off x.ls j + J) (by omega) hln.2 g4 hvn
      have htab := hnam.put (by decide) hne0 hgood
      refine wpS_rd2 (rd_at (L := x.L) (a := x.base) (off x.ls j + J) .W64 (by xent) (by simp only [Width.bytes]; omega) hdi') (fun r2 => ?_)
      xstep 1
      refine wpS_wr2 (wr64_place (a := s.regs.r14.toBitVec + 2162688#64) (ws := g.km) (j := slot 10 (win x.L (off x.ls j + J)))
        (v := win x.L (off x.ls j + J)) (ea := s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2162688#64) (by xent)
        (tab_place h9n 8 2162688 2162688 _ (by omega) (by decide) (by omega)) (by omega)) (fun w1 => ?_)
      xstep 1
      refine wpS_wr2 (wr32_place (a := s.regs.r14.toBitVec + 2195456#64) (ws := g.vm) (j := 2 * slot 10 (win x.L (off x.ls j + J)))
        (v := nmAt q.ids v) (ea := s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2195456#64) (by xent)
        (tab_place h9n 8 2195456 2195456 _ (by omega) (by decide) (by omega)) (by omega) (by omega)) (fun w2 => ?_)
      xstep 1
      refine wpS_wr2 (wr32_place (a := s.regs.r14.toBitVec + 2195456#64)
        (ws := g.vm.set (2 * slot 10 (win x.L (off x.ls j + J))) (nmAt q.ids v)) (j := 2 * slot 10 (win x.L (off x.ls j + J)) + 1)
        (v := BitVec.setWidth 32 (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec))
        (ea := s.regs.r14.toBitVec + s.regs.r9.toBitVec * 8#64 + 2195460#64) (by xent)
        (tab_place h9n 8 2195460 2195456 _ (by omega) (by decide) (by omega)) (by rw [List.length_set]; omega) (by omega)) (fun w3 => ?_)
      xrun hk stops ["ps_plain__gen", "ps_plain__nn_pre"]
      have hcn : BitVec.setWidth 32 (s.regs.rdx.toBitVec - s.regs.rdi.toBitVec) = BitVec.ofNat 32 n := by
        rw [hcx]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      xcut (.pre (some z) (g.putNam (win x.L (off x.ls j + J)) (nmAt q.ids v) (BitVec.ofNat 32 n)) r10 (J + n) sI sP v)
      · exact ⟨(NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).tab (by rw [hln.1]; decide) htab, hK, g1, g3,
          hvn, hdx, rfl⟩
      · simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]
        rw [hcn] at hm
        xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain

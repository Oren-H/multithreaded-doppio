import ConLecheX86.F2.Prove.UwL.RD1

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)
open ConLecheX86.F2.Prove.Head (CoA CoreOK wmCoreC coreP wpS_callQ)

namespace ConLecheX86.F2.Prove.UwL

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t : MachineData}

/-- The 80 bytes below the frame opened: three words to keep, the constant's word, the rest. -/
theorem top80 (r0 : BitVec 64) : memRegion (r0 - 80#64) 24 = memRegion (r0 - 80#64) 8 ∗ (memRegion (r0 - 72#64) 8 ∗ memRegion (r0 - 64#64) 8) := by
  have e1 := memRegion_split (r0 - 80#64) 8 16 (by decide)
  have e2 := memRegion_split (r0 - 72#64) 8 8 (by decide)
  rw [show r0 - 80#64 + BitVec.ofNat 64 8 = r0 - 72#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e1
  rw [show r0 - 72#64 + BitVec.ofNat 64 8 = r0 - 64#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show (24 : Nat) = 8 + 16 from rfl, e1, show (16 : Nat) = 8 + 8 from rfl, e2]

set_option maxHeartbeats 4000000 in
theorem r_go_some {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat) (v : Handle)
    (args : List Handle) (c : Handle) (b : Handle) (i : Nat) : Reg W E (.go g lim v args (some c) b i) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨hB, h10, hA, hdi, hsi, hlook⟩ := hpre
  have he := hB.way.live G
  obtain ⟨h1, h2, -, nm, us, cv, hint, hcv, -⟩ := hB.raw_ c rfl
  have hc64 : (BitVec.ofNat 64 c).toNat = c := by
    obtain ⟨-, -, -, -, -, -, -, hc32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hB.way.rep.1 hcv
    rw [BitVec.toNat_ofNat]; lia
  have hinb := hB.inb
  obtain ⟨hL, hbx, hbp, h9⟩ := id hinb
  obtain ⟨hal, hneed, harea⟩ := hL.stk G hC.nc
  obtain ⟨hfr, hfw⟩ := hL.frame G
  have hr13 := hL.r13
  simp only [MemL, TailFr, LCell] at hmem ⊢
  rw [top80]
  xrun hk
  refine wpS_callQ (KView.withEnv W) (by xtgt) hC.core
    (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨b, levOf (some c), s.regs.r9.toBitVec, args, i, x.a.d, limWord lim⟩⟩ : KArgs (KView.withEnv W) CoA)
    ?hmem ?h14 ?h15 ?hregs (core_ok hB hA h1 h2 he _ _ _) hB.way.rep ?hn ?htop ?hlo hneed ?hacc ?hxacc harea hal hB.way.df ?hret ?hend
    (F := ((s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 64#64) ↦₆₄ s.regs.r9.toBitVec) ∗ (((s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 72#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
      (((s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ (TailFr ra t (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) ∗
      (memRegion s.regs.rsp.toBitVec (bufSz args.length - 4 * args.length) ∗ (LCell (some c) (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 56#64) ∗
      (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 48#64) 48 ∗ R)))))))
  case hmem =>
    simp only [KAt, CoA.cells, Args, Knot, TailFr, LCell, ConLecheX86.Prove.F7.p32_eq]
    rw [← h9]
    xent
  case h14 => show s.regs.r14.toBitVec = _; rw [hB.way.r14]; exact G.args.1.1
  case h15 => show s.regs.r15.toBitVec = _; rw [hB.way.r15]; exact G.args.1.2.1
  case hregs =>
    refine ⟨hdi, rfl, hsi, hL.r12, ?_, ?_, ?_⟩
    · exact G.args.1.2.2.1.2.1
    · show s.regs.r10.toBitVec.toNat = limWord lim
      rw [h10]; exact limW_nat lim
    · exact hc64
  case hn => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.1
  case htop => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
  case hlo => exact G.args.1.2.2.2.2.2.2.1
  case hacc => exact KAcc.of_geom G.acc.1 hB.way.geo
  case hxacc =>
    show RdOK s.regs.r9.toBitVec (4 * args.length)
    have hge := bufSz_ge args.length
    have hrl := s.regs.rsp.toBitVec.isLt
    have hlow := hL.low
    refine hfr.within ?_
    rw [h9]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]
    lia
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ct_end hg hB.way.r14 hB.way.r15 (absorb (absorb (absorb (absorb (absorb (absorb (absorb hm')))))))))
  case hret =>
    intro s' w σ' x' φ' hmod hres hrep' hgeo hext hφ hpads hq
    have hrd80 : RdOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) 8 := by
      refine hfr.within ?_
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]; lia
    have hrd72 : RdOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 72#64) 8 := by
      refine hfr.within ?_
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]; lia
    have hrd64 : RdOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 64#64) 8 := by
      refine hfr.within ?_
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]; lia
    have hcl : (⟨b, levOf (some c), s.regs.r9.toBitVec, args, i, x.a.d, limWord lim⟩ : CoA).cells = Args args (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) := by
      simp only [CoA.cells, Args, ConLecheX86.Prove.F7.p32_eq]; rw [← h9]
    simp only [KAt, afterCall]
    rw [hcl]
    cases w with
    | none =>
      have hz : s'.regs.rax.toBitVec.toNat = 0 := hres
      have hz' : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hz]; rfl
      xrun hk stops ["unfold_whnf_c__r_inst", "unfold_whnf_c__core"]
      xcut (.inst ⟨σ', x', φ'⟩ args (some c) b i)
      · have hw : Way E x t ⟨σ', x', φ'⟩ (instX E x args (some c) b i) s := hB.way.call
          ((look_yes hlook h1 h2).trans (core_none hmod)) hrep' hgeo hext hφ hpads rfl rfl hB.way.df
        exact ⟨v, (hB.call hw hext hinb he).same rfl rfl rfl rfl rfl rfl rfl rfl rfl, hA.call hB.way.rep.1.wf hext hB.live, hdi, hsi⟩
      · simp only [MemL, Knot, TailFr, LCell] at hm ⊢
        rw [top80]
        xsep hm
    | some r =>
      obtain ⟨hr, hlv⟩ := hres
      obtain ⟨vr, hvr⟩ := Option.isSome_iff_exists.mp hlv
      obtain ⟨hr1, hr32⟩ := handle_bounds hrep'.1.wf (ConLecheX86.Link.node?_of_viewE hvr)
      have hr' : s'.regs.rax.toBitVec.toNat = r := hr
      have hz' : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_setWidth, hr', Nat.mod_eq_of_lt hr32] at this
        rw [this] at hr1; exact absurd hr1 (by decide)
      xrun hk stops ["unfold_whnf_c__r_inst", "unfold_whnf_c__core"]
      xcut (.core ⟨σ', x', φ'⟩ args (some c) r)
      · have hw : Way E x t ⟨σ', x', φ'⟩ (fun σ => .ok (some (r, 4096), σ)) s := hB.way.call
          ((look_yes hlook h1 h2).trans (core_some hmod)) hrep' hgeo hext hφ hpads rfl rfl hB.way.df
        refine ⟨hw.same rfl rfl rfl, hL.same rfl rfl rfl, hlv, hr', ?_⟩
        have h7 : φ' + 262144 ≤ g.φ := hq rfl
        have h8 := hB.way.fuel
        show φ' + 4096 ≤ x.φ
        lia
      · simp only [MemL, Knot, TailFr, LCell] at hm ⊢
        rw [top80]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_go_none {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat) (v : Handle)
    (args : List Handle) (b : Handle) (i : Nat) : Reg W E (.go g lim v args none b i) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨hB, h10, hA, hdi, hsi, hlook⟩ := hpre
  have he := hB.way.live G
  have hinb := hB.inb
  obtain ⟨hL, hbx, hbp, h9⟩ := id hinb
  obtain ⟨hal, hneed, harea⟩ := hL.stk G hC.nc
  obtain ⟨hfr, hfw⟩ := hL.frame G
  have hr13 := hL.r13
  obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp hB.live
  have hok := hB.way.rep.1
  obtain ⟨-, -, -, hle, -⟩ := live_facts2 hok hve
  obtain ⟨-, -, -, hlv, -⟩ := live_facts2 hok hvv
  have hue := Node.units_pos (Node.e ve)
  have huv := Node.units_pos (Node.e vv)
  have hbxl : s.regs.rbx.toBitVec.toNat < g.x.img.us.length := by rw [hbx]; lia
  have hbpl : s.regs.rbp.toBitVec.toNat < g.x.img.us.length := by rw [hbp]; lia
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hB.way.r15]; exact G.args.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
    rw [h15]; exact (KAcc.of_geom G.acc.1 hB.way.geo).1.2.1
  simp only [MemL, TailFr, LCell, Knot, KCells, StoreCells2] at hmem ⊢
  rw [top80, ← h15]
  xrun hk stops ["unfold_whnf_c__inst"]
  ·
    have h0 : g.σ.store.lbr x.a.i ≠ 0 := by
      refine ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hve ?_
      rw [← hbx]; assumption
    xcut (.inst g args none b i)
    · exact ⟨v, (hB.next (look_open hlook (fun h => h0 h.1))).same rfl rfl rfl rfl rfl rfl rfl rfl hB.way.df, hA, hdi, hsi⟩
    · simp only [MemL, Knot, TailFr, LCell, KCells, StoreCells2]
      rw [top80, ← h15]
      xsep hm
  ·
    have h0 : g.σ.store.lbr v ≠ 0 := by
      refine ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_ne_zero16 hok hvv ?_
      rw [← hbp]; assumption
    xcut (.inst g args none b i)
    · exact ⟨v, (hB.next (look_open hlook (fun h => h0 h.2))).same rfl rfl rfl rfl rfl rfl rfl rfl hB.way.df, hA, hdi, hsi⟩
    · simp only [MemL, Knot, TailFr, LCell, KCells, StoreCells2]
      rw [top80, ← h15]
      xsep hm
  have h1 : g.σ.store.lbr x.a.i = 0 := by
    refine ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hve ?_
    rw [← hbx]; assumption
  have h2 : g.σ.store.lbr v = 0 := by
    refine ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hvv ?_
    rw [← hbp]; assumption
  refine wpS_callQ (KView.withEnv W) (by xtgt) hC.core
    (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨b, levOf none, s.regs.r9.toBitVec, args, i, x.a.d, limWord lim⟩⟩ : KArgs (KView.withEnv W) CoA)
    ?hmem ?h14 ?h15 ?hregs (core_ok hB hA h1 h2 he _ _ _) hB.way.rep ?hn ?htop ?hlo hneed ?hacc ?hxacc harea hal hB.way.df ?hret ?hend
    (F := ((s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 64#64) ↦₆₄ s.regs.r9.toBitVec) ∗ (((s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 72#64) ↦₆₄ s.regs.rsi.toBitVec) ∗
      (((s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) ↦₆₄ s.regs.rdi.toBitVec) ∗ (TailFr ra t (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) ∗
      (memRegion s.regs.rsp.toBitVec (bufSz args.length - 4 * args.length) ∗ (LCell none (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 56#64) ∗
      (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 48#64) 48 ∗ R)))))))
  case hmem =>
    simp only [KAt, CoA.cells, Args, Knot, TailFr, LCell, ConLecheX86.Prove.F7.p32_eq]
    rw [← h9]
    simp only [KCells, StoreCells2, ConLecheX86.Prove.F7.p32_eq]
    rw [← h15]
    xent
  case h14 => show s.regs.r14.toBitVec = _; rw [hB.way.r14]; exact G.args.1.1
  case h15 => show s.regs.r15.toBitVec = _; rw [hB.way.r15]; exact G.args.1.2.1
  case hregs =>
    refine ⟨hdi, rfl, hsi, hL.r12, ?_, ?_, ?_⟩
    · exact G.args.1.2.2.1.2.1
    · show s.regs.r10.toBitVec.toNat = limWord lim
      rw [h10]; exact limW_nat lim
    · rfl
  case hn => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.1
  case htop => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
  case hlo => exact G.args.1.2.2.2.2.2.2.1
  case hacc => exact KAcc.of_geom G.acc.1 hB.way.geo
  case hxacc =>
    show RdOK s.regs.r9.toBitVec (4 * args.length)
    have hge := bufSz_ge args.length
    have hrl := s.regs.rsp.toBitVec.isLt
    have hlow := hL.low
    refine hfr.within ?_
    rw [h9]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]
    lia
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ct_end hg hB.way.r14 hB.way.r15 (absorb (absorb (absorb (absorb (absorb (absorb (absorb hm')))))))))
  case hret =>
    intro s' w σ' x' φ' hmod hres hrep' hgeo hext hφ hpads hq
    have hrd80 : RdOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) 8 := by
      refine hfr.within ?_
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]; lia
    have hrd72 : RdOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 72#64) 8 := by
      refine hfr.within ?_
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]; lia
    have hrd64 : RdOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 64#64) 8 := by
      refine hfr.within ?_
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]; lia
    have hcl : (⟨b, levOf none, s.regs.r9.toBitVec, args, i, x.a.d, limWord lim⟩ : CoA).cells = Args args (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) := by
      simp only [CoA.cells, Args, ConLecheX86.Prove.F7.p32_eq]; rw [← h9]
    simp only [KAt, afterCall]
    rw [hcl]
    cases w with
    | none =>
      have hz : s'.regs.rax.toBitVec.toNat = 0 := hres
      have hz' : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hz]; rfl
      xrun hk stops ["unfold_whnf_c__inst", "unfold_whnf_c__core"]
      xcut (.inst ⟨σ', x', φ'⟩ args none b i)
      · have hw : Way E x t ⟨σ', x', φ'⟩ (instX E x args none b i) s := hB.way.call
          ((look_yes hlook h1 h2).trans (core_none hmod)) hrep' hgeo hext hφ hpads rfl rfl hB.way.df
        exact ⟨v, (hB.call hw hext hinb he).same rfl rfl rfl rfl rfl rfl rfl rfl rfl, hA.call hB.way.rep.1.wf hext hB.live, hdi, hsi⟩
      · simp only [MemL, Knot, TailFr, LCell] at hm ⊢
        rw [top80]
        xsep hm
    | some r =>
      obtain ⟨hr, hlv⟩ := hres
      obtain ⟨vr, hvr⟩ := Option.isSome_iff_exists.mp hlv
      obtain ⟨hr1, hr32⟩ := handle_bounds hrep'.1.wf (ConLecheX86.Link.node?_of_viewE hvr)
      have hr' : s'.regs.rax.toBitVec.toNat = r := hr
      have hz' : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_setWidth, hr', Nat.mod_eq_of_lt hr32] at this
        rw [this] at hr1; exact absurd hr1 (by decide)
      xrun hk stops ["unfold_whnf_c__inst", "unfold_whnf_c__core"]
      xcut (.core ⟨σ', x', φ'⟩ args none r)
      · have hw : Way E x t ⟨σ', x', φ'⟩ (fun σ => .ok (some (r, 4096), σ)) s := hB.way.call
          ((look_yes hlook h1 h2).trans (core_some hmod)) hrep' hgeo hext hφ hpads rfl rfl hB.way.df
        refine ⟨hw.same rfl rfl rfl, hL.same rfl rfl rfl, hlv, hr', ?_⟩
        have h7 : φ' + 262144 ≤ g.φ := hq rfl
        have h8 := hB.way.fuel
        show φ' + 4096 ≤ x.φ
        lia
      · simp only [MemL, Knot, TailFr, LCell] at hm ⊢
        rw [top80]
        xsep hm

end ConLecheX86.F2.Prove.UwL

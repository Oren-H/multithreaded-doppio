import ConLecheX86.F2.Prove.UwL.RD2
import ConLecheX86.F2.Prove.UwL.RBBase
import ConLecheX86.F2.Prove.F7.WhnfCoreModel
import ConLecheX86.Prove.F7.WcR4Aux
import ConLecheX86.F2.Prove.UwL.AppK

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)
open ConLecheX86.F2.Prove.F7.InstLr (LrA lrSig lrH instLrK)

namespace ConLecheX86.F2.Prove.UwL

/-- The handles of the first `i` cells. -/
theorem cells_back {st : Store} (hwf : st.WF) {args : List Handle} (h : ∀ a ∈ args, LiveE st a) (i : Nat) :
    ((args.map (BitVec.ofNat 32)).take i).map BitVec.toNat = args.take i := by
  rw [← List.map_take, List.map_map]
  conv => rhs; rw [← List.map_id (args.take i)]
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h a (List.mem_of_mem_take ha))
  have := (handle_bounds hwf (ConLecheX86.Link.node?_of_viewE hv)).2
  simp only [Function.comp, id, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt this

theorem cells_mem {st : Store} (hwf : st.WF) {args : List Handle} (h : ∀ a ∈ args, LiveE st a) {i : Nat} {c : BitVec 32}
    (hc : c ∈ (args.map (BitVec.ofNat 32)).take i) : c.toNat ∈ args := by
  have h1 : c.toNat ∈ ((args.map (BitVec.ofNat 32)).take i).map BitVec.toNat := List.mem_map_of_mem hc
  rw [cells_back hwf h i] at h1
  exact List.mem_of_mem_take h1

variable [XHost] {W : KView} {E : Env} {x : KArgs (KView.withEnv W) HDL} {R : SepProp} {ra : Int64} {t : MachineData}

/-- The buffer's address. -/
theorem InB.r9n {v : Handle} {k : Nat} {s : MachineData} (h : InB E x t v k s) : s.regs.r9.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (bufSz k - 4 * k) := by
  have h1 := h.1.low; have h2 := h.1.r13; have h3 := bufSz_ge k; have h4 := t.regs.rsp.toBitVec.isLt
  rw [h.2.2.2]
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h2]
  omega

/-- The arguments of the body are live. -/
theorem Body.live_args {g : St (KView.withEnv W)} {run : RM (Option (Handle × Nat))} {v : Handle} {args : List Handle} {raw : Option Handle} {s : MachineData}
    (h : Body E x t g run v args raw s) : ∀ a ∈ args, LiveE g.σ.store a :=
  RB.args_live h.way.rep.1.wf h.args

set_option maxHeartbeats 4000000 in
theorem r_inst_none {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W))
    (args : List Handle) (b : Handle) (i : Nat) : Reg W E (.inst g args none b i) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨v, hB, hA, hdi, hsi⟩ := hpre
  have hinb := hB.inb
  obtain ⟨hL, hbx, hbp, h9⟩ := id hinb
  obtain ⟨hal, hneed, harea⟩ := hL.stk G hC.nd
  obtain ⟨hfr, hfw⟩ := hL.frame G
  have h9n := hinb.r9n
  have hr13 := hL.r13
  have hlow := hL.low
  have htl := t.regs.rsp.toBitVec.isLt
  have hik := hA.ik
  have hi1 := hA.i1
  have hge := bufSz_ge args.length
  have hwf := hB.way.rep.1.wf
  have hla := hB.live_args
  have hcl : ((args.map (BitVec.ofNat 32)).take i).length = i := by
    rw [List.length_take, List.length_map]; omega
  have hrsi : s.regs.rsi.toBitVec * 4#64 = BitVec.ofNat 64 (4 * i) := ConLecheX86.Prove.F7.WhnfCore.mul4_eq hsi
  have htop : s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64 - BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length) = s.regs.r9.toBitVec := by
    rw [hrsi, hcl]; exact BitVec.add_sub_cancel _ _
  have he := hB.way.live G
  obtain ⟨ve, hve⟩ := Option.isSome_iff_exists.mp he
  have hok := hB.way.rep.1
  obtain ⟨-, -, -, hle, -⟩ := live_facts2 hok hve
  have hue := Node.units_pos (Node.e ve)
  have hbxl : s.regs.rbx.toBitVec.toNat < g.x.img.us.length := by rw [hbx]; omega
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hB.way.r15]; exact G.args.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
    rw [h15]; exact (KAcc.of_geom G.acc.1 hB.way.geo).1.2.1
  simp only [MemL, TailFr, LCell, Knot, KCells, StoreCells2] at hmem ⊢
  rw [← h15]
  xrun hk
  ·
    have h0 : g.σ.store.lbr x.a.i = 0 := by
      refine ConLecheX86.Hand.Prove.F7.Infer.LoopTests.lbr_zero16 hok hve ?_
      rw [← hbx]; assumption
    have hclo := clo_args hwf _ _ _ hB.args (clo_of_lbr hwf he h0) (by simp)
    refine wpS_callK (KView.withEnv W) (by xtgt) hC.rangeC
      (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨b, s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64, (args.map (BitVec.ofNat 32)).take i, 0⟩⟩ :
        KArgs (KView.withEnv W) ConLecheX86.Prove.F7.RangeA)
      ?hmem ?h14 ?h15 ?hregs hB.way.rep ?hn ?htop ?hlo hneed ?hacc ?hxacc harea hal hB.way.df ?hret ?hend
      (F := ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
          ((args.map (BitVec.ofNat 32)).drop i) ∗ (TailFr ra t (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec (bufSz args.length - 4 * args.length) ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) 24 ∗
        (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 56#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 48#64) 48 ∗ R))))))
    case hmem =>
      simp only [KAt, ConLecheX86.Prove.F7.RangeA.xcells, Args, TailFr, KCells, StoreCells2]
      rw [htop, ← h9, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i, ← h15]
      try simp only [ConLecheX86.Prove.F7.p32_eq]
      xent
    case h14 => show s.regs.r14.toBitVec = _; rw [hB.way.r14]; exact G.args.1.1
    case h15 => show s.regs.r15.toBitVec = _; rw [hB.way.r15]; exact G.args.1.2.1
    case hregs =>
      refine ⟨?_, fun c hc => (hclo _ (cells_mem hwf hla hc)).2, Or.inl rfl⟩
      refine ⟨hdi, rfl, ?_, rfl, ?_, dec_live hwf hA.live, fun c hc => dec_live hwf (hla _ (cells_mem hwf hla hc))⟩
      · show s.regs.rsi.toBitVec.toNat = ((args.map (BitVec.ofNat 32)).take i).length
        rw [hcl]; exact hsi
      · show 4 * ((args.map (BitVec.ofNat 32)).take i).length ≤ (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64).toNat
        rw [hrsi, hcl, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    case hn => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
    case htop => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
    case hlo => exact G.args.1.2.2.2.2.2.2.1
    case hacc => exact KAcc.of_geom G.acc.1 hB.way.geo
    case hxacc =>
      show RdOK (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64 - BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
        (4 * ((args.map (BitVec.ofNat 32)).take i).length)
      rw [htop, hcl]
      refine hfr.within ?_
      have hrl := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, h9n]
      omega
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (ct_end hg hB.way.r14 hB.way.r15 (absorb (absorb (absorb (absorb (absorb (absorb hm'))))))))
    case hret =>
      intro s' w σ' x' φ' hmod hres hrep' hgeo hext hφ hpads
      have hmod' : instOf (E.lr x.fe) args none b i g.σ = .ok (w, σ') := by
        show Red.instRevRangeF2 b args.toArray 0 i 0 g.σ = _
        rw [← ConLecheX86.F2.Prove.F7.WhnfCore.instRevRange_take hik]
        have h := hmod
        simp only [ConLecheX86.Prove.F7.RangeA.args] at h
        rw [hcl, cells_back hwf hla i] at h
        exact h
      simp only [KAt, afterCall]
      xrun hk stops ["unfold_whnf_c__insted"]
      xcut (.insted ⟨σ', x', φ'⟩ args none w i)
      · have hw : Way E x t ⟨σ', x', φ'⟩ (mkX E x args w i) s := hB.way.call (inst_mk hmod') hrep' hgeo hext hφ hpads rfl rfl hB.way.df
        exact ⟨hw.same rfl rfl rfl, hL.same rfl rfl rfl, hres.2, fun h hh => ConLecheX86.Prove.F7.LiveE.ext hext (hla h hh), hi1, hik, hres.1, hsi⟩
      · simp only [MemL, Knot, TailFr, LCell, Args, ConLecheX86.Prove.F7.RangeA.xcells] at hm ⊢
        rw [htop] at hm
        rw [← h9, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i]
        try simp only [ConLecheX86.Prove.F7.p32_eq] at hm ⊢
        xsep hm
  ·
    refine wpS_callK (KView.withEnv W) (by xtgt) hC.range
      (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨b, s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64, (args.map (BitVec.ofNat 32)).take i, 0⟩⟩ :
        KArgs (KView.withEnv W) ConLecheX86.Prove.F7.RangeA)
      ?hmem ?h14 ?h15 ?hregs hB.way.rep ?hn ?htop ?hlo hneed ?hacc ?hxacc harea hal hB.way.df ?hret ?hend
      (F := ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
          ((args.map (BitVec.ofNat 32)).drop i) ∗ (TailFr ra t (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) ∗
        (memRegion s.regs.rsp.toBitVec (bufSz args.length - 4 * args.length) ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) 24 ∗
        (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 56#64) 8 ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 48#64) 48 ∗ R))))))
    case hmem =>
      simp only [KAt, ConLecheX86.Prove.F7.RangeA.xcells, Args, TailFr, KCells, StoreCells2]
      rw [htop, ← h9, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i, ← h15]
      try simp only [ConLecheX86.Prove.F7.p32_eq]
      xent
    case h14 => show s.regs.r14.toBitVec = _; rw [hB.way.r14]; exact G.args.1.1
    case h15 => show s.regs.r15.toBitVec = _; rw [hB.way.r15]; exact G.args.1.2.1
    case hregs =>
      refine ⟨hdi, rfl, ?_, rfl, ?_, dec_live hwf hA.live, fun c hc => dec_live hwf (hla _ (cells_mem hwf hla hc))⟩
      · show s.regs.rsi.toBitVec.toNat = ((args.map (BitVec.ofNat 32)).take i).length
        rw [hcl]; exact hsi
      · show 4 * ((args.map (BitVec.ofNat 32)).take i).length ≤ (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64).toNat
        rw [hrsi, hcl, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    case hn => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
    case htop => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
    case hlo => exact G.args.1.2.2.2.2.2.2.1
    case hacc => exact KAcc.of_geom G.acc.1 hB.way.geo
    case hxacc =>
      show RdOK (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64 - BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
        (4 * ((args.map (BitVec.ofNat 32)).take i).length)
      rw [htop, hcl]
      refine hfr.within ?_
      have hrl := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, h9n]
      omega
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (ct_end hg hB.way.r14 hB.way.r15 (absorb (absorb (absorb (absorb (absorb (absorb hm'))))))))
    case hret =>
      intro s' w σ' x' φ' hmod hres hrep' hgeo hext hφ hpads
      have hmod' : instOf (E.lr x.fe) args none b i g.σ = .ok (w, σ') := by
        show Red.instRevRangeF2 b args.toArray 0 i 0 g.σ = _
        rw [← ConLecheX86.F2.Prove.F7.WhnfCore.instRevRange_take hik]
        have h := hmod
        simp only [ConLecheX86.Prove.F7.RangeA.args] at h
        rw [hcl, cells_back hwf hla i] at h
        exact h
      simp only [KAt, afterCall]
      xrun hk stops ["unfold_whnf_c__insted"]
      xcut (.insted ⟨σ', x', φ'⟩ args none w i)
      · have hw : Way E x t ⟨σ', x', φ'⟩ (mkX E x args w i) s := hB.way.call (inst_mk hmod') hrep' hgeo hext hφ hpads rfl rfl hB.way.df
        exact ⟨hw.same rfl rfl rfl, hL.same rfl rfl rfl, hres.2, fun h hh => ConLecheX86.Prove.F7.LiveE.ext hext (hla h hh), hi1, hik, hres.1, hsi⟩
      · simp only [MemL, Knot, TailFr, LCell, Args, ConLecheX86.Prove.F7.RangeA.xcells] at hm ⊢
        rw [htop] at hm
        rw [← h9, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i]
        try simp only [ConLecheX86.Prove.F7.p32_eq] at hm ⊢
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_inst_some {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W))
    (args : List Handle) (c : Handle) (b : Handle) (i : Nat) : Reg W E (.inst g args (some c) b i) := by
  intro x R ra t G _
  xenter hk
  obtain ⟨v, hB, hA, hdi, hsi⟩ := hpre
  have hinb := hB.inb
  obtain ⟨hL, hbx, hbp, h9⟩ := id hinb
  obtain ⟨hal, hneed, harea⟩ := hL.stk G (n := 912) (by decide)
  obtain ⟨hfr, hfw⟩ := hL.frame G
  have h9n := hinb.r9n
  have hr13 := hL.r13
  have hlow := hL.low
  have htl := t.regs.rsp.toBitVec.isLt
  have hik := hA.ik
  have hi1 := hA.i1
  have hge := bufSz_ge args.length
  have hwf := hB.way.rep.1.wf
  have hla := hB.live_args
  have he := hB.way.live G
  obtain ⟨h1, h2, -, nm', us, cv, hint, hcv, hfh, -, hls⟩ := hB.raw_ c rfl
  obtain ⟨-, -, -, -, -, -, -, hc32⟩ := ConLecheX86.F2.Prove.F5c.CtAt.Facts.const_facts hB.way.rep.1 hcv
  have hc64 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  have hclo := clo_args hwf _ _ _ hB.args (clo_of_lbr hwf he h1) (by simp)
  have hrd56 : RdOK (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 56#64) 8 := by
    refine hfr.within ?_
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr13]; omega
  have hcl : ((args.map (BitVec.ofNat 32)).take i).length = i := by
    rw [List.length_take, List.length_map]; omega
  have hrsi : s.regs.rsi.toBitVec * 4#64 = BitVec.ofNat 64 (4 * i) := ConLecheX86.Prove.F7.WhnfCore.mul4_eq hsi
  have htop : s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64 - BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length) = s.regs.r9.toBitVec := by
    rw [hrsi, hcl]; exact BitVec.add_sub_cancel _ _
  simp only [MemL, TailFr, LCell] at hmem ⊢
  xrun hk
  refine ConLecheX86.Hand.Prove.F10.UnfoldWhnfHC.wpS_callKF (KView.withEnv W) (sig := lrSig) (xf := fun fe σ x => x.fits fe σ) (m := fun x fe _ => lrH fe x.L x.t x.args) (n := fuelTop) (by xtgt) hC.lr
    (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim, ⟨c, b, s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64, (args.map (BitVec.ofNat 32)).take i⟩⟩ :
      KArgs (KView.withEnv W) LrA)
    ?hmem ?h14 ?h15 ?hregs ?hfits hB.way.rep ?hn ?htop ?hlo (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (show lrSig.need ≤ 912 by simp only [lrSig]; omega) _) _) hneed) ?hacc ?hxacc harea hal hB.way.df ?hret ?hend
    (F := ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
        ((args.map (BitVec.ofNat 32)).drop i) ∗ (TailFr ra t (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) ∗
      (memRegion s.regs.rsp.toBitVec (bufSz args.length - 4 * args.length) ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 80#64) 24 ∗
      (LCell (some c) (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 56#64) ∗ (memRegion (s.regs.rsp.toBitVec + s.regs.r13.toBitVec - 48#64) 48 ∗ R))))))
  case hmem =>
    simp only [KAt, lrSig, LrA.xcells, Args, Knot, TailFr, LCell]
    rw [htop, ← h9, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i]
    xent
  case h14 => show s.regs.r14.toBitVec = _; rw [hB.way.r14]; exact G.args.1.1
  case h15 => show s.regs.r15.toBitVec = _; rw [hB.way.r15]; exact G.args.1.2.1
  case hregs =>
    refine ⟨hdi, rfl, ?_, hc64, ?_, hA.live, fun a ha => ⟨hla _ (cells_mem hwf hla ha), ?_⟩⟩
    · show s.regs.rsi.toBitVec.toNat = ((args.map (BitVec.ofNat 32)).take i).length
      rw [hcl]; exact hsi
    · show 4 * ((args.map (BitVec.ofNat 32)).take i).length ≤ (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64).toNat
      rw [hrsi, hcl, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have h0 := (hclo _ (cells_mem hwf hla ha)).2
      simp only [lbrCut, h0]; decide
  case hfits =>
    cases hv : g.σ.store.viewLs? us with
    | none => simp [Store.lsLen?, hv] at hls
    | some usL =>
      refine ⟨nm', us, usL, _, hcv, hv, hfh, ?_, fun _ => ?_⟩
      · have h : usL.length = cv.lps.length := by simpa [Store.lsLen?, hv] using hls
        exact h
      · show 0 < ((args.map (BitVec.ofNat 32)).take i).length
        rw [hcl]; exact hi1
  case hn => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
  case htop => exact Nat.le_trans hB.way.fuel G.args.1.2.2.2.2.2.1
  case hlo => exact G.args.1.2.2.2.2.2.2.1
  case hacc => exact KAcc.of_geom G.acc.1 hB.way.geo
  case hxacc =>
    show RdOK (s.regs.r9.toBitVec + s.regs.rsi.toBitVec * 4#64 - BitVec.ofNat 64 (4 * ((args.map (BitVec.ofNat 32)).take i).length))
      (4 * ((args.map (BitVec.ofNat 32)).take i).length)
    rw [htop, hcl]
    refine hfr.within ?_
    have hrl := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, h9n]
    omega
  case hend =>
    intro ra' a' s' hg hm'
    exact Runs.done (Or.inl (ct_end hg hB.way.r14 hB.way.r15 (absorb (absorb (absorb (absorb (absorb (absorb hm'))))))))
  case hret =>
    intro s' w σ' x' φ' hmod hres hrep' hgeo hext hφ hpads
    have hmod' : instOf (E.lr x.fe) args (some c) b i g.σ = .ok (w, σ') := by
      show E.lr x.fe c b (args.toArray.extract 0 i) g.σ = _
      have h := hmod
      simp only [LrA.args] at h
      rw [cells_back hwf hla i] at h
      rw [hC.lr_, show args.toArray.extract 0 i = (args.take i).toArray by simp]
      exact h
    simp only [KAt, afterCall]
    xrun hk
    xcut (.insted ⟨σ', x', φ'⟩ args (some c) w i)
    · have hw : Way E x t ⟨σ', x', φ'⟩ (mkX E x args w i) s := hB.way.call (inst_mk hmod') hrep' hgeo hext hφ hpads rfl rfl hB.way.df
      exact ⟨hw.same rfl rfl rfl, hL.same rfl rfl rfl, hres.2, fun h hh => ConLecheX86.Prove.F7.LiveE.ext hext (hla h hh), hi1, hik, hres.1, hsi⟩
    · simp only [MemL, Knot, TailFr, LCell, Args, lrSig, LrA.xcells] at hm ⊢
      rw [htop] at hm
      rw [← h9, ConLecheX86.Prove.F7.WhnfCore.p32_take_drop s.regs.r9.toBitVec (args.map (BitVec.ofNat 32)) i]
      try simp only [ConLecheX86.Prove.F7.p32_eq] at hm ⊢
      xsep hm

end ConLecheX86.F2.Prove.UwL

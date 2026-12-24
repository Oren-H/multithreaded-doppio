import ConLecheX86.F2.Prove.Lvl.SimpWalk
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)
open ConLecheX86.F2.Prove.Lvl.SimpM ConLecheX86.F2.Prove.Lvl.Simp
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC
open ConLecheX86.F2.Prove.Lvl.SimpW

namespace ConLecheX86.F2.Prove.Lvl.SimpBin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

/-! ## The model's `simplify` at the shapes the two blocks test -/

/-- `Level.simplify`'s `imax` arm when the left side simplifies to `zero` or to `succ zero`: the right side
(the machine's `lvl_simplify__sb`). -/
theorem simplify_imax_01 {la lb : Level} (h : Level.simplify la = .zero ∨ Level.simplify la = .succ .zero) :
    Level.simplify (.imax la lb) = Level.simplify lb := by
  rw [Level.simplify]
  have hb : (decide (Level.simplify la = .zero) || decide (Level.simplify la = .succ .zero)) = true := by
    rcases h with h | h <;> simp [h]
  simp only [hb, ↓reduceIte]

/-- The children of a binary level node (`max` or `imax`): their handles are smaller and they decode; which
of the two the node is, is told by the view. -/
theorem dec_bin {st : Store} {h p q : Handle} {v : NodeL} {l : Level} (hd : st.decodeL h = some l)
    (hv : st.viewL? h = some v) (hc : v = .max p q ∨ v = .imax p q) :
    ∃ lp lq, p < h ∧ q < h ∧ st.decodeL p = some lp ∧ st.decodeL q = some lq ∧
      ((v = .max p q ∧ l = .max lp lq) ∨ (v = .imax p q ∧ l = .imax lp lq)) := by
  have hi := decodeL_inv hd
  cases l with
  | zero =>
    have hi : st.viewL? h = some .zero := hi
    rw [hv] at hi; cases hi; rcases hc with h' | h' <;> cases h'
  | succ _ =>
    obtain ⟨_, hv', -⟩ := hi
    rw [hv] at hv'; cases hv'; rcases hc with h' | h' <;> cases h'
  | max u1 u2 =>
    obtain ⟨p', q', hv', hp, hq, hdp, hdq⟩ := hi
    rw [hv] at hv'
    rcases hc with rfl | rfl
    · cases hv'; exact ⟨u1, u2, hp, hq, hdp, hdq, Or.inl ⟨rfl, rfl⟩⟩
    · cases hv'
  | imax u1 u2 =>
    obtain ⟨p', q', hv', hp, hq, hdp, hdq⟩ := hi
    rw [hv] at hv'
    rcases hc with rfl | rfl
    · cases hv'
    · cases hv'; exact ⟨u1, u2, hp, hq, hdp, hdq, Or.inr ⟨rfl, rfl⟩⟩
  | param _ =>
    obtain ⟨_, hv', -⟩ := hi
    rw [hv] at hv'; cases hv'; rcases hc with h' | h' <;> cases h'

/-- A level node's units `xh + d`, `d < 4` (header, the unit after it, the two child fields) are no lsimp cell: the
lsimp cell of a level node `h` is its unit `h + 4`, and two level nodes lie six units apart. -/
theorem lgrow_node {st' : Store} {img img' : StoreImg2} {xh d : Nat} (hwf : st'.WF2)
    (hg : LGrow st' img img') (hx : IsL st' xh) (hd : d < 4) (hlt : xh + d < img.top) :
    img'.us.getD (xh + d) 0 = img.us.getD (xh + d) 0 := by
  rcases hg.old (xh + d) hlt with he | ⟨h, hj, hlh⟩
  · exact he
  · exfalso
    obtain ⟨e1, he1, v1, hv1⟩ := hlh.entry
    obtain ⟨e2, he2, v2, hv2⟩ := hx.entry
    rcases Nat.lt_or_ge h xh with hlth | hge
    · have hap := hwf.apart h e1 xh e2 he1 he2 hlth
      have e : e1.node.units = 6 := by rw [hv1]; cases v1 <;> rfl
      rw [e] at hap
      have h6 : h + 6 ≤ xh := hap
      lia
    · lia

/-- The child fields of a level node (units `xh + 2`, `xh + 3`, read as the packed word) are kept by `LGrow`. -/
theorem lgrow_u64 {st' : Store} {img img' : StoreImg2} {xh : Nat} (hwf : st'.WF2)
    (hg : LGrow st' img img') (hx : IsL st' xh) (hlt : xh + 3 < img.top) :
    u64At img'.us (xh + 2) = u64At img.us (xh + 2) := by
  unfold u64At
  rw [lgrow_node (d := 2) hwf hg hx (by lia) (by lia), show xh + 2 + 1 = xh + 3 from rfl,
    lgrow_node (d := 3) hwf hg hx (by lia) (by lia)]

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem r_bin {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat)
    (hself : (SimpW.simpBelow V n).Meets 0 (Kraken.Labels.label! "lvl_simplify"))
    (hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining"))
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (SimpW.scuts V (n + 1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) .bin := by
  xenter hk
  obtain ⟨hF, kk, xh, lx, a, b, hch, hvx⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hg, hun, hbx, hnone⟩ := hF
  obtain ⟨h12, h13, hchain, hkx, hdx⟩ := hch
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC] at hst hu hsa hva
  have hlim' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim
  have hsN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h2 := hst.2.1
    have h3 := s.regs.rsp.toBitVec.isLt
    have h4 : x.lo.toNat + 331776 ≤ t.regs.rsp.toBitVec.toNat := by lia
    rw [hsp] at h2 h4 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2 h4 ⊢
    lia
  obtain ⟨vx, hvxv, hvxc⟩ : ∃ vx, x.σ.store.viewL? xh = some vx ∧ (vx = .max a b ∨ vx = .imax a b) :=
    hvx.elim (fun h => ⟨_, h, Or.inl rfl⟩) (fun h => ⟨_, h, Or.inr rfl⟩)
  obtain ⟨hlenx, htagx, hfox⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hok.wf2 hok.arena hvxv
  have hfo : u64At x.img.us (xh + 2) = pack a b := by rcases hvxc with rfl | rfl <;> exact hfox
  obtain ⟨la, lb, halt, hblt, hda, hdb, hcase⟩ := dec_bin hdx hvxv hvxc
  have halt' : @LT.lt Nat instLTNat a xh := halt
  have hblt' : @LT.lt Nat instLTNat b xh := hblt
  have ha32 : a < 2 ^ 32 := lt32L hok hda
  have hb32 : b < 2 ^ 32 := lt32L hok hdb
  have hx32 : xh < 2 ^ 32 := lt32L hok hdx
  have hxspan := ConLecheX86.F2.Prove.Lvl.LvlC.IsL.span2 hok.wf2 (isL_of_decodeL hdx)
  have htop : x.img.top = x.σ.store.top := hok.top
  have han : a < n := by lia
  have hbn : b < n := by lia
  simp only [SMem, LCells, StoreCells2]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hjx : s.regs.r13.toBitVec.toNat < x.img.us.length := by rw [h13]; lia
  have hjx3 : s.regs.r13.toBitVec.toNat + 3 < x.img.us.length := by rw [h13]; lia
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hst (by lia)
  have hrdi := lo_half2 h13 hfo ha32 hb32
  rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  xcallHe hself with (⟨x.σ, x.img, x.vi, x.lo, x.lim⟩ : LArgs V) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [SimpW.simpBelow, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LCells,
      StoreCells2]
    rw [memRegion_zero]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [SimpW.simpBelow, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hok, hvok, hls, hlim, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by rw [hrdi]; lia, by rw [hrdi, hda]; rfl⟩,
      by rw [hrdi]; lia⟩
  case hacc =>
    simp only [SimpW.simpBelow, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hsa, by rw [h14]; exact hva, ?_⟩
    have h48 := StackArea.below (n := 48) hst (by lia)
    rw [hsp, show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at h48
    exact h48
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) = 0#64 := by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> rw [e] <;> simp
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (lv_exh (R := R) hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
      hends.2.2.2.1 (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2) (Zeroness.any_of (by xent) hm')))
  case hret =>
    intro s' _
    refine wpS_open3 (fun σ₁ img₁ vi₁ hφ => ?_)
    obtain ⟨sa, hrun1, ⟨hax1, la', hda', hdec1⟩, hP1⟩ := hφ
    simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun1 hax1 hda' hdec1 hP1
    rw [hrdi] at hrun1 hda'
    rw [simplifyLH_eq hda] at hrun1
    have ela : la' = la := Option.some.inj (hda'.symm.trans hda)
    rw [ela] at hdec1
    rw [h14] at hP1
    have hsa32 : sa < 2 ^ 32 := lt32L hP1.imgOK hdec1
    have hlen1 : img₁.us.length = x.img.us.length := hP1.grow.len
    have hsacc1 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img₁ :=
      StoreAcc2.of_geom hsa hP1.grow.len hP1.grow.tabs hP1.grow.keep
    have hrB1 : RdOK s.regs.r15.toBitVec (4 * img₁.us.length) := hsacc1.2.1
    have hdb1 : σ₁.store.decodeL b = some lb := decodeL_ext hP1.ext hdb
    have hxL1 : IsL σ₁.store xh := (isL_of_decodeL hdx).ext hP1.ext
    have hfo1 : u64At img₁.us (xh + 2) = pack a b := by
      rw [lgrow_u64 hP1.imgOK.wf2 hP1.grow hxL1 (by lia)]; exact hfo
    have hjx1 : s.regs.r13.toBitVec.toNat < img₁.us.length := by rw [h13, hlen1]; lia
    have hjx13 : s.regs.r13.toBitVec.toNat + 3 < img₁.us.length := by rw [h13, hlen1]; lia
    have hbpv := zext32 hax1 hsa32
    have hrdi2 := hi_half2 h13 hfo1 ha32 hb32
    simp only [callEntry, Reg64s.get64, Reg64s.set64, LCells, StoreCells2]
    xrun hk
    xcallHe hself with (⟨σ₁, img₁, vi₁, x.lo, x.lim⟩ : LArgs V) (frame := F2)
    case hd => decide
    case hmem =>
      simp only [SimpW.simpBelow, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LCells,
        StoreCells2]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => rfl
    case hargs =>
      simp only [SimpW.simpBelow, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨⟨hP1.imgOK, hP1.tabs, hP1.ls, hlim, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by rw [hrdi2]; lia,
        by rw [hrdi2, hdb1]; rfl⟩, by rw [hrdi2]; lia⟩
    case hacc =>
      simp only [SimpW.simpBelow, simpC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hsacc1, by rw [h14]; exact hP1.tacc, ?_⟩
      have h48 := StackArea.below (n := 48) hst (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h48
      exact h48
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 -
          (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) = 0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> rw [e] <;> simp
    case hend =>
      intro ra' a' s'' hends hm'
      exact Runs.done (Or.inl (lv_exh (R := R) hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
        hends.2.2.2.1 (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2) (Zeroness.any_of (by xent) hm')))
    case hret =>
      intro s'' _
      refine wpS_open3 (fun σ₂ img₂ vi₂ hφ => ?_)
      obtain ⟨sb, hrun2, ⟨hax2, lb', hdb', hdec2⟩, hP2⟩ := hφ
      simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun2 hax2 hdb' hdec2 hP2
      rw [hrdi2] at hrun2 hdb'
      rw [simplifyLH_eq hdb1] at hrun2
      have elb : lb' = lb := Option.some.inj (hdb'.symm.trans hdb1)
      rw [elb] at hdec2
      rw [h14] at hP2
      have hP12 := hP1.trans hP2
      have hsb32 : sb < 2 ^ 32 := lt32L hP2.imgOK hdec2
      have hdsa2 : σ₂.store.decodeL sa = some (Level.simplify la) := decodeL_ext hP2.ext hdec1
      have hlen2 : img₂.us.length = x.img.us.length := hP12.grow.len
      have hsacc2 : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img₂ :=
        StoreAcc2.of_geom hsa hP12.grow.len hP12.grow.tabs hP12.grow.keep
      have hrB2 : RdOK s.regs.r15.toBitVec (4 * img₂.us.length) := hsacc2.2.1
      have hxL2 : IsL σ₂.store xh := hxL1.ext hP2.ext
      have htop1 := hP1.grow.top
      have hw2 : img₂.us.getD xh 0 = x.img.us.getD xh 0 := by
        have e1 := lgrow_node (d := 0) hP2.imgOK.wf2 hP2.grow hxL2 (by lia) (by lia)
        have e2 := lgrow_node (d := 0) hP1.imgOK.wf2 hP1.grow hxL1 (by lia) (by lia)
        simp only [Nat.add_zero] at e1 e2
        exact e1.trans e2
      have htag2 := htagx
      rw [show hdrAt x.img.us xh = hdrAt img₂.us xh by unfold hdrAt; rw [hw2]] at htag2
      have hjx2 : s.regs.r13.toBitVec.toNat < img₂.us.length := by rw [h13, hlen2]; lia
      have hX2 := tag8 (us := img₂.us) h13 hx32 htag2
      simp only [callEntry, Reg64s.get64, Reg64s.set64, LCells, StoreCells2]
      xrun hk
      ·
        rename_i hne18
        rw [hX2] at hne18
        obtain ⟨hvi1, hvi2⟩ : vx = .imax a b ∧ lx = .imax la lb := by
          rcases hcase with ⟨h1, -⟩ | h2
          · rw [h1] at hne18
            simp only [tagOf] at hne18
            exact absurd hne18 (by decide)
          · exact h2
        subst hvi1
        subst hvi2
        xcut (.imax σ₂ img₂ vi₂ 0)
        · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hargs', hacc', hg, hun, hbx, hnone⟩, kk, xh, la, lb, a, b,
            sa, sb, ⟨h12, h13, hchain, hkx, hdx⟩, hvxv, hbpv, zext32 hax2 hsb32, hsa32, hsb32, hdsa2, hdec2,
            hP12, fun c σ₃ h3 => walk_imax hvxv hrun1 hrun2 h3, fun h => absurd h (by lia),
            fun h => absurd h (by lia)⟩
        · simp only [SMem, LCells, StoreCells2, memRegion_zero] at hm ⊢
          rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia), ← h14, ← h15]
          xsep hm
        · lia
      ·
        rename_i h18
        rw [hX2] at h18
        obtain ⟨hvm1, hvm2⟩ : vx = .max a b ∧ lx = .max la lb := by
          rcases hcase with h1 | ⟨h2, -⟩
          · exact h1
          · rw [h2] at h18
            simp only [tagOf] at h18
            exact absurd h18 (by decide)
        subst hvm1
        subst hvm2
        have hesi := zext32 hax2 hsb32
        xcallHe hcomb with (⟨σ₂, img₂, vi₂, x.lo, x.lim⟩ : LArgs V) (frame := F3)
        case hd => decide
        case hmem =>
          simp only [combC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LCells, StoreCells2]
          rw [memRegion_zero]
          xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          simp only [combC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          exact ⟨hP12.imgOK, hP12.tabs, hP12.ls, hlim, by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
            ⟨by rw [hbpv]; lia, by rw [hbpv, hdsa2]; rfl⟩, ⟨by rw [hesi]; lia, by rw [hesi, hdec2]; rfl⟩⟩
        case hacc =>
          simp only [combC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine ⟨hsacc2, by rw [h14]; exact hP12.tacc, ?_⟩
          have h48 := StackArea.below (n := 48) hst (by lia)
          rw [hsp, show s.regs.rsp.toBitVec + 40#64 - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
            at h48
          exact h48
        case hstk =>
          show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
          have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 -
              (t.regs.rsp.toBitVec - BitVec.ofNat 64 48) = 0#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> rw [e] <;> simp
        case hend =>
          intro ra' a' s3 hends hm'
          exact Runs.done (Or.inl (lv_exh (R := R) hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
            hends.2.2.2.1 (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2) (Zeroness.any_of (by xent) hm')))
        case hret =>
          intro s3 _
          refine wpS_open3 (fun σ₃ img₃ vi₃ hφ => ?_)
          obtain ⟨cc, hrun3, ⟨hax3, la2, lb2, hd1, hd2, hdec3⟩, hP3⟩ := hφ
          simp only [afterCall, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hrun3 hax3 hd1 hd2 hdec3 hP3
          rw [hbpv, hesi] at hrun3
          rw [hbpv] at hd1
          rw [hesi] at hd2
          have e1 : la2 = Level.simplify la := Option.some.inj (hd1.symm.trans hdsa2)
          have e2 : lb2 = Level.simplify lb := Option.some.inj (hd2.symm.trans hdec2)
          rw [e1, e2] at hdec3
          rw [h14] at hP3
          rw [combLH_eq hdsa2] at hrun3
          have hc32 : cc < 2 ^ 32 := lt32L hP3.imgOK hdec3
          simp only [callEntry, Reg64s.get64, Reg64s.set64, LCells, StoreCells2]
          xrun hk
          xcut (.wrapq σ₃ img₃ vi₃)
          · exact ⟨⟨hsp, hal, h14, h15, rfl, hkept, hargs', hacc', hg, hun, hbx, hnone⟩, kk, xh, cc,
              .max la lb, ⟨h12, h13, hchain, hkx, hdx⟩, hax3, hc32, walk_max hvxv hrun1 hrun2 hrun3, hdec3,
              hP12.trans hP3⟩
          · simp only [SMem, LCells, StoreCells2, memRegion_zero] at hm ⊢
            rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia), ← h14, ← h15]
            xsep hm

set_option maxHeartbeats 4000000 in
theorem r_imax0 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat)
    (hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining"))
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ₂ : RState) (img₂ : StoreImg2) (vi₂ : V.Img) :
    (SimpW.scuts V (n + 1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 0) := by
  xenter hk
  obtain ⟨hF, kk, xh, la, lb, a, b, sa, sb, hch, hvx, hbp, hsi, hsa32, hsb32, hdsa, hdsb, hP, hrun, -, -⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hg, hun, hbx, hnone⟩ := hF
  obtain ⟨h12, h13, hchain, hkx, hdx⟩ := hch
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC] at hst hu hsa hva
  simp only [SMem, LCells, StoreCells2]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hlen2 : img₂.us.length = x.img.us.length := hP.grow.len
  have hrB : RdOK s.regs.r15.toBitVec (4 * img₂.us.length) := by
    rw [hlen2]; exact hsa.2.1
  obtain ⟨vsa, hvsa⟩ := viewL_some_of_decodeL hdsa
  obtain ⟨hlensa, htagsa, hfosa⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hP.imgOK.wf2 hP.imgOK.arena hvsa
  have hjsa : s.regs.rbp.toBitVec.toNat < img₂.us.length := by lia
  have hjsa3 : s.regs.rbp.toBitVec.toNat + 3 < img₂.us.length := by lia
  have hXa := tag8 (us := img₂.us) hbp hsa32 htagsa
  xrun hk
  ·
    rename_i hn16 hn17
    rw [hXa] at hn16 hn17
    have hz := tag_n16 hn16
    have hs := tag_n17 hn17
    xcut (.imax σ₂ img₂ vi₂ 1)
    · exact ⟨hF', kk, xh, la, lb, a, b, sa, sb, ⟨h12, h13, hchain, hkx, hdx⟩, hvx, hbp, hsi, hsa32, hsb32,
        hdsa, hdsb, hP, hrun, fun _ => ⟨dec_nz hdsa hvsa hz, dec_nsucc hdsa hvsa hs .zero⟩,
        fun h => absurd h (by lia)⟩
    · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia
  ·
    rename_i hn16 h17
    rw [hXa] at hn16 h17
    have hz := tag_n16 hn16
    obtain ⟨c, e⟩ := tag_17 h17
    subst e
    obtain ⟨l', hl', hclt, hdc⟩ := dec_succ hdsa hvsa
    have hc32 : c < 2 ^ 32 := lt32L hP.imgOK hdc
    replace hfosa : u64At img₂.us (sa + 2) = pack c 0 := hfosa
    have hrax := lo_half2 hbp hfosa hc32 (by lia)
    obtain ⟨vc, hvc⟩ := viewL_some_of_decodeL hdc
    obtain ⟨hlenc, htagc, -⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hP.imgOK.wf2 hP.imgOK.arena hvc
    obtain ⟨rc, hrcd⟩ : ∃ rc : BitVec 64,
        BitVec.setWidth 64 (img₂.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32) = rc := ⟨_, rfl⟩
    rw [hrcd]
    rw [hrcd] at hrax
    have hjc : rc.toNat < img₂.us.length := by rw [hrax]; lia
    have hXc := tag8 (us := img₂.us) hrax hc32 htagc
    xrun hk
    ·
      rename_i hcn16
      rw [hXc] at hcn16
      have hzc := dec_nz hdc hvc (tag_n16 hcn16)
      xcut (.imax σ₂ img₂ vi₂ 1)
      · refine ⟨hF', kk, xh, la, lb, a, b, sa, sb, ⟨h12, h13, hchain, hkx, hdx⟩, hvx, hbp, hsi, hsa32, hsb32,
          hdsa, hdsb, hP, hrun, fun _ => ⟨dec_nz hdsa hvsa hz, ?_⟩, fun h => absurd h (by lia)⟩
        rw [hl']; intro he; exact hzc (by simpa only [Level.succ.injEq] using he)
      · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
      · lia
    ·
      rename_i hc16
      rw [hXc] at hc16
      have ec := tag_16 hc16
      subst ec
      have h0 : Level.simplify la = .succ .zero := by rw [hl', dec_zero hdc hvc]
      xcut (.wrapq σ₂ img₂ vi₂)
      · exact ⟨hF', kk, xh, sb, .imax la lb, ⟨h12, h13, hchain, hkx, hdx⟩, zext32 hsi hsb32, hsb32,
          hrun sb σ₂ (imaxTail_01 (Or.inr h0)), by rw [simplify_imax_01 (Or.inr h0)]; exact hdsb, hP⟩
      · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
      · lia
  ·
    rename_i h16
    rw [hXa] at h16
    have e := tag_16 h16
    subst e
    have h0 : Level.simplify la = .zero := dec_zero hdsa hvsa
    xcut (.wrapq σ₂ img₂ vi₂)
    · exact ⟨hF', kk, xh, sb, .imax la lb, ⟨h12, h13, hchain, hkx, hdx⟩, zext32 hsi hsb32, hsb32,
        hrun sb σ₂ (imaxTail_01 (Or.inl h0)), by rw [simplify_imax_01 (Or.inl h0)]; exact hdsb, hP⟩
    · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia

end ConLecheX86.F2.Prove.Lvl.SimpBin

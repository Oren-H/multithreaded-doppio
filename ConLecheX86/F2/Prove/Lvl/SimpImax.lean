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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Lvl.LvlHit
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Link2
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

namespace ConLecheX86.F2.Prove.Lvl.SimpImax
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

/-! ## The `imax` arm of `Level.simplify`, after the two tests of `ls` -/

/-- The two tests of `ls` failed: `Level.simplify`'s `imax` case is the match on `rs`. -/
theorem lsimp_imax_n01 {la lb : Level} (h0 : Level.simplify la ≠ .zero)
    (h1 : Level.simplify la ≠ .succ .zero) :
    Level.simplify (.imax la lb) = (match Level.simplify lb with
      | .zero => .zero
      | .succ _ => Level.combining (Level.simplify la) (Level.simplify lb)
      | _ => .imax (Level.simplify la) (Level.simplify lb)) := by
  rw [Level.simplify]; dsimp only
  have e : (decide (Level.simplify la = .zero) || decide (Level.simplify la = .succ .zero)) = false := by
    simp only [decide_eq_false_iff_not, h0, h1, not_false_eq_true, Bool.or_self]
  rw [e]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `rs` is `zero`: the whole `imax` simplifies to `zero` (= `rs`). -/
theorem lsimp_imax_rz {la lb : Level} (h0 : Level.simplify la ≠ .zero)
    (h1 : Level.simplify la ≠ .succ .zero) (hz : Level.simplify lb = .zero) :
    Level.simplify (.imax la lb) = Level.simplify lb := by
  rw [lsimp_imax_n01 h0 h1, hz]

/-- `rs` is a `succ`: the whole `imax` simplifies to `combining ls rs`. -/
theorem lsimp_imax_rs {la lb l' : Level} (h0 : Level.simplify la ≠ .zero)
    (h1 : Level.simplify la ≠ .succ .zero) (hs : Level.simplify lb = .succ l') :
    Level.simplify (.imax la lb) = Level.combining (Level.simplify la) (Level.simplify lb) := by
  rw [lsimp_imax_n01 h0 h1, hs]

/-- `rs` is neither: the whole `imax` is `imax ls rs`. -/
theorem lsimp_imax_mk {la lb : Level} (h0 : Level.simplify la ≠ .zero)
    (h1 : Level.simplify la ≠ .succ .zero) (hz : Level.simplify lb ≠ .zero)
    (hs : ∀ l', Level.simplify lb ≠ .succ l') :
    Level.simplify (.imax la lb) = .imax (Level.simplify la) (Level.simplify lb) := by
  rw [lsimp_imax_n01 h0 h1]
  cases hr : Level.simplify lb with
  | zero => exact absurd hr hz
  | succ l' => exact absurd hr (hs l')
  | _ => rfl

/-- The two children of an `imax` node, from the handle's decode and the node's view. -/
theorem imax_kids {st : Store} {xh a b : Nat} {la lb : Level}
    (hd : st.decodeL xh = some (.imax la lb)) (hv : st.viewL? xh = some (.imax a b)) :
    a < xh ∧ b < xh ∧ st.decodeL a = some la ∧ st.decodeL b = some lb := by
  obtain ⟨a', b', hv', ha, hb, hda, hdb⟩ := decodeL_inv hd
  rw [hv] at hv'
  injection hv' with e
  injection e with e1 e2
  subst e1; subst e2
  exact ⟨ha, hb, hda, hdb⟩

/-! ## Reading the two child fields of a node (`cmpl 8(..)`, `cmpl 12(..)`: units `h + 2`, `h + 3`) -/

/-- The first child field (`cmpl 8(%r15,%r13,4), ..`: unit `h + 2`), as WordsAt2's unit rule writes the 32-bit
compare's memory operand. -/
theorem lo32_pack {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    us.getD (r.toNat + 2) 0#32 = BitVec.ofNat 32 a := by
  rw [hr]; exact (u64At_pack hf ha hb).1

/-- The second child field (`cmpl 12(%r15,%r13,4), ..`: unit `h + 3`). -/
theorem hi32_pack {us : List (BitVec 32)} {r : BitVec 64} {h a b : Nat} (hr : r.toNat = h)
    (hf : u64At us (h + 2) = pack a b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    us.getD (r.toNat + 3) 0#32 = BitVec.ofNat 32 b := by
  rw [hr]; exact (u64At_pack hf ha hb).2

/-- A 32-bit compare that is equal, as numbers. -/
theorem eq32 {w : BitVec 64} {p q : Nat} (hw : w.toNat = p) (hp : p < 2 ^ 32) (hq : q < 2 ^ 32)
    (h : BitVec.setWidth 32 w = BitVec.ofNat 32 q) : p = q := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw] at h'
  lia

/-- A 32-bit compare that is not equal, as numbers. -/
theorem ne32 {w : BitVec 64} {p q : Nat} (hw : w.toNat = p) (hp : p < 2 ^ 32) (hq : q < 2 ^ 32)
    (h : (BitVec.setWidth 32 w == BitVec.ofNat 32 q) = false) : p ≠ q := by
  intro e
  have h2 : BitVec.setWidth 32 w = BitVec.ofNat 32 q := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw]
    lia
  rw [h2, beq_self_eq_true] at h
  exact absurd h (by decide)

/-! ## `imaxTail` after the two tests of `ls` -/

/-- `rs` is `zero`: the tail answers `sb`, the state unchanged. -/
theorem imaxTail_rz {la lb : Level} {sa sb : Handle} {σ : RState} (h0 : Level.simplify la ≠ .zero)
    (h1 : Level.simplify la ≠ .succ .zero) (hz : Level.simplify lb = .zero) :
    imaxTail la lb sa sb σ = .ok (sb, σ) := by
  rw [imaxTail_n01 h0 h1, hz]
  rfl

/-- `rs` is a `succ`: the tail is `combiningLH ls sa sb`. -/
theorem imaxTail_rs {la lb l' : Level} {sa sb : Handle} {σ : RState} (h0 : Level.simplify la ≠ .zero)
    (h1 : Level.simplify la ≠ .succ .zero) (hs : Level.simplify lb = .succ l') :
    imaxTail la lb sa sb σ = combiningLHF2 (Level.simplify la) sa sb σ := by
  rw [imaxTail_n01 h0 h1, hs]

/-- `rs` is neither: the tail is the intern of `imax sa sb`. -/
theorem imaxTail_mk {la lb : Level} {sa sb : Handle} {σ : RState} (h0 : Level.simplify la ≠ .zero)
    (h1 : Level.simplify la ≠ .succ .zero) (hz : Level.simplify lb ≠ .zero)
    (hs : ∀ l', Level.simplify lb ≠ .succ l') :
    imaxTail la lb sa sb σ = internLHF2 (.imax sa sb) σ := by
  rw [imaxTail_n01 h0 h1]
  cases hr : Level.simplify lb with
  | zero => exact absurd hr hz
  | succ l' => exact absurd hr (hs l')
  | _ => rfl

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_imax1 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat)
    (hcomb : (combC V).Meets 0 (Kraken.Labels.label! "lvl_combining"))
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ₂ : RState) (img₂ : StoreImg2) (vi₂ : V.Img) :
    (SimpW.scuts V (n + 1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 1) := by
  xenter hk
  obtain ⟨hF, kk, xh, la, lb, a, b, sa, sb, ⟨h12, h13, hch, hkx, hdx⟩, hvx, hbp, hsi, hsa32, hsb32,
    hda, hdb, hP, hmod, hs1, hs2⟩ := hpre
  obtain ⟨h0a, h1a⟩ := hs1 (by lia)
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hg, hun, hbx, hnone⟩ := hF
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC, MachineData.noMem] at hst hu hsa hva
  have hlim' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hst (by lia)
  have hsN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h2 := hst.2.1
    have h3 := hg
    rw [hsp] at h2 h3 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h2 h3 ⊢
    lia
  have hok2 := hP.imgOK
  have hwf2 := hok2.wf2
  have har2 := hok2.arena
  have hdx2 : σ₂.store.decodeL xh = some (.imax la lb) := decodeL_ext hP.ext hdx
  have hvx2 : σ₂.store.viewL? xh = some (.imax a b) := hP.ext.viewL? hvx
  obtain ⟨hab, hbb, hdla, hdlb⟩ := imax_kids hdx2 hvx2
  have hx32 : xh < 2 ^ 32 := lt32L hok2 hdx2
  obtain ⟨hlenx, htagx, hfox⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hwf2 har2 hvx2
  replace hfox : u64At img₂.us (xh + 2) = pack a b := hfox
  obtain ⟨vb, hvb⟩ := viewL_some_of_decodeL hdb
  obtain ⟨hlenb, htagb, hfob⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hwf2 har2 hvb
  have hsa2 : StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec img₂ :=
    StoreAcc2.of_geom hsa hP.grow.len hP.grow.tabs hP.grow.keep
  simp only [SMem, LCells, StoreCells2]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa2
  have hrB : RdOK s.regs.r15.toBitVec (4 * img₂.us.length) := hsa2.2.1
  have hjb : s.regs.rsi.toBitVec.toNat < img₂.us.length := by lia
  have hj13 : s.regs.r13.toBitVec.toNat + 3 < img₂.us.length := by lia
  have hXb := tag8 (us := img₂.us) hsi hsb32 htagb
  have ha32 : a < 2 ^ 32 := by lia
  have hb32 : b < 2 ^ 32 := by lia
  have hpa : img₂.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := lo32_pack h13 hfox ha32 hb32
  have hpb : img₂.us.getD (s.regs.r13.toBitVec.toNat + 3) 0#32 = BitVec.ofNat 32 b := hi32_pack h13 hfox ha32 hb32
  xrun hk
  ·
    rename_i hn16 h17
    rw [hXb] at h17
    obtain ⟨cb, eb⟩ := tag_17 h17
    subst eb
    obtain ⟨lsb, elb, hcb, hdcb⟩ := dec_succ hdb hvb
    have hstA : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
      have h := StackArea.below hst (n := 48) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    have hsp8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
    xcallHe hcomb with (⟨σ₂, img₂, vi₂, x.lo, x.lim⟩ : LArgs V) (frame := F)
    case hd => decide
    case hmem =>
      simp only [combC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LCells, StoreCells2]
      rw [memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [combC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hok2, hP.tabs, hP.ls, hlim, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · show x.lo.toNat + 16 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
        rw [hsp8]; lia
      · rw [zext32 hbp hsa32]; exact hsa32
      · rw [zext32 hbp hsa32, hda]; rfl
      · rw [hsi]; exact hsb32
      · rw [hsi, hdb]; rfl
    case hacc =>
      simp only [combC, lvC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      exact ⟨hsa2, by rw [h14]; exact hP.tacc, hstA⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - 48#64) = 0#64 := by
        rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> rw [e] <;> simp
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (lv_exh hends.1 (hends.2.1.trans h14) (hends.2.2.1.trans h15)
        hends.2.2.2.1 (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2)
        (Zeroness.any_of (by xent) hm')))
    case hret =>
      intro s' _
      refine wpS_open3 (fun σ₃ img₃ vi₃ hφ => ?_)
      obtain ⟨v, hrun, ⟨hax, la', lb', hdsa, hdsb, hdv⟩, hP3⟩ := hφ
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hrun hdsa hdsb hax
      rw [zext32 hbp hsa32] at hrun hdsa
      rw [hsi] at hrun hdsb
      obtain rfl : la' = Level.simplify la := Option.some.inj (hdsa.symm.trans hda)
      obtain rfl : lb' = Level.simplify lb := Option.some.inj (hdsb.symm.trans hdb)
      have hP3' : LPost V t.regs.r14.toBitVec σ₂ σ₃ img₂ img₃ vi₃ := by rw [← h14]; exact hP3
      have hwalk : simpWalkLHF2 (.imax la lb) xh x.σ = .ok (v, σ₃) :=
        hmod v σ₃ ((imaxTail_rs h0a h1a elb).trans ((combLH_eq hda).symm.trans hrun))
      have hv32 : v < 2 ^ 32 := lt32L hP3.imgOK hdv
      xrun hk
      xcut (.wrapq σ₃ img₃ vi₃)
      · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hargs', hacc', hg, hun, hbx, hnone⟩, kk, xh, v,
          .imax la lb, ⟨h12, h13, hch, hkx, hdx⟩, hax, hv32, hwalk, ?_, hP.trans hP3'⟩
        rw [lsimp_imax_rs h0a h1a elb]
        exact hdv
      · simp only [SMem, LCells, StoreCells2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
          memRegion_zero] at hm ⊢
        rw [← h14, ← h15]
        rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
        xsep hm
      · lia
  ·
    rename_i h16
    rw [hXb] at h16
    have evb := tag_16 h16
    subst evb
    have hbz0 : Level.simplify lb = .zero := dec_zero hdb hvb
    xcut (.wrapq σ₂ img₂ vi₂)
    · exact ⟨hF', kk, xh, sb, .imax la lb, ⟨h12, h13, hch, hkx, hdx⟩, zext32 hsi hsb32, hsb32,
        hmod sb σ₂ (imaxTail_rz h0a h1a hbz0), by rw [lsimp_imax_rz h0a h1a hbz0]; exact hdb, hP⟩
    · simp only [SMem, LCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
    · lia
  ·
    rename_i hn16 hn17 hne1
    rw [hXb] at hn16 hn17
    have hbz0 : Level.simplify lb ≠ .zero := dec_nz hdb hvb (tag_n16 hn16)
    have hbs0 : ∀ l', Level.simplify lb ≠ .succ l' := dec_nsucc hdb hvb (tag_n17 hn17)
    rw [hpa] at hne1
    have hnea : sa ≠ a := ne32 hbp hsa32 ha32 hne1
    xcut (.imax σ₂ img₂ vi₂ 2)
    · exact ⟨hF', kk, xh, la, lb, a, b, sa, sb, ⟨h12, h13, hch, hkx, hdx⟩, hvx, hbp, hsi, hsa32, hsb32,
        hda, hdb, hP, hmod, fun _ => ⟨h0a, h1a⟩, fun _ => ⟨⟨hbz0, hbs0⟩, fun h => hnea h.1⟩⟩
    · simp only [SMem, LCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
    · lia
  ·
    rename_i hn16 hn17 he1 hne2
    rw [hXb] at hn16 hn17
    have hbz0 : Level.simplify lb ≠ .zero := dec_nz hdb hvb (tag_n16 hn16)
    have hbs0 : ∀ l', Level.simplify lb ≠ .succ l' := dec_nsucc hdb hvb (tag_n17 hn17)
    rw [hpb] at hne2
    have hneb : sb ≠ b := ne32 hsi hsb32 hb32 hne2
    xcut (.imax σ₂ img₂ vi₂ 2)
    · exact ⟨hF', kk, xh, la, lb, a, b, sa, sb, ⟨h12, h13, hch, hkx, hdx⟩, hvx, hbp, hsi, hsa32, hsb32,
        hda, hdb, hP, hmod, fun _ => ⟨h0a, h1a⟩, fun _ => ⟨⟨hbz0, hbs0⟩, fun h => hneb h.2⟩⟩
    · simp only [SMem, LCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
    · lia
  ·
    rename_i hn16 hn17 he1 he2
    rw [hXb] at hn16 hn17
    have hbz0 : Level.simplify lb ≠ .zero := dec_nz hdb hvb (tag_n16 hn16)
    have hbs0 : ∀ l', Level.simplify lb ≠ .succ l' := dec_nsucc hdb hvb (tag_n17 hn17)
    have hea : sa = a := eq32 hbp hsa32 ha32 (he1.trans hpa)
    have heb : sb = b := eq32 hsi hsb32 hb32 (he2.trans hpb)
    subst hea
    subst heb
    have ela : la = Level.simplify la := Option.some.inj (hdla.symm.trans hda)
    have elb : lb = Level.simplify lb := Option.some.inj (hdlb.symm.trans hdb)
    have hidx : σ₂.store.index[Node.l (NodeL.imax sa sb)]? = some xh :=
      (hwf2.index _ _).mpr (node?_of_viewL hvx2)
    have hit : imaxTail la lb sa sb σ₂ = .ok (xh, σ₂) :=
      (imaxTail_mk h0a h1a hbz0 hbs0).trans (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_hit2 hidx)
    xcut (.wrapq σ₂ img₂ vi₂)
    · refine ⟨hF', kk, xh, xh, .imax la lb, ⟨h12, h13, hch, hkx, hdx⟩, zext32 h13 hx32, hx32,
        hmod xh σ₂ hit, ?_, hP⟩
      rw [lsimp_imax_mk h0a h1a hbz0 hbs0, ← ela, ← elb]
      exact hdx2
    · simp only [SMem, LCells, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
    · lia

set_option maxHeartbeats 1000000 in
theorem r_imax2 {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat)
    (himax : (ConLecheX86.F2.Prove.Store.mkLIMaxVC V).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (σ₂ : RState) (img₂ : StoreImg2) (vi₂ : V.Img) :
    (SimpW.scuts V (n + 1) x R ra t).Region ((simpC V).Outcome 0 x R ra t) (.imax σ₂ img₂ vi₂ 2) := by
  xenter hk
  obtain ⟨hF, kk, xh, la, lb, a, b, sa, sb, ⟨h12, h13, hch, hkx, hdx⟩, hvx, hbp, hsi, hsa32, hsb32,
    hda, hdb, hP, hmod, hs1, hs2⟩ := hpre
  obtain ⟨h0a, h1a⟩ := hs1 (by lia)
  obtain ⟨⟨hbz, hbs⟩, hkeep⟩ := hs2 (by lia)
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hg, hun, hbx, hnone⟩ := hF
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC, MachineData.noMem] at hst hu hsa hva
  have hlim' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim
  have ⟨hr48, hw48⟩ := StackArea.guard (slack := 48) hst (by lia)
  have hsN : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h2 := hst.2.1
    have h3 := hg
    rw [hsp] at h2 h3 ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h2 h3 ⊢
    lia
  simp only [SMem]
  rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  xcallHe himax with (⟨σ₂.store, img₂, vi₂⟩ : MkArgs2 V) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, LCells]
    rw [memRegion_zero, h14, h15]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hP.imgOK, hP.tabs, ?_, ?_⟩
    · rw [zext32 hbp hsa32, hda]; rfl
    · rw [hsi, hdb]; rfl
  case hacc =>
    simp only [ConLecheX86.F2.Prove.Store.mkLIMaxVC, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h14, h15]
    exact ⟨StoreAcc2.of_geom hsa hP.grow.len hP.grow.tabs hP.grow.keep, hP.tacc, trivial⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    have e : s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 0 - (t.regs.rsp.toBitVec - 48#64) = 0#64 := by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    refine ⟨hr48.within ?_, hw48.within ?_⟩ <;> rw [e] <;> simp
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (lv_exh (hends.1 ▸ ConLecheX86.Prove.Exit.GiveUp.exhausted)
      (hends.2.2.1.trans h14) (hends.2.2.2.1.trans h15) hends.2.2.2.2.1
      (ConLecheX86.Prove.Exit.kept_trans hkept hends.2.2.2.2.2) (Zeroness.any_of (by xent) hm')))
  case hret =>
    intro s' _
    refine wpS_open3 (fun st' img' vi' hφ => ?_)
    obtain ⟨hmk, hok', hvok', hva', hgr, hfresh, -⟩ := hφ
    simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk
    rw [zext32 hbp hsa32, hsi] at hmk
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkLIMax2_spec_WF2 hP.imgOK.wf2 hda hdb hmk
    have hi : σ₂.store.intern2 (.l (.imax sa sb)) = some (s'.regs.rax.toBitVec.toNat, st') := hmk
    have hc32 := lt32L hok' hdec
    have hva2 : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hva'
    have hP2 : LPost V t.regs.r14.toBitVec σ₂ { σ₂ with store := st' } img₂ img' vi' :=
      LPost.intern hP.ls hP.imgOK (by simp only [KidsOK, hda, hdb, Option.isSome_some, and_self]) hi hok' hvok'
        hva2 hgr (hfresh 2 (by simp))
    xrun hk
    xcut (.wrapq { σ₂ with store := st' } img' vi')
    · refine ⟨⟨hsp, hal, h14, h15, rfl, hkept, hargs', hacc', hg, hun, hbx, hnone⟩, kk, xh,
        s'.regs.rax.toBitVec.toNat, .imax la lb, ⟨h12, h13, hch, hkx, hdx⟩, rfl, hc32,
        hmod _ _ ((imaxTail_mk h0a h1a hbz hbs).trans (ConLecheX86.F2.Prove.Lvl.LvlC.internLH_ok hi)), ?_, hP.trans hP2⟩
      rw [lsimp_imax_mk h0a h1a hbz hbs]
      exact hdec
    · simp only [SMem, LCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero] at hm ⊢
      rw [Zeroness.split8 (r := s.regs.rsp.toBitVec) (by lia)]
      rw [h14, h15] at hm
      xsep hm
    · lia

end ConLecheX86.F2.Prove.Lvl.SimpImax

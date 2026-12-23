import ConLecheX86.F2.Prove.F11.DpinsR5
import ConLecheX86.F2.Prove.F11.DpinsECCuts
import ConLecheX86.F2.Prove.F11.Code.IbTargetPins
import ConLecheX86.F2.Prove.F11.DpinsCallees
import ConLecheX86.F2.Prove.F11.DpinsCuts
import ConLecheX86.F2.Prove.F11.DpinsSpec
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.LpsEq
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenLemmas
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.DpinsR5
import ConLecheX86.Prove.F11.DpinsCuts
import ConLecheX86.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F1.Decl (BlockAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO pointsToWords32RO_nil pointsToWords32RO_cons)

namespace ConLecheX86.F2.Prove.F11.Pins.EC
open_if_ns ConLecheX86.Prove.F11.Pins.EC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Pins

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.Code.IbTargetPins (code)

variable [XHost] (T : TierI)

open ConLecheX86.F2.Prove.F11.Pins.R5

theorem r_mkE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (want : List Handle) (σ1 : RState) (n0 : Handle) (σ2 : RState) (i : Nat) (acc : List Handle) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.mk w g want σ1 n0 σ2 i acc) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨hcom, hst4, hn0, hlive, hown, hcnt, h13, hbp, hi, hlv, hmap, hhold⟩ := hpre
  obtain ⟨hsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom, hlists⟩ := id hcom
  have hnR : a.a.p.recs.length < 2 ^ 32 := by
    rw [← hwok.2.2.2.1]; exact (lo32 a.a.hdr 1).isLt
  have hhl : 0 < a.a.hdr.length := by rw [hwok.1]; decide
  have hA : (auxR a.a.p).length < 2 ^ 32 := by omega
  obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [hsp]; exact BitVec.add_sub_cancel _ _
  have hstk := harea.guard (slack := 72) (by omega)
  have hstk : StackAt 72 t.regs.rsp.toBitVec := hstk
  unfold StackAt at hstk
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec from hts] at hstk
  xrun hk
  case ht =>
    rename_i hge
    rw [ConLecheX86.Prove.F11.Pins.R5.ult32_iff hbp h13 (by omega) hA] at hge
    have hiA : i = (auxR a.a.p).length := by simp only [decide_eq_false_iff_not] at hge; omega
    refine ConLecheX86.Prove.F11.Pins.R5.wpS_sat (fun m hm => memC_hdr0 T hrbx hhl hm) ?_
    simp only [MemC, FrameM, Slot24, Slot32, SlotB, W.cells]
    have hrdpa : RdOK s.regs.rbx.toBitVec 72 := hrbx ▸ hwacc.1
    obtain ⟨hsr, hsw⟩ := hstk
    xrun hk
    xcut (.auxall w g acc n0 0)
    · refine ⟨?_, henv⟩
      unfold pre
      have hacl : acc.length = (auxR a.a.p).length := by
        rw [mapM_ok_length _ _ hmap, List.length_range, hiA]
      refine ⟨hcom, ⟨⟨want, σ1, n0, σ2, hst4, hiA ▸ hmap⟩, hacl, hlv, hiA ▸ hhold, hn0, hown, hcnt⟩, rfl, ?_, h13,
        rfl, Nat.zero_le _, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 0 0#64))).toNat = a.a.p.k
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hwok.2.1
    · exact SepProp.Satisfies.drop_left hm
    · simp only [meas, stg, Nat.sub_zero]
      have hb := Nat.mul_le_mul (Nat.le_of_lt hA) (show a.a.p.recs.length + 2 ≤ 2 ^ 32 + 2 by omega)
      omega
  · rename_i hlt
    rw [ConLecheX86.Prove.F11.Pins.R5.ult32_iff hbp h13 (by omega) hA] at hlt
    have hiA : i < (auxR a.a.p).length := by simpa using hlt
    refine ConLecheX86.Prove.F11.Pins.R5.exitS_sat_ex (memC_buf_open T a w R ra t g _ _ _) (fun bs => ConLecheX86.Prove.F11.Pins.R5.exitS_sat_pure fun hbl => ?_)
    xcut (.dig w g want σ1 n0 σ2 i acc (i + 1) 16 bs)
    · refine ⟨?_, henv⟩
      unfold pre
      refine ⟨hcom, hst4, hn0, hlive, hown, hcnt, h13, hbp, hiA, hlv, hmap, hhold, rfl, Nat.le_refl _, hbl, ?_,
        Nat.succ_pos _, Nat.le_refl _, rfl, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rbp.toBitVec + 1#64))).toNat = i + 1
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, hbp, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i + 1 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)]
      · rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    · exact hm
    · simp only [meas, stg]
      have := decBytes_length_le (n := i + 1) (by omega)
      omega

theorem r_digE {k : Nat} (hk : XInfixAt code k) {nd : Nat} (H : Hyps T nd) (a : IArgs T PinsA)
    (R : SepProp) (ra : Int64) (t : MachineData) (w : W) (g : G T) (want : List Handle) (σ1 : RState) (n0 : Handle) (σ2 : RState) (i : Nat) (acc : List Handle) (q p : Nat) (buf : List (BitVec 8)) :
    (cutsE T nd a R ra t).Region ((pinsEC T nd).Outcome 0 a R ra t) (.dig w g want σ1 n0 σ2 i acc q p buf) := by
  xenter hk
  obtain ⟨hpre, henv⟩ := hpre
  change g.x.env = a.x.env at henv
  obtain ⟨hcom, hst4, hn0, hlive, hown, hcnt, h13, hbp, hi, hlv, hmap, hhold, hrdi, hp, hbl, hrax, hq0, hqi, hrcx,
    hdec⟩ := hpre
  obtain ⟨hsp, hrbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep, hgeo, hka,
    hext, hφ, hext_pk, hrt, hroom, hlists⟩ := id hcom
  have hnR : a.a.p.recs.length < 2 ^ 32 := by
    rw [← hwok.2.2.2.1]; exact (lo32 a.a.hdr 1).isLt
  have hA : (auxR a.a.p).length < 2 ^ 32 := by omega
  have hd10 := decBytes_length_le (n := i + 1) (by omega)
  have hdq := decBytes_length_pos q
  have hlen := congrArg List.length hdec
  rw [List.length_append, List.length_drop, hbl] at hlen
  have hp7 : 7 ≤ p := by omega
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra0, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 80) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [hsp]; exact BitVec.add_sub_cancel _ _
  have hstk := harea.guard (slack := 72) (by omega)
  have hstk : StackAt 72 t.regs.rsp.toBitVec := hstk
  unfold StackAt at hstk
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec from hts] at hstk
  obtain ⟨hsr, hsw⟩ := hstk
  have hrspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [hsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hrdiN : s.regs.rdi.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + p := by
    rw [hrdi, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p < 2 ^ 64 by omega)]
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hq32 : q < 2 ^ 32 := by omega
  have hd := ConLecheX86.Prove.F11.Pins.R5.dig_byte hrax hq32 hrcx
  simp only [mem]
  rw [R3.memC_list]
  simp only [R3.MemCL, FrameM, Slot24, Slot32, SlotB]
  rw [ConLecheX86.Prove.F11.Pins.R5.bytes_split s.regs.rsp.toBitVec buf (p - 1) (by omega), show p - 1 + 1 = p by omega]
  xrun hk
  case ht =>
    rename_i hne
    have hq10 : q / 10 ≠ 0 := by
      intro h0
      have : (BitVec.setWidth 32 s.regs.rax.toBitVec / BitVec.setWidth 32 s.regs.rcx.toBitVec) = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        have := ConLecheX86.Prove.F11.Pins.R5.dig_quot hrax hq32 hrcx
        simp only [BitVec.toNat_setWidth] at this
        rw [Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at this
        rw [this, h0]; rfl
      rw [this] at hne; exact absurd hne (by decide)
    have hqg : 10 ≤ q := by
      rcases Nat.lt_or_ge q 10 with h | h
      · exact absurd (Nat.div_eq_of_lt h) hq10
      · exact h
    rw [hd]
    xcut (.dig w g want σ1 n0 σ2 i acc (q / 10) (p - 1) (buf.take (p - 1) ++ digB (q % 10) :: buf.drop p))
    · refine ⟨?_, henv⟩
      unfold pre
      refine ⟨hcom, hst4, hn0, hlive, hown, hcnt, h13, hbp, hi, hlv, hmap, hhold, ?_, by omega, ?_, ?_,
        Nat.pos_of_ne_zero hq10, by omega, hrcx, ?_⟩
      · show s.regs.rdi.toBitVec - 1#64 = s.regs.rsp.toBitVec + BitVec.ofNat 64 (p - 1)
        rw [hrdi]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := s.regs.rsp.toBitVec.isLt
        omega
      · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, hbl]; omega
      · exact ConLecheX86.Prove.F11.Pins.R5.dig_quot hrax hq32 hrcx
      · rw [List.drop_append_of_le_length (by simp only [List.length_take, hbl]; omega),
          List.drop_eq_nil_of_le (by simp only [List.length_take, hbl]; omega), List.nil_append, hdec,
          decBytes_ge hqg, List.append_assoc]
        rfl
    · simp only [mem]
      rw [R3.memC_list]
      simp only [R3.MemCL, FrameM, Slot24, Slot32, SlotB]
      rw [ConLecheX86.Prove.F11.Pins.R5.bytes_mid, List.length_take, Nat.min_eq_left (by omega), show p - 1 + 1 = p by omega]
      xsep hm
    · simp only [meas, stg]
      rw [decBytes_ge hqg, List.length_append]
      simp only [List.length_singleton]
      omega
  case h.hdx => rfl
  case h.hd0 =>
    intro h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_setWidth] at this
    simp [Reg64s.get64, hrcx] at this
  rename_i hz
  have hq10 : q < 10 := by
    have := ConLecheX86.Prove.F11.Pins.R5.dig_quot hrax hq32 hrcx
    rw [hz] at this
    simp at this
    omega
  have hdq1 : decBytes q = [digB q] := decBytes_lt hq10
  rw [Nat.mod_eq_of_lt hq10] at hd
  rw [hd]
  have hA5 : s.regs.rsp.toBitVec + BitVec.ofNat 64 (p - 5) = s.regs.rdi.toBitVec - 5#64 := by
    rw [hrdi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := s.regs.rsp.toBitVec.isLt
    omega
  have et : List.take (p - 1) buf = List.take (p - 5) buf ++ List.take 4 (List.drop (p - 5) buf) := by
    rw [← List.take_add]; congr 1; omega
  rw [et, pointsToBytes_append, List.length_take, Nat.min_eq_left (show p - 5 ≤ buf.length by omega), hA5]
  refine ConLecheX86.Prove.F11.Pins.R5.wpS_swap (X := (s.regs.rdi.toBitVec - 5#64) ↦ₛ List.take 4 (List.drop (p - 5) buf))
    (Y := memRegion (s.regs.rdi.toBitVec - 5#64) 4) (by xent) ?_ ?_
  · have := pointsToBytes_memRegion (s.regs.rdi.toBitVec - 5#64) (List.take 4 (List.drop (p - 5) buf))
    rwa [List.length_take, List.length_drop, hbl, Nat.min_eq_left (by omega)] at this
  xrun hk
  have hstr : strBytes s!"rec_{i + 1}" = [0x72#8, 0x65#8, 0x63#8, 0x5f#8] ++ digB q :: List.drop p buf := by
    rw [strBytes_rec_n, hdec, hdq1]; rfl
  have hslen : (strBytes s!"rec_{i + 1}").length = 21 - p := by
    rw [hstr]; simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop, hbl]; omega
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; bv_omega]
      at this
  r5callKF2 H.his with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
    ⟨s.regs.rdi.toBitVec - 5#64, s!"rec_{i + 1}"⟩⟩ : KArgs T.V StrA) (frame := F1)
  case hmem =>
    refine SepProp.entails_trans (Q := (((s.regs.rdi.toBitVec - 5#64) ↦₃₂ 1600349554#32) ∗
      ((s.regs.rsp.toBitVec + BitVec.ofNat 64 (p - 1)) ↦₈ digB q) ∗
      ((s.regs.rsp.toBitVec + BitVec.ofNat 64 p) ↦ₛ List.drop p buf)) ∗ _) (by xent) ?_
    refine SepProp.entails_trans (SepProp.sepConj_mono_left (ConLecheX86.Prove.F11.Pins.R5.join_rec (by decide) ?_ ?_)) ?_
    · rw [hrdi]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      omega
    · rw [hrdi]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      omega
    rw [← hstr]
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_⟩
    · simp [callEntry, Reg64s.get64, Reg64s.set64]
    · rw [hslen]
      simp only [callEntry, Reg64s.get64, Reg64s.set64]
      show (s.regs.rsp.toBitVec + 16#64 - (s.regs.rdi.toBitVec - 5#64)).toNat = 21 - p
      rw [hrdi]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt
      omega
  case hrep => exact hrep
  case hn => exact Nat.le_trans hφ hφt
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hacc => exact hka
  case hxacc =>
    show RdOK (s.regs.rdi.toBitVec - 5#64) (strBytes s!"rec_{i + 1}").length
    rw [hslen, ← hA5]
    exact hsr.sub (p - 5) (21 - p) (by omega)
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (ConLecheX86.Prove.F11.Pins.R5.toEnd2 (by xent) hm')))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
  case hret =>
    intro s1 v1 τ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    r5callKF2 H.hns with (⟨a.S, a.B, a.fe, x1, τ1, φ1, false, a.lo, a.lim, ⟨n0, v1⟩⟩ : KArgs T.V NS) (frame := F2)
    case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
    case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, ConLecheX86.Link.isSome_decodeN_ext hext1 hlive, hres1.2⟩
      · show (BitVec.setWidth 64 (BitVec.ofNat 32 n0)).toNat = n0
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hn0, Nat.mod_eq_of_lt (Nat.lt_trans hn0 (by decide))]
      · exact hres1.1
    case hrep => exact hrep1
    case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1
    case hxacc => trivial
    case harea => exact harea8
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept (ConLecheX86.Prove.F11.Pins.R5.toEnd2 (by xent) hm')))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
    case hret =>
      intro s2 v2 τ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      have hwL : WrOK g.L (4 * g.lv.length) := ConLecheX86.Prove.F11.Pins.R5.list_wr hra0.2.2.2 hlists hroom.le2
      have hiL : i < g.lv.length := by omega
      xrun hk
      have hm1' : Red.runW (·.internSC2 s!"rec_{i + 1}") g.σ = .ok (v1, τ1) := hm1
      have hm2' : Red.runW (·.mkNStr2 n0 v1) τ1 = .ok (v2, τ2) := hm2
      have hacl : acc.length = i := by rw [mapM_ok_length _ _ hmap, List.length_range]
      have hv2 : v2 < 2 ^ 32 := ConLecheX86.F2.Prove.F11.Pins.R5.lt32_of_decodeN' hrep2.1.wf hres2.2
      have hv2' : (BitVec.setWidth 32 s2.regs.rax.toBitVec).toNat = v2 := by
        have h1 : s2.regs.rax.toBitVec.toNat = v2 := hres2.1
        rw [BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt hv2]
      rw [hbp]
      xcut (.mk w ⟨τ2, x2, φ2, g.top, g.L, g.lv.set i (BitVec.setWidth 32 s2.regs.rax.toBitVec)⟩ want σ1 n0 σ2
        (i + 1) (acc ++ [v2]))
      · refine ⟨?_, (kgeom_env hgeo2).trans ((kgeom_env hgeo1).trans henv)⟩
        unfold pre
        refine ⟨⟨hsp, hrbx, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwok, hwacc, hrep2,
          ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (hgeo1.trans hgeo2)), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka (hgeo1.trans hgeo2),
          hext.trans (hext1.trans hext2), Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1.trans hext2) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)), hrt, hroom,
          ⟨hlists.1, by rw [List.length_set]; exact hlists.2.1, hlists.2.2⟩⟩, hst4, hn0,
          ConLecheX86.Link.isSome_decodeN_ext hext2 (ConLecheX86.Link.isSome_decodeN_ext hext1 hlive), hown, hcnt,
          h13, ?_, by omega, by rw [List.length_set]; exact hlv,
          mapM_range_succ _ i hmap (genName_ok T hm1' hm2'), ConLecheX86.Prove.F11.Pins.R5.holds_set hhold hacl hiL hv2'⟩
        show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec + 1#32)).toNat = i + 1
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, hbp, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show i + 1 < 2 ^ 32 by omega),
          Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)]
      · simp only [mem]
        rw [R3.memC_list]
        simp only [R3.MemCL, FrameM, Slot24, Slot32, SlotB, List.length_set]
        refine SepProp.Satisfies.mono ?_ hm
        refine SepProp.entails_trans (Q := ((s.regs.rsp.toBitVec ↦ₛ List.take (p - 5) buf) ∗
          ((s.regs.rdi.toBitVec - 5#64) ↦ₛ strBytes s!"rec_{i + 1}")) ∗ _) (by xent) ?_
        refine SepProp.entails_trans (SepProp.sepConj_mono_left (ConLecheX86.Prove.F11.Pins.R5.buf_join ?_ ?_)) ?_
        · rw [List.length_take, Nat.min_eq_left (show p - 5 ≤ buf.length by omega), hA5]
        · rw [List.length_take, Nat.min_eq_left (show p - 5 ≤ buf.length by omega), hslen]; omega
        xent
      · simp only [meas, stg]
        rw [hdq1]
        simp only [List.length_singleton]
        omega

end ConLecheX86.F2.Prove.F11.Pins.EC

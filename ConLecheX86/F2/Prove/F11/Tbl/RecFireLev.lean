import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.KCallO
import X86WP.Heap.Words
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.Tbl.RecFireLev
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

/-- A u32 cell of the arena's unit list: unit `i`, the cell `e` beside the rest `Q`. -/
theorem lev_u32_of_words {B e : BitVec 64} {us : List (BitVec 32)} {i : Nat} (hi : i < us.length)
    (he : e = B + BitVec.ofNat 64 (4 * i)) :
    ∃ Q : SepProp, (X86WP.Heap.pointsToWords32 B us) = (e ↦₃₂ us.getD i 0#32) ∗ Q := by
  refine ⟨(X86WP.Heap.pointsToWords32 B (us.take i)) ∗
    (X86WP.Heap.pointsToWords32 (B + BitVec.ofNat 64 (4 * i) + 4#64) (us.drop (i + 1))), ?_⟩
  rw [he]
  exact X86WP.Heap.WordList.words32_cell B us i hi

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_lev {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T RfA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : NG T) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.lev g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hN, hrun, hps, hσ, hj, hrt, hcx,
    hdx, h8, hbp, h13⟩ := hpre
  obtain ⟨⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrtle, hroom⟩, hext1, hext2, hgaa, hldom, hls, hlargs, hlps, hargs32,
    hlv32, hfr1, hfr8, hfrl, hfrt⟩ := id hN
  have hfbge : 16 + 4 * g.lvls.length ≤ ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g := by simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb, fbOf]; omega
  have hrl := a.rl.isLt
  have hr8n : s.regs.r8.toBitVec.toNat = g.fr.toNat + 8 + 4 * g.j := by
    rw [h8]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨-, hra, -, -⟩ := id hacc
  have hwr8 : WrOK s.regs.r8.toBitVec (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * g.j) := by
    have h1 := hra.2.2.2.sub (g.fr.toNat - a.rt.toNat + 8 + 4 * g.j) (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * g.j) (by omega)
    have e : s.regs.r8.toBitVec = a.rt + BitVec.ofNat 64 (g.fr.toNat - a.rt.toNat + 8 + 4 * g.j) := by
      apply X86WP.eq_add_of_toNat
      rw [BitVec.toNat_sub, hr8n]
      have := a.rt.isLt
      omega
    rw [e]; exact h1
  have hwr4 : WrOK s.regs.r8.toBitVec 4 := by
    have := hwr8.sub 0 4 (by omega); simpa using this
  delta Saved Rest Loc3
  xrun hk
  case h.hf =>
    rename_i af hnz
    have hlt : g.j < g.lvls.length := by
      have hne : s.regs.rcx.toBitVec ≠ 0#64 := by simpa using hnz
      have h0 : s.regs.rcx.toBitVec.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    rw [hσ] at hrep
    obtain ⟨-, hlvv, hlsb, -, -⟩ := lsnode hrep.1.wf2 hrep.1.arena hls
    dsimp only [Handle] at hlsb
    have hcap : g.x.img.us.length ≤ 2 ^ 32 := by rw [hrep.1.arena.len]; exact hrep.1.wf2.cap_le
    have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
    rw [hB15] at hdx
    have hrdx : s.regs.rdx.toBitVec = a.B + BitVec.ofNat 64 (4 * (g.us + 4 + g.j)) := by
      rw [X86WP.eq_add_of_toNat hdx]; congr 2; omega
    obtain ⟨Q, hQ⟩ := lev_u32_of_words (us := g.x.img.us) (e := s.regs.rdx.toBitVec) (i := g.us + 4 + g.j)
      (by omega) hrdx
    have hlv : g.x.img.us.getD (g.us + 4 + g.j) 0#32 = BitVec.ofNat 32 g.lvls[g.j] := by
      apply BitVec.eq_of_toNat_eq
      rw [show (0#32 : BitVec 32) = 0 from rfl, hlvv g.j hlt, BitVec.toNat_ofNat]
      have := (g.x.img.us.getD (g.us + 4 + g.j) 0).isLt
      rw [hlvv g.j hlt] at this
      omega
    rw [hlv] at hQ
    have hrd : RdOK s.regs.rdx.toBitVec 4 := by
      have h1 := (hka.1.2.1).sub (4 * (g.us + 4) + 4 * g.j) 4 (by omega)
      rwa [← X86WP.eq_add_of_toNat hdx] at h1
    rw [kcells_at (B' := a.B) rfl, hQ, ConLecheX86.Prove.F11.Tbl.RecFire.lev_split4 s.regs.r8.toBitVec _ (by omega) (by omega)]
    have hdxn : 4 * (g.us + 4) + 4 * g.j + 4 < 2 ^ 64 := by dsimp only [Handle]; omega
    xrun hk
    xcut (.lev { g with j := g.j + 1 })
    · refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hN, hrun, hps, hσ, ?_, hrt,
        ?_, ?_, ?_, hbp, h13⟩
      · show g.j + 1 ≤ g.lvls.length
        omega
      · show (s.regs.rcx.toBitVec - 1#64).toNat = g.lvls.length - (g.j + 1)
        rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
        have := s.regs.rcx.toBitVec.isLt
        omega
      · show (s.regs.rdx.toBitVec + 4#64 - s.regs.r15.toBitVec).toNat = 4 * (g.us + 4) + 4 * (g.j + 1)
        rw [hB15, ConLecheX86.Prove.F11.Tbl.RecFire.lev_sub_add4 hdx hdxn]
        dsimp only [Handle]
        omega
      · show s.regs.r8.toBitVec + 4#64 = g.fr + 8#64 + BitVec.ofNat 64 (4 * (g.j + 1))
        rw [h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · delta Saved Rest Loc3
      dsimp only
      rw [kcells_at (B' := a.B) rfl, hQ, ConLecheX86.Prove.F11.Tbl.RecFire.lev_ib_snoc _ _ _ hlt, ← h8,
        show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a { g with j := g.j + 1 } - 8 - 4 * (g.j + 1) = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * g.j - 4 by
          simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb, ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np]; omega]
      xsep hm
    · show g.lvls.length - (g.j + 1) + ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 4 < g.lvls.length - g.j + ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 4
      omega
  case ht =>
    rename_i af1 hz af2 h4
    have hjn : g.j = g.lvls.length := by
      rw [hz] at hcx; simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hcx; omega
    have hev : g.lvls.length % 2 = 0 := by
      have h1 := ConLecheX86.Prove.F11.Tbl.RecFire.lev_and4 _ (show s.regs.r8.toBitVec.toNat % 4 = 0 by rw [hr8n]; omega)
      rw [h4, hr8n] at h1
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h1
      omega
    xcut (.levpad g)
    · refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hN, hrun, hps, hσ, hrt, ?_,
        hbp, h13⟩
      show s.regs.r8.toBitVec = g.fr + 8#64 + BitVec.ofNat 64 (4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length)
      simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, hev, List.replicate_zero, List.append_nil, u32s, List.length_map]
      rw [h8, hjn]
    · delta Saved Rest Loc3
      simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, hev, List.replicate_zero, List.append_nil, List.length_map]
      rw [show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * g.lvls.length = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * g.j by rw [hjn]]
      rw [List.take_of_length_le (show g.lvls.length ≤ g.j by omega)] at hm
      xsep hm
    · show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 3 < g.lvls.length - g.j + ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 4
      omega
  case ht.h.hf =>
    rename_i af1 hz af2 h4
    have hjn : g.j = g.lvls.length := by
      rw [hz] at hcx; simp only [BitVec.toNat_ofNat, Nat.zero_mod] at hcx; omega
    have hodd : g.lvls.length % 2 = 1 := by
      have h1 := ConLecheX86.Prove.F11.Tbl.RecFire.lev_and4 _ (show s.regs.r8.toBitVec.toNat % 4 = 0 by rw [hr8n]; omega)
      have hne : (s.regs.r8.toBitVec &&& 4#64) ≠ 0#64 := by simpa using h4
      have hne' : (s.regs.r8.toBitVec &&& 4#64).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
      rw [h1, hr8n] at hne'
      omega
    xcut (.levpad g)
    · refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hN, hrun, hps, hσ, hrt, ?_,
        hbp, h13⟩
      show s.regs.r8.toBitVec + 4#64 = g.fr + 8#64 + BitVec.ofNat 64 (4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length)
      simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, hodd, List.length_append, List.length_replicate, u32s, List.length_map]
      rw [h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · delta Saved Rest Loc3
      simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, hodd, List.replicate_one]
      rw [ConLecheX86.Prove.F11.Tbl.RecFire.lev_ib_app1, show (4 * (u32s g.lvls).length) = 4 * g.j by simp [u32s, hjn], ← h8,
        show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * (u32s g.lvls ++ [0#32]).length = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * g.j - 0 - 4 by
          simp only [List.length_append, u32s, List.length_map, List.length_singleton]; omega]
      rw [List.take_of_length_le (show g.lvls.length ≤ g.j by omega)] at hm
      xsep hm
    · show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 3 < g.lvls.length - g.j + ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 4
      omega

set_option maxHeartbeats 8000000 in
theorem r_levpad {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (halloc : (allocIC T nd).Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsf : (spineFillG T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (a : IArgs T RfA) (R : SepProp) (ra : Int64) (t : MachineData) (g : NG T) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.levpad g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hN, hrun, hps, hσ, hrt, h8, hbp,
    h13⟩ := hpre
  obtain ⟨⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrtle, hroom⟩, hext1, hext2, hgaa, hldom, hls, hlargs, hlps, hargs32,
    hlv32, hfr1, hfr8, hfrl, hfrt⟩ := id hN
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by omega)
  rw [hts] at hsr hsw
  have harea80 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega] at this
  have hfbge : 16 + 4 * g.lvls.length ≤ ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g := by simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb, fbOf]; omega
  have hD1 : (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length = g.lvls.length + g.lvls.length % 2 := by
    simp only [ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1, pad1, List.length_append, u32s, List.length_map, List.length_replicate]
  have hrl := a.rl.isLt
  have hr8n : s.regs.r8.toBitVec.toNat = g.fr.toNat + 8 + 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length := by
    rw [h8]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hwr8 : WrOK s.regs.r8.toBitVec (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length) := by
    have h1 := hra.2.2.2.sub (g.fr.toNat - a.rt.toNat + 8 + 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length)
      (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length) (by omega)
    have e : s.regs.r8.toBitVec = a.rt + BitVec.ofNat 64 (g.fr.toNat - a.rt.toNat + 8 + 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length) := by
      apply X86WP.eq_add_of_toNat
      rw [BitVec.toNat_sub, hr8n]
      have := a.rt.isLt
      omega
    rw [e]; exact h1
  have hwr4 : WrOK s.regs.r8.toBitVec 4 := by
    have := hwr8.sub 0 4 (by omega); simpa using this
  have hS14 : s.regs.r14.toBitVec = a.S := by rw [h14]; exact hS
  have hrtop : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [hS14]; exact RdOK.of_wr hra.2.1
  have hnpl : ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g ≤ g.args.length := by show g.args.length - nIOf T a ≤ g.args.length; omega
  have hD2 : ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a g = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g ++ [BitVec.ofNat 32 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g)] := by
    show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g ++ (BitVec.ofNat 32 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g) :: u32s g.ps) = _
    rw [hps]; rfl
  have hD2l : (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a g).length = (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length + 1 := by
    rw [hD2, List.length_append, List.length_singleton]
  have hr12 : s.regs.r8.toBitVec + 4#64 = g.fr + 8#64 + BitVec.ofNat 64 (4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a g).length) := by
    rw [hD2l, h8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  delta Saved Rest Loc3
  rw [ConLecheX86.Prove.F11.Tbl.RecFire.lev_room_at hS14]
  xrun hk
  case ht =>
    rename_i af0 hz0
    have hnp0 : ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g = 0 := by
      have := congrArg BitVec.toNat hz0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    rw [← ConLecheX86.Prove.F11.Tbl.RecFire.lev_room_at hS14]
    xcut (.pinpad g)
    · refine ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hN, ?_, ?_, hrt, hr12⟩
      · rw [hps, hnp0]; rfl
      · exact DoneP.last hrun (by rw [hnp0]; simp)
    · delta Saved Rest Loc3
      rw [hD2, ConLecheX86.Prove.F11.Tbl.RecFire.lev_ib_app1, ← h8,
        show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g ++ [BitVec.ofNat 32 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g)]).length =
          ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length - 0 - 4 by
          simp only [List.length_append, List.length_singleton]; omega]
      rw [ConLecheX86.Prove.F11.Tbl.RecFire.lev_sw32] at hm
      xsep hm
    · show 1 < ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 3
      omega
  rename_i af hnz
  rw [← ConLecheX86.Prove.F11.Tbl.RecFire.lev_room_at hS14]
  have hk32 : g.args.length < 2 ^ 32 := hargs32
  have hrtv : g.rt = g.fr + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) halloc (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl, ⟨4 * g.args.length⟩⟩ :
      IArgs T AlA)
    ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc
    ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only
    xent
  case h14 => exact hS14
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    show (s.regs.r13.toBitVec * 4#64).toNat = 4 * g.args.length
    rw [BitVec.toNat_mul, h13]; simp only [BitVec.toNat_ofNat]; omega
  case hxargs => trivial
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra.mono hrtle hroom.le2
  case hxacc => trivial
  case harea => exact harea80
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hxt1 hφ1 hxt1_pk hrt1 hroom1 hkeep
    dsimp only at hM1 hres1 hrep1 hgeo1 hka1 hxt1 hφ1 hrt1 hroom1
    have hσ1 : σ1 = g.σ := pure_inv hM1
    subst hσ1
    delta IAt
    dsimp only
    refine ConLecheX86.Prove.F11.Tbl.RecFire.lev_wpS_pure_in4 (fun ⟨hax, hrt1'⟩ => ?_)
    have hax' : s1.regs.rax.toBitVec = g.rt := hax
    have hnp1 : 0 < ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g := by
      rcases Nat.eq_zero_or_pos (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g) with h0 | h0
      · rw [h0] at hnz; exact absurd hnz (by decide)
      · exact h0
    have hk4 : 4 * g.args.length + 8 ≤ 2 ^ 64 := by omega
    have hr8le := ConLecheX86.Prove.F11.Tbl.RecFire.lev_le_r8 (4 * g.args.length)
    have hrt1l : rt1.toNat ≤ a.rl.toNat := hroom1.le2
    have hwbuf : WrOK g.rt (4 * g.args.length) := by
      have h1 := (hra.mono hrtle hroom.le2).2.2.2.sub 0 (4 * g.args.length) (by omega)
      simpa using h1
    have hφ1t : φ1 ≤ fuelTop := Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
    have hdom32 : g.dom < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 (hσ ▸ hrep.1.wf2) hldom
    rw [ConLecheX86.Prove.F11.Tbl.RecFire.lev_split_r8 g.rt (4 * g.args.length) hk4]
    xrun hk
    refine ConLecheX86.F2.Prove.F11.wpS_callKO T.V (F := ?F2) (by xtgt) hsf
      (⟨a.S, a.B, a.fe, x1, g.σ, φ1, false, a.lo, a.lim, ⟨g.dom, g.rt, g.args⟩⟩ : KArgs T.V SfA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?hiacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xent
    case h14 => exact hS14
    case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbp.toBitVec)).toNat = g.dom
        have h32 : g.dom < 2 ^ 32 := hdom32
        dsimp only [Handle] at h32
        simp only [BitVec.toNat_setWidth]; rw [hbp]; omega
      · exact hax'
      · exact h13
      · show LiveE g.σ.store g.dom; rw [hσ]; exact hldom
      · show @getAppArgs RState T.I coreWalkFuel g.dom g.σ = .ok (g.args, g.σ); rw [hσ]; exact hgaa
      ·
        show g.rt.toNat + 4 * g.args.length ≤ 2 ^ 64
        have hb : g.rt.toNat + round8 (4 * g.args.length) ≤ rt1.toNat := by omega
        omega
    case hrep => exact hrep1
    case hn => exact hφ1t
    case htop => exact hφ1t
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hacc => exact hka1
    case hxacc => trivial
    case hiacc => exact hwbuf
    case harea => exact harea80
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => rfl
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
    case hret =>
      intro s2 v2 σ2 x2 φ2 hM2 hres2 hrep2 hgeo2 hxt2 hφ2 hxt2_pk
      dsimp only at hM2 hres2 hrep2 hgeo2 hxt2 hφ2
      have hσ2 : σ2 = g.σ := pure_inv hM2
      subst hσ2
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk
      have enp : ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a ({ g with x := x2, φ := φ2, rt := rt1 } : NG T) = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g := rfl
      have efb : ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a ({ g with x := x2, φ := φ2, rt := rt1 } : NG T) = ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g := rfl
      have eD2 : ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D2 T a ({ g with x := x2, φ := φ2, rt := rt1 } : NG T) =
          ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g ++ [BitVec.ofNat 32 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g)] := hD2
      xcut (.pin ({ g with x := x2, φ := φ2, rt := rt1 } : NG T))
      · refine ⟨⟨htsp, h14, h15, (by first | rfl | exact hdf), hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩,
          ⟨⟨hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1) (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2), hka1.of_geom hgeo2, hext,
            Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ),
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hxt1 hext_pk
              (ConLecheX86.F2.Prove.F7.KPadsKept.trans hxt1 hxt2 hxt1_pk hxt2_pk),
            Nat.le_trans hrtle hrt1, hroom1⟩, hext1, hext2, hgaa, hldom, hls,
            hlargs, hlps, hargs32, hlv32, hfr1, hfr8, hfrl, ?_⟩, hrun, ?_, hr12, ?_, ?_, hnp1⟩
        · show g.fr.toNat + ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g ≤ rt1.toNat; omega
        · show g.ps.length ≤ ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g; rw [hps]; exact Nat.zero_le _
        · show s1.regs.rax.toBitVec = g.fr + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g) + BitVec.ofNat 64 (4 * g.ps.length)
          rw [hax', hps, hrtv]; simp
        · show (g.fr + BitVec.ofNat 64 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g)).toNat + round8 (4 * g.args.length) ≤ rt1.toNat
          rw [← hrtv]; omega
      · delta Saved Rest Loc3
        try dsimp only
        try rw [enp]
        try rw [efb]
        try rw [eD2]
        simp only [hps, List.length_nil, Nat.sub_zero]
        rw [ConLecheX86.Prove.F11.Tbl.RecFire.lev_ib_app1, ← h8, ← hrtv,
          show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g ++ [BitVec.ofNat 32 (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g)]).length =
            ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.fb T a g - 8 - 4 * (ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.D1 T g).length - 0 - 4 by
            simp only [List.length_append, List.length_singleton]; omega,
          show rt1.toNat - (g.rt.toNat + round8 (4 * g.args.length)) = 0 by omega, memRegion_zero, emp_sepConj]
        rw [ConLecheX86.Prove.F11.Tbl.RecFire.lev_sw32] at hm
        xsep hm
      · show ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g - g.ps.length + 2 < ConLecheX86.F2.Prove.F11.Tbl.RecFire.NG.np T a g + 3
        omega

end ConLecheX86.F2.Prove.F11.Tbl.RecFire

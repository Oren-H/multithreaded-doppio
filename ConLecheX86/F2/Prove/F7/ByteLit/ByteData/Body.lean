import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Core

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ByteData
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

/-- The word `c(%r14)` as the entry `i` of the handle table. -/
theorem hs_rd {P F : SepProp} {S : BitVec 64} {hs : List (BitVec 32)} (c i : Nat)
    (h : P ⊢ (ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) hs) ∗ F) (hi : i < hs.length) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) :
    MemRd (Satisfies P) (S + BitVec.ofNat 64 c) .W32 (hs.getD i 0#32) := by
  have := ConLecheX86.Prove.Store.MemRd.of_words32_in (ea := S + BitVec.ofNat 64 c) (off := 4 * i) h
    (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by lia) (by lia)
  rwa [show 4 * i / 4 = i by lia] at this

/-- The access check of `hs_rd`. -/
theorem hs_acc {S : BitVec 64} {n : Nat} [XHost] (c i : Nat) (h : RdOK (S + 8192#64) (4 * n)) (hi : i < n) (hc : c = 8192 + 4 * i) (hc2 : c < 2 ^ 32) :
    RdOK (S + BitVec.ofNat 64 c) 4 :=
  RdOK.within h (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia)

section Region

variable [XHost] (V : KView)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- A byte is taken. -/
theorem r_body {k : Nat} (hk : XInfixAt code k) {nd nc : Nat} (hnd : nc + 32 ≤ nd)
    (hnat : (mkNatLitK V nc).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (happ : (mkAppK V nc).Meets 0 (Kraken.Labels.label! "st_mk_app")) (hview : LitView V)
    (x : KArgs V ConLecheX86.Prove.F7.N1) (b : ByteArray) (hb : x.σ.store.viewB? x.a.v = some b) (R : SepProp) (ra : Int64)
    (t : MachineData) (hargs : (byteDataK V nd).args x t) (hacc0 : (byteDataK V nd).acc x t)
    (j : Nat) (e : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat) (h0 : 0 < j) :
    (cuts V nd x b R ra t).Region ((byteDataK V nd).Outcome 0 x R ra t) (.loop j e σ' x' φ') := by
  xenter hk
  obtain ⟨hsp, hal0, hbp, h14, h15, hdf, hkept, hbx, h12, h13, inv⟩ := hpre
  obtain ⟨ht14, ht15, -, hrep0, hφn, hφt, hlim, hneed0⟩ := hargs
  obtain ⟨hacc, -, harea⟩ := hacc0
  have hS : s.regs.r14.toBitVec = x.S := by rw [h14]; exact ht14
  have hBx : s.regs.r15.toBitVec = x.B := by rw [h15]; exact ht15
  have hok' := inv.rep.1
  have hb' := ByteLit.viewB_ext inv.ext hb
  obtain ⟨-, hspan, hn32, hbyte⟩ := ByteLit.bytes_at hok' (V.payload inv.rep.2.1) hb'
  have hL := hview _ _ _ hrep0
  have hlen := hL.len
  have hhs : x'.hs = x.x.hs := inv.geo.2.2.2.1
  have hus : x'.img.us.length ≤ 2 ^ 32 := by rw [hok'.arena.len]; exact hok'.wf2.cap_le
  have hB : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := by
    rw [hBx]; exact (hacc.of_geom inv.geo).1.2.1
  have hHr : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x'.hs.length) := by
    rw [hS]; exact (hacc.of_geom inv.geo).2.2.2.1
  have hneed1 : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed0
  have htl := t.regs.rsp.toBitVec.isLt
  have hrs : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by
    have : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 := by rw [hsp, BitVec.add_sub_cancel]
    rw [this]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 32) (by lia)
    rwa [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hj32 : j < 2 ^ 32 := Nat.lt_of_le_of_lt inv.le hn32
  have h24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨v, hv, hrd⟩ := byte_rd (P := LMem V x R ra t x' φ' s) (B := x.B)
    (by simp only [LMem, KCells, StoreCells2]; xent) hspan inv.le hbyte hbx h12
  have hrok := byte_rdok (by rw [← hBx]; exact hB) hus hspan inv.le hbx h12
  have hlen' : 108 ≤ x'.hs.length := by rw [hhs]; exact hlen
  have hw0 : RdOK s.regs.rsp.toBitVec 8 := rd_stack harea (by lia) (by lia)
  have hw1 : RdOK (s.regs.rsp.toBitVec + 8#64) 8 := rd_stack harea
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hw2 : RdOK (s.regs.rsp.toBitVec + 16#64) 8 := rd_stack harea
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  have hw3 : RdOK (s.regs.rsp.toBitVec + 24#64) 8 := rd_stack harea
    (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia) (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia)
  simp only [LMem, KCells, StoreCells2] at hrd ⊢
  rw [← hS, ← hBx] at hrd ⊢
  xstep 3
  all_goals first
    | (exfalso; rename_i hz; rw [h12] at hz; have := congrArg BitVec.toNat hz; simp only [BitVec.toNat_ofNat] at this; lia)
    | skip
  have hea : s.regs.rbx.toBitVec + s.regs.r12.toBitVec * BitVec.ofNat 64 Width.W8.bytes + (-1 : Int64).toBitVec = s.regs.rbx.toBitVec + s.regs.r12.toBitVec - 1#64 := by
    rw [show BitVec.ofNat 64 Width.W8.bytes = 1#64 from rfl, show (-1 : Int64).toBitVec = 18446744073709551615#64 from rfl]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine wpS_movzx (RdM.mem AddrEq.base_idx_disp 
      (by show MemRd (Satisfies _) (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * BitVec.ofNat 64 Width.W8.bytes + (-1 : Int64).toBitVec) .W8 _; rw [hea]; exact hrd)
      (by show RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * BitVec.ofNat 64 Width.W8.bytes + (-1 : Int64).toBitVec) 1; rw [hea]; exact hrok)) WrM.reg32 ?_
  xnorm
  have E0 := fun (_ : Unit) => (⟨⟨hb, hsp, hal0, hbp, h14, h15, hdf, hbx, h13⟩, ⟨ht14, ht15, hS, hBx, hb', hhs, hrs⟩⟩
      :
      (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
  clear hb hsp hal0 hbp h14 h15 hdf hbx h13 ht14 ht15 hS hBx hb' hhs hrs
  xrun hk
  all_goals obtain ⟨⟨hb, hsp, hal0, hbp, h14, h15, hdf, hbx, h13⟩, ⟨ht14, ht15, hS, hBx, hb', hhs, hrs⟩⟩ := E0 ()
  · rename_i hz
    obtain ⟨bb, hbb⟩ : ∃ bb, bb = b.data.toList[j - 1]'(by have := inv.le; lia) := ⟨_, rfl⟩
    have hvb : v.toNat = bb.toNat := by rw [hbb]; exact hv h0
    xcallK2 hnat with
      (⟨x.S, x.B, x.fe, x', σ', φ', x.e, x.lo, x.lim, ⟨bb.toNat⟩⟩ : KArgs V ConLecheX86.Prove.F7.N1) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
      rw [← hS, ← hBx]
      xent
    case h14 => exact hS
    case h15 => exact hBx
    case hregs =>
      show (BitVec.setWidth 64 (BitVec.setWidth 32 v)).toNat = _
      rw [zext32, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]; exact hvb
    case hrep => exact inv.rep
    case hn => exact Nat.le_trans inv.fuel hφt
    case htop => exact Nat.le_trans inv.fuel hφt
    case hlo => exact hlim
    case hneed => show x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hacc => exact hacc.of_geom inv.geo
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hpk1
      simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
      obtain ⟨hr1, hl1⟩ := hres1
      have hG1 : KGeom V x.x x1 := inv.geo.trans hgeo1
      have hX1 : x.σ.store.Ext σ1.store := inv.ext.trans hext1
      have hP1 := KPadsKept.trans inv.ext hext1 inv.pads hpk1
      have hΦ1 : φ1 ≤ x.φ := Nat.le_trans hφ1 inv.fuel
      have hhs1 : x1.hs = x.x.hs := hG1.2.2.2.1
      have hlen1 : 108 ≤ x1.hs.length := by rw [hhs1]; exact hlen
      have hHr1 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x1.hs.length) := by
        rw [hS]; exact (hacc.of_geom hG1).2.2.2.1
      simp only [KCells, StoreCells2]
      rw [← hS, ← hBx]
      refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
        (hs_rd (hs := x1.hs) (S := s.regs.r14.toBitVec) 8608 104 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen1) rfl (by decide))
        (hs_acc 8608 104 hHr1 (Nat.lt_of_lt_of_le (by decide) hlen1) rfl (by decide)))) WrM.reg32 ?_
      xnorm
      have E1 := fun (_ : Unit) => (⟨⟨hnd, hb, hsp, hal0, hbp, h14, h15, hdf, hbx⟩, ⟨h12, h13, ht14, ht15, hφn, hφt,
          hlim, hneed0, hS⟩, ⟨hBx, hb', hspan, hn32, hbyte, hlen, hhs, hneed1, htl⟩, ⟨hrs, h24, hv, hrd, hrok, hlen',
          hz, hbb, hvb⟩, ⟨hm1, hφ1, hr1, hΦ1, hhs1⟩⟩ :
          (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
          _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _))
      clear hnd hb hsp hal0 hbp h14 h15 hdf hbx h12 h13 ht14 ht15 hφn hφt hlim hneed0 hS hBx hb' hspan hn32 hbyte hlen
        hhs hneed1 htl hrs h24 hv hrd hrok hlen' hz hbb hvb hm1 hφ1 hr1 hΦ1 hhs1
      xrun hk
      all_goals obtain ⟨⟨hnd, hb, hsp, hal0, hbp, h14, h15, hdf, hbx⟩, ⟨h12, h13, ht14, ht15, hφn, hφt, hlim, hneed0,
                  hS⟩, ⟨hBx, hb', hspan, hn32, hbyte, hlen, hhs, hneed1, htl⟩, ⟨hrs, h24, hv, hrd, hrok, hlen', hz,
                  hbb, hvb⟩, ⟨hm1, hφ1, hr1, hΦ1, hhs1⟩⟩ := E1 ()
      xcallK2 happ with
        (⟨x.S, x.B, x.fe, x1, σ1, φ1, x.e, x.lo, x.lim, ⟨(x.x.hs.getD 104 0#32).toNat, v1⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
        rw [← hS, ← hBx]
        xent
      case h14 => exact hS
      case h15 => exact hBx
      case hregs =>
        exact ⟨by show (BitVec.setWidth 64 (x1.hs.getD 104 0#32)).toNat = _; rw [zext32, hhs1],
            zx32 (show s1.regs.rax.toBitVec.toNat = v1 from hr1) (live_lt V hrep1 hl1), LiveE.ext hX1 hL.live104, hl1⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hΦ1 hφt
      case htop => exact Nat.le_trans hΦ1 hφt
      case hlo => exact hlim
      case hneed => show x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hacc.of_geom hG1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept
          (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hpk2
        simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
        obtain ⟨hr2, hl2⟩ := hres2
        have hG2 : KGeom V x.x x2 := hG1.trans hgeo2
        have hX2 : x.σ.store.Ext σ2.store := hX1.trans hext2
        have hP2 := KPadsKept.trans hX1 hext2 hP1 hpk2
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hΦ1
        have hhs2 : x2.hs = x.x.hs := hG2.2.2.2.1
        have hlen2 : 108 ≤ x2.hs.length := by rw [hhs2]; exact hlen
        have hHr2 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
          rw [hS]; exact (hacc.of_geom hG2).2.2.2.1
        simp only [KCells, StoreCells2]
        rw [← hS, ← hBx]
        refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
          (hs_rd (hs := x2.hs) (S := s.regs.r14.toBitVec) 8616 106 (by xent) (Nat.lt_of_lt_of_le (by decide) hlen2) rfl (by decide))
          (hs_acc 8616 106 hHr2 (Nat.lt_of_lt_of_le (by decide) hlen2) rfl (by decide)))) WrM.reg32 ?_
        xnorm
        have E2 := fun (_ : Unit) => (⟨⟨hnd, hb, hsp, hal0, hbp, h14, h15, hdf, hbx⟩, ⟨h12, h13, ht14, ht15, hφn, hφt,
            hlim, hneed0, hS⟩, ⟨hBx, hb', hspan, hn32, hbyte, hlen, hhs, hneed1, htl⟩, ⟨hrs, h24, hv, hrd, hrok,
            hlen', hz, hbb, hvb⟩, ⟨hm1, hφ1, hr1, hΦ1, hhs1, hlen1, hm2, hφ2, hr2⟩, ⟨hΦ2, hhs2⟩⟩ :
            (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
            ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _))
        clear hnd hb hsp hal0 hbp h14 h15 hdf hbx h12 h13 ht14 ht15 hφn hφt hlim hneed0 hS hBx hb' hspan hn32 hbyte
          hlen hhs hneed1 htl hrs h24 hv hrd hrok hlen' hz hbb hvb hm1 hφ1 hr1 hΦ1 hhs1 hlen1 hm2 hφ2 hr2 hΦ2 hhs2
        xrun hk
        all_goals obtain ⟨⟨hnd, hb, hsp, hal0, hbp, h14, h15, hdf, hbx⟩, ⟨h12, h13, ht14, ht15, hφn, hφt, hlim,
                    hneed0, hS⟩, ⟨hBx, hb', hspan, hn32, hbyte, hlen, hhs, hneed1, htl⟩, ⟨hrs, h24, hv, hrd, hrok,
                    hlen', hz, hbb, hvb⟩, ⟨hm1, hφ1, hr1, hΦ1, hhs1, hlen1, hm2, hφ2, hr2⟩, ⟨hΦ2, hhs2⟩⟩ := E2 ()
        xcallK2 happ with
          (⟨x.S, x.B, x.fe, x2, σ2, φ2, x.e, x.lo, x.lim, ⟨(x.x.hs.getD 106 0#32).toNat, v2⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F3)
        case hmem =>
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
          rw [← hS, ← hBx]
          xent
        case h14 => exact hS
        case h15 => exact hBx
        case hregs =>
          exact ⟨by show (BitVec.setWidth 64 (x2.hs.getD 106 0#32)).toNat = _; rw [zext32, hhs2],
              zx32 (show s2.regs.rax.toBitVec.toNat = v2 from hr2) (live_lt V hrep2 hl2), LiveE.ext hX2 hL.live106, hl2⟩
        case hrep => exact hrep2
        case hn => exact Nat.le_trans hΦ2 hφt
        case htop => exact Nat.le_trans hΦ2 hφt
        case hlo => exact hlim
        case hneed => show x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hacc.of_geom hG2
        case hxacc => trivial
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept
            (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
        case hret =>
          intro s3 v3 σ3 x3 φ3 hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
          simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
          obtain ⟨hr3, hl3⟩ := hres3
          have hG3 : KGeom V x.x x3 := hG2.trans hgeo3
          have hX3 : x.σ.store.Ext σ3.store := hX2.trans hext3
          have hP3 := KPadsKept.trans hX2 hext3 hP2 hpk3
          have hΦ3 : φ3 ≤ x.φ := Nat.le_trans hφ3 hΦ2
          have hhs3 : x3.hs = x.x.hs := hG3.2.2.2.1
          have hlen3 : 108 ≤ x3.hs.length := by rw [hhs3]; exact hlen
          have hHr3 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x3.hs.length) := by
            rw [hS]; exact (hacc.of_geom hG3).2.2.2.1
          simp only [KCells, StoreCells2]
          rw [← hS, ← hBx]
          have E3 := fun (_ : Unit) => (⟨⟨hnd, hb, hsp, hal0, hbp, h14, h15, hdf, hbx⟩, ⟨h12, h13, ht14, ht15, hφn,
              hφt, hlim, hneed0, hS⟩, ⟨hBx, hb', hspan, hn32, hbyte, hlen, hhs, hneed1, htl⟩, ⟨hrs, h24, hv, hrd,
              hrok, hlen', hz, hbb, hvb⟩, ⟨hm1, hφ1, hr1, hΦ1, hhs1, hlen1, hm2, hφ2, hr2⟩, ⟨hΦ2, hhs2, hlen2, hm3,
              hφ3, hr3, hΦ3, hhs3⟩⟩ :
              (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
              _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ (_ ∧ _ ∧ _ ∧ _ ∧ _
              ∧ _ ∧ _ ∧ _))
          clear hnd hb hsp hal0 hbp h14 h15 hdf hbx h12 h13 ht14 ht15 hφn hφt hlim hneed0 hS hBx hb' hspan hn32 hbyte
            hlen hhs hneed1 htl hrs h24 hv hrd hrok hlen' hz hbb hvb hm1 hφ1 hr1 hΦ1 hhs1 hlen1 hm2 hφ2 hr2 hΦ2 hhs2
            hlen2 hm3 hφ3 hr3 hΦ3 hhs3
          xrun hk
          all_goals obtain ⟨⟨hnd, hb, hsp, hal0, hbp, h14, h15, hdf, hbx⟩, ⟨h12, h13, ht14, ht15, hφn, hφt, hlim,
                      hneed0, hS⟩, ⟨hBx, hb', hspan, hn32, hbyte, hlen, hhs, hneed1, htl⟩, ⟨hrs, h24, hv, hrd, hrok,
                      hlen', hz, hbb, hvb⟩, ⟨hm1, hφ1, hr1, hΦ1, hhs1, hlen1, hm2, hφ2, hr2⟩, ⟨hΦ2, hhs2, hlen2, hm3,
                      hφ3, hr3, hΦ3, hhs3⟩⟩ := E3 ()
          xcallK2 happ with
            (⟨x.S, x.B, x.fe, x3, σ3, φ3, x.e, x.lo, x.lim, ⟨v3, e⟩⟩ : KArgs V ConLecheX86.Prove.F7.HH) (frame := F4)
          case hmem =>
            simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell, KCells, StoreCells2]
            rw [← hS, ← hBx]
            xent
          case h14 => exact hS
          case h15 => exact hBx
          case hregs =>
            exact ⟨zx32 (show s3.regs.rax.toBitVec.toNat = v3 from hr3) (live_lt V hrep3 hl3),
                zx32 h13 (live_lt V inv.rep inv.live), hl3, LiveE.ext (hext1.trans (hext2.trans hext3)) inv.live⟩
          case hrep => exact hrep3
          case hn => exact Nat.le_trans hΦ3 hφt
          case htop => exact Nat.le_trans hΦ3 hφt
          case hlo => exact hlim
          case hneed => show x.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hacc.of_geom hG3
          case hxacc => trivial
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (rmC.out_end_of V hg' h14 h15 hkept
              (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
          case hret =>
            intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hpk4
            simp only [KAt, KnotWords, LimitCell, FuelCell, TowerCell]
            obtain ⟨hr4, hl4⟩ := hres4
            have hG4 : KGeom V x.x x4 := hG3.trans hgeo4
            have hX4 : x.σ.store.Ext σ4.store := hX3.trans hext4
            have hP4 := KPadsKept.trans hX3 hext4 hP3 hpk4
            have hΦ4 : φ4 ≤ x.φ := Nat.le_trans hφ4 hΦ3
            have hhs4 : x4.hs = x.x.hs := hG4.2.2.2.1
            have hlen4 : 108 ≤ x4.hs.length := by rw [hhs4]; exact hlen
            have hHr4 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x4.hs.length) := by
              rw [hS]; exact (hacc.of_geom hG4).2.2.2.1
            simp only [KCells, StoreCells2]
            rw [← hS, ← hBx]
            xrun hk
            xcut (.loop (j - 1) v4 σ4 x4 φ4)
            · refine ⟨hsp, hal0, hbp, h14, h15, (by first | rfl | exact hdf), hkept, hbx, ?_,
                zx32 (show s4.regs.rax.toBitVec.toNat = v4 from hr4) (live_lt V hrep4 hl4),
                ⟨Nat.le_trans (Nat.sub_le _ _) inv.le, ?_, hl4, hrep4, hG4, hX4, hΦ4, hP4⟩⟩
              · show s.regs.r12.toBitVec - 1#64 = _
                rw [h12]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                lia
              · rw [inv.fold, take_last h0 inv.le, ← hbb]
                exact fold_snoc (step_run hm1 hm2 hm3 hm4)
            · simp only [LMem, KCells, StoreCells2]
              rw [← hS, ← hBx]
              xsep hm
            · show 2 * (j - 1) + 1 < 2 * j + 1; lia

end Region
end
end ConLecheX86.F2.Prove.F7.ByteData

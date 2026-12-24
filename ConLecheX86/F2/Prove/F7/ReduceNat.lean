import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.ReduceNatSucc
import ConLecheX86.F2.Prove.F7.ReduceNatBinEntry
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.RecEtaTele
import X86WP.Loop.Tactic
import ConLecheX86.F2.Store.GivenUnits
import ConLecheX86.Prove.F7.WcR4Aux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7.RecEtaTele (to_any2)

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem r_entry {kk : Nat} (hk : XInfixAt code kk) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hLit : (litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K f x R ra t).Region ((rnc V K f).Outcome 0 x R ra t) .entry := by
  xenter hk
  have hpre0 := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, hregs, hrep, hφn, hφt, hlo, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hS
  xstep 3
  case ht =>
    xrun hk
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (to_any2 hm)
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by
      have : cStackSlack = 331776 := rfl; omega
    obtain ⟨hfrR, hfrW⟩ : StackAt 24 s.regs.rsp.toBitVec := harea.guard h24
    obtain ⟨hdi, hsi, hle⟩ := hregs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hle
    have hok := hrep.1
    obtain ⟨htag, hfl, he1, he2, he32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
    have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
      rw [h15]; exact hsA.2.1
    have hdi3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.x.img.us.length := by rw [hdi]; exact he2
    simp only [StoreCells2]
    refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU => ?_)
    obtain ⟨rd0, ra0⟩ := hU.tag s.regs.rdi.toBitVec (by omega)
    obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rdi.toBitVec 4 1 rfl (by omega)
    xstep 3
    rotate_left
    ·
      have h5 : BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = 5#8 := by assumption
      rw [hdi] at h5
      obtain ⟨f1, bb, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff v).mp (tag8_eq hok.arena hv h5)
      have hkid : x.x.img.us.getD (x.a.i + 1) 0 = BitVec.ofNat 32 f1 ∧
          x.x.img.us.getD (x.a.i + 2) 0 = BitVec.ofNat 32 bb := hfl
      obtain ⟨hf1i, hbi, hf1l, hbl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
      obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hf1l
      obtain ⟨htag1, hfl1, hf11, hf12, hf132⟩ := live_facts2 hok hv1
      have hu1 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e v1)
      have hrax : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
        rw [hdi]; exact unit_val hkid.1 hf132
      generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = r1 at hrax ⊢
      have hr13 : r1.toNat + 3 ≤ x.x.img.us.length := by omega
      clear rd0 ra0 rd1 ra1
      obtain ⟨rd0, ra0⟩ := hU.tag r1 (by omega)
      obtain ⟨rd1, ra1⟩ := hU.unit r1 4 1 rfl (by omega)
      xstep 3
      ·
        xcut .full
        · exact ⟨hsp, hsaved, hdf, hkept, hal, hpre0.2.2.2.2.2.1, hpre0.2.2.2.2.2.2, hlim, f1, bb, hv⟩
        · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          (try rw [← h14, ← h15, ← hsp])
          try xsep hm
      ·
        have h5e : BitVec.setWidth 8 (x.x.img.us.getD r1.toNat 0#32) = 5#8 := by assumption
        rw [hrax] at h5e
        obtain ⟨f2, aa, rfl⟩ := (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff v1).mp (tag8_eq hok.arena hv1 h5e)
        have hkid1 : x.x.img.us.getD (f1 + 1) 0 = BitVec.ofNat 32 f2 ∧
            x.x.img.us.getD (f1 + 2) 0 = BitVec.ofNat 32 aa := hfl1
        obtain ⟨hf2i, haai, hf2l, haal⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv1
        obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp hf2l
        obtain ⟨htag2, hfl2, hf21, hf22, hf232⟩ := live_facts2 hok hv2
        have hu2 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e v2)
        have hrcx : (BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 1) 0#32)).toNat = f2 := by
          rw [hrax]; exact unit_val hkid1.1 hf232
        generalize BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 1) 0#32) = r2 at hrcx ⊢
        have hr23 : r2.toNat + 3 ≤ x.x.img.us.length := by omega
        clear rd0 ra0 rd1 ra1
        obtain ⟨rd0, ra0⟩ := hU.tag r2 (by omega)
        xrun hk
        ·
          xcut .full
          · exact ⟨hsp, hsaved, hdf, hkept, hal, hpre0.2.2.2.2.2.1, hpre0.2.2.2.2.2.2, hlim, f1, bb, hv⟩
          · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            (try rw [← h14, ← h15, ← hsp])
            try xsep hm
        ·
          have h4 : (BitVec.setWidth 8 (x.x.img.us.getD r2.toNat 0#32) == 4#8) = false := by assumption
          rw [hrcx] at h4
          have hnc : ∀ c us, v2 ≠ .const c us := by
            intro c us he
            exact absurd ((tag_const_iff v2).mpr ⟨c, us, he⟩) (tag8_ne hok.arena hv2 h4)
          xend
          refine ret_out V K none x.σ x.x x.φ hsp h24 rfl hdf hsaved hkept
            ⟨rn_b_head hv hv1 hv2 hnc, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _,
              fun _ _ _ => rfl⟩ hm ?_
          simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15, frame3 h24]
          xent
    ·
      xrun hk
      have h5 : (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) == 5#8) = false := by
        assumption
      rw [hdi] at h5
      have hne : ∀ g a, v ≠ .app g a := by
        intro g a hga
        exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff v).mpr ⟨g, a, hga⟩) (tag8_ne hok.arena hv h5)
      xend
      refine ret_out V K none x.σ x.x x.φ hsp h24 rfl hdf hsaved hkept
        ⟨rn_notapp hv hne, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15, frame3 h24]
      xent

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem r_full {kk : Nat} (hk : XInfixAt code kk) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hLit : (litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1))
    (hrb : (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte"))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K f x R ra t).Region ((rnc V K f).Outcome 0 x R ra t) .full := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, hregs, hrep, hφn, hφt, hlo, hneed⟩,
    ⟨hacc, -, harea⟩, hlim, f1, bb, hv⟩ := hpre
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hS
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by
    have : cStackSlack = 331776 := rfl; omega
  obtain ⟨hfrR, hfrW⟩ : StackAt 24 s.regs.rsp.toBitVec := harea.guard h24
  obtain ⟨hdi, hsi, -⟩ := hregs
  have hok := hrep.1
  obtain ⟨htag, hfl, he1, he2, he32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15]; exact hsA.2.1
  have hdi3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.x.img.us.length := by rw [hdi]; exact he2
  simp only [StoreCells2]
  rw [frame3 h24]
  xstep 5
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := x.x.img.us) (by xent) hB (fun hU => ?_)
  obtain ⟨rd1, ra1⟩ := hU.unit s.regs.rdi.toBitVec 4 1 rfl (by omega)
  obtain ⟨rd2, ra2⟩ := hU.unit s.regs.rdi.toBitVec 8 2 rfl (by omega)
  xstep 2
  have hkid : x.x.img.us.getD (x.a.i + 1) 0 = BitVec.ofNat 32 f1 ∧
      x.x.img.us.getD (x.a.i + 2) 0 = BitVec.ofNat 32 bb := hfl
  obtain ⟨hf1i, hbi, hf1l, hbl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hf1l
  obtain ⟨htag1, hfl1, hf11, hf12, hf132⟩ := live_facts2 hok hv1
  have hu1 := ConLecheX86.F2.Prove.F5.Spine.three_le_units (Node.e v1)
  have hbb32 : bb < 2 ^ 32 := (show LiveE x.σ.store bb from hbl).lt32 hok.wf
  have hrax : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
    rw [hdi]; exact unit_val hkid.1 hf132
  have hrbp : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = bb := by
    rw [hdi]; exact unit_val hkid.2 hbb32
  generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = r1 at hrax ⊢
  generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = rb at hrbp ⊢
  have hr13 : r1.toNat + 3 ≤ x.x.img.us.length := by omega
  clear rd1 ra1 rd2 ra2
  obtain ⟨rd0, ra0⟩ := hU.tag r1 (by omega)
  obtain ⟨rd1, ra1⟩ := hU.unit r1 4 1 rfl (by omega)
  obtain ⟨rd2, ra2⟩ := hU.unit r1 8 2 rfl (by omega)
  xstep 7
  rotate_left 2
  ·
    have h5e : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD r1.toNat 0#32)) = 5#32 := by
      assumption
    rw [hrax] at h5e
    obtain ⟨f2, aa, rfl⟩ :=
      (ConLecheX86.F2.Prove.F5.Spine.tag_app_iff v1).mp (tag32_eq hok.arena hv1 h5e)
    have hkid1 : x.x.img.us.getD (f1 + 1) 0 = BitVec.ofNat 32 f2 ∧
        x.x.img.us.getD (f1 + 2) 0 = BitVec.ofNat 32 aa := hfl1
    obtain ⟨hf2i, haai, hf2l, haal⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv1
    have hf232 : f2 < 2 ^ 32 := (show LiveE x.σ.store f2 from hf2l).lt32 hok.wf
    have haa32 : aa < 2 ^ 32 := (show LiveE x.σ.store aa from haal).lt32 hok.wf
    have hrcx : (BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 1) 0#32)).toNat = f2 := by
      rw [hrax]; exact unit_val hkid1.1 hf232
    have hrbx : (BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 2) 0#32)).toNat = aa := by
      rw [hrax]; exact unit_val hkid1.2 haa32
    generalize BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 1) 0#32) = r2 at hrcx ⊢
    generalize BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 2) 0#32) = rA at hrbx ⊢
    refine be_wpS_ent ?hE (r_bin V K hk hV nd hnd hMk f hKB hrb x R ra t _ ?hP hv hbl hv1 hf2l haal ?hc ?hx ?hb ?hd)
    case hc => exact hrcx
    case hx => exact hrbx
    case hb => exact hrbp
    case hd => exact hdi
    case hP =>
      refine ⟨?_, hdf, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsi, ?_, ?_, ?_, ?_, ?_,
        hlo, hφn, hφt, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl,
        ⟨hsA, htA, heA, hhA, hkA⟩⟩
      · rw [← hsp]; try rfl
      · rw [← hsaved.2.2.2.2.1]; exact h14
      · rw [← hsaved.2.2.2.2.2]; exact h15
      · rw [← hsp]; exact hal
      · rw [← hsp]; exact hlim
      · rw [← hsp]; exact harea
    case hE =>
      simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14, ← h15]
      xent
  ·
    have h4e : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD r1.toNat 0#32)) = 4#32 := by
      assumption
    rw [hrax] at h4e
    obtain ⟨cn, usv, rfl⟩ := (tag_const_iff v1).mp (tag32_eq hok.arena hv1 h4e)
    have hpk1 : u64At x.x.img.us (f1 + 2) = pack cn usv := hfl1
    obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩⟩ := const_kids hok.wf hv1
    obtain ⟨-, hcn6, hcn32⟩ := name_facts hok hcn
    obtain ⟨-, hus4, hus32, -, -⟩ := ls_facts hok hus
    obtain ⟨hu2c, hu3c⟩ := u64At_pack hpk1 hcn32 hus32
    have h8u : (Node.e (NodeE.const cn usv)).units = 8 := by
      first | rfl | simp [Node.units, Node.small, Node.words]
    rw [h8u] at hf12
    have hr18 : r1.toNat + 8 ≤ x.x.img.us.length := by omega
    intro m0 hm0
    xgoto hk hm0
    obtain ⟨rd3, ra3⟩ := hU.unit r1 12 3 rfl (by omega)
    xstep 2
    clear rd0 ra0 rd1 ra1 rd3 ra3
    have hrdx : (BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 3) 0#32)).toNat = usv := by
      rw [hrax]; exact unit_val hu3c hus32
    generalize BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 3) 0#32) = rU at hrdx ⊢
    have hrU4 : rU.toNat + 4 ≤ x.x.img.us.length := by omega
    obtain ⟨rd3, ra3⟩ := hU.pair rU 8 2 rfl (by omega)
    xstep 2
    ·
      rename_i hz0
      have hlsne : ls ≠ [] := ls_ne_nil_of_nz hok hus hrdx hz0
      clear hz0
      have hnn : x.σ.store.viewLs? usv ≠ some [] := by
        rw [hus]; exact fun he => hlsne (Option.some.inj he)
      xrun hk
      xend
      refine ret_out V K none x.σ x.x x.φ hsp h24 rfl hdf hsaved hkept
        ⟨rn_s_lv hv hv1 hnn, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xent
    ·
      rename_i hz0
      have hnil : ls = [] := ls_nil_of_zero hok hus hrdx hz0
      clear hz0
      subst hnil
      xstep 1
      have hrN : (BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 2) 0#32)).toNat = cn := by
        rw [hrax]; exact unit_val hu2c hcn32
      generalize BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 2) 0#32) = rN at hrN ⊢
      have hF := hV x.fe x.x x.σ hrep
      have hwk5 : (x.x.hs.getD 5 0).toNat = x.fe.wk.get .natSuccName := hF.1
      obtain ⟨us0, hz70, hl0⟩ := hF.2.1
      have h70 : 70 < x.x.hs.length := slot70 hok.wf hz70
      have hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hhA
      have hR5 : RdOK (s.regs.r14.toBitVec + 8212#64) 4 := RdOK.within hH (by rw [hs_off5]; omega)
      xrun hk
      ·
        have heq5 : BitVec.setWidth 32 rN = x.x.hs.getD 5 0#32 := by assumption
        refine be_wpS_ent ?_ (r_succ_go V K hk hV nd hnd hLit hMk f hKB x R ra t s hsp hsaved hdf hkept hal h14
          h15 hrep hφn hφt hlo harea hsA htA heA hhA hkA hS hlim h24 hfrR hfrW hsi hB hH hv hbl hv1 hus hcn32
          hwk5 hz70 hl0 h70 r1 rN rb hrbp hrN heq5)
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        xent
      ·
        have hne5 : (BitVec.setWidth 32 rN == x.x.hs.getD 5 0#32) = false := by assumption
        refine jmp_byte V K hrb (by rw [← hsp]; exact h24) (by rw [← hsp]) (by exact hdf) (by exact hsaved) (by rw [← hsp]; exact hal)
          (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15) (by exact hdi) (by exact hsi)
          (by unfold LiveE; rw [hv]; rfl) ⟨f1, bb, cn, usv, hv, hus, Or.inl hv1⟩ hrep hφn hφt hlo
          ⟨hsA, htA, heA, hhA, hkA⟩ (by rw [← hsp]; exact harea)
          (rn_s_byte hv hv1 hus (name_ne hrN hwk5 hne5)) ?_
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp, ← h14, ← h15]
        xent
  ·
    xrun hk
    have h4 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD r1.toNat 0#32)) == 4#32) = false := by
      assumption
    have h5b : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD r1.toNat 0#32)) == 5#32) = false := by
      assumption
    rw [hrax] at h4 h5b
    have hnc : ∀ c us, v1 ≠ .const c us := by
      intro c us he
      exact absurd ((tag_const_iff v1).mpr ⟨c, us, he⟩) (tag32_ne hok.arena hv1 h4)
    have hna : ∀ g a, v1 ≠ .app g a := by
      intro g a he
      exact absurd ((ConLecheX86.F2.Prove.F5.Spine.tag_app_iff v1).mpr ⟨g, a, he⟩)
        (tag32_ne hok.arena hv1 h5b)
    xend
    refine ret_out V K none x.σ x.x x.φ hsp h24 rfl hdf hsaved hkept
      ⟨rn_head_other hv hv1 hnc hna, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    xent

end ConLecheX86.F2.Prove.F7.ReduceNat

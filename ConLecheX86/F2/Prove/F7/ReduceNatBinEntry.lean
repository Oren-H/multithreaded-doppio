import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F7.ReduceNatBinEntry
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open Kraken.X64.Parser
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

/-! ## Store-free helpers -/

/-- A `wpS` goal at a weaker assertion. -/
theorem be_wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) :=
  wpS_conseq (fun _ hm => SepProp.Satisfies.mono he hm) h

/-- The return's `rsp`: three pops and the `ret` above the frame's bottom. -/
theorem be_rsp_ret {a b : BitVec 64} (h : a = b - 24#64) : a + 32#64 = b + 8#64 := by rw [h]; bv_omega

theorem be_off24_16 (a : BitVec 64) : a + 24#64 - 16#64 = a + 8#64 := by bv_omega

theorem be_off24_8 (a : BitVec 64) : a + 24#64 - 8#64 = a + 16#64 := by bv_omega

/-- The flag number read at the register's unit is the one at the name node's handle. -/
theorem be_flag_eq {us : List (BitVec 32)} {r : BitVec 64} {c : Nat} (hr : r.toNat = c) :
    (u64At us (r.toNat + 4) >>> 32).toNat % 32 = (u64At us (c + 4) >>> 32).toNat % 32 := by
  rw [hr]

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **The binary arm's body**: from the head's head to the cut `reduce_nat__a_lit`, at every state `s` with the cut
facts at the entry's image, `rcx` the head's head `f2`, `rbx` the first operand `aa`, `rbp` the second `bb`. -/
theorem r_bin {kk : Nat} (hk : XInfixAt code kk) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1))
    (hrb : (reduceByteC V K f).Meets 0 (Kraken.Labels.label! "reduce_byte"))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t s : MachineData)
    (hpre : CPre V f x t x.σ x.x x.φ s)
    {f1 bb f2 aa : Handle}
    (hv : x.σ.store.viewE? x.a.i = some (NodeE.app f1 bb))
    (hbl : (x.σ.store.viewE? bb).isSome = true)
    (hv1 : x.σ.store.viewE? f1 = some (NodeE.app f2 aa))
    (hf2l : (x.σ.store.viewE? f2).isSome = true)
    (haal : (x.σ.store.viewE? aa).isSome = true)
    (hrcx : s.regs.rcx.toBitVec.toNat = f2) (hrbx : s.regs.rbx.toBitVec.toNat = aa)
    (hrbp : s.regs.rbp.toBitVec.toNat = bb) (hrdi : s.regs.rdi.toBitVec.toNat = x.a.i) :
    wpS
      (⸨prog|
        cmpb $4, (%r15,%rcx,4)
        jne reduce_nat__none
      reduce_nat__two:
        movl 12(%r15,%rcx,4), %edx
        cmpq $0, 8(%r15,%rdx,4)
        jne reduce_nat__none
        movl 8(%r15,%rcx,4), %edx
        movzbl 20(%r15,%rdx,4), %eax
        andl $31, %eax
        subl $8, %eax
        jbe reduce_nat__none
        cmpl $14, %eax
        ja reduce_nat__byte
        subl $1, %eax
        movl %ebx, %edi
        movl %eax, %ebx
        movq %r12, %rsi
        callq whnf
        cmpb $9, (%r15,%rax,4)
        je reduce_nat__a_lit
        cmpl 8472(%r14), %eax
        jne reduce_nat__none
        xorl %edi, %edi
        callq st_mk_natlit⸩)
      (fun s' =>
        Runs (Host.addrOf (kk + List.length b0 + List.length b0f)) s'
          ((cuts V K f x R ra t).Tgt ((rnc V K f).Outcome 0 x R ra t) 3))
      (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((rnc V K f).Outcome 0 x R ra t) 3))
      s
      (SepProp.Satisfies (FrameC ra t ∗ ((KCells V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ x.e ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗ R))) := by
  obtain ⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, -, -, -, -,
    hacc⟩ := hpre
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := t_of_s hsp24
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hwf := hok.wf
  obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp hf2l
  obtain ⟨htag2, hfl2, hf21, hf22, hf232⟩ := live_facts2 hok hv2
  have hu2 := Node.units_pos (Node.e v2)
  have hrcx' : s.regs.rcx.toBitVec.toNat < x.x.img.us.length := by omega
  have haa32 : aa < 2 ^ 32 := (show LiveE x.σ.store aa from haal).lt32 hwf
  have hsl : cStackSlack = 1048576 := rfl
  have h32 : 32 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp24, sub24_8 _ h32]; exact harea.below (by omega)
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp24]; exact sub24_al _ (by omega) hal
  have hneedC : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp24, sub24_nat _ (by omega)]; omega
  obtain ⟨hfrR0, hfrW0⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard h24t
  have hfrR : RdOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrR0
  have hfrW : WrOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrW0
  have hB0 : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
    rw [h15']; exact RdOK.of_wr hacc.1.2.1
  have hH0 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by
    rw [h14']; exact hacc.2.2.2.1
  simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← hsp24, ht, ← h14', ← h15']
  xrun hk
  ·
    have h4e := ‹BitVec.setWidth 8 (x.x.img.us.getD _ 0#32) = 4#8›
    rw [hrcx] at h4e
    obtain ⟨cn, usv, rfl⟩ := (tag_const_iff v2).mp (tag8_eq hok.arena hv2 h4e)
    have hpk2 : u64At x.x.img.us (f2 + 2) = pack cn usv := hfl2
    obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩⟩ := const_kids hwf hv2
    obtain ⟨-, hcn6, hcn32⟩ := name_facts hok hcn
    obtain ⟨-, hus4, hus32, -, -⟩ := ls_facts hok hus
    obtain ⟨hu2c, hu3c⟩ := u64At_pack hpk2 hcn32 hus32
    have h8u : (Node.e (NodeE.const cn usv)).units = 8 := by
      first | rfl | simp [Node.units, Node.small, Node.words]
    rw [h8u] at hf22
    have hrcx8 : s.regs.rcx.toBitVec.toNat + 8 ≤ x.x.img.us.length := by omega
    xrun hk
    have hrdx : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32)).toNat = usv := by
      rw [hrcx]; exact unit_val hu3c hus32
    generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 3) 0#32) = rU at hrdx ⊢
    have hrU4 : rU.toNat + 4 ≤ x.x.img.us.length := by omega
    xstep
    ·
      rename_i hz0
      have hlsne : ls ≠ [] := ls_ne_nil_of_nz hok hus hrdx hz0
      clear hz0
      have hnn : x.σ.store.viewLs? usv ≠ some [] := by
        rw [hus]; exact fun he => hlsne (Option.some.inj he)
      xrun hk
      xend
      refine ret_out V K none x.σ x.x x.φ (s := t) rfl h24t ?_ hdf ?_ hkept
        ⟨rn_b_lv hv hv1 hv2 hnn, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
      · exact be_rsp_ret hsp24
      · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
      · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
        xent
    ·
      rename_i hz0
      have hnil : ls = [] := ls_nil_of_zero hok hus hrdx hz0
      clear hz0
      subst hnil
      have hF := hV x.fe x.x x.σ hrep
      have hrC : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32)).toNat = cn := by
        rw [hrcx]; exact unit_val hu2c hcn32
      generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rcx.toBitVec.toNat + 2) 0#32) = rC at hrC ⊢
      have hrC6 : rC.toNat + 6 ≤ x.x.img.us.length := by omega
      have hz64 := be_flag_eq (us := x.x.img.us) hrC
      have hF32r : (u64At x.x.img.us (rC.toNat + 4) >>> 32).toNat % 32 < 32 := Nat.mod_lt _ (by decide)
      xrun hk
      ·
        rename_i hjbe hja
        simp only [flag_val] at hjbe hja
        have h9r := fl_ge9 hF32r hjbe
        have h22r := fl_le22 hF32r h9r hja
        have h9 : 9 ≤ (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 := by rw [← hz64]; exact h9r
        have h22 : (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 ≤ 22 := by rw [← hz64]; exact h22r
        obtain ⟨op, hop, hopi⟩ := op_of_flag hF hcn
          (j := (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 - 9) (by omega) (by omega)
        have hcode9 : (BitVec.setWidth 64 (BitVec.ofNat 32
            ((u64At x.x.img.us (rC.toNat + 4) >>> 32).toNat % 32) - 9#32)).toNat = op.ctorIdx := by
          rw [flag_code9 hF32r h9r, hopi, hz64]
        have hgo : rnM V K f x x.σ = bTail (K x.fe f x.e) x.fe x.a.d aa bb op x.σ :=
          rn_b_go hv hv1 hv2 hus hop
        simp only [flag_val]
        rw [h14', h15']
        xcallK2 (hKB f (Nat.lt_succ_self f)).whnf with (re V x x.x x.σ x.φ (⟨aa, x.a.d⟩ : HD)) (frame := F1)
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
          xent
        case h14 => exact h14'
        case h15 => exact h15'
        case hregs => exact ⟨ConLecheX86.Prove.F7.RecEtaTele.zext32 hrbx haa32, hr12, haal⟩
        case hrep => exact hrep
        case hn => exact hφn
        case htop => exact hφt
        case hlo => exact hlo
        case hneed =>
          show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
          have := hneedC; omega
        case hacc => exact hacc
        case hxacc => trivial
        case harea => exact hareaC
        case hal => exact halC
        case hdf => exact hdf
        case hend =>
          intro ra' a' s'' hg hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg ?_ ?_ ?_
            (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
          · simp only [callEntry, X86WP.set64_rsp]; exact h14
          · simp only [callEntry, X86WP.set64_rsp]; exact h15
          · simp only [Kept, callEntry]; exact hkept
        case hret =>
          intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
          simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
          have hax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
          obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp hres2.2
          have hok2 := hrep2.1
          obtain ⟨-, -, -, hw2, hw32⟩ := live_facts2 hok2 hvw
          have hupw := Node.units_pos (Node.e vw)
          have hacc2 : KAcc V x.S x.B x2 := hacc.of_geom hgeom2
          have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
            rw [h15']; exact RdOK.of_wr hacc2.1.2.1
          have hH2 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
            rw [h14']; exact hacc2.2.2.2.1
          have hax2' : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by omega
          have hF2 := hV x.fe x2 σ2 hrep2
          obtain ⟨us0', hz70', hl0'⟩ := hF2.2.1
          have h70' : 70 < x2.hs.length := slot70 hok2.wf hz70'
          have hR70 : RdOK (s.regs.r14.toBitVec + 8472#64) 4 := RdOK.within hH2 (by rw [hs_off70]; omega)
          obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hbl
          have hbl2 : (σ2.store.viewE? bb).isSome = true := by rw [hext2.viewE? hvb]; rfl
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
          rw [← h14', ← h15']
          xrun hk
          ·
            rename_i h9t
            rw [hax2] at h9t
            obtain ⟨n1, rfl⟩ := (tag_natLit_iff vw).mp (tag8_eq hok2.arena hvw h9t)
            have hMa : rnM V K f x x.σ = aRest (K x.fe f x.e) x.fe x.a.d bb op n1 σ2 := by
              rw [hgo]; exact b_mid hm2 (raw_lit hvw)
            xcut (.aLit σ2 x2 φ2 op bb w n1)
            · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep2,
                hgeom2, hext2, hφ2, hext2_pk, hacc2⟩, hax2, hvw, hcode9, hrbp, hbl2, hMa⟩
            · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
              rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
              xsep hm
          ·
            have h70e : BitVec.setWidth 32 s2.regs.rax.toBitVec = x2.hs.getD 70 0#32 := by assumption
            have hwz : w = (x2.hs.getD 70 0#32).toNat := slot_eq hax2 hw32 h70e
            rw [h14', h15']
            xcallK2 hMk with (re V x x2 σ2 φ2 (⟨0⟩ : N1)) (frame := F3)
            case hmem =>
              simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
              xent
            case h14 => exact h14'
            case h15 => exact h15'
            case hregs => first | rfl | simp [N1.regs]
            case hrep => exact hrep2
            case hn => exact Nat.le_trans hφ2 hφt
            case htop => exact Nat.le_trans hφ2 hφt
            case hlo => exact hlo
            case hneed => exact hneedC
            case hacc => exact hacc2
            case hxacc => trivial
            case harea => exact hareaC
            case hal => exact halC
            case hdf => rfl
            case hend =>
              intro ra' a' s'' hg hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg ?_ ?_ ?_
                (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
              · simp only [callEntry, X86WP.set64_rsp]; exact h14
              · simp only [callEntry, X86WP.set64_rsp]; exact h15
              · simp only [Kept, callEntry]; exact hkept
            case hret =>
              intro s3 z σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
              simp only [re] at hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
              have hr0 := raw_zero_of_eq hF2 hwz hm3
              have hMa : rnM V K f x x.σ = aRest (K x.fe f x.e) x.fe x.a.d bb op 0 σ3 := by
                rw [hgo]; exact b_mid hm2 hr0
              have hvz : σ3.store.viewE? z = some (.natLit 0) := mkNatLit_view hok2.wf hm3
              have hax3 : s3.regs.rax.toBitVec.toNat = z := hres3.1
              have hacc3 : KAcc V x.S x.B x3 := hacc2.of_geom hgeom3
              have hbl3 : (σ3.store.viewE? bb).isSome = true := by
                rw [hext3.viewE? (hext2.viewE? hvb)]; rfl
              simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
              rw [← h14', ← h15']
              xrun hk
              xcut (.aLit σ3 x3 φ3 op bb z 0)
              · exact ⟨⟨hsp24, rfl, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep3,
                  hgeom2.trans hgeom3, hext2.trans hext3, Nat.le_trans hφ3 hφ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk), hacc3⟩, hax3, hvz, hcode9, hrbp,
                  hbl3, hMa⟩
              · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
                xsep hm
          ·
            have h9n : (BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) == 9#8) = false := by
              assumption
            have h70n : (BitVec.setWidth 32 s2.regs.rax.toBitVec == x2.hs.getD 70 0#32) = false := by
              assumption
            rw [hax2] at h9n
            have hnl : ∀ n, vw ≠ .natLit n := by
              intro n he
              exact absurd ((tag_natLit_iff vw).mpr ⟨n, he⟩) (tag8_ne hok2.arena hvw h9n)
            have hne : w ≠ (x2.hs.getD 70 0).toNat := slot_ne hax2 hw32 h70n
            have hrn := raw_none_of_ne hF2 hok2.wf hvw hnl hne
            xend
            refine ret_out V K none σ2 x2 φ2 (s := t) rfl h24t ?_ rfl ?_ hkept
              ⟨by rw [hgo]; exact b_none1 hm2 hrn, rfl, hrep2, hgeom2, hext2, hφ2, hext2_pk⟩ hm ?_
            · exact be_rsp_ret hsp24
            · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
            · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
              rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
              xent
      ·
        rename_i _ hjbe _
        simp only [flag_val] at hjbe
        have h8 : (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 ≤ 8 := by
          rw [← hz64]; exact fl_le8 hF32r hjbe
        have hno : natBinOpOfH? x.fe cn = none := no_op_of_flag hF hcn (by omega)
        have hng := ne_get_of_flag hF hcn (by omega)
        xend
        refine ret_out V K none x.σ x.x x.φ (s := t) rfl h24t ?_ hdf ?_ hkept
          ⟨rn_b_noop hv hv1 hv2 hus hno hng, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
        · exact be_rsp_ret hsp24
        · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
        · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
          xent
      ·
        rename_i _ hjbe hja
        simp only [flag_val] at hjbe hja
        have h9r := fl_ge9 hF32r hjbe
        have h22r := fl_gt22 hF32r h9r hja
        have h22 : 22 < (u64At x.x.img.us (cn + 4) >>> 32).toNat % 32 := by rw [← hz64]; exact h22r
        have hno : natBinOpOfH? x.fe cn = none := no_op_of_flag hF hcn (by omega)
        refine jmp_byte V K hrb h24t (by exact ht.symm) (by exact hdf) (by exact ⟨rfl, rfl, rfl, h13, h14, h15⟩) hal hS hB
          (by exact hrdi) (by exact hr12)
          (by unfold LiveE; rw [hv]; rfl) ⟨f1, bb, cn, usv, hv, hus, Or.inr ⟨f2, aa, hv1, hv2⟩⟩ hrep hφn hφt hlo
          hacc harea (rn_b_byte hv hv1 hv2 hus hno) ?_
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
        xent
  ·
    have h4b : (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rcx.toBitVec.toNat 0#32) == 4#8) = false := by
      assumption
    rw [hrcx] at h4b
    have hnc : ∀ c u, v2 ≠ .const c u := by
      intro c u he
      exact absurd ((tag_const_iff v2).mpr ⟨c, u, he⟩) (tag8_ne hok.arena hv2 h4b)
    xend
    refine ret_out V K none x.σ x.x x.φ (s := t) rfl h24t ?_ hdf ?_ hkept
      ⟨rn_b_head hv hv1 hv2 hnc, rfl, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
    · exact be_rsp_ret hsp24
    · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
    · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← hsp24, ht, be_off24_16, be_off24_8, ← h14', ← h15']
      xent

end ConLecheX86.F2.Prove.F7.ReduceNat

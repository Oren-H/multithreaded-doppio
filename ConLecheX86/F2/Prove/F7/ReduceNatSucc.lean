import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.F7.ReduceNatSucc
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLeche.Cached
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open Kraken.X64.Parser
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceNat
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.ReduceNat

open ConLecheX86.Prove.F7.RecEtaTele (zext32)

variable (V : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 8000000 in
/-- **The name is `Nat.succ`**: `lit_ok`, `whnf b`, `raw`, to the cut `reduce_nat__s_lit` or `reduce_nat__none`. -/
theorem r_succ_go {kk : Nat} (hk : XInfixAt code kk) (hV : RnView V) (nd : Nat) (hnd : nd ≤ 65536)
    (hLit : (litNatK V nd).Meets 0 (Kraken.Labels.label! "lit_ok"))
    (hMk : (mkNatLitK V nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit"))
    (f : Nat) (hKB : KnotBelow V K (f + 1)) (x : KArgs V HD) (R : SepProp) (ra : Int64)
    (t s : MachineData) (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s)
    (hdf : s.df = false) (hkept : Kept t s) (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (h14 : s.regs.r14.toBitVec = x.S) (h15 : s.regs.r15.toBitVec = x.B)
    (hrep : KRep V x.fe x.x x.σ) (hφn : x.φ ≤ f) (hφt : x.φ ≤ fuelTop)
    (hlo : x.lo.toNat + cStackSlack ≤ x.lim.toNat) (harea : StackArea x.lo s.regs.rsp.toBitVec)
    (hsA : StoreAcc2 x.B x.S x.x.img) (htA : V.T.acc x.S x.x.tv) (heA : V.envAcc x.S x.B x.x.env)
    (hhA : RdOK (x.S + 8192#64) (4 * x.x.hs.length)) (hkA : V.keptAcc x.S x.B x.x.kept)
    (hS : WrOK s.regs.r14.toBitVec 4096)
    (hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat) (h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)
    (hfrR : RdOK (s.regs.rsp.toBitVec - 24#64) (24 + 8)) (hfrW : WrOK (s.regs.rsp.toBitVec - 24#64) (24 + 8))
    (hsi : s.regs.rsi.toBitVec.toNat = x.a.d)
    (hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length))
    (hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length))
    {f1 bb cn us : Handle} (hv : x.σ.store.viewE? x.a.i = some (NodeE.app f1 bb))
    (hbl : (x.σ.store.viewE? bb).isSome = true)
    (hv1 : x.σ.store.viewE? f1 = some (NodeE.const cn us)) (hus : x.σ.store.viewLs? us = some [])
    (hcn32 : cn < 2 ^ 32)
    (hwk5 : (x.x.hs.getD 5 0).toNat = x.fe.wk.get WkN.natSuccName)
    {us0 : Handle}
    (hz70 : x.σ.store.node? (x.x.hs.getD 70 0).toNat = some (Node.e (NodeE.const (x.fe.wk.get WkN.natZeroName) us0)))
    (hl0 : x.σ.store.node? us0 = some (Node.ls [])) (h70 : 70 < x.x.hs.length)
    (r1 rN rb : BitVec 64) (hrbp : rb.toNat = bb) (hrN : rN.toNat = cn)
    (heq : BitVec.setWidth 32 rN = x.x.hs.getD 5 0#32) {rc : BitVec 64} {fl : StatusFlags} :
    wpS
        (⸨prog|
          call lit_ok
          testl %eax, %eax
          jz reduce_nat__none
          movl %ebp, %edi
          movq %r12, %rsi
          call whnf
          cmpb $9, (%r15, %rax, 4)
          jz reduce_nat__s_lit
          cmpl 8472(%r14), %eax
          jnz reduce_nat__none
          xorl %edi, %edi
          call st_mk_natlit⸩)
        (fun s' =>
          Runs (Host.addrOf (kk + List.length b0 + List.length b0f + List.length b1 + List.length b2 + List.length b3)) s'
            ((cuts V K f x R ra t).Tgt ((rnc V K f).Outcome 0 x R ra t) 3))
        (fun a s' => Runs a s' ((cuts V K f x R ra t).Tgt ((rnc V K f).Outcome 0 x R ra t) 3))
        {
          regs :=
            { rax := { toBitVec := r1 }, rbx := s.regs.rbx, rcx := { toBitVec := rc },
              rdx := { toBitVec := rN }, rsi := s.regs.rsi, rdi := { toBitVec := 1#64 },
              rsp := { toBitVec := s.regs.rsp.toBitVec - 24#64 }, rbp := { toBitVec := rb }, r8 := s.regs.r8,
              r9 := s.regs.r9, r10 := s.regs.r10, r11 := s.regs.r11, r12 := s.regs.rsi, r13 := s.regs.r13,
              r14 := s.regs.r14, r15 := s.regs.r15 },
          zmms := s.zmms, status := fl, df := s.df, dmem := s.dmem }
        ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
            (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
              (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                  ((KCells V s.regs.r14.toBitVec s.regs.r15.toBitVec x.x ∗
                      KnotWords s.regs.r14.toBitVec x.lim x.φ x.e ∗
                        memRegion x.lo ((s.regs.rsp.toBitVec - 24#64).toNat - x.lo.toNat)) ∗
                    R)).Satisfies := by
  have hok := hrep.1
  have hF := hV x.fe x.x x.σ hrep
  have hs : wkIs x.fe cn .natSuccName = true := name_eq hrN hcn32 hwk5 heq
  have h32 : 32 ≤ s.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have hneedM : x.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by
    rw [sub24_nat _ (by omega)]; have : cStackSlack = 1048576 := rfl; omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
    rw [sub24_8 _ h32]; exact harea.below (by have : cStackSlack = 1048576 := rfl; omega)
  have halC := sub24_al _ (by omega) hal
  have hacc0 : KAcc V x.S x.B x.x := ⟨hsA, htA, heA, hhA, hkA⟩
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [h14, h15]
  xcallK2 hLit with (re V x x.x x.σ x.φ ()) (frame := F0)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => rfl
  case hrep => exact hrep
  case hn => exact hφt
  case htop => exact hφt
  case hlo => exact hlo
  case hneed => exact hneedM
  case hacc => exact hacc0
  case hxacc => trivial
  case harea => exact hareaC
  case hal => exact halC
  case hdf => exact hdf
  case hend =>
    intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
      (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
  case hret =>
    intro s1 lv σ1 x1 φ1 hm1 hres1 hrep1 hgeom1 hext1 hφ1 hext1_pk
    simp only [re] at hm1 hrep1 hgeom1 hext1 hφ1 hext1_pk
    rw [litV_run] at hm1
    obtain ⟨hlv, hσ1⟩ : natLitH x.σ.store x.fe x.fe.wk = lv ∧ x.σ = σ1 := by
      injection hm1 with h; injection h with h1 h2; exact ⟨h1, h2⟩
    subst hσ1
    have hax1 : (afterCall _ s1).regs.rax.toBitVec.toNat = lv.toNat := hres1
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    rw [← h14, ← h15]
    have hlv1 : lv.toNat ≤ 1 := by cases lv <;> decide
    xrun hk
    ·
      rename_i _ hnz
      have hlvT : lv = true := by
        cases lv with
        | true => rfl
        | false =>
          exfalso
          have e : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by
            apply BitVec.eq_of_toNat_eq
            have h0 : s1.regs.rax.toBitVec.toNat = 0 := hax1
            simp [BitVec.toNat_setWidth, h0]
          rw [e] at hnz; exact absurd hnz (by decide)
      subst hlvT
      have hbb32 : bb < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (show LiveE x.σ.store bb from hbl)
      rw [h14, h15]
      xcallK2 (hKB f (Nat.lt_succ_self f)).whnf with (re V x x1 x.σ φ1 (⟨bb, x.a.d⟩ : HD)) (frame := F1)
      case hmem =>
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        xent
      case h14 => exact h14
      case h15 => exact h15
      case hregs => exact ⟨zext32 hrbp hbb32, hsi, hbl⟩
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 hφn
      case htop => exact Nat.le_trans hφ1 hφt
      case hlo => exact hlo
      case hneed =>
        show x.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat
        have := hneedM; omega
      case hacc => exact hacc0.of_geom hgeom1
      case hxacc => trivial
      case harea => exact hareaC
      case hal => exact halC
      case hdf => rfl
      case hend =>
        intro ra' a' s'' hg hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2
          hkept (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
      case hret =>
        intro s2 w σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
        have hax2 : s2.regs.rax.toBitVec.toNat = w := hres2.1
        obtain ⟨vw, hvw⟩ := Option.isSome_iff_exists.mp hres2.2
        have hok2 := hrep2.1
        have hw32 : w < 2 ^ 32 := (live_facts2 hok2 hvw).2.2.2.2
        have hw3 : w + 3 ≤ x2.img.us.length := viewE_span hok2 hvw
        have hG2 : KGeom V x.x x2 := hgeom1.trans hgeom2
        have hacc2 : KAcc V x.S x.B x2 := hacc0.of_geom hG2
        have hB2 : RdOK s.regs.r15.toBitVec (4 * x2.img.us.length) := by
          rw [h15]; exact RdOK.of_wr hacc2.1.2.1
        have hH2 : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x2.hs.length) := by
          rw [h14]; exact hacc2.2.2.2.1
        have hax2' : s2.regs.rax.toBitVec.toNat < x2.img.us.length := by
          simp only [Handle] at hw3 hax2 ⊢; omega
        have hF2 := hV x.fe x2 σ2 hrep2
        obtain ⟨us0', hz70', hl0'⟩ := hF2.2.1
        have h70' : 70 < x2.hs.length := slot70 hok2.wf hz70'
        have hR70 : RdOK (s.regs.r14.toBitVec + 8472#64) 4 := by
          refine RdOK.within hH2 ?_
          have e : s.regs.r14.toBitVec + 8472#64 - (s.regs.r14.toBitVec + 8192#64) = 280#64 := by
            rw [show s.regs.r14.toBitVec + 8472#64 = s.regs.r14.toBitVec + 8192#64 + 280#64 by
              rw [BitVec.add_assoc]; rfl]
            exact X86WP.bv_add_sub_cancel_left _ _
          have e2 : (280#64 : BitVec 64).toNat = 280 := rfl
          rw [e, e2]; omega
        have hX2 : x.σ.store.Ext σ2.store := hext2
        have hX2_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ2.store x.x.img x2.img :=
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk
        have hΦ2 : φ2 ≤ x.φ := Nat.le_trans hφ2 hφ1
        have hgo : rnM V K f x x.σ = sTail (K x.fe f x.e) x.fe x.a.d bb x.σ := rn_s_go hv hv1 hus hs hlv
        simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
        rw [← h14, ← h15]
        xrun hk
        ·
          have h9 : BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) = 9#8 := by assumption
          rw [hax2] at h9
          obtain ⟨n, rfl⟩ := (tag_natLit_iff vw).mp (tag8_eq hok2.arena hvw h9)
          have hM : rnM V K f x x.σ = sRest x.fe n σ2 := by rw [hgo]; exact s_mid hm2 (raw_lit hvw)
          xcut (.sLit σ2 x2 φ2 w n)
          · refine ⟨⟨?_, rfl, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsi, ?_, ?_, ?_, ?_, ?_,
              hlo, hφn, hφt, hrep2, hG2, hX2, hΦ2, hX2_pk, hacc2⟩, hax2, hvw, hM⟩
            · show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64; rw [hsp]
            · rw [← hsaved.2.2.2.2.1]; exact h14
            · rw [← hsaved.2.2.2.2.2]; exact h15
            · rw [← hsp]; exact hal
            · rw [← hsp]; exact hlim
            · rw [← hsp]; exact harea
          · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14, ← h15]
            xsep hm
        ·
          have h70e : BitVec.setWidth 32 s2.regs.rax.toBitVec = x2.hs.getD 70 0#32 := by assumption
          have hwz : w = (x2.hs.getD 70 0#32).toNat := eq_of_sw32 hax2 hw32 h70e
          rw [h14, h15]
          xcallK2 hMk with (re V x x2 σ2 φ2 (⟨0⟩ : N1)) (frame := F3)
          case hmem =>
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            xent
          case h14 => exact h14
          case h15 => exact h15
          case hregs => first | rfl | simp [N1.regs]
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hΦ2 hφt
          case htop => exact Nat.le_trans hΦ2 hφt
          case hlo => exact hlo
          case hneed => exact hneedM
          case hacc => exact hacc2
          case hxacc => trivial
          case harea => exact hareaC
          case hal => exact halC
          case hdf => rfl
          case hend =>
            intro ra' a' s'' hg hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg hsaved.2.2.2.2.1
              hsaved.2.2.2.2.2 hkept (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
          case hret =>
            intro s3 z σ3 x3 φ3 hm3 hres3 hrep3 hgeom3 hext3 hφ3 hext3_pk
            simp only [re] at hm3 hrep3 hgeom3 hext3 hφ3 hext3_pk
            have hr0 : rawNatLitH?F2 x.fe w σ2 = .ok (some 0, σ3) := raw_zero_of_eq hF2 hwz hm3
            have hM : rnM V K f x x.σ = sRest x.fe 0 σ3 := by rw [hgo]; exact s_mid hm2 hr0
            have hvz : σ3.store.viewE? z = some (.natLit 0) := mkNatLit_view hok2.wf hm3
            have hax3 : s3.regs.rax.toBitVec.toNat = z := hres3.1
            have hG3 : KGeom V x.x x3 := hG2.trans hgeom3
            have hacc3 : KAcc V x.S x.B x3 := hacc0.of_geom hG3
            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
            rw [← h14, ← h15]
            xrun hk
            xcut (.sLit σ3 x3 φ3 z 0)
            · refine ⟨⟨?_, rfl, hkept, hsaved.2.2.2.1, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hsi, ?_, ?_, ?_, ?_, ?_,
                hlo, hφn, hφt, hrep3, hG3, hX2.trans hext3, Nat.le_trans hφ3 hΦ2, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk), hacc3⟩, hax3, hvz, hM⟩
              · show s.regs.rsp.toBitVec - 24#64 = t.regs.rsp.toBitVec - 24#64; rw [hsp]
              · rw [← hsaved.2.2.2.2.1]; exact h14
              · rw [← hsaved.2.2.2.2.2]; exact h15
              · rw [← hsp]; exact hal
              · rw [← hsp]; exact hlim
              · rw [← hsp]; exact harea
            · simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
              rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14, ← h15]
              xsep hm
        ·
          have h9n : (BitVec.setWidth 8 (x2.img.us.getD s2.regs.rax.toBitVec.toNat 0#32) == 9#8) = false := by
            assumption
          have h70n : (BitVec.setWidth 32 s2.regs.rax.toBitVec == x2.hs.getD 70 0#32) = false := by assumption
          rw [hax2] at h9n
          have hnl : ∀ n, vw ≠ .natLit n := by
            intro n he
            exact absurd ((tag_natLit_iff vw).mpr ⟨n, he⟩) (tag8_ne hok2.arena hvw h9n)
          have hne : w ≠ (x2.hs.getD 70 0#32).toNat := ne_of_sw32 hax2 hw32 h70n
          have hrn : rawNatLitH?F2 x.fe w σ2 = .ok (none, σ2) := raw_none_of_ne hF2 hok2.wf hvw hnl hne
          xend
          refine ret_out V K none σ2 x2 φ2 hsp h24 rfl rfl hsaved hkept
            ⟨by rw [hgo]; exact s_none hm2 hrn, rfl, hrep2, hG2, hX2, hΦ2, hX2_pk⟩ hm ?_
          simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          xent
    ·
      rename_i _ hz0 _
      have hlvF : lv = false := by
        cases lv with
        | false => rfl
        | true =>
          exfalso
          have h1 : s1.regs.rax.toBitVec.toNat = 1 := hax1
          have h2 := congrArg BitVec.toNat hz0
          simp only [BitVec.toNat_setWidth, h1] at h2
          exact absurd h2 (by decide)
      subst hlvF
      xend
      refine ret_out V K none x.σ x1 φ1 hsp h24 rfl rfl hsaved hkept
        ⟨rn_s_no hv hv1 hus hs hlv, rfl, hrep1, hgeom1, hext1, hφ1, hext1_pk⟩ hm ?_
      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xent

set_option maxHeartbeats 8000000 in
/-- **The cut `reduce_nat__s_lit`**: `nat_succ(h)`, then the return of its node; its give-up is the function's. -/
theorem r_sLit {kk : Nat} (hk : XInfixAt code kk) (nd : Nat) (hnd : nd ≤ 65536)
    (hSucc : (succK V nd).Meets 0 (Kraken.Labels.label! "nat_succ"))
    (f : Nat) (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData)
    (σc : RState) (xc : KImg V) (φc h n : Nat) :
    (cuts V K f x R ra t).Region ((rnc V K f).Outcome 0 x R ra t) (.sLit σc xc φc h n) := by
  xenter hk
  obtain ⟨⟨hsp24, hdf, hkept, h13, h14, h15, hr12, hS, hB, hal, hlim, harea, hlo, hφn, hφt, hrep, hG, hX, hΦ, hX_pk,
    hacc⟩, hax, hvh, hM⟩ := hpre
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := t_rsp hsp24
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hB
  have hok := hrep.1
  have hl : (σc.store.viewE? h).isSome = true := by rw [hvh]; rfl
  have hh32 : h < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (show LiveE σc.store h from hl)
  have hnode : σc.store.node? h = some (.e (.natLit n)) := ConLecheX86.F2.Prove.F5.Spine.node_of_viewE hvh
  have h32 : 32 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have h24t : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have : cStackSlack = 1048576 := rfl; omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    rw [hsp24, sub24_8 _ h32]; exact harea.below (by have : cStackSlack = 1048576 := rfl; omega)
  have halC : s.regs.rsp.toBitVec.toNat % 16 = 0 := by rw [hsp24]; exact sub24_al _ (by omega) hal
  have hneedC : x.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat := by
    rw [hsp24, sub24_nat _ (by omega)]; have : cStackSlack = 1048576 := rfl; omega
  have hfr : StackAt 24 t.regs.rsp.toBitVec := harea.guard h24t
  obtain ⟨hfrR0, hfrW0⟩ := hfr
  have hfrR : RdOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrR0
  have hfrW : WrOK s.regs.rsp.toBitVec (24 + 8) := by rw [hsp24]; exact hfrW0
  simp only [FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
  rw [← hsp24, ht, ← h14', ← h15']
  xrun hk
  rw [h14', h15']
  xcallK2 hSucc with (re V x xc σc φc (⟨h, n⟩ : HN)) (frame := F0)
  case hmem =>
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    xent
  case h14 => exact h14'
  case h15 => exact h15'
  case hregs => exact ⟨zext32 hax hh32, hnode⟩
  case hrep => exact hrep
  case hn => exact Nat.le_trans hΦ hφt
  case htop => exact Nat.le_trans hΦ hφt
  case hlo => exact hlo
  case hneed => exact hneedC
  case hacc => exact hacc
  case hxacc => trivial
  case harea => exact hareaC
  case hal => exact halC
  case hdf => exact hdf
  case hend =>
    intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of V hg h14 h15 hkept
      (ConLecheX86.Prove.F7.RecEtaTele.any_drop hm' (by xent))))
  case hret =>
    intro s2 r σ2 x2 φ2 hm2 hres2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    simp only [re] at hm2 hrep2 hgeom2 hext2 hφ2 hext2_pk
    have hMr : rnM V K f x x.σ = .ok (some r, σ2) := hM.trans (s_rest_ok hm2)
    have hax2 : s2.regs.rax.toBitVec.toNat = r := hres2.1
    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2, re]
    rw [← h14', ← h15']
    xrun hk
    xend
    refine ret_out V K (some r) σ2 x2 φ2 (s := t) rfl h24t ?_ rfl ?_ hkept
      ⟨hMr, ⟨hax2, hres2.2⟩, hrep2, hG.trans hgeom2, hX.trans hext2, Nat.le_trans hφ2 hΦ, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX hext2 hX_pk hext2_pk)⟩ hm ?_
    · exact rsp_ret hsp24
    · exact ⟨rfl, rfl, rfl, h13, h14, h15⟩
    · simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← hsp24, ht, off24_16, off24_8, ← h14', ← h15']
      xent

end
end ConLecheX86.F2.Prove.F7.ReduceNat

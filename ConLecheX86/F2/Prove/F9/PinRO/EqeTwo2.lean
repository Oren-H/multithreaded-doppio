import ConLecheX86.F2.Prove.F9.PinRO.EqeBase2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Link X86WP.Heap X86WP.Mech X86WP.Loop ConLeche
open ConLecheX86.Prove.Store (ArenaOK2 FieldsOK2 tagOf pack fld)
open ConLecheX86.Prove.F10.B3 (rd_lp rd_tag rd_fields rd_live node_of_decodeE tag8_eq_iff pack_lo32 pack_hi32
  decodeE_two_view)
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe
open_if_ns ConLecheX86.Prove.F9.PinEq.RO.Eqe ConLecheX86.Prove.F9.PinEq.RO ConLecheX86.Prove.F9.PinEq ConLecheX86.Prove.F9 ConLecheX86.Prove

open ConLecheX86.F2.Prove.F9.PinEq.Eql (idx8 idx8p lo32_of hi32_of setz_val beq_bv beq_bv32 beq_n any2 any_absorb
  ret_mem tag_eq_of tag32_eq_iff frame_split sub_24_8 toNat_subk join3 ce_rsp ac_eq not_ult below8 rd_fields2)

/-- A child unit read by `movl c(%r15,%reg,4)`, zero-extended: the unit `J = j` holds `a`. -/
private theorem unit_at {us : List (BitVec 32)} {J j a : Nat} (hJ : J = j) (hf : us.getD j 0 = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 32) : (BitVec.setWidth 64 (us.getD J 0#32)).toNat = a := by
  subst hJ; exact ConLecheX86.F2.Prove.F5.HLB.unit_val hf ha

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The region `pin_eqe__two`**: the frame, the call on the first children, then the return of `0` or the tail
jump on the second children. -/
theorem r_two {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (ih : ∀ m < n, (EBX m).Meets 0 (Kraken.Labels.label! "pin_eqe")) (x : PArgs Expr) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((EBX n).Outcome 0 x R ra t) .two := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hal,
      ⟨⟨hS, hB, hM, hdi, hsi, hwf, har, hmap, hdr, hdp, hlim⟩, hpn⟩,
      ⟨haW, haH, haL, haLim, haM, harea⟩, hrS⟩, hge, a1, a2, b1, b2, vr, vp, hvr, hvp, hkind⟩ := hpre
  have hnr := node?_of_viewE hvr
  have hnp := node?_of_viewE hvp
  obtain ⟨-, hlr, hW⟩ := live_e hwf har hnr
  obtain ⟨-, hlp, -⟩ := live_e hwf har hnp
  delta Handle at hlr hlp
  have hrw : s.regs.rdi.toBitVec.toNat < x.us.length := by homega
  have hpw : s.regs.rsi.toBitVec.toNat < x.us.length := by homega
  have hrw1 : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by homega
  have hpw1 : s.regs.rsi.toBitVec.toNat + 2 < x.us.length := by homega
  have hr32 : x.r < 2 ^ 32 := by homega
  have hp32 : x.p < 2 ^ 32 := by homega
  obtain ⟨e1, e2, f1, f2, he1, he2, hf1, hf2, hb1, hb2, hiff⟩ :=
    se_two x.np (x.nr.map .param) hdr hdp hvr hvp hkind
  have hfr : x.us.getD (x.r + 1) 0 = BitVec.ofNat 32 a1 ∧ x.us.getD (x.r + 2) 0 = BitVec.ofNat 32 a2 := by
    rcases hkind with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact rd_fields2 har hnr
  have hfp : x.us.getD (x.p + 1) 0 = BitVec.ofNat 32 b1 ∧ x.us.getD (x.p + 2) 0 = BitVec.ofNat 32 b2 := by
    rcases hkind with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact rd_fields2 har hnp
  have hb32 : ∀ {h : Nat} {u : Expr}, x.st.decodeE h = some u → h + 3 ≤ x.us.length := by
    intro h u hu
    obtain ⟨_, -, hn⟩ := node_of_decodeE hu
    exact (live_e hwf har hn).2.1
  have ha1 := hb32 he1; have ha2 := hb32 he2; have hb1' := hb32 hf1; have hb2' := hb32 hf2
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 48) hge
  have hT32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by omega
  simp only [pinC_pre, pcells_def]
  rw [← hS, ← hB, ← hM]
  rw [← hS] at haH haLim
  rw [← hB] at haW
  rw [← hM] at haM
  rw [← hsp, frame_split hT32]
  xstep 7
  xcallHe (ih x.p hpn) with ({ x with r := a1, p := b1, er := e1, ep := f1 } : PArgs Expr) (frame := F)
  case hd => omega
  case hmem =>
    rw [ebx_pre]; simp only [pcells_def]
    rw [ce_rsp, X86WP.get64_rsp]
    dsimp only
    rw [sub_24_8 (by omega), memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS, ← hM]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    rw [toNat_subk (a := 24) (by omega)]; omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, he1, hf1, hlim⟩, hb1⟩
    · exact unit_at (a := a1) (by homega) hfr.1 (by homega)
    · exact unit_at (a := b1) (by homega) hfp.1 (by homega)
  case hacc =>
    refine ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, ?_⟩
    rw [ce_rsp]
    show StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [sub_24_8 (by omega)]
    exact harea.below (n := 32) (by omega)
  case hstk =>
    rw [X86WP.get64_rsp]
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [sub_24_8 (by omega)]
    exact (harea.below (n := 32) (by omega)).guard (slack := 0) (by rw [toNat_subk (by omega)]; omega)
  case hend =>
    intro ra' a' s'' hend hm'
    refine X86WP.Runs.done (Or.inl (Or.inr ⟨⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hend.1
      (hsaved.2.2.2.2.1) (hsaved.2.2.2.2.2) hkept, hend.2⟩, ?_⟩))
    exact any_absorb (any_absorb (any_absorb (any_absorb hm')))
  case hret =>
    intro s'' hres
    have hr1 : s''.regs.rax.toBitVec = if x.st.pinEqE a1 (subE x.np x.nr f1) then 1#64 else 0#64 := hres.1
    have hr10 : s''.regs.r10 = s.regs.r10 := hres.2.1
    have hr11 : s''.regs.r11 = s.regs.r11 := hres.2.2
    rw [ite_pinEqE he1] at hr1
    rw [ebx_post]; simp only [pcells_def]
    rw [ce_rsp, X86WP.get64_rsp, ac_eq]
    dsimp only
    rw [sub_24_8 (by omega), memRegion_zero, SepProp.emp_sepConj, ← hB, ← hS, ← hM]
    xrun hk
    ·
      rename_i hnz
      have h1 : e1 = subE x.np x.nr f1 := by
        by_cases hn : e1 = subE x.np x.nr f1
        · exact hn
        · have e : (if e1 = subE x.np x.nr f1 then (1#64 : BitVec 64) else 0#64) = 0#64 := by simp [hn]
          rw [e] at hr1; rw [hr1] at hnz; simp at hnz
      refine p_tailX (ih x.p hpn) (x' := { x with r := a2, p := b2, er := e2, ep := f2 }) ?_ rfl hsp hal rfl
        hsaved hkept ⟨hr10.trans hun.1, hr11.trans hun.2⟩ ⟨⟨hS, hB, hM, ?_, ?_, hwf, har, hmap, he2, hf2, hlim⟩, hb2⟩
        ⟨hB ▸ haW, hS ▸ haH, haL, hS ▸ haLim, hM ▸ haM, harea⟩ ?_
      · dsimp only; simp only [pcells_def]; rw [← hS, ← hB, ← hM]
        exact SepProp.entails_trans (by xent) (join3 (v1 := s.regs.rdx.toBitVec) (v2 := s.regs.rsi.toBitVec)
          (v3 := s.regs.rdi.toBitVec) hT32)
      · exact unit_at (a := a2) (by homega) hfr.2 (by homega)
      · exact unit_at (a := b2) (by homega) hfp.2 (by homega)
      · show x.st.pinEqE a2 (subE x.np x.nr f2) = x.st.pinEqE x.r (subE x.np x.nr x.ep)
        rw [Bool.eq_iff_iff, pinEqE_iff _ he2, pinEqE_iff _ hdr]
        exact ⟨fun h => hiff.2 ⟨h1, h⟩, fun h => (hiff.1 h).2⟩
    ·
      rename_i hz
      have h1 : ¬ e1 = subE x.np x.nr f1 := by
        intro hy
        have e : (if e1 = subE x.np x.nr f1 then (1#64 : BitVec 64) else 0#64) = 1#64 := by simp [hy]
        rw [e] at hr1; rw [hr1] at hz; simp at hz
      have hne : ¬ x.er = subE x.np x.nr x.ep := fun h => h1 (hiff.1 h).1
      xend
      refine p_retX (dec := Store.decodeE) (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved hkept
        ⟨hr10.trans hun.1, hr11.trans hun.2⟩ hr1 ?_ (ret_mem ?_)
      · rw [ite_pinEqE hdr]; simp only [subE_def, h1, hne, ite_false]
      · rw [← hsp]; simp only [pcells_def]; rw [← hS, ← hB, ← hM]
        exact SepProp.Satisfies.mono (SepProp.entails_trans (by xent) (join3 (v1 := s.regs.rdx.toBitVec)
          (v2 := s.regs.rsi.toBitVec) (v3 := s.regs.rdi.toBitVec) hT32)) hm

end ConLecheX86.F2.Prove.F9.PinEq.RO.Eqe

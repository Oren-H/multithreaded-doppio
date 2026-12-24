import ConLecheX86.F2.Prove.Store.WordRd
import ConLecheX86.F2.Prove.F7.DefeqCtorT
import ConLecheX86.F2.Prove.F7.DefeqE
import ConLecheX86.F2.Prove.F7.Infer.Darg
import ConLecheX86.F2.Prove.F7.V13.Code

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.DefeqC
open ConLecheX86.F2.Prove.F7.DefeqCtor

namespace ConLecheX86.F2.Prove.F7.V13.CtorT
open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F7.DefeqCtorT

variable [XHost]

/-- `defeq_ctor_target(rdi e)` for an `e` without free variables: `ctorTargetH fe e`. -/
def ctorTargetNK (V : KView) (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := fun σ h t => E1.regs σ h t ∧ σ.store.hasFV h = false, res := resON, need := nd }
    (fun x fe _ => ctorTargetH fe x) fuelTop

section Machine
variable (W : KView)

inductive Cut | entry

def cuts (nd : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "defeq_ctor_target"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorTargetNK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).args x s ∧
        (ctorTargetNK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗
          R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt CtorTarget.code k) (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W nd x R ra t).Region ((ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hle⟩, hfv0⟩, hrep, hφn, hφt, hlim, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have he32 : x.a < 2 ^ 32 := hle.lt32 hrep.1.wf
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by simp only at hneed; lia
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (show (x.σ.store.viewE? x.a).isSome = true from hle)
  obtain ⟨htag0, hfl0, hh0, hw0, hh032⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv0
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hel : x.a < x.x.img.us.length := by simp only [handle_eq] at hw0 ⊢; lia
  simp only [KCells, StoreCells2]
  rw [← h15, frame3 (by lia : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)]
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by lia)
  xrun hk
  ·
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) (by lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hal' : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
    have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by lia
    rw [← h14]
    refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?fr1) (by xtgt) hsl x x.x x.σ x.φ emp x.a ?mem1 h14 h15
      hdi hle hrep hacc harea' hlo8 hal' (by first | rfl | exact hdf) ?ret1
    case mem1 =>
      simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14, ← h15]
      xent
    case ret1 =>
    intro s1 ⟨na, h1, hna, hfn, hax1, hdx1, hl1⟩
    simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [← h14, ← h15]
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hl1
    obtain ⟨htag1, hfl1, hh1, hw2, hh32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv1
    have hax1' : s1.regs.rax.toBitVec.toNat = na := hax1
    have hdx1' : s1.regs.rdx.toBitVec.toNat = h1 := hdx1
    have hhl : h1 < x.x.img.us.length := by lia
    have htv := tag_val8 hrep.1.arena hv1
    have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; lia
    xnorm
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s1.regs.rdx.toBitVec) (us := x.x.img.us) (by xent) (by lia)) (fun rdT => ?_)
    refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s1.regs.rdx.toBitVec) (us := x.x.img.us) (c := 8)
      (j := s1.regs.rdx.toBitVec.toNat + 2) (by xent) rfl rfl (by lia)) (fun rdC => ?_)
    xrun hk
    ·
      rename_i hb
      rw [hdx1', htv] at hb
      obtain ⟨c, us, rfl⟩ : ∃ c us, v1 = .const c us := by
        cases v1 <;> simp [tagOf] at hb ⊢
      obtain ⟨vc, hvc⟩ := const_name hrep.1.wf hv1
      have hc32 := (handle_bounds hrep.1.wf hvc).2
      have hc1 := (handle_bounds hrep.1.wf hvc).1
      have hlo : x.x.img.us.getD (h1 + 2) 0#32 = BitVec.ofNat 32 c := const_unit hfl1
      have hrc : (BitVec.setWidth 64 (x.x.img.us.getD (s1.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = c := by
        rw [hdx1', hlo]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        simp only [handle_eq] at hc32 ⊢; lia
      refine wpS_callEnvFind W (F := ?fr2) (by xtgt) hef x x.x x.σ x.φ emp c ?mem2 h14 h15 hrc ⟨vc, hvc⟩ hrep hφ64
        hacc harea' hlo8 hal' (by first | rfl | exact hdf) ?ret2 ?end2
      case mem2 =>
        simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
        rw [← h14, ← h15]
        xent
      case end2 =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyDC hm')))
      case ret2 =>
      intro s2 φ2 hφ2 hfa2 q1 q2 q3 q4
      clear q1 q2 q3 q4
      simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      unfold FindAns at hfa2
      have hEA : EnvAcc x.x.env := hacc.2.2.1
      have hER : EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.1
      cases hfv : x.fe.findV x.σ.store c with
      | none =>
        simp only [hfv] at hfa2
        have hax2 : s2.regs.rax.toBitVec = 0#64 := hfa2.1
        xstep 2
        rotate_left
        · exfalso
          have h0 : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
          rw [hax2] at h0
          exact absurd h0 (by decide)
        xrun hk
        xend
        refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
          (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
          (ct_notctor hfv0 hfn hv1 (fun cv np nf T h => by rw [hfv] at h; cases h)) rfl hrep hφ2 ?_
        rw [h14, h15] at hm
        simp only [KCells, StoreCells2]
        xsep hm
      | some ci =>
        simp only [hfv] at hfa2
        obtain ⟨base, ws, lim, o, Oth, hraxN, hcr, hlim', hbg, hb0, hwb, hEC⟩ :=
          crec_gen (S := s.regs.r14.toBitVec) hfa2 hER hEA
        have hraxN' : s2.regs.rax.toBitVec.toNat = base.toNat + 8 * o := hraxN
        clear hraxN
        have hrb : RdOK base (8 * ws.length) := RdOK.of_wr hwb
        have ho6 := hcr.1
        have hEnv : W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env = (base ↦₆₄* ws) ∗ Oth := hEC
        rw [hEnv]
        have k0 : (s2.regs.rax.toBitVec - base).toNat = 8 * o := by rw [BitVec.toNat_sub, hraxN']; lia
        have k20 : (s2.regs.rax.toBitVec + 20#64 - base).toNat = 8 * (o + 2) + 4 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
        have k24 : (s2.regs.rax.toBitVec + 24#64 - base).toNat = 8 * (o + 3) := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
        have k28 : (s2.regs.rax.toBitVec + 28#64 - base).toNat = 8 * (o + 3) + 4 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hraxN']; simp only [BitVec.toNat_ofNat]; lia
        have hhs : x.x.hs.length = 4096 := (hW _ _ _ hrep.2.2.2.1).1
        have hnat : (x.x.hs.getD 3 0#32).toNat = x.fe.wk.get .natName := (hW _ _ _ hrep.2.2.2.1).2
        have hH3 : RdOK (s.regs.r14.toBitVec + 8204#64) 4 := by
          have hH : RdOK (s.regs.r14.toBitVec + 8192#64) (4 * x.x.hs.length) := by rw [h14]; exact hacc.2.2.2.1
          rw [hhs] at hH
          refine RdOK.within hH ?_
          rw [show s.regs.r14.toBitVec + 8204#64 - (s.regs.r14.toBitVec + 8192#64) = 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide
        xnorm
        have a0 : RdOK (s2.regs.rax.toBitVec) 1 := hrb.within (by rw [k0]; lia)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W8) (a := base) (ws := ws) (i := o) (by xent) k0 (by lia)) (fun rd0 => ?_)
        have a20 : RdOK (s2.regs.rax.toBitVec + 20#64) 4 := hrb.within (by rw [k20]; lia)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hi (a := base) (ws := ws) (i := o + 2) (by xent) k20 (by lia)) (fun rd20 => ?_)
        have a24 : RdOK (s2.regs.rax.toBitVec + 24#64) 4 := hrb.within (by rw [k24]; lia)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W32) (a := base) (ws := ws) (i := o + 3) (by xent) k24 (by lia)) (fun rd24 => ?_)
        have a28 : RdOK (s2.regs.rax.toBitVec + 28#64) 4 := hrb.within (by rw [k28]; lia)
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_hi (a := base) (ws := ws) (i := o + 3) (by xent) k28 (by lia)) (fun rd28 => ?_)
        clear k0 k20 k24 k28
        xrun hk
        ·
          have hb5 : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8 := by
            assumption
          have hTn : (BitVec.setWidth 32 (ws.getD (o + 2) 0#64 >>> (8 * 4)) == x.x.hs.getD 3 0#32) = false := by
            assumption
          have hkeq : s1.regs.rax.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD (o + 3) 0#64 >>> (8 * 4))) +
              BitVec.setWidth 64 (BitVec.setWidth 32
                (ws.getD (o + 3) 0#64)) := by
            assumption
          obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
          have hrdiT : (BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD (o + 2) 0#64 >>> (8 * 4)))).toNat = T := by
            exact hi_val rfl hT
          have hTne : T ≠ x.fe.wk.get .natName := by
            intro hTe
            have h1 := hi32 (w := ws.getD (o + 2) 0#64) (k := 8 * 4) rfl hT
            have h2 : BitVec.setWidth 32 (ws.getD (o + 2) 0#64 >>> (8 * 4)) = x.x.hs.getD 3 0#32 :=
              BitVec.eq_of_toNat_eq (by rw [h1, hnat, hTe])
            rw [h2] at hTn
            simp at hTn
          have hkk : na = np + nf := by
            have h1 := sum_val (w := ws.getD (o + 3) 0#64) (k := 8 * 4) rfl hnp hnf
            rw [← hkeq, hax1'] at h1
            lia
          have hnmT : ∃ v, x.σ.store.node? T = some (.n v) := hrep.2.2.1.2 c _ hfv
          refine wpS_callEnvFind W (F := ?fr3) (by xtgt) hef x x.x x.σ φ2 emp T ?mem3 h14 h15 hrdiT hnmT hrep
            (by lia) hacc harea' hlo8 hal' (by first | rfl | exact hdf) ?ret3 ?end3
          case mem3 =>
            simp only [KAt, KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
            rw [← h14, ← h15, hEnv]
            xent
          case end3 =>
            intro ra' a' s' hg' hm'
            exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by xanyDC hm')))
          case ret3 =>
          intro s3 φ3 hφ3 hfa3 q1 q2 q3 q4
          clear q1 q2 q3 q4
          simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          unfold FindAns at hfa3
          cases hfT : x.fe.findV x.σ.store T with
          | none =>
            simp only [hfT] at hfa3
            have hax3 : s3.regs.rax.toBitVec = 0#64 := hfa3.1
            xstep 2
            rotate_left
            · exfalso
              have h0 : (s3.regs.rax.toBitVec == 0#64) = false := by assumption
              rw [hax3] at h0
              exact absurd h0 (by decide)
            xrun hk
            xend
            refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
              (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
              (ct_indnone hfv0 hfn hv1 hfv hna hTne hkk hfT) rfl hrep (by lia) ?_
            rw [h14, h15] at hm
            simp only [KCells, StoreCells2]
            xsep hm
          | some ci2 =>
            simp only [hfT] at hfa3
            obtain ⟨base2, ws2, lim2, o2, Oth2, hraxN2, hcr2, hlim2, hbg2, hb02, hwb2, hEC2⟩ :=
              crec_gen (S := s.regs.r14.toBitVec) hfa3 hER hEA
            have hraxN2' : s3.regs.rax.toBitVec.toNat = base2.toNat + 8 * o2 := hraxN2
            clear hraxN2
            have hrb2 : RdOK base2 (8 * ws2.length) := RdOK.of_wr hwb2
            have ho62 := hcr2.1
            have hEnv2 : W.withEnv.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                (base2 ↦₆₄* ws2) ∗ Oth2 := hEC2
            rw [hEnv2]
            xnorm
            have j0 : (s3.regs.rax.toBitVec - base2).toNat = 8 * o2 := by rw [BitVec.toNat_sub, hraxN2']; lia
            have aT : RdOK (s3.regs.rax.toBitVec) 1 := hrb2.within (by rw [j0]; lia)
            refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W8) (a := base2) (ws := ws2) (i := o2) (by xent) j0 (by lia)) (fun rdT => ?_)
            have aC : RdOK (s3.regs.rax.toBitVec) 4 := hrb2.within (by rw [j0]; lia)
            refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_lo (w := .W32) (a := base2) (ws := ws2) (i := o2) (by xent) j0 (by lia)) (fun rdC => ?_)
            clear j0
            xrun hk
            ·
              have h0 : s3.regs.rax.toBitVec = 0#64 := by assumption
              exfalso
              have := congrArg BitVec.toNat h0
              rw [hraxN2', BitVec.toNat_ofNat] at this
              lia
            ·
              have hb : (BitVec.setWidth 8 (ws2.getD o2 0#64) == 4#8)
                  = false := by
                assumption
              have hk4 : fld (ws2.getD o2 0) 0 8 ≠ 4 := by
                intro h4
                have e : BitVec.setWidth 8 (ws2.getD o2 0#64) = 4#8 :=
                  BitVec.eq_of_toNat_eq (by rw [ConLecheX86.Prove.F5.Spine.tag_byte]; exact h4)
                rw [e] at hb; exact absurd hb (by decide)
              xend
              refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
                (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
                (ct_notind hfv0 hfn hv1 hfv hna hTne hkk hfT (kind_ne4 hcr2 hk4)) rfl hrep (by lia) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
              xsep hm
            ·
              have hb4 : BitVec.setWidth 8 (ws2.getD o2 0#64) = 4#8 := by
                assumption
              have hz : BitVec.setWidth 32 (ws2.getD o2 0#64) &&&
                  131072#32 = 0#32 := by
                assumption
              obtain ⟨cv', caps, rfl, heta, hnz⟩ := ind_of hcr2 hb4
              have hnzf : caps.neverZero = false := by
                have h1 := bit17 (w := ws2.getD o2 0#64) hnz
                rw [hz] at h1
                revert h1; cases caps.neverZero <;> decide
              xend
              refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
                (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
                (by rw [ct_caps hfv0 hfn hv1 hfv hna hTne hkk hfT, hnzf] <;> rfl) rfl hrep (by lia) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
              xsep hm
            ·
              have hb4 : BitVec.setWidth 8 (ws2.getD o2 0#64) = 4#8 := by
                assumption
              have hz : (BitVec.setWidth 32 (ws2.getD o2 0#64) &&&
                  131072#32 == 0#32) = false := by
                assumption
              have he : (BitVec.setWidth 32 (ws2.getD o2 0#64) &&&
                  65536#32 == 0#32) = false := by
                assumption
              obtain ⟨cv', caps, rfl, heta, hnz⟩ := ind_of hcr2 hb4
              have hetat : caps.eta = true := by
                have h1 := bit16 (w := ws2.getD o2 0#64) heta
                rw [he] at h1
                revert h1; cases caps.eta <;> decide
              xend
              refine ct_ret W none φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
                (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
                (by rw [ct_caps hfv0 hfn hv1 hfv hna hTne hkk hfT, hetat, Bool.not_true, Bool.and_false] <;> rfl)
                rfl hrep (by lia) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
              xsep hm
            ·
              have hb4 : BitVec.setWidth 8 (ws2.getD o2 0#64) = 4#8 := by
                assumption
              have hz : (BitVec.setWidth 32 (ws2.getD o2 0#64) &&&
                  131072#32 == 0#32) = false := by
                assumption
              have he : BitVec.setWidth 32 (ws2.getD o2 0#64) &&&
                  65536#32 = 0#32 := by
                assumption
              obtain ⟨cv', caps, rfl, heta, hnz⟩ := ind_of hcr2 hb4
              have hnzt : caps.neverZero = true := by
                have h1 := bit17 (w := ws2.getD o2 0#64) hnz
                rw [hz] at h1
                revert h1; cases caps.neverZero <;> decide
              have hetaf : caps.eta = false := by
                have h1 := bit16 (w := ws2.getD o2 0#64) heta
                rw [he] at h1
                revert h1; cases caps.eta <;> decide
              xend
              refine ct_ret W (some c) φ3 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
                (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
                (by rw [ct_caps hfv0 hfn hv1 hfv hna hTne hkk hfT, hnzt, hetaf] <;> rfl)
                (show _ ∧ 0 < c ∧ c < 2 ^ 32 from ⟨hrc, hc1, hc32⟩) hrep (by lia) ?_
              simp only [KCells, StoreCells2]
              rw [← h14, ← h15, hEnv2]
              xsep hm
        ·
          have h0 : s2.regs.rax.toBitVec = 0#64 := by assumption
          exfalso
          have := congrArg BitVec.toNat h0
          rw [hraxN', BitVec.toNat_ofNat] at this
          lia
        ·
          have hb : (BitVec.setWidth 8 (ws.getD o 0#64) == 5#8) = false := by
            assumption
          have hk5 : fld (ws.getD o 0) 0 8 ≠ 5 := by
            intro h5
            have e : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8 :=
              BitVec.eq_of_toNat_eq (by rw [ConLecheX86.Prove.F5.Spine.tag_byte]; exact h5)
            rw [e] at hb; exact absurd hb (by decide)
          xend
          refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
            (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
            (ct_notctor hfv0 hfn hv1 (fun cv np nf T h => kind_ne5 hcr hk5 cv np nf T
              (Option.some.inj (hfv.symm.trans h)))) rfl hrep hφ2 ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, hEnv]
          xsep hm
        ·
          have hb5 : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8 := by
            assumption
          have hTe : BitVec.setWidth 32 (ws.getD (o + 2) 0#64 >>> (8 * 4)) = x.x.hs.getD 3 0#32 := by
            assumption
          obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
          have hTnat : T = x.fe.wk.get .natName := by
            have h1 := hi32 (w := ws.getD (o + 2) 0#64) (k := 8 * 4) rfl hT
            rw [hTe, hnat] at h1
            exact h1.symm
          xend
          refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
            (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
            (ct_nat hfv0 hfn hv1 hfv hna hTnat) rfl hrep hφ2 ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, hEnv]
          xsep hm
        ·
          have hb5 : BitVec.setWidth 8 (ws.getD o 0#64) = 5#8 := by
            assumption
          have hkne : (s1.regs.rax.toBitVec == BitVec.setWidth 64 (BitVec.setWidth 32
              (ws.getD (o + 3) 0#64 >>> (8 * 4))) +
              BitVec.setWidth 64 (BitVec.setWidth 32
                (ws.getD (o + 3) 0#64))) = false := by
            assumption
          obtain ⟨cv, np, nf, T, rfl, hnp, hnf, hT⟩ := ctor_of hcr hb5
          have hkk : na ≠ np + nf := by
            have h1 := ne_of_beq hkne
            rw [sum_val (w := ws.getD (o + 3) 0#64) (k := 8 * 4) rfl hnp hnf, hax1'] at h1
            lia
          xend
          refine ct_ret W none φ2 (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
            (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
            (ct_count hfv0 hfn hv1 hfv hna hkk) rfl hrep hφ2 ?_
          simp only [KCells, StoreCells2]
          rw [← h14, ← h15, hEnv]
          xsep hm
    ·
      have hb : (BitVec.setWidth 8 (x.x.img.us.getD s1.regs.rdx.toBitVec.toNat 0#32) == 4#8)
          = false := by assumption
      rw [hdx1', htv] at hb
      have hnc : ∀ d us, v1 ≠ .const d us := by
        rintro d us rfl; simp [tagOf] at hb
      xend
      refine ct_ret W none x.φ (w1 := s.regs.rbx.toBitVec) (w2 := s.regs.rbp.toBitVec) hsp (by lia)
        (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
        (ct_notconst hfv0 hfn hv1 hnc) rfl hrep (Nat.le_refl _) ?_
      rw [h14, h15] at hm
      simp only [KCells, StoreCells2]
      xsep hm

/-- `ctorTargetNK` with its fields in sight. -/
abbrev ctorTargetNKR (V : KView) (nd : Nat) : Contract (KArgs V Handle) :=
  rmC V { regs := fun σ h t => E1.regs σ h t ∧ σ.store.hasFV h = false, res := resON, need := nd }
    (fun x fe _ => ctorTargetH fe x) fuelTop

theorem ctorTargetNK_eq (V : KView) (nd : Nat) : ctorTargetNK V nd = ctorTargetNKR V nd := rfl

/-- **The code of `defeq_ctor_target` meets `ctorTargetNK`** wherever it sits, for every `need` of at least 40 bytes (its
frame of 24, a callee's return address and its frame). -/
theorem defeq_ctor_target_meets_code {k : Nat} (hk : XInfixAt CtorTarget.code k)
    (hW : NatNameSlot (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 40 ≤ nd) :
    (ctorTargetNK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0 (Kraken.Labels.label! "defeq_ctor_target") := by
  rw [ctorTargetNK_eq]
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [ctorTargetNKR, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cuts W nd x R ra t).runs_label
    (fun | .entry => r_entry W hk hW hef hsl nd hnd x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-! ## `defeq_ctor_target_fv` -/

inductive CutF | entry

def cutsF (nd : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts CutF where
  lab | .entry => "defeq_ctor_target_fv"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).args x s ∧
        (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗
          ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗ ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_fv {k : Nat} (hk : XInfixAt CtorTargetFv.code k) (nd : Nat) (hnd : 40 ≤ nd)
    (hct : (ctorTargetNK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_target"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsF W nd x R ra t).Region
      ((ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hle⟩, hrep, hφn, hφt, hlim, hneed⟩, hacc0⟩ := hpre
  obtain ⟨hacc, -, harea⟩ := id hacc0
  have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by simp only at hneed; lia
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (show (x.σ.store.viewE? x.a).isSome = true from hle)
  obtain ⟨htag0, hfl0, hh0, hw0, hh032⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv0
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  have hel : x.a < x.x.img.us.length := by simp only [handle_eq] at hw0 ⊢; lia
  have hfvb := hasFV_bit hrep.1.arena hv0
  simp only [KCells, StoreCells2]
  rw [← h15]
  xrun hk
  ·
    rename_i hz
    have hfv0 : x.σ.store.hasFV x.a = false := by
      rw [hdi] at hz
      have h1 := fv_test1 (x.x.img.us.getD x.a 0#32)
      rw [hz] at h1
      rw [hfvb]
      simpa using h1
    refine ConLecheX86.F2.Prove.F7.Infer.Darg.tail_exit (ConLecheX86.F2.Prove.F7.KView.withEnv W) hct x x.a
      (fun st h => Or.inl h) ?_ hsp hsaved hkept hdf hal
      ⟨h14, h15, ⟨⟨hdi, hle⟩, hfv0⟩, hrep, hφn, hφt, hlim, hneed⟩ hacc0 rfl rfl rfl rfl
    intro mm hmm
    simp only [KCells, StoreCells2, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h15]
    xsep hmm
  ·
    rename_i hz _
    have hfv0 : x.σ.store.hasFV x.a = true := by
      rw [hdi, fv_test1] at hz
      rw [hfvb]
      simpa using hz
    xend
    refine ct_ret0 W none hsp (by lia) (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf) hsaved hkept
      (ct_fv hfv0) rfl hrep ?_
    rw [frame3 (by lia : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat)] at hm
    simp only [KCells, StoreCells2]
    rw [← h15]
    xsep hm
  all_goals first
    | (show RdOK s.regs.rsp.toBitVec 8
       simpa using (harea.guard (slack := 0) (by have := harea.1; lia)).1)

/-- **The code of `defeq_ctor_target_fv` meets `ctorTargetK`** wherever it sits. -/
theorem defeq_ctor_target_fv_meets_code {k : Nat} (hk : XInfixAt CtorTargetFv.code k) (nd : Nat) (hnd : 40 ≤ nd)
    (hct : (ctorTargetNK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_target")) :
    (ctorTargetK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_target_fv") := by
  rw [ctorTargetK_eq]
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [ctorTargetKR, rmC, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, BitVec.sub_zero,
    memRegion_zero, emp_sepConj] at hmem
  exact (cutsF W nd x R ra t).runs_label
    (fun | .entry => r_fv W hk nd hnd hct x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-! ## `defeq_ctor_against` and `defeq_e` -/

omit [XHost] in
/-- `defeq_ctor_against`'s blocks are those its proof is about. -/
theorem ctorAgainst_code : CtorAgainst.code = ConLecheX86.F2.Prove.F7.DefeqCtorAgainst.code := by rfl

/-- **The code of `defeq_ctor_against` meets `ctorAgainstK`.** -/
theorem defeq_ctor_against_meets_code {k : Nat} (hk : XInfixAt CtorAgainst.code k)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (nd : Nat) (hnd : 24 ≤ nd) :
    (ctorAgainstK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nd).Meets 0
      (Kraken.Labels.label! "defeq_ctor_against") :=
  ConLecheX86.F2.Prove.F7.DefeqCtor.ctorAgainst_meets_code W (by rwa [ctorAgainst_code] at hk)
    (fun _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩) hef hsl nd hnd

end Machine

end ConLecheX86.F2.Prove.F7.V13.CtorT

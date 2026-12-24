import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.Head.Rounds
import ConLecheX86.F2.Prove.Head.WmIotaOk
import ConLecheX86.F2.Prove.Env.FindLemmas
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.Hand.Prove.F7.ProjLazyDef
import ConLecheX86.Hand.Prove.F7.ProjLazyPeel
import ConLecheX86.Hand.Prove.F7.ConstInstC
import ConLecheX86.Hand.Prove.F7.ProjLazyBase
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.WhnfCoreLemmas
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

/-! ## The frame given back -/

/-- One word of the stack area below `b + j'` (`j' = j + 8`) taken off its top. -/
theorem tl_cut8 {lo b : BitVec 64} (j j' : Nat) (hj : j' = j + 8) (hlo : lo.toNat ≤ b.toNat)
    (hb : b.toNat + j' < 2 ^ 64) :
    memRegion lo ((b + BitVec.ofNat 64 j').toNat - lo.toNat) =
      memRegion (b + BitVec.ofNat 64 j) 8 ∗ memRegion lo ((b + BitVec.ofNat 64 j).toNat - lo.toNat) := by
  subst hj
  have e1 : (b + BitVec.ofNat 64 (j + 8)).toNat = b.toNat + j + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e2 : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 8) (by lia)]
  have e3 : b + BitVec.ofNat 64 (j + 8) - BitVec.ofNat 64 8 = b + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, e1, e2]
    simp only [BitVec.toNat_ofNat]
    lia
  rw [e3, e1, e2, show b.toNat + j + 8 - 8 = b.toNat + j by lia]

/-- **The stack area up to the entry's `rsp` (`b + 72`)**, split into the nine words of the frame at `b` and the
area below `b`. -/
theorem tl_area9 {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 72 < 2 ^ 64) :
    memRegion lo ((b + 72#64).toNat - lo.toNat) =
      memRegion (b + 64#64) 8 ∗ (memRegion (b + 56#64) 8 ∗ (memRegion (b + 48#64) 8 ∗ (memRegion (b + 40#64) 8 ∗
        (memRegion (b + 32#64) 8 ∗ (memRegion (b + 24#64) 8 ∗ (memRegion (b + 16#64) 8 ∗ (memRegion (b + 8#64) 8 ∗
          (memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat))))))))) := by
  rw [tl_cut8 64 72 rfl hlo (by lia), tl_cut8 56 64 rfl hlo (by lia), tl_cut8 48 56 rfl hlo (by lia),
    tl_cut8 40 48 rfl hlo (by lia), tl_cut8 32 40 rfl hlo (by lia), tl_cut8 24 32 rfl hlo (by lia),
    tl_cut8 16 24 rfl hlo (by lia), tl_cut8 8 16 rfl hlo (by lia), tl_cut8 0 8 rfl hlo (by lia)]
  simp only [BitVec.add_zero]

/-- **The frame given back at the `retq`**: the return cell as a region, the eight other words of the frame into the
stack area. -/
theorem tl_ret_mem {b lo ra v1 v2 v3 v4 v5 v6 v7 : BitVec 64} {A B R : SepProp} (hlo : lo.toNat ≤ b.toNat)
    (hb : b.toNat + 72 < 2 ^ 64) :
    (((b + 72#64) ↦₆₄ ra) ∗ ((b + 64#64) ↦₆₄ v1) ∗ ((b + 56#64) ↦₆₄ v2) ∗ ((b + 48#64) ↦₆₄ v3) ∗
      ((b + 40#64) ↦₆₄ v4) ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 24#64) 8 ∗ ((b + 16#64) ↦₆₄ v5) ∗
      ((b + 8#64) ↦₆₄ v6) ∗ (b ↦₆₄ v7)) ∗ ((A ∗ B ∗ memRegion lo (b.toNat - lo.toNat)) ∗ R) ⊢
    memRegion (b + 72#64) 8 ∗ ((A ∗ B ∗ emp ∗ memRegion lo ((b + 72#64).toNat - lo.toNat)) ∗ R) := by
  rw [tl_area9 hlo hb]
  refine SepProp.entails_trans (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
          (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))))))) ?_
  xent

/-! ## Small facts -/

/-- Everything but the caller's frame goes into `anyHeap` (one part). -/
theorem tl_any_frame {A R : SepProp} {m : DataMem} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

/-- Everything but the caller's frame goes into `anyHeap` (the next part). -/
theorem tl_any_absorb {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact tl_any_frame hm

/-- `subq $c, S_FUEL` without a borrow: the fuel less `c`. -/
theorem tl_fuel_sub {φ c : Nat} (h1 : c ≤ φ) (h2 : φ < 2 ^ 64) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 φ - BitVec.ofNat 64 c = BitVec.ofNat 64 (φ - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- No borrow on `subq $c, S_FUEL`: the fuel is at least `c`. -/
theorem tl_fuel_ge {φ c : Nat} (h : (BitVec.ofNat 64 φ).ult (BitVec.ofNat 64 c) = false) (h2 : φ < 2 ^ 64)
    (hc : c < 2 ^ 64) : c ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  lia

/-- The spine count of `h` (from `n`) is at most `h + n`. -/
theorem tl_numArgs_le {st : Store} : ∀ (h n m : Nat), Red.numArgsS st h n = some m → m ≤ h + n := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro n m hm
    unfold Red.numArgsS at hm
    split at hm
    · rename_i f' a hv
      by_cases hf : f' < h
      · rw [ite_eq_left hf] at hm
        have := ih f' hf (n + 1) m hm
        have hf2 : @LT.lt Nat instLTNat f' h := hf
        lia
      · rw [ite_eq_right hf] at hm
        simp at hm
    · simp at hm; lia
    · simp at hm

/-- The text's buffer size (`leaq 15(,%r12,4), %rcx; andq $-16, %rcx`, the mask as the reader writes it) is
`bufSz k`. -/
theorem tl_bufSz {k : Nat} (hk : 4 * k + 15 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 15#64 &&& 18446744073709551600#64).toNat = ConLecheX86.Prove.F7.WhnfCore.bufSz k := by
  have e : (18446744073709551600#64 : BitVec 64) = BitVec.ofInt 64 (-16) := by decide
  have hlt := ConLecheX86.Prove.F7.WhnfCore.bufSz_lt k
  rw [e, ConLecheX86.Prove.F7.WhnfCore.bufSz_bv hk hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]

/-! ## The model's parts at the levels -/

section LevelsModel

variable {L : Lim2} {fe : EnvV} {eg : Bool} {sn i pe h na b f : Nat} {σ : RState}

/-- The question for the one walk reads only. -/
theorem tl_one_kept {v : Nat} (hk : σ.constVal.get? h = some v) : oneWalkH fe h f σ = .ok (false, σ) := by
  unfold oneWalkH
  rw [ConLecheX86.Prove.F7.RM.bind_ok (show probeConstVal h σ = .ok (some v, σ) by rw [← hk]; rfl)]
  rfl

/-- No value kept: the constant's name has a link, and the field's stored range is known. -/
theorem tl_one_none {c us : Handle} (hk : σ.constVal.get? h = none) (hv : σ.store.viewE? h = some (.const c us)) :
    oneWalkH fe h f σ = .ok ((fe.base.findH σ.store c).isSome && σ.store.lbr f != satLbr, σ) := by
  unfold oneWalkH
  rw [ConLecheX86.Prove.F7.RM.bind_ok (show probeConstVal h σ = .ok (none, σ) by rw [← hk]; rfl)]
  dsimp only
  rw [ConLecheX86.Prove.F7.RM.bind_ok (ConLecheX86.Prove.F7.WhnfCore.view_run hv)]
  rfl

/-- The rest behind the mark where the one walk is not taken. -/
theorem tl_sel_two {a : Nat} {q : Bool} (hr : oneWalkH fe h f σ = .ok (q, σ)) (hq : a ≠ 0 ∨ q = false) :
    (do if a = 0 && (← oneWalkH fe h f) then plOne fe pe h f else plParts L fe eg sn i pe h na b f a) σ = plParts L fe eg sn i pe h na b f a σ := by
  rw [ConLecheX86.Prove.F7.RM.bind_ok hr]
  rcases hq with h1 | rfl
  · rw [ite_eq_right (by simp [h1])]
  · rw [ite_eq_right (by simp)]

/-- The cache holds the value: the parts are taken as they are. -/
theorem tl_parts_kept {a v : Nat} (hk : σ.constVal.get? h = some v) :
    plParts L fe eg sn i pe h na b f a σ = plArgs L fe eg sn i pe na b f a σ := by
  unfold plParts partsAtHF2
  rw [bind_assoc, ConLecheX86.Prove.F7.RM.bind_ok (show probeConstVal h σ = .ok (some v, σ) by rw [← hk]; rfl)]
  rfl

/-- No value kept, the answer 0: the field alone goes to the levels. -/
theorem tl_parts_zero (hk : σ.constVal.get? h = none) :
    plParts L fe eg sn i pe h na b f 0 σ = (asks (constInstHF2 fe h f) >>= fun f1 => plArgs L fe eg sn i pe na b f1 0) σ := by
  unfold plParts partsAtHF2
  rw [bind_assoc, ConLecheX86.Prove.F7.RM.bind_ok (show probeConstVal h σ = .ok (none, σ) by rw [← hk]; rfl)]
  dsimp only
  rw [ite_eq_left rfl, bind_assoc]
  simp only [pure_bind]

/-- No value kept, the answer 0: the one walk or the two. -/
theorem tl_sel_zero {q : Bool} (hk : σ.constVal.get? h = none) (hr : oneWalkH fe h f σ = .ok (q, σ)) :
    (do if (0 : Nat) = 0 && (← oneWalkH fe h f) then plOne fe pe h f else plParts L fe eg sn i pe h na b f 0) σ = plLvf L fe eg sn i pe h na b f σ := by
  unfold plLvf
  rw [ConLecheX86.Prove.F7.RM.bind_ok hr, ConLecheX86.Prove.F7.RM.bind_ok hr]
  cases q with
  | true => rfl
  | false => exact tl_parts_zero hk

/-- No value kept, the answer 1: the value at the levels, and its body. -/
theorem tl_parts_one (hk : σ.constVal.get? h = none) :
    plParts L fe eg sn i pe h na b f 1 σ = (asks (M3c.constValHF2 fe h) >>= fun v => plPeel2 L fe eg sn i pe na na f v) σ := by
  unfold plParts partsAtHF2
  rw [bind_assoc, ConLecheX86.Prove.F7.RM.bind_ok (show probeConstVal h σ = .ok (none, σ) by rw [← hk]; rfl)]
  dsimp only
  rw [ite_eq_right (by decide), bind_assoc]
  refine congrFun (congrArg (fun k => asks (M3c.constValHF2 fe h) >>= k) (funext fun v => ?_)) σ
  unfold plPeel2
  rw [bind_assoc]
  congr 1
  funext o
  cases o <;> simp only [pure_bind]

/-- No argument, the cache holds the value: the field as it is. -/
theorem tl_closed_kept {v : Nat} (hk : σ.constVal.get? h = some v) : plClosed fe h f σ = .ok (some f, σ) := by
  unfold plClosed atLevelsHF2
  rw [bind_assoc, ConLecheX86.Prove.F7.RM.bind_ok (show probeConstVal h σ = .ok (some v, σ) by rw [← hk]; rfl)]
  rfl

/-- No argument, no value kept: the field at the levels. -/
theorem tl_closed_none (hk : σ.constVal.get? h = none) :
    plClosed fe h f σ = (asks (constInstHF2 fe h f) >>= fun f1 => pure (some f1)) σ := by
  unfold plClosed atLevelsHF2
  rw [bind_assoc, ConLecheX86.Prove.F7.RM.bind_ok (show probeConstVal h σ = .ok (none, σ) by rw [← hk]; rfl)]

/-- The second peel at a lambda, at another node, and with none left. -/
theorem tl_peel2_lam {t ty bd : Handle} (hv : σ.store.viewE? t = some (.lam ty bd)) (m : Nat) :
    plPeel2 L fe eg sn i pe na (m + 1) f t σ = plPeel2 L fe eg sn i pe na m f bd σ := by
  unfold plPeel2
  exact pb_bind_congr (pb_peelLams_lam hv m)

theorem tl_peel2_none {t : Handle} {v : NodeE} (hv : σ.store.viewE? t = some v) (hn : ∀ ty b, v ≠ .lam ty b) (m : Nat) :
    plPeel2 L fe eg sn i pe na (m + 1) f t σ = .ok (none, σ) := by
  unfold plPeel2
  rw [ConLecheX86.Prove.F7.RM.bind_ok (pb_peelLams_none hv hn m)]
  rfl

theorem tl_peel2_zero (t : Handle) : plPeel2 L fe eg sn i pe na 0 f t = plArgs L fe eg sn i pe na t f 1 := by
  simp only [plPeel2, peelLamsH, pure_bind]

end LevelsModel

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__kok`**: no arguments gives the closed field; else `kr_x_seen(pe)`, an answer above
1 gives none, the answer is kept at `32(%rsp)`; then by the node's kept value and the answer: on to `proj_lazy__lv_k` with the
parts as they are, to `proj_lazy__lv_f` (the field to the levels) or to `proj_lazy__whole` (the value at the levels). -/
theorem r_kok {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    {ns : Nat} (hns : ns + 128 ≤ cStackSlack)
    (hXS : (ConLecheX86.Hand.Prove.F7.AsksC.asksSeenK (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "asks_seen"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (g : G W) (hh na b f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.kok g hh na b f') := by
  xenter hk
  obtain ⟨hbase, hHd, h12, h13, hlv, hlb, hna, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe, -⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc1
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14S]; exact hacc0.1.1
  have haccg := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hf32 : f' < 2 ^ 32 := by
    first | exact hlv.lt32 hrep.1.wf2 | exact hlv.lt32 hrep.1.wf
  have hpe32 : @LT.lt Nat instLTNat x.a.pe (2 ^ 32) := by
    first | exact hpe.lt32 hrep0.1.wf2 | exact hpe.lt32 hrep0.1.wf
  have hpe1 := @id (LiveE g.σ1.store x.a.pe) (ConLecheX86.Prove.F7.LiveE.ext hext hpe)
  have hna32 : na < 2 ^ 32 := by
    have := tl_numArgs_le _ _ _ hna
    lia
  have hsl := @id (cStackSlack = 331776) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨-, hswF⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hswF
  xrun hk
  ·
    rename_i hz
    have hna0 : na = 0 := by rw [← h12, hz]; rfl
    subst hna0
    rw [ite_eq_left rfl] at htie
    xcut (.closed g hh f')
    · exact ⟨hb0, hHd, h13, hlv, htie⟩
    · exact SepProp.Satisfies.mono (Mem.weaken W) hm
  ·
    rename_i hnz
    have hna1 : na ≠ 0 := by
      intro h0; rw [h0] at h12
      simp only [beq_eq_false_iff_ne, ne_eq] at hnz
      exact hnz (BitVec.eq_of_toNat_eq (by rw [h12]; rfl))
    have ht1 := htie
    rw [ite_eq_right hna1] at ht1
    refine ConLecheX86.F2.Prove.F7.wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (F := Fr ra t s.regs.rsp.toBitVec (some (BitVec.ofNat 64 b)) ∗ R) (by xtgt) hXS
      (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim, x.a.pe⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle)
      ?hmem h14S h15S ?hregs hrep (by show g.φ1 ≤ fuelTop; lia) (by show g.φ1 ≤ fuelTop; lia) hlo
      (by show x.lo.toNat + ns + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) haccg trivial hareaC hal0
      (by first | rfl | exact hdf) ?hret ?hend
    case hmem =>
      simp only [Mem, ConLecheX86.F2.Prove.F7.KAt]
      xent
    case hregs =>
      exact ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbx hpe32, hpe1⟩
    case hend =>
      intro ra' a' s'' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg
        h14 h15 hkept (tl_any_absorb hm')))
    case hret =>
      intro s3 a σ' x' φ' hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
      have hm3' := @id (askSeenH x.a.pe g.σ1 = .ok (a, σ')) hm3
      obtain ⟨hra, ha32⟩ := hres3
      have hgeo3' := @id (ConLecheX86.F2.Prove.F7.KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) g.x1 x') hgeo3
      have hext3' := @id (g.σ1.store.Ext σ'.store) hext3
      have hφ3' : φ' ≤ g.φ1 := hφ3
      have hpk3' := @id (KPadsKept g.σ1.store σ'.store g.x1.img x'.img) hpk3
      have ht2 := Tie.bind W K L ht1 hm3'
      have hb1 : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.df = false → Kept t s' →
          s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.regs.rbx = s.regs.rbx →
          Base W K L npl f x t ⟨x', σ', φ'⟩ s' := by
        intro s' e1 e2 e3 e4 e5 e6
        refine ⟨?_, e2, e3, ?_, ?_, ?_, hal, hlim, hargs, hacc, hrep3,
          ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo3', hext.trans hext3', Nat.le_trans hφ3' hφ,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext3' hpk hpk3'⟩
        · rw [e1]; exact hsp
        · rw [e4]; exact h14
        · rw [e5]; exact h15
        · rw [e6]; exact hbx
      have hra' := @id ((afterCall s s3).regs.rax.toBitVec.toNat = a) hra
      have hra3 := @id (s3.regs.rax.toNat = a) hra
      have heax : BitVec.setWidth 32 (afterCall s s3).regs.rax.toBitVec = BitVec.ofNat 32 a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, hra', BitVec.toNat_ofNat]
      have hHd' := hHd.ext W (s' := afterCall s s3) hrep hrep3 hext3' rfl
      obtain ⟨hbp, hc, hus, hvh, -⟩ := id hHd'
      have hbp' : s.regs.rbp.toBitVec.toNat = hh := hbp
      obtain ⟨-, -, -, hend, -⟩ := ConLecheX86.Prove.Store.live_facts2 hrep3.1 hvh
      have hu8 : (Node.e (NodeE.const hc hus)).units = 8 := by simp [Node.units, Node.small, Node.words]
      rw [hu8] at hend
      have hrb : s.regs.rbp.toBitVec.toNat + 7 < x'.img.us.length := by lia
      obtain ⟨hs1, hs0⟩ := slot_probe (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW) hrep3 hvh
      have haccg' := ConLecheX86.F2.Prove.F7.KAcc.of_geom haccg hgeo3'
      have hRd' : RdOK s.regs.r15.toBitVec (4 * x'.img.us.length) := by rw [h15S]; exact haccg'.1.2.1
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, Fr, Slot]
      rw [← h15S]
      have hsplit : memRegion (s.regs.rsp.toBitVec + 32#64) 8 =
          memRegion (s.regs.rsp.toBitVec + 32#64) 4 ∗ memRegion (s.regs.rsp.toBitVec + 36#64) 4 := by
        rw [show s.regs.rsp.toBitVec + 36#64 = s.regs.rsp.toBitVec + 32#64 + BitVec.ofNat 64 4 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        exact memRegion_split _ 4 4 (by decide)
      rw [hsplit]
      have heax3 := @id (BitVec.setWidth 32 s3.regs.rax.toBitVec = BitVec.ofNat 32 a) heax
      have hna' := ConLecheX86.Prove.F7.UnfoldDef.numArgsS_ext hext3' _ hna
      have hlv' := ConLecheX86.Prove.F7.LiveE.ext hext3' hlv
      have hlb' := ConLecheX86.Prove.F7.LiveE.ext hext3' hlb
      xrun hk
      ·
        rename_i hja
        have h1a : 1 < a := by
          simp only [heax, BitVec.ult, BitVec.toNat_ofNat] at hja
          first | lia | (simp at hja; lia) | (simp [BitVec.toNat_setWidth] at hja; lia)
        xcut (.none_ ⟨x', σ', φ'⟩)
        · exact ⟨hb1 _ rfl (by first | rfl | exact hdf) hkept rfl rfl rfl, Tie.pure W K L (Tie.of_eq W K L ht2 (by rw [ite_eq_left h1a]))⟩
        · refine SepProp.Satisfies.mono (Mem.weaken W (w := BitVec.ofNat 64 b)) ?_
          simp only [Mem, Fr, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15S, hsplit]
          xsep hm
      ·
        rename_i hja hnz
        have ha1 : a ≤ 1 := by
          simp only [heax, BitVec.ult, BitVec.toNat_ofNat] at hja
          first | lia | (simp at hja; lia) | (simp [BitVec.toNat_setWidth] at hja; lia)
        obtain ⟨hg, -⟩ := hs1 (by
          intro h0
          have e : x'.img.us.getD (s.regs.rbp.toBitVec.toNat + 7) 0#32 = 0#32 := by
            rw [hbp']; exact BitVec.eq_of_toNat_eq h0
          rw [e] at hnz
          exact absurd hnz (by decide))
        have ht3 : Tie W K L f x (plParts L x.fe x.e x.a.sn x.a.i x.a.pe hh na b f' a) σ' :=
          Tie.of_eq W K L ht2 ((by rw [ite_eq_right (by lia)] : _ = _).trans (tl_sel_two (tl_one_kept hg) (.inr rfl)))
        xcut (.lvk ⟨x', σ', φ'⟩ na b f' a 0)
        · exact ⟨hb1 _ rfl (by first | rfl | exact hdf) hkept rfl rfl rfl, h12, h13, hlv', hlb', by lia, ha1, hna', Kw.zero,
            Tie.of_eq W K L ht3 (tl_parts_kept hg)⟩
        · simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15S, ← heax3]
          xsep hm
      ·
        rename_i hja hz _ hanz
        have ha1 : a ≤ 1 := by
          simp only [heax, BitVec.ult, BitVec.toNat_ofNat] at hja
          first | lia | (simp at hja; lia) | (simp [BitVec.toNat_setWidth] at hja; lia)
        have ha0 : a ≠ 0 := by
          rintro rfl
          have e := heax
          first
          | (rw [e] at hanz; simp at hanz; done)
          | (rw [heax3] at hanz; simp at hanz; done)
        obtain rfl : a = 1 := by lia
        have hg := hs0 (by
          have := congrArg BitVec.toNat hz
          rw [hbp'] at this
          simpa using this)
        have ht3 : Tie W K L f x (plParts L x.fe x.e x.a.sn x.a.i x.a.pe hh na b f' 1) σ' :=
          Tie.of_eq W K L ht2 ((by rw [ite_eq_right (by lia)] : _ = _).trans (tl_sel_two (tl_one_none hg hvh) (.inl (by decide))))
        xcut (.whole ⟨x', σ', φ'⟩ hh na b f')
        · exact ⟨hb1 _ rfl (by first | rfl | exact hdf) hkept rfl rfl rfl, hHd', h12, h13, hlv', by lia, hna',
            Tie.of_eq W K L ht3 (tl_parts_one hg)⟩
        · simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15S, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← heax3]
          xsep hm
        · lia
      ·
        rename_i hja hz _ haz
        have ha0 : a = 0 := by
          have h1 : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := haz
          rw [heax3] at h1
          have := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_ofNat] at this
          have ha32' : a < 2 ^ 32 := ha32
          lia
        subst ha0
        have hg := hs0 (by
          have := congrArg BitVec.toNat hz
          rw [hbp'] at this
          simpa using this)
        have ht3 : Tie W K L f x (plLvf L x.fe x.e x.a.sn x.a.i x.a.pe hh na b f') σ' :=
          Tie.of_eq W K L ht2 ((by rw [ite_eq_right (by lia)] : _ = _).trans (tl_sel_zero hg (tl_one_none hg hvh)))
        xcut (.lvf ⟨x', σ', φ'⟩ hh na b f')
        · exact ⟨hb1 _ rfl (by first | rfl | exact hdf) hkept rfl rfl rfl, hHd', h12, h13, hlv', hlb', by lia, hna', hg, ht3⟩
        · simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
          rw [← h15S]
          rw [heax3] at hm
          xsep hm

/-- A name with a link stands in the environment's table. -/
theorem tl_isSome {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {ind : Handle} {v : NodeN}
    (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e) (hn : st.node? ind = some (.n v)) (hw : ConLecheX86.F2.Prove.Env.nw img.us ind ≠ 0) :
    (V.base.findH st ind).isSome := by
  obtain ⟨hiff, hk⟩ := hr.word ind v hn
  have hd : st.declOf ind ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨k, hk1⟩ : ∃ k, st.declOf ind = k + 1 := ⟨st.declOf ind - 1, by lia⟩
  have hoff := hk k hk1
  have hklt : k < V.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hoff).1
    rw [hr.off_len] at this; exact this
  unfold EnvT.findH
  rw [hk1]
  show (V.base.consts[k]?).isSome = true
  rw [Array.getElem?_eq_getElem hklt]; rfl

/-- A name whose node has a link: the table has its constant, and it is the one the view finds. -/
theorem tl_link {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {n : Handle} {v : NodeN} (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (hn : st.node? n = some (.n v)) (hw : ConLecheX86.F2.Prove.Env.nw img.us n ≠ 0) : ∃ c, V.base.findH st n = some c ∧ V.findV st n = some c := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (tl_isSome hr hn hw)
  refine ⟨c, hc, ?_⟩
  unfold EnvV.findV
  have hovl : V.ovl.find? (fun c => c.cv.name == n) = none := by
    apply ConLecheX86.Prove.Env.find?_none_of_rev
    intro j c' hc'
    have hname := ConLecheX86.F2.Prove.Env.ovl_name hr hc'
    have hfr := (hr.fresh j (ConLecheX86.F2.Prove.Env.ovl_idx_lt hr hc')).2.1
    simp only [beq_eq_false_iff_ne]
    intro he
    rw [hname] at he
    rw [he] at hfr
    exact hw hfr
  rw [hovl]; exact hc

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__lv_f`**: the constant's name has a link and the field's stored range is known: the constant node is kept at `36(%rsp)`, on to
`proj_lazy__lv_k`; else to `proj_lazy__lv_two`. -/
theorem r_lvf {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (hh na b f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.lvf g hh na b f') := by
  xenter hk
  obtain ⟨hbase, hHd, h12, h13, hlv, hlb, hna1, hna, hcv0, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe, -⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc1
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have haccg := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hsl := @id (cStackSlack = 331776) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  obtain ⟨-, hswF⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hswF
  obtain ⟨hbp, hc, hus, hvh, cv, cy, cr, hfv, hll⟩ := id hHd
  have hok := hrep.1
  obtain ⟨htag, hfl, h2h, hend, hh32⟩ := live_facts2 hok hvh
  obtain ⟨hnd, ⟨lus, hlus⟩, hn32, hus32, hpkw⟩ := ConLecheX86.Hand.Prove.F7.ProjLazy.UW.viewE_const2 hok hvh
  have hu8 : (Node.e (NodeE.const hc hus)).units = 8 := by simp [Node.units, Node.small, Node.words]
  have hf32 : f' < 2 ^ 32 := by
    first | exact hlv.lt32 hrep.1.wf2 | exact hlv.lt32 hrep.1.wf
  have hnmv : g.x1.img.us.getD (hh + 2) 0#32 = BitVec.ofNat 32 hc := by
    have h1 := ConLecheX86.Prove.Store.u64At_low g.x1.img.us (hh + 2)
    rw [hpkw] at h1
    apply BitVec.eq_of_toNat_eq
    rw [show (0#32 : BitVec 32) = 0 from rfl, ← h1, BitVec.toNat_ofNat]
    simp only [pack, BitVec.toNat_ofNat]
    lia
  have hrdx1 : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat = hc := by
    rw [hbp, hnmv, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn32,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn32 (by decide))]
  have hB' : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by
    rw [h15S]; exact haccg.1.2.1
  have hbpl : s.regs.rbp.toBitVec.toNat + 3 < g.x1.img.us.length := by lia
  obtain ⟨vN, hvN⟩ := hnd
  have hnw5 := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvN
  have hb4 : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 2) 0#32)).toNat + 4 < g.x1.img.us.length := by rw [hrdx1]; lia
  have henv := @id (ConLecheX86.F2.Prove.Env.EnvRep g.σ1.store x.fe g.x1.img g.x1.env) hrep.2.2.1.rep
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlv
  have hendf := (ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.node_lt hok (ConLecheX86.Link.node?_of_viewE hvf)).1
  have hf0 : s.regs.r13.toBitVec.toNat < g.x1.img.us.length := by rw [h13]; exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hendf
  obtain ⟨hr1, hr2⟩ := ConLecheX86.F2.Prove.Head.lbr16 hok hlv
  have hno : ((x.fe.base.findH g.σ1.store hc).isSome && g.σ1.store.lbr f' != satLbr) = false →
      Tie W K L f x (asks (constInstHF2 x.fe hh f') >>= fun f1 => plArgs L x.fe x.e x.a.sn x.a.i x.a.pe na b f1 0) g.σ1 := fun h0 =>
    Tie.of_eq W K L htie (by unfold plLvf; rw [ConLecheX86.Prove.F7.RM.bind_ok (tl_one_none hcv0 hvh), h0]; rfl)
  simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← h15S]
  xrun hk
  ·
    rename_i hz
    rw [hrdx1] at hz
    have hnone : x.fe.base.findH g.σ1.store hc = none :=
      ConLecheX86.F2.Prove.Env.findH_none henv hvN (by rw [ConLecheX86.F2.Prove.Env.Block.nw_eq]; exact congrArg BitVec.toNat hz)
    xcut (.lvtwo g hh na b f')
    · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, hHd, h12, h13, hlv, hlb, hna1, hna,
        hno (by rw [hnone]; rfl)⟩
    · simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15S]
      xsep hm
  ·
    rename_i hnz hz
    have hsat : g.σ1.store.lbr f' = satLbr := by
      rw [h13] at hz
      first
      | (rw [hr1] at hz
         have := congrArg BitVec.toNat (beq_iff_eq.mp hz)
         simp only [BitVec.toNat_ofNat] at this
         show g.σ1.store.lbr f' = 65535; lia)
      | (rw [hr1] at hz
         have := congrArg BitVec.toNat hz
         simp only [BitVec.toNat_ofNat] at this
         show g.σ1.store.lbr f' = 65535; lia)
    xcut (.lvtwo g hh na b f')
    · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, hHd, h12, h13, hlv, hlb, hna1, hna,
        hno (by rw [hsat]; simp)⟩
    · simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15S]
      xsep hm
  ·
    rename_i hnz hnsat
    rw [hrdx1] at hnz
    obtain ⟨c, hbf, hfv'⟩ := tl_link henv hvN (by
      rw [ConLecheX86.F2.Prove.Env.Block.nw_eq]
      intro h0
      have e : g.x1.img.us.getD (hc + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq h0
      rw [e] at hnz; exact absurd hnz (by decide))
    have hcc : c = .defnInfo cv cy cr := by rw [hfv] at hfv'; exact (Option.some.inj hfv').symm
    have hnsat' : g.σ1.store.lbr f' ≠ satLbr := by
      intro h0
      rw [h13, hr1, h0] at hnsat
      exact absurd hnsat (by decide)
    have hyes : ((x.fe.base.findH g.σ1.store hc).isSome && g.σ1.store.lbr f' != satLbr) = true := by
      rw [hbf]; simp [hnsat']
    have hh0 : hh ≠ 0 := by lia
    have ht1 : Tie W K L f x (plArgsO L x.fe x.e x.a.sn x.a.i x.a.pe na b f' 0 hh) g.σ1 :=
      Tie.of_eq W K L htie (by
        unfold plLvf
        rw [ConLecheX86.Prove.F7.RM.bind_ok (tl_one_none hcv0 hvh), hyes]
        unfold plArgsO plOne plWalkO
        simp only [ite_eq_right hh0]; rfl)
    have hls : ∃ usL, g.σ1.store.viewLs? hus = some usL ∧ usL.length = cv.lps.length := by
      unfold Store.lsLen? at hll
      cases hv : g.σ1.store.viewLs? hus with
      | none => rw [hv] at hll; cases hll
      | some vs => rw [hv] at hll; exact ⟨vs, rfl, Option.some.inj hll⟩
    obtain ⟨usL, hu1, hu2⟩ := hls
    xcut (.lvk g na b f' 0 hh)
    · exact ⟨⟨hsp, by first | rfl | exact hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, h12, h13, hlv, hlb, hna1, by decide, hna,
        ⟨hh32, fun _ => ⟨rfl, hc, hus, usL, c, hvh, hu1, hbf, by rw [hu2, hcc]; rfl⟩⟩, ht1⟩
    · have hw : BitVec.setWidth 32 s.regs.rbp.toBitVec = BitVec.ofNat 32 hh := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hbp, BitVec.toNat_ofNat]
      simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15S, ← hw]
      xsep hm

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__lv_two`**: the field to the constant's levels (`const_inst_at`), then `proj_lazy__lv_k`. -/
theorem r_lvtwo {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hCI : (ConLecheX86.Hand.Prove.F7.AsksC.asksConstInstK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_inst"))
    (g : G W) (hh na b f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.lvtwo g hh na b f') := by
  xenter hk
  obtain ⟨hbase, hHd, h12, h13, hlv, hlb, hna1, hna, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe, -⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc1
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have haccg := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hsl := @id (cStackSlack = 331776) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨hbp, hc, hus, hvh, -⟩ := id hHd
  obtain ⟨-, -, -, hend, hh32⟩ := ConLecheX86.Prove.Store.live_facts2 hrep.1 hvh
  have hu8 : (Node.e (NodeE.const hc hus)).units = 8 := by simp [Node.units, Node.small, Node.words]
  rw [hu8] at hend
  have hf32 : f' < 2 ^ 32 := by
    first | exact hlv.lt32 hrep.1.wf2 | exact hlv.lt32 hrep.1.wf
  xrun hk
  refine ConLecheX86.F2.Prove.F7.wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (F := FrA ra t s.regs.rsp.toBitVec (some (BitVec.ofNat 64 b)) 0#32 0#32 ∗ R) (by xtgt) hCI
    (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim, ⟨hh, f'⟩⟩ :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) _)
    ?hmem h14S h15S ?hregs hrep (by show g.φ1 ≤ fuelTop; lia) (by show g.φ1 ≤ fuelTop; lia) hlo
    (by show x.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) haccg trivial hareaC hal0
    (by first | rfl | exact hdf) ?hret ?hend
  case hmem =>
    simp only [Mem, MemA, ConLecheX86.F2.Prove.F7.KAt]
    xent
  case hregs =>
    exact ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbp hh32, ⟨hc, hus, hvh⟩, ConLecheX86.Prove.F7.UnfoldDef.zext32 h13 hf32, hlv⟩
  case hend =>
    intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg
      h14 h15 hkept (tl_any_absorb hm')))
  case hret =>
    intro s3 v σ' x' φ' hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
    have hm3' := @id (asks (constInstHF2 x.fe hh f') g.σ1 = .ok (v, σ')) hm3
    obtain ⟨hrv, hlv3⟩ := hres3
    have hext3' := @id (g.σ1.store.Ext σ'.store) hext3
    have hv32 := @id (v < 2 ^ 32) (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlv3)
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    xcut (.lvk ⟨x', σ', φ'⟩ na b v 0 0)
    · exact ⟨pb_base_step W K L hb0 x' σ' φ' rfl (by first | rfl | exact hdf) rfl rfl rfl hrep3 hgeo3 hext3 hφ3 hpk3, h12,
        ConLecheX86.Prove.F7.UnfoldDef.zext32 hrv hv32, hlv3, ConLecheX86.Prove.F7.LiveE.ext hext3' hlb, hna1, trivial,
        ConLecheX86.Prove.F7.UnfoldDef.numArgsS_ext hext3' _ hna, Kw.zero, by have h := Tie.bind W K L htie hm3'; exact h⟩
    · simp only [MemA]
      rw [show (BitVec.ofNat 32 0 : BitVec 32) = 0#32 from rfl]
      xsep hm

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__whole`**: the constant's value at its levels (`const_val_at`), then the second peel. -/
theorem r_whole {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hCV : (ConLecheX86.F2.Prove.F7.asksConstValK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_val"))
    (g : G W) (hh na b f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.whole g hh na b f') := by
  xenter hk
  obtain ⟨hbase, hHd, h12, h13, hlv, hna1, hna, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe, -⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc1
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have haccg := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hsl := @id (cStackSlack = 331776) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨hbp, hc, hus, hvh, -⟩ := id hHd
  obtain ⟨-, -, -, hend, hh32⟩ := ConLecheX86.Prove.Store.live_facts2 hrep.1 hvh
  have hu8 : (Node.e (NodeE.const hc hus)).units = 8 := by simp [Node.units, Node.small, Node.words]
  rw [hu8] at hend
  xrun hk
  refine ConLecheX86.F2.Prove.F7.wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (F := FrA ra t s.regs.rsp.toBitVec (some (BitVec.ofNat 64 b)) 1#32 0#32 ∗ R) (by xtgt) hCV
    (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim, ⟨hh⟩⟩ :
      KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) _)
    ?hmem h14S h15S ?hregs hrep (by show g.φ1 ≤ fuelTop; lia) (by show g.φ1 ≤ fuelTop; lia) hlo
    (by show x.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) haccg trivial hareaC hal0
    (by first | rfl | exact hdf) ?hret ?hend
  case hmem =>
    simp only [Mem, MemA, ConLecheX86.F2.Prove.F7.KAt]
    xent
  case hregs =>
    exact ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbp hh32, hc, hus, hvh⟩
  case hend =>
    intro ra' a' s'' hg hm'
    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg
      h14 h15 hkept (tl_any_absorb hm')))
  case hret =>
    intro s3 v σ' x' φ' hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
    have hm3' := @id (asks (M3c.constValHF2 x.fe hh) g.σ1 = .ok (v, σ')) hm3
    obtain ⟨hrv, hlv3⟩ := hres3
    have hext3' := @id (g.σ1.store.Ext σ'.store) hext3
    have hv32 := @id (v < 2 ^ 32) (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlv3)
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xrun hk
    xcut (.peel2 ⟨x', σ', φ'⟩ na b f' 0 v)
    · refine ⟨pb_base_step W K L hb0 x' σ' φ' rfl (by first | rfl | exact hdf) rfl rfl rfl hrep3 hgeo3 hext3 hφ3 hpk3, h12, h13,
        ConLecheX86.Prove.F7.LiveE.ext hext3' hlv, ConLecheX86.Prove.F7.UnfoldDef.numArgsS_ext hext3' _ hna,
        (by rw [Nat.sub_zero]; exact h12), ConLecheX86.Prove.F7.UnfoldDef.zext32 hrv hv32, by lia, hlv3, ?_⟩
      rw [Nat.sub_zero]
      exact Tie.bind W K L htie hm3'
    · simp only [MemA]
      xsep hm
    · lia

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__peel2`**: one lambda of the value at the levels, as the first loop takes them; after the last the body
goes to the frame and on to `proj_lazy__lv_k`. -/
theorem r_peel2 {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (na b f' j tt : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.peel2 g na b f' j tt) := by
  xenter hk
  obtain ⟨hbase, h12, h13, hlv, hna, hsi, hdi, hjn, hlive, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe, -⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc1
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have haccg := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hsl := @id (cStackSlack = 331776) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨-, hswF⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hswF
  have hok := hrep.1
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [h15S]; exact haccg.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htag, hfl, h2t, hend, h32⟩ := ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hv
  have hup := Node.units_pos (Node.e v)
  have hdi' : s.regs.rdi.toBitVec.toNat < g.x1.img.us.length := by lia
  simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← h15S]
  obtain ⟨m', hm'⟩ : ∃ m', na - j = m' + 1 := ⟨na - j - 1, by lia⟩
  xrun hk
  ·
    rename_i hn6
    rw [hdi] at hn6
    have ht6 := pb_tag8_not hok.arena hv hn6
    have hnl : ∀ ty b, v ≠ .lam ty b := by rintro ty b rfl; exact ht6 rfl
    rw [hm'] at htie
    xcut (.none_ g)
    · exact ⟨hb0, htie none g.σ1 (tl_peel2_none hv hnl m')⟩
    · refine SepProp.Satisfies.mono (MemA.weaken W (w := some (BitVec.ofNat 64 b)) (v := 1#32) (u := 0#32)) ?_
      simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15S]
      xsep hm
    · lia
  ·
    rename_i h6
    rw [hdi] at h6
    have hte := pb_tag8_is hok.arena hv (by decide) h6
    obtain ⟨ty, bd, rfl⟩ : ∃ ty bd, v = .lam ty bd := by
      cases v <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
    have hfb : g.x1.img.us.getD (tt + 2) 0 = BitVec.ofNat 32 bd := hfl.2
    have hu3 : (Node.e (NodeE.lam ty bd)).units = 3 := rfl
    have hd2 : s.regs.rdi.toBitVec.toNat + 2 < g.x1.img.us.length := by lia
    obtain ⟨-, hlbd⟩ := ConLecheX86.Prove.F7.WhnfCore.lam_kids_live hok.wf hv
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp hlbd
    have hb32 := (ConLecheX86.F2.Prove.F5.HLB.live_facts2 hok hbv).2.2.2.2
    have hdi1 : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = bd := by
      rw [hdi]; exact ConLecheX86.F2.Prove.F5.HLB.unit_val hfb hb32
    have hsi1 : (s.regs.rsi.toBitVec - 1#64).toNat = na - (j + 1) := by
      have hl := s.regs.rsi.toBitVec.isLt
      rw [BitVec.toNat_sub, hsi]
      rw [hsi] at hl
      simp only [BitVec.toNat_ofNat]
      lia
    have htie1 : Tie W K L f x (plPeel2 L x.fe x.e x.a.sn x.a.i x.a.pe na m' f' bd) g.σ1 := by
      rw [hm'] at htie
      exact Tie.of_eq W K L htie (tl_peel2_lam hv m')
    xrun hk
    ·
      rename_i hne
      have hj1 : j + 1 < na := by
        have h1 : s.regs.rsi.toBitVec.toNat ≠ 1 := by
          intro h1
          have e1 : s.regs.rsi.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
          rw [e1] at hne; simp at hne
        lia
      xcut (.peel2 g na b f' (j + 1) bd)
      · refine ⟨hb0, h12, h13, hlv, hna, hsi1, hdi1, hj1, hlbd, ?_⟩
        rw [show na - (j + 1) = m' by lia]
        exact htie1
      · simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [← h15S]
        xsep hm
      · lia
    ·
      rename_i hz
      have h1 : s.regs.rsi.toBitVec.toNat = 1 := by
        first
        | (rw [hz]; rfl)
        | (rw [beq_iff_eq.mp hz]; rfl)
        | (simp only [beq_iff_eq] at hz; rw [hz]; rfl)
      have hm0 : m' = 0 := by lia
      subst hm0
      xcut (.lvk g na bd f' 1 0)
      · exact ⟨hb0, h12, h13, hlv, hlbd, by lia, trivial, hna, Kw.zero, Tie.of_eq W K L htie1 (by rw [tl_peel2_zero]; rfl)⟩
      · simp only [MemA, FrA, Slot, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        rw [← h15S, ← pb_ofNat hdi1]
        xsep hm
      · lia

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__lv_k`**: the buffer size, the stack limit and the room tests (a give-up at `cl_exhausted`) and on to
`proj_lazy__buf`. -/
theorem r_lvk {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (na b f' a w : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.lvk g na b f' a w) := by
  xenter hk
  obtain ⟨hbase, h12, h13, hlv, hlb, hna1, ha1, hna, hkw, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe, -⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc1
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have haccg := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hsl := @id (cStackSlack = 331776) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14S]; exact hacc0.1.1
  have hpe32 : @LT.lt Nat instLTNat x.a.pe (2 ^ 32) := by
    first | exact hpe.lt32 hrep0.1.wf2 | exact hpe.lt32 hrep0.1.wf
  have hna32 : na < 2 ^ 32 := by
    have := tl_numArgs_le _ _ _ hna
    lia
  simp only [MemA, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14S]
  xrun hk
  all_goals first
    | (xend
       refine ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept ?_
       have h' := tl_any_frame hm
       repeat replace h' := tl_any_absorb h'
       exact h')
    | skip
  rename_i hge hroom
  have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; exact hge
  have hrcx := tl_bufSz (k := na) (by lia) h12
  have hroom' : ConLecheX86.Prove.F7.WhnfCore.bufSz na ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hroom
    rw [hrcx, BitVec.toNat_sub] at hroom
    have := x.lim.isLt
    lia
  xcut (.buf g na b f' a w)
  · exact ⟨hb0, h12, h13, hlv, hlb, hna1, ha1, hna, hrcx, hge', hroom', hkw, htie⟩
  · simp only [MemA, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
    rw [← h14S]
    xsep hm

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__closed`**: no argument; the field goes to the constant's levels unless the node keeps its value. -/
theorem r_closed {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hCI : (ConLecheX86.Hand.Prove.F7.AsksC.asksConstInstK (ConLecheX86.F2.Prove.F7.KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_inst"))
    (hW : ConLecheX86.Hand.Prove.F7.CvHit.CvT9 W)
    (g : G W) (hh f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.closed g hh f') := by
  xenter hk
  obtain ⟨hbase, hHd, h13, hlv, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe, -⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, harea⟩ := hacc1
  replace harea := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have h15S : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have haccg := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hsl := @id (cStackSlack = 331776) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      at this
  obtain ⟨hbp, hc, hus, hvh, -⟩ := id hHd
  obtain ⟨-, -, -, hend, hh32⟩ := ConLecheX86.Prove.Store.live_facts2 hrep.1 hvh
  have hu8 : (Node.e (NodeE.const hc hus)).units = 8 := by simp [Node.units, Node.small, Node.words]
  rw [hu8] at hend
  have hf32 : f' < 2 ^ 32 := by
    first | exact hlv.lt32 hrep.1.wf2 | exact hlv.lt32 hrep.1.wf
  have hrb : s.regs.rbp.toBitVec.toNat + 7 < g.x1.img.us.length := by lia
  obtain ⟨hs1, hs0⟩ := slot_probe (ConLecheX86.Hand.Prove.F7.CvHit.cvT9_withEnv hW) hrep hvh
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by rw [h15S]; exact haccg.1.2.1
  simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [← h15S]
  xrun hk
  ·
    rename_i hnz
    obtain ⟨hg, -⟩ := hs1 (by
      intro h0
      have e : g.x1.img.us.getD (s.regs.rbp.toBitVec.toNat + 7) 0#32 = 0#32 := by
        rw [hbp]; exact BitVec.eq_of_toNat_eq h0
      rw [e] at hnz
      exact absurd hnz (by decide))
    xcut (.clk g f')
    · exact ⟨hb0, h13, hlv, htie (some f') g.σ1 (tl_closed_kept hg)⟩
    · simp only [Mem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15S]
      xsep hm
  ·
    rename_i hz
    have hg := hs0 (by
      have := congrArg BitVec.toNat hz
      rw [hbp] at this
      simpa using this)
    have ht1 := Tie.of_eq W K L htie (tl_closed_none hg)
    refine ConLecheX86.F2.Prove.F7.wpS_callK (ConLecheX86.F2.Prove.F7.KView.withEnv W)
      (F := Fr ra t s.regs.rsp.toBitVec none ∗ R) (by xtgt) hCI
      (⟨x.S, x.B, x.fe, g.x1, g.σ1, g.φ1, x.e, x.lo, x.lim, ⟨hh, f'⟩⟩ :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) _)
      ?hmem h14S h15S ?hregs hrep (by show g.φ1 ≤ fuelTop; lia) (by show g.φ1 ≤ fuelTop; lia) hlo
      (by show x.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia) haccg trivial hareaC hal0
      (by first | rfl | exact hdf) ?hret ?hend
    case hmem =>
      simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [← h15S]
      xent
    case hregs =>
      exact ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hbp hh32, ⟨hc, hus, hvh⟩, ConLecheX86.Prove.F7.UnfoldDef.zext32 h13 hf32, hlv⟩
    case hend =>
      intro ra' a' s'' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg
        h14 h15 hkept (tl_any_absorb hm')))
    case hret =>
      intro s3 v σ' x' φ' hm3 hres3 hrep3 hgeo3 hext3 hφ3 hpk3
      have hm3' := @id (asks (constInstHF2 x.fe hh f') g.σ1 = .ok (v, σ')) hm3
      obtain ⟨hrv, hlv3⟩ := hres3
      have hv32 := @id (v < 2 ^ 32) (ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep3.1.wf2 hlv3)
      simp only [ConLecheX86.F2.Prove.F7.KAt]
      xrun hk
      xcut (.clk ⟨x', σ', φ'⟩ v)
      · exact ⟨pb_base_step W K L hb0 x' σ' φ' rfl (by first | rfl | exact hdf) rfl rfl rfl hrep3 hgeo3 hext3 hφ3 hpk3,
          ConLecheX86.Prove.F7.UnfoldDef.zext32 hrv hv32, hlv3, Tie.pure W K L (v := some v) (by have h := Tie.bind W K L ht1 hm3'; exact h)⟩
      · simp only [Mem]
        xsep hm

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__closed_k`**: the field is the answer, seven units of fuel spent. -/
theorem r_clk {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.clk g f') := by
  xenter hk
  obtain ⟨hbase, h13, hlv, hmdl⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, -, -, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, -⟩ := hacc1
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14S]; exact hacc0.1.1
  have hf32 : f' < 2 ^ 32 := by
    first | exact hlv.lt32 hrep.1.wf2 | exact hlv.lt32 hrep.1.wf
  have hrax := ConLecheX86.Prove.F7.UnfoldDef.zext32 h13 hf32
  have htop : g.φ1 < 2 ^ 64 := by unfold fuelTop at hφt; lia
  simp only [Mem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
  rw [← h14S]
  xrun hk
  ·
    xend
    refine ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept ?_
    have h' := tl_any_frame hm
    repeat replace h' := tl_any_absorb h'
    exact h'
  ·
    rename_i hnb
    have h7 : 7 ≤ g.φ1 := tl_fuel_ge (c := 7) hnb htop (by decide)
    xcut (.ret { g with φ1 := g.φ1 - 7 } (some f'))
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, show g.φ1 - 7 ≤ x.φ by lia, hpk⟩, hmdl,
        hrax, hlv⟩
    · rw [tl_fuel_sub (c := 7) h7 htop (by decide)] at hm
      simp only [Mem, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
      rw [← h14S]
      xsep hm

set_option maxHeartbeats 40000000 in
theorem r_none {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.none_ g) := by
  xenter hk
  obtain ⟨hbase, hmdl⟩ := hpre
  xrun hk
  xcut (.ret g none)
  · exact ⟨hbase, hmdl, rfl⟩
  · exact hm

set_option maxHeartbeats 40000000 in
theorem r_ret {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (v : Option Handle) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.ret g v) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, hmdl, hres⟩ := hpre
  obtain ⟨-, -, -, -, -, -, hlo, -⟩ := hargs
  obtain ⟨-, -, harea0⟩ := hacc
  have harea : StackArea x.lo t.regs.rsp.toBitVec := harea0
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hb : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by lia)
  have e72 : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e72] at hsr hsw
  simp only [Mem, Fr, Slot]
  xrun hk
  xend
  have hlo' : x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by have := harea.1; lia
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v g.σ1 g.x1 g.φ1 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmdl, hres, hrep, hgeo, hext, hφ, hpk⟩ ?_
  · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
    rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · rw [← hsp]
    exact Satisfies.mono (tl_ret_mem hlo' (by lia)) hm

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy

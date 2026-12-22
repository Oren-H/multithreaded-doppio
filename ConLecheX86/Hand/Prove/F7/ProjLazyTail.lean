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
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [memRegion_split_below (n := 8) (by omega)]
  have e3 : b + BitVec.ofNat 64 (j + 8) - BitVec.ofNat 64 8 = b + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, e1, e2]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [e3, e1, e2, show b.toNat + j + 8 - 8 = b.toNat + j by omega]

/-- **The stack area up to the entry's `rsp` (`b + 72`)**, split into the nine words of the frame at `b` and the
area below `b`. -/
theorem tl_area9 {lo b : BitVec 64} (hlo : lo.toNat ≤ b.toNat) (hb : b.toNat + 72 < 2 ^ 64) :
    memRegion lo ((b + 72#64).toNat - lo.toNat) =
      memRegion (b + 64#64) 8 ∗ (memRegion (b + 56#64) 8 ∗ (memRegion (b + 48#64) 8 ∗ (memRegion (b + 40#64) 8 ∗
        (memRegion (b + 32#64) 8 ∗ (memRegion (b + 24#64) 8 ∗ (memRegion (b + 16#64) 8 ∗ (memRegion (b + 8#64) 8 ∗
          (memRegion b 8 ∗ memRegion lo (b.toNat - lo.toNat))))))))) := by
  rw [tl_cut8 64 72 rfl hlo (by omega), tl_cut8 56 64 rfl hlo (by omega), tl_cut8 48 56 rfl hlo (by omega),
    tl_cut8 40 48 rfl hlo (by omega), tl_cut8 32 40 rfl hlo (by omega), tl_cut8 24 32 rfl hlo (by omega),
    tl_cut8 16 24 rfl hlo (by omega), tl_cut8 8 16 rfl hlo (by omega), tl_cut8 0 8 rfl hlo (by omega)]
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
  omega

/-- No borrow on `subq $c, S_FUEL`: the fuel is at least `c`. -/
theorem tl_fuel_ge {φ c : Nat} (h : (BitVec.ofNat 64 φ).ult (BitVec.ofNat 64 c) = false) (h2 : φ < 2 ^ 64)
    (hc : c < 2 ^ 64) : c ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  omega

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
        omega
      · rw [ite_eq_right hf] at hm
        simp at hm
    · simp at hm; omega
    · simp at hm

/-- The text's buffer size (`leaq 15(,%r12,4), %rcx; andq $-16, %rcx`, the mask as the reader writes it) is
`bufSz k`. -/
theorem tl_bufSz {k : Nat} (hk : 4 * k + 15 < 2 ^ 64) {r : BitVec 64} (hr : r.toNat = k) :
    (r * 4#64 + 15#64 &&& 18446744073709551600#64).toNat = ConLecheX86.Prove.F7.WhnfCore.bufSz k := by
  have e : (18446744073709551600#64 : BitVec 64) = BitVec.ofInt 64 (-16) := by decide
  have hlt := ConLecheX86.Prove.F7.WhnfCore.bufSz_lt k
  rw [e, ConLecheX86.Prove.F7.WhnfCore.bufSz_bv hk hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
/-- **The region of `proj_lazy__kok`**: no arguments gives the closed field; else `kr_x_seen(pe)`, an answer above
1 gives none, the answer is kept at `32(%rsp)`, then the buffer size, the stack limit and the room tests (a
give-up at `cl_exhausted`) and on to `proj_lazy__buf`. -/
theorem r_kok {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    {ns : Nat} (hns : ns + 128 ≤ cStackSlack)
    (hXS : (seenC (ConLecheX86.F2.Prove.F7.KView.withEnv W) ns).Meets 0 (Kraken.Labels.label! "kr_x_seen"))
    (g : G W) (na b f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.kok g na b f') := by
  xenter hk
  obtain ⟨hbase, h12, h13, hlv, hlb, hna, htie⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, ⟨-, -, -, -, -, hpe⟩, hrep0, -, hφt, hlo, -⟩ := hargs0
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
    omega
  have hsl := @id (cStackSlack = 1048576) rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    omega
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
  have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by rw [← hsp]; bv_omega]
      at this
  obtain ⟨-, hswF⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec by rw [← hsp]; bv_omega] at hswF
  xrun hk
  ·
    rename_i hz
    have hna0 : na = 0 := by rw [← h12, hz]; rfl
    subst hna0
    have ht0 : Tie W K L f x (Pure.pure (some f')) g.σ1 := by rw [ite_eq_left rfl] at htie; exact htie
    xcut (.closed g f')
    · refine ⟨hb0, ?_, hlv, Tie.pure W K L ht0⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = f'
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, h13, Nat.mod_eq_of_lt hf32, Nat.mod_eq_of_lt (by omega)]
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
      ?hmem h14S h15S ?hregs hrep (by show g.φ1 ≤ fuelTop; omega) (by show g.φ1 ≤ fuelTop; omega) hlo
      (by show x.lo.toNat + ns + 8 ≤ s.regs.rsp.toBitVec.toNat; omega) haccg trivial hareaC hal0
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
      have hm3' := @id (xSeenH x.a.pe g.σ1 = .ok (a, σ')) hm3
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
      simp only [ConLecheX86.F2.Prove.F7.KAt, Fr, Slot, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell,
        TowerCell]
      rw [← h14S]
      have hsplit : memRegion (s.regs.rsp.toBitVec + 32#64) 8 =
          memRegion (s.regs.rsp.toBitVec + 32#64) 4 ∗ memRegion (s.regs.rsp.toBitVec + 36#64) 4 := by
        rw [show s.regs.rsp.toBitVec + 36#64 = s.regs.rsp.toBitVec + 32#64 + BitVec.ofNat 64 4 by bv_omega]
        exact memRegion_split _ 4 4 (by decide)
      rw [hsplit]
      xrun hk
      all_goals first
        | (xend
           refine ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 (by first | rfl | exact hdf) hkept ?_
           have h' := tl_any_frame hm
           repeat replace h' := tl_any_absorb h'
           exact h')
        | skip
      ·
        have h1a : 1 < a := by
          rename_i hja
          simp only [heax, BitVec.ult, BitVec.toNat_ofNat] at hja
          first | omega | (simp at hja; omega) | (simp [BitVec.toNat_setWidth] at hja; omega)
        xcut (.none_ ⟨x', σ', φ'⟩)
        · exact ⟨hb1 _ rfl (by first | rfl | exact hdf) hkept rfl rfl rfl, Tie.pure W K L (Tie.of_eq W K L ht2 (by rw [ite_eq_left h1a]))⟩
        · refine SepProp.Satisfies.mono (Mem.weaken W (w := BitVec.ofNat 64 b)) ?_
          simp only [Mem, Fr, Slot, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          rw [← h14S, hsplit]
          xsep hm
      ·
        rename_i hja _ hge hroom
        have ha1 : a ≤ 1 := by
          simp only [heax, BitVec.ult, BitVec.toNat_ofNat] at hja
          first | omega | (simp at hja; omega) | (simp [BitVec.toNat_setWidth] at hja; omega)
        have ht3 : Tie W K L f x (plArgs L x.fe x.e x.a.sn x.a.i x.a.pe na b f' a) σ' :=
          Tie.of_eq W K L ht2 (by rw [ite_eq_right (by omega)])
        have hge' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge; exact hge
        have hrcx := tl_bufSz (k := na) (by omega) h12
        have hroom' : ConLecheX86.Prove.F7.WhnfCore.bufSz na ≤ s.regs.rsp.toBitVec.toNat - x.lim.toNat := by
          simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hroom
          rw [hrcx, BitVec.toNat_sub] at hroom
          have := x.lim.isLt
          omega
        xcut (.buf ⟨x', σ', φ'⟩ na b f' a)
        · exact ⟨hb1 _ rfl (by first | rfl | exact hdf) hkept rfl rfl rfl, h12, h13, ConLecheX86.Prove.F7.LiveE.ext hext3' hlv, ConLecheX86.Prove.F7.LiveE.ext hext3' hlb,
            by omega, ha1, ConLecheX86.Prove.F7.UnfoldDef.numArgsS_ext hext3' _ hna, hrcx, hge', hroom', ht3⟩
        · simp only [MemA, FrA, Slot, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell]
          have heax3 := @id (BitVec.setWidth 32 s3.regs.rax.toBitVec = BitVec.ofNat 32 a) heax
          rw [← h14S, ← heax3]
          xsep hm

set_option maxHeartbeats 40000000 in
theorem r_closed {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (g : G W) (f' : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.closed g f') := by
  xenter hk
  obtain ⟨hbase, hrax, hlv, hmdl⟩ := hpre
  have hb0 := hbase
  obtain ⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩ := hbase
  have hargs0 := hargs
  have hacc1 := hacc
  obtain ⟨h14t, h15t, -, -, -, hφt, hlo, -⟩ := hargs0
  obtain ⟨hacc0, -, -⟩ := hacc1
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14S]; exact hacc0.1.1
  have htop : g.φ1 < 2 ^ 64 := by unfold fuelTop at hφt; omega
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
    · exact ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hal, hlim, hargs, hacc, hrep, hgeo, hext, show g.φ1 - 7 ≤ x.φ by omega, hpk⟩, hmdl,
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
  have hsl : cStackSlack = 1048576 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hb : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    omega
  obtain ⟨hsr, hsw⟩ : StackAt 72 t.regs.rsp.toBitVec := harea.guard (by omega)
  have e72 : t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec := by rw [← hsp]; bv_omega
  rw [e72] at hsr hsw
  simp only [Mem, Fr, Slot]
  xrun hk
  xend
  have hlo' : x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by have := harea.1; omega
  refine ConLecheX86.F2.Prove.F7.rmC.out_ret _ v g.σ1 g.x1 g.φ1 ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
    ⟨hmdl, hres, hrep, hgeo, hext, hφ, hpk⟩ ?_
  · show s.regs.rsp.toBitVec + 80#64 = t.regs.rsp.toBitVec + 8#64
    rw [← hsp]; bv_omega
  · rw [← hsp]
    exact Satisfies.mono (tl_ret_mem hlo' (by omega)) hm

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy

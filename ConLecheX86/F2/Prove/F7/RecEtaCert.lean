import ConLecheX86.F2.Prove.F7.RecEtaCertA
import X86WP.Loop.Tactic
import ConLecheX86Text.F2
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt RuleAt BitIs kindOf ckOf)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC FindArgs)

namespace ConLecheX86.F2.Prove.F7.RecEtaCert
open_if_ns ConLecheX86.Prove.F7.RecEtaCert
open_if_ns ConLecheX86.Prove

/-- The tag byte of unit `i` (`movzbl (%r15,%rdx,4)` with `rdx = i`), zero-extended to 32 bits. -/
theorem tag32U {us : List (BitVec 32)} {i : BitVec 64} {h : Nat} {v : NodeE} (hi : i.toNat = h)
    (htag : Store.fld (hdrAt us h) 0 8 = tagOf (.e v)) :
    BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD i.toNat 0#32)) = BitVec.ofNat 32 (tagOf (.e v)) := by
  rw [hi]
  have hlt := tagOf_lt (v := v)
  have ht := F2.Prove.F5.Spine.tag_byte us h
  rw [htag] at ht
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ht]

/-- The tag byte of unit `i` (`cmpb $4, (%r15,%rdx,4)`). -/
theorem tag8U {us : List (BitVec 32)} {i : BitVec 64} {h : Nat} {v : NodeE} (hi : i.toNat = h)
    (htag : Store.fld (hdrAt us h) 0 8 = tagOf (.e v)) :
    BitVec.setWidth 8 (us.getD i.toNat 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  rw [hi]
  have hlt := tagOf_lt (v := v)
  have ht := F2.Prove.F5.Spine.tag_byte us h
  rw [htag] at ht
  apply BitVec.eq_of_toNat_eq
  rw [ht, BitVec.toNat_ofNat]
  omega

theorem notconst_ofU {us : List (BitVec 32)} {i : BitVec 64} {h : Nat} {v : NodeE} (hi : i.toNat = h)
    (htag : Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (h4 : (BitVec.setWidth 8 (us.getD i.toNat 0#32) == 4#8) = false) : ∀ c us', v ≠ .const c us' := by
  rw [tag8U hi htag] at h4
  intro c us' hv
  subst hv
  simp [tagOf] at h4

theorem const_ofU {us : List (BitVec 32)} {i : BitVec 64} {h : Nat} {v : NodeE} (hi : i.toNat = h)
    (htag : Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (h4 : BitVec.setWidth 8 (us.getD i.toNat 0#32) = 4#8) : ∃ c us', v = .const c us' := by
  rw [tag8U hi htag] at h4
  cases v <;> simp [tagOf] at h4 ⊢

/-- A head tag `lam` (6), `letE` (8) or `bvar` (1): `ioNeutral` is `false`. -/
theorem io_noU {us : List (BitVec 32)} {i : BitVec 64} {h c : Nat} {v : NodeE} (hi : i.toNat = h)
    (htag : Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (hc : BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD i.toNat 0#32)) = BitVec.ofNat 32 c)
    (hc' : c = 6 ∨ c = 8 ∨ c = 1) : ioN v = false := by
  rw [tag32U hi htag] at hc
  rcases hc' with rfl | rfl | rfl <;> cases v <;> simp [tagOf, ioN] at hc ⊢

/-- Any other head tag: `ioNeutral` is `true`. -/
theorem io_yesU {us : List (BitVec 32)} {i : BitVec 64} {h : Nat} {v : NodeE} (hi : i.toNat = h)
    (htag : Store.fld (hdrAt us h) 0 8 = tagOf (.e v))
    (h6 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD i.toNat 0#32)) == 6#32) = false)
    (h8 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD i.toNat 0#32)) == 8#32) = false)
    (h1 : (BitVec.setWidth 32 (BitVec.setWidth 8 (us.getD i.toNat 0#32)) == 1#32) = false) :
    ioN v = true := by
  rw [tag32U hi htag] at h6 h8 h1
  cases v <;> simp [tagOf, ioN] at h6 h8 h1 ⊢

/-- The low unit of a packed 64-bit field (`movl 8(%r15,%rdx,4)`: the name of a `const`), zero-extended. -/
theorem lo_of_u64At {us : List (BitVec 32)} {j c a : Nat} (hp : u64At us j = pack c a) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 (us.getD j 0#32)).toNat = c := by
  have h1 := u64At_low us j
  rw [hp, show (0 : BitVec 32) = 0#32 from rfl] at h1
  have h2 : (pack c a).toNat % 2 ^ 32 = c := by unfold pack; rw [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_setWidth]
  have := (us.getD j 0#32).isLt
  omega

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

/-! ## The entry: the checks -/

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hSp : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hFd : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n x R ra t).Region ((recEtaCertC W K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlo, hneed⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  obtain ⟨hsA, htA, heA, hhA, hkA⟩ := hacc
  have hS := hsA.state
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  rw [← h14] at hS
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1
      hsaved.2.2.2.2.2 hdf hkept (to_any2 hm)
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by
      have : cStackSlack = 1048576 := rfl; omega
    obtain ⟨hfrR, hfrW⟩ : StackAt 40 s.regs.rsp.toBitVec := harea.guard h40
    rw [frame5 h40]
    have h48 : x.lo.toNat + 48 ≤ s.regs.rsp.toBitVec.toNat := by
      have : cStackSlack = 1048576 := rfl; omega
    have hsn : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := sub40_toNat (by omega)
    have hareaC : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      rw [show s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 48 by bv_omega]
      exact harea.below h48
    have hlo8 : x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat := by omega
    have halC : (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0 := by omega
    have hB : RdOK x.B (4 * x.x.img.us.length) := RdOK.of_wr hsA.2.1
    have hB' : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hB
    have hok := hrep.1
    have ha32 : x.a.a < 2 ^ 32 := hla.lt32 hok.wf
    have hb32 : x.a.b < 2 ^ 32 := hlb.lt32 hok.wf
    xrun hk
    refine wpS_callSpineLen (F := ?F1) (by xtgt) hSp x x.x x.σ x.φ emp x.a.a ?hmem h15 hdi hla hok hB hareaC
      hlo8 halC hdf ?hret
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell]
      rw [← h14, ← h15]
      xent
    case hret =>
      intro s1 ka ha hka hha hax1 hdx1 hlha
      obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hlha
      obtain ⟨htag1, -, hha1, hha2, hha32⟩ := F2.Prove.F5.Spine.live_facts hok hva
      have hdx1' : s1.regs.rdx.toBitVec.toNat = ha := hdx1
      have hha' : s1.regs.rdx.toBitVec.toNat < x.x.img.us.length := by rw [hdx1']; omega
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xrun hk
      ·
        have hio := io_yesU hdx1' htag1 (by assumption) (by assumption) (by assumption)
        refine wpS_callSpineLen (F := ?F2) (by xtgt) hSp x x.x x.σ x.φ emp x.a.b ?hmem h15 ?hrdi hlb hok hB hareaC
          hlo8 halC ?hdf ?hret
        case hmem =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          xent
        case hrdi => first | exact zext32 hsi hb32 | exact zext32 (zext32 hsi hb32) hb32
        case hdf => first | rfl | exact hdf
        case hret =>
          intro s2 kb hb2 hkb hhb hax2 hdx2 hlhb
          have hax2' : s2.regs.rax.toBitVec.toNat = kb := hax2
          have hdx2' : s2.regs.rdx.toBitVec.toNat = hb2 := hdx2
          obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlhb
          obtain ⟨htag2, hfl2, hhb1, hhb2, hhb32⟩ := F2.Prove.F5.Spine.live_facts hok hvb
          have hhb' : s2.regs.rdx.toBitVec.toNat < x.x.img.us.length := by rw [hdx2']; omega
          have hhb1' : s2.regs.rdx.toBitVec.toNat + 1 < x.x.img.us.length := by rw [hdx2']; omega
          have hioT : ioNeutralH x.a.a x.σ = .ok (true, x.σ) := by rw [io_ok hha hva, hio]
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          xrun hk
          ·
            obtain ⟨c, us, rfl⟩ := const_ofU hdx2' htag2 (by assumption)
            have hpk : u64At x.x.img.us (hb2 + 2) = pack c us := hfl2
            have hcn := const_name hok.wf hvb
            have hc32 : c < 2 ^ 32 := by
              obtain ⟨_, hcv⟩ := hcn; exact (handle_bounds hok.wf hcv).2
            have hφ64 : x.φ < 2 ^ 64 := by unfold fuelTop at hφt; omega
            refine wpS_callEnvFindW W (F := ?F3) (by xtgt) hFd x x.x x.σ x.φ emp c ?hmem h14 h15 ?hrdi hcn hrep hφ64
              ⟨hsA, htA, heA, hhA, hkA⟩ hareaC hlo8 halC ?hdf ?hret ?hend
            case hmem =>
              simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
              rw [← h14, ← h15]
              xent
            case hrdi =>
              rw [hdx2']; exact lo_of_u64At hpk hc32
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg hm'
              exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                (any_drop hm' (by xent))))
            case hret =>
              intro s3 φ3 hφ3 hans
              cases hfc : x.fe.findV x.σ.store c with
              | none =>
                simp only [FindAnsW, hfc] at hans
                have h0 : s3.regs.rax.toBitVec = 0#64 := hans.1
                simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                rw [← h14, ← h15]
                xrun hk
                xend
                refine ret_out W K false x.σ x.x φ3 hsp h40 rfl rfl hsaved hkept
                  ⟨cert_none hioT (p_nofind hhb hvb hfc), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ3, fun _ _ _ => rfl⟩ hm ?_
                simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                rw [← h14, ← h15]
                xent
              | some ciF2 =>
                simp only [FindAnsW, hfc] at hans
                have hne := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans
                obtain ⟨base, ws, lim, o, ob, Rest, hax3, hob, hdx3, hcr, hlim, ⟨hgeo0, hgeo⟩, hrd, hES⟩ :=
                  crec_split x.S hrep.2.2.1.1 heA hans
                rw [hax3] at hne
                refine wpS_rax_rdx hax3 hdx3 ?_
                simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES,
                  ← h14, ← h15]
                have ho6 := hcr.1
                have hb8 : 8 * o + 48 < 2 ^ 64 := by omega
                xrun hk
                ·
                  rename_i hK256
                  obtain ⟨v, mI, rP, isK, rulesF2, rfl⟩ := rec_of hob (by omega) hcr (by assumption)
                  obtain ⟨-, hisK, hmI, -, -, -⟩ := hcr.2.2.2.2
                  have hK1 : isK = true := bitK_ne0 hob (by omega) hisK hK256
                  subst hK1
                  have e3 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := idx_k hob 24 (by omega)
                  have hmIv : (BitVec.setWidth 64 (BitVec.setWidth 32
                      (ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64))).toNat = mI := by
                    rw [e3, lo32_fld]; exact hmI
                  have hle : kb ≤ mI := ult_false hmIv hax2' (by assumption)
                  have hmI32 : mI < 2 ^ 32 := by rw [← hmI]; exact fld32_lt _ _
                  xcut (.go (mI + 1 - kb) φ3)
                  · exact ⟨by rw [hsp], by first | rfl | exact hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
                      zext32 hdi ha32, zext32 hsi hb32, hdx, count_val hmIv hax2' hle hmI32,
                      by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
                      by rw [← hsp]; exact hal, by rw [← hsp]; omega,
                      by rw [← hsp]; exact harea, hlo, hφn, hφt, m_isK hioT hhb hvb hfc hkb hle, hrep, hφ3, hla, hlb,
                      ⟨hsA, htA, heA, hhA, hkA⟩⟩
                  · simp only [FrameCells, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES,
                      ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14, ← h15]
                    xsep hm
                  all_goals decide
                ·
                  rename_i hK0 hl1
                  obtain ⟨v, mI, rP, isK, rulesF2, rfl⟩ := rec_of hob (by omega) hcr (by assumption)
                  obtain ⟨-, hisK, hmI, -, hlen, hrules⟩ := hcr.2.2.2.2
                  have hKf : isK = false := bitK_eq0 hob (by omega) hisK hK0
                  subst hKf
                  have hl : rulesF2.length = 1 := by rw [← hlen]; exact len1_of hob (by omega) hl1
                  obtain ⟨rl, rfl⟩ := one_of hl
                  have hR := hrules 0 (by simp)
                  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hR
                  obtain ⟨hr2, hctor, -, -, -⟩ := hR
                  have e3 : (ob * 8#64 + 24#64).toNat / 8 = o + 3 := idx_k hob 24 (by omega)
                  have hmIv : (BitVec.setWidth 64 (BitVec.setWidth 32
                      (ws.getD ((ob * 8#64 + 24#64).toNat / 8) 0#64))).toNat = mI := by
                    rw [e3, lo32_fld]; exact hmI
                  have hle : kb ≤ mI := ult_false hmIv hax2' (by assumption)
                  have hmI32 : mI < 2 ^ 32 := by rw [← hmI]; exact fld32_lt _ _
                  have hR0v : (BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 4) 0#64 >>> 32))).toNat =
                      Store.fld (ws.getD (o + 4) 0) 32 32 := by rw [hob, hi32_fld]; rfl
                  have hR032 : Store.fld (ws.getD (o + 4) 0) 32 32 < 2 ^ 32 := fld32_lt _ _
                  generalize hR0g : BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (ob.toNat + 4) 0#64 >>> 32)) = R0
                    at hR0v ⊢
                  have hr0w : R0.toNat + 2 ≤ ws.length := by omega
                  xrun hk
                  have hφ3' : φ3 < 2 ^ 64 := by omega
                  have hnm : ∃ v, x.σ.store.node? rl.ctor = some (.n v) :=
                    hrep.2.2.1.2 c _ hfc rl (List.mem_singleton.mpr rfl)
                  have eR : (R0 * 8#64).toNat / 8 = Store.fld (ws.getD (o + 4) 0) 32 32 := by
                    rw [BitVec.toNat_mul, hR0v]; simp only [BitVec.toNat_ofNat]; omega
                  refine wpS_callEnvFindW W (F := ?F4) (by xtgt) hFd x x.x x.σ φ3 emp rl.ctor ?hmem h14 h15 ?hrdi hnm
                    hrep hφ3' ⟨hsA, htA, heA, hhA, hkA⟩ hareaC hlo8 halC ?hdf ?hret ?hend
                  case hmem =>
                    simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES,
                      ← h14, ← h15]
                    xent
                  case hrdi => rw [eR, lo32_fld]; exact hctor
                  case hdf => first | rfl | exact hdf
                  case hend =>
                    intro ra' a' s' hg hm'
                    exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                      (any_drop hm' (by xent))))
                  case hret =>
                    intro s4 φ4 hφ4 hans2
                    cases hfc2 : x.fe.findV x.σ.store rl.ctor with
                    | none =>
                      simp only [FindAnsW, hfc2] at hans2
                      have h0 : s4.regs.rax.toBitVec = 0#64 := hans2.1
                      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                      rw [← h14, ← h15]
                      xrun hk
                      xend
                      refine ret_out W K false x.σ x.x φ4 hsp h40 rfl rfl hsaved hkept
                        ⟨m_rule_false hioT hhb hvb hfc hkb (maj_nofind hfc2), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
                          Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ hm ?_
                      simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                      rw [← h14, ← h15]
                      xent
                    | some cj =>
                      simp only [FindAnsW, hfc2] at hans2
                      have hne2 := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans2
                      obtain ⟨base2, ws2, lim2, o2, ob2, Rest2, hax4, hob2, hdx4, hcr2, hlim2, ⟨hgeo20, hgeo2⟩, hrd2, hES2⟩ :=
                        crec_split x.S hrep.2.2.1.1 heA hans2
                      rw [hax4] at hne2
                      refine wpS_rax_rdx hax4 hdx4 ?_
                      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES2,
                        ← h14, ← h15]
                      have ho62 := hcr2.1
                      have hb82 : 8 * o2 + 48 < 2 ^ 64 := by omega
                      xrun hk
                      ·
                        rename_i hk5
                        obtain ⟨v2, np, nf, T, rfl⟩ := ctor_of hob2 (by omega) hcr2 hk5
                        obtain ⟨-, hT, -, -⟩ := hcr2.2.2.2.2
                        have hnT : ∃ v, x.σ.store.node? T = some (.n v) := hrep.2.2.1.2 rl.ctor _ hfc2
                        have hφ4' : φ4 < 2 ^ 64 := by omega
                        refine wpS_callEnvFindW W (F := ?F5) (by xtgt) hFd x x.x x.σ φ4 emp T ?hmem h14 h15 ?hrdi hnT
                          hrep hφ4' ⟨hsA, htA, heA, hhA, hkA⟩ hareaC hlo8 halC ?hdf ?hret ?hend
                        case hmem =>
                          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                          rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES2, ← h14, ← h15]
                          xent
                        case hrdi => rw [hob2, hi32_fld]; exact hT
                        case hdf => first | rfl | exact hdf
                        case hend =>
                          intro ra' a' s' hg hm'
                          exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                            (any_drop hm' (by xent))))
                        case hret =>
                          intro s5 φ5 hφ5 hans3
                          cases hfc3 : x.fe.findV x.σ.store T with
                          | none =>
                            simp only [FindAnsW, hfc3] at hans3
                            have h0 : s5.regs.rax.toBitVec = 0#64 := hans3.1
                            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                            rw [← h14, ← h15]
                            xrun hk
                            xend
                            refine ret_out W K false x.σ x.x φ5 hsp h40 rfl rfl hsaved hkept
                              ⟨m_rule_false hioT hhb hvb hfc hkb (maj_noind hfc2 hfc3), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
                                Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ hm ?_
                            simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                            rw [← h14, ← h15]
                            xent
                          | some ck =>
                            simp only [FindAnsW, hfc3] at hans3
                            have hne3 := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans3
                            obtain ⟨base3, ws3, lim3, o3, ob3, Rest3, hax5, hob3, hdx5, hcr3, hlim3, ⟨hgeo30, hgeo3⟩, hrd3, hES3⟩ :=
                              crec_split x.S hrep.2.2.1.1 heA hans3
                            rw [hax5] at hne3
                            refine wpS_rax_rdx hax5 hdx5 ?_
                            simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                            rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES3, ← h14, ← h15]
                            have ho63 := hcr3.1
                            have hb83 : 8 * o3 + 48 < 2 ^ 64 := by omega
                            xrun hk
                            ·
                              obtain ⟨w, capsF2, rfl⟩ := ind_of hob3 (by omega) hcr3 (by assumption)
                              obtain ⟨-, heta, -⟩ := hcr3.2.2.2.2
                              have he1 : capsF2.eta = true := bitE_ne0 hob3 (by omega) heta (by assumption)
                              xcut (.go (mI + 1 - kb) φ5)
                              · exact ⟨by rw [hsp], by first | rfl | exact hdf, hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2,
                                  zext32 hdi ha32, zext32 hsi hb32, hdx, count_val hmIv hax2' hle hmI32,
                                  by rw [← hsaved.2.2.2.2.1]; exact h14, by rw [← hsaved.2.2.2.2.2]; exact h15,
                                  by rw [← hsp]; exact hal, by rw [← hsp]; omega,
                                  by rw [← hsp]; exact harea, hlo, hφn, hφt,
                                  m_rule_true hioT hhb hvb hfc hkb hle (by rw [maj_ind hfc2 hfc3, he1]), hrep, by omega, hla, hlb,
                                  ⟨hsA, htA, heA, hhA, hkA⟩⟩
                              · simp only [FrameCells, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                                rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES3,
                                  ← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1, ← h14, ← h15]
                                xsep hm
                              all_goals decide
                            ·
                              xend
                              refine ret_out W K false x.σ x.x φ5 hsp h40 rfl rfl hsaved hkept
                                ⟨m_rule_false hioT hhb hvb hfc hkb (maj_notind hfc2 hfc3 (notind_of hob3 (by omega) hcr3 (by assumption))), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
                                  Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ hm ?_
                              simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                              rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES3, ← h14, ← h15]
                              xent
                            ·
                              obtain ⟨w, capsF2, rfl⟩ := ind_of hob3 (by omega) hcr3 (by assumption)
                              obtain ⟨-, heta, -⟩ := hcr3.2.2.2.2
                              have he0 : capsF2.eta = false := bitE_eq0 hob3 (by omega) heta (by assumption)
                              xend
                              refine ret_out W K false x.σ x.x φ5 hsp h40 rfl rfl hsaved hkept
                                ⟨m_rule_false hioT hhb hvb hfc hkb (by rw [maj_ind hfc2 hfc3, he0]), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
                                  Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ hm ?_
                              simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                              rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES3, ← h14, ← h15]
                              xent
                      ·
                        xend
                        refine ret_out W K false x.σ x.x φ4 hsp h40 rfl rfl hsaved hkept
                          ⟨m_rule_false hioT hhb hvb hfc hkb (maj_notctor hfc2 (notctor_of hob2 (by omega) hcr2 (by assumption))), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
                            Store.Ext.refl _, by omega, fun _ _ _ => rfl⟩ hm ?_
                        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                        rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES2, ← h14, ← h15]
                        xent
                ·
                  xend
                  refine ret_out W K false x.σ x.x φ3 hsp h40 rfl rfl hsaved hkept
                    ⟨m_notrec hioT hhb hvb hfc hob (by omega) hcr (by assumption), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
                      Store.Ext.refl _, hφ3, fun _ _ _ => rfl⟩ hm ?_
                  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES,
                    ← h14, ← h15]
                  xent
                ·
                  xend
                  refine ret_out W K false x.σ x.x φ3 hsp h40 rfl rfl hsaved hkept
                    ⟨m_gt hioT hhb hvb hfc hkb hob hb8 hcr (by assumption) hax2' (by assumption), rfl, hrep,
                      ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ3, fun _ _ _ => rfl⟩ hm ?_
                  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES,
                    ← h14, ← h15]
                  xent
                ·
                  xend
                  refine ret_out W K false x.σ x.x φ3 hsp h40 rfl rfl hsaved hkept
                    ⟨m_len hioT hhb hvb hfc hkb hob hb8 hcr (by assumption) (by assumption) (by assumption), rfl,
                      hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, hφ3, fun _ _ _ => rfl⟩ hm ?_
                  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B x.x.env = EnvCells x.S x.x.env from rfl, hES,
                    ← h14, ← h15]
                  xent
          ·
            xend
            refine ret_out W K false x.σ x.x x.φ hsp h40 rfl rfl hsaved hkept
              ⟨cert_none hioT (p_notconst hhb hvb (notconst_ofU hdx2' htag2 (by assumption))), rfl, hrep,
                ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
            simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
            rw [← h14, ← h15]
            xent
      all_goals
        xend
        have hio := io_noU hdx1' htag1 (by assumption) (by decide)
        refine ret_out W K false x.σ x.x x.φ hsp h40 rfl rfl hsaved hkept
          ⟨cert_io (by rw [io_ok hha hva, hio]), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
        simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← h14, ← h15]
        xent

end Cuts

/-! ## The contract -/

section Main

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

theorem meets_code {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (hSp : F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hFd : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hK : KnotMeets (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n)
    (hRT : (RecEtaTele.recEtaTeleC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Meets 0 (Kraken.Labels.label! "rec_eta_tele")) :
    (recEtaCertC W K n).Meets 0 (Kraken.Labels.label! "rec_eta_cert") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts W K n x R ra t).runs_label
    (fun
      | .entry => r_entry W K hk n hSp hFd x R ra t
      | .go nn φg => r_go W K hk n hK hRT x R ra t nn φg) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F2.fn.rec_eta_cert := by rfl

end Main

end ConLecheX86.F2.Prove.F7.RecEtaCert

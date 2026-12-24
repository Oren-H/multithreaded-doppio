import ConLecheX86.F2.Prove.F7.WcR3K

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.WhnfCoreH ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLeche

open ConLecheX86.Hand.Model.ProjLazy
open ConLecheX86.Link.Head (whnfCoreLoopWF2 whnfCoreStepWF2 wmProjHF2 wmPm WmFns)

namespace ConLecheX86.F2.Prove.F7.WhnfCore

open ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.WhnfCore
open ConLecheX86.Prove.F7.WhnfCore.R3Aux
open ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH) (L : WcL)

set_option maxHeartbeats 4000000 in
/-- **The walk from `whnf_core__app_sl`** (`spine_len`'s loop inline): the frame built, `rdx` = the current node `c`,
an application node, `rax` = the count `n` of arguments passed, `n + c ≤ cur`; the count and the head of `c` with `n`
give those of `cur`. The odd exit `whnf_core__app_sl_one` counts the last argument; both exits go on at
`whnf_core__app_k` (`app_k`). Every cut it reaches has a measure below `n0`. -/
theorem app_sl {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (f : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K (f + 1)) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) (n0 : Nat) (hn0 : φ * 2 ^ 66 + 2 ^ 65 < n0) (l : Loc) (hφm : φ ≤ mf) (a0 b0 : Handle)
    (hvc : σ.store.viewE? cur = some (.app a0 b0)) (c n : Nat) (s : MachineData)
    (hcom : Com W K (f + 1) f y t σ x φ P (pk t P) (ML W K L f y (mf + 1) P cur) s)
    (hbx : s.regs.rbx.toBitVec.toNat = cur)
    (hdx : s.regs.rdx.toBitVec.toNat = c) (hax : s.regs.rax.toBitVec.toNat = n)
    (hnum : Red.numArgsS σ.store cur 0 = Red.numArgsS σ.store c n)
    (hfn : Red.appFnS σ.store cur = Red.appFnS σ.store c)
    (hcv : ∃ a b, σ.store.viewE? c = some (.app a b)) (hbd : n + c ≤ cur) :
    ExitS (fun a s' => Runs a s' ((cuts W K L (f + 1) y R ra t).Tgt
        ((whnfCoreC (KView.withEnv W) K (f + 1)).Outcome 0 y R ra t) n0))
      (Kraken.Labels.label! "whnf_core__app_sl") s
      (SepProp.Satisfies (KAt (KView.withEnv W) y x φ emp (pk t P) (Fr L.r ra t y.a.d y.a.f l P ∗ R))) := by
  induction c using Nat.strongRecOn generalizing n s with
  | _ c ih =>
  obtain ⟨fc, ac, hv⟩ := hcv
  have hcom0 := hcom
  obtain ⟨-, hB15, -, -, -, -, -, -, -, -, -, h15, -, -, -, -, -, -, -, -, -, -, -, hrep, -, -, hacc, -, -⟩ := hcom0
  have hok := hrep.1
  have hcurL : ConLecheX86.F2.Prove.F7.KeyE σ.store cur := ConLecheX86.F2.Prove.F7.KeyE.of_view hvc (fun _ _ => nofun)
  obtain ⟨-, -, -, -, hc32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hcurL.live
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hu1' : x.img.us.getD (c + 1) 0#32 = BitVec.ofNat 32 fc := hu1
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15, hB15]
  refine exit_runs (fun m0 hm0 => ?_)
  simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm0
  xgoto hk hm0
  refine wpS_subst { s with regs := { s.regs with r15 := UInt64.ofBitVec y.B } } (by rw [← h15']) ?_
  have hr15 : UInt64.ofBitVec y.B = s.regs.r15 := UInt64.toBitVec_inj.mp (by rw [h15'])
  have hdx' : s.regs.rdx.toBitVec.toNat + 1 < x.img.us.length := by omega
  have hBw : RdOK y.B (4 * x.img.us.length) := hacc.1.2.1
  have hB1 : RdOK y.B (4 * x.img.us.length) := hBw
  xstep 2
  have hfv : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = fc := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
  have hb1 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1 <
      x.img.us.length := by omega
  xrun hk stops ["whnf_core__app_sl", "whnf_core__app_k"]
  ·
    have hb : BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) = 5#8 := by
      assumption
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : x.img.us.getD (fc + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext (by omega)
    have hb2 : (BitVec.setWidth 64 (x.img.us.getD
        ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat <
        x.img.us.length := by omega
    xrun hk stops ["whnf_core__app_sl", "whnf_core__app_k"]
    ·
      have hb' : BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) = 5#8 := by
        assumption
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
        (ih f' (Nat.lt_trans hf' hf) (n + 1 + 1) _ ?hc ?hbx ?hdx ?hax ?hnum ?hfn ⟨f'', a'', hvf'⟩ ?hbd)
      case hc => exact com_walk W K hcom rfl rfl rfl rfl hr15 rfl
      case hbx => exact hbx
      case hdx => exact hf'v
      case hax =>
        show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
      case hnum => rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf']
      case hfn => rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
      case hbd => omega
      case hmem => first | exact hm | (simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢; first | exact hm | xsep hm)
    ·
      have hb' : (BitVec.setWidth 8 (x.img.us.getD (BitVec.setWidth 64 (x.img.us.getD
          ((BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1)
            0#32)).toNat 0#32) == 5#8) = false := by
        assumption
      rw [hf'v] at hb'
      have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
        (app_k W K L hk H f hbelow y R ra t σ x φ mf P cur hd n0 hn0 l _ ?hc ?hbx hφm a0 b0 hvc (n + 1 + 1) f'
          ?hnk ?hfh ?hrax ?hrdx)
      case hc => exact com_walk W K hcom rfl rfl rfl rfl hr15 rfl
      case hbx => exact hbx
      case hnk =>
        rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf',
          ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna]
      case hfh =>
        rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf',
          ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna]
      case hrax =>
        show (s.regs.rax.toBitVec + 2#64).toNat = n + 1 + 1
        rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
        omega
      case hrdx => exact hf'v
      case hmem => first | exact hm | (simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢; first | exact hm | xsep hm)
  ·
    have hb : (BitVec.setWidth 8 (x.img.us.getD
        (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat 0#32) == 5#8) =
        false := by
      assumption
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
      (app_k W K L hk H f hbelow y R ra t σ x φ mf P cur hd n0 hn0 l _ ?hc ?hbx hφm a0 b0 hvc (n + 1) fc
        ?hnk ?hfh ?hrax ?hrdx)
    case hc => exact com_walk W K hcom rfl rfl rfl rfl hr15 rfl
    case hbx => exact hbx
    case hnk => rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna]
    case hfh => rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]
    case hrax =>
      show (s.regs.rax.toBitVec + 1#64).toNat = n + 1
      rw [BitVec.toNat_add, hax, BitVec.toNat_ofNat]
      omega
    case hrdx => exact hfv
    case hmem => first | exact hm | (simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢; first | exact hm | xsep hm)

set_option maxHeartbeats 4000000 in
/-- The application arm: `spine_len`'s loop inline (`whnf_core__app`, then `app_sl` from `whnf_core__app_sl`), then
`app_k`: a stuck head: `env_find`, the tests, buffer A, the fill loop, `iota_rec`, `mk_app_n`; else `whnf_core__ns`. -/
theorem r_app {k : Nat} (hk : XInfixAt code k) {N : Needs} (H : Hyp W K L N) (n : Nat)
    (hbelow : KnotBelow (KView.withEnv W) K n) (y : KArgs (KView.withEnv W) HFD) (R : SepProp) (ra : Int64)
    (t : MachineData) (σ : RState) (x : KImg (KView.withEnv W)) (φ mf : Nat) (P : List Handle) (cur : Handle)
    (hd : y.a.d < 2 ^ 64) :
    Reg W K L n y R ra t (.app σ x φ mf P cur) := by
  xenterR3 hk
  obtain ⟨f, hcom, hbx, hφm, a0, b0, hvc⟩ := hpre
  have hcom0 := hcom
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl, -, -, -, -, hrep, -, -, -, -, -⟩ := hcom0
  have hok := hrep.1
  have hcur : ConLecheX86.F2.Prove.F7.KeyE σ.store cur := ConLecheX86.F2.Prove.F7.KeyE.of_view hvc (fun _ _ => nofun)
  obtain ⟨-, -, -, -, hc32⟩ := ConLecheX86.F2.Prove.F7.Whnf.live_facts hok hcur.live
  xrun hk stops ["whnf_core__app_sl"]
  refine ConLecheX86.Prove.F7.WhnfCore.R4.exitS_conseq (fun m hm => ?hmem)
    (app_sl W K L hk H f hbelow y R ra t σ x φ mf P cur hd _ ?hn0 l hφm a0 b0 hvc cur 0 _ ?hc ?hbx ?hdx ?hax rfl rfl
      ⟨a0, b0, hvc⟩ (by omega))
  case hc => exact com_walk W K hcom rfl rfl rfl rfl rfl rfl
  case hbx => exact hbx
  case hn0 => simp only [fuelOf, rank]; omega
  case hdx =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = cur
    simp only [BitVec.toNat_setWidth, hbx]; omega
  case hax => simp
  case hmem =>
    simp only [KAt, KCells, StoreCells2, Fr, LocCells] at hm ⊢
    xsep hm

end ConLecheX86.F2.Prove.F7.WhnfCore

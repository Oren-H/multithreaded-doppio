import ConLecheX86.F2.Prove.F7.ReduceProj
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.Hand.Prove.Env.FindInline

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F7.ReduceProj
open_if_ns ConLecheX86.Prove

section Region

variable (W : KView) [XHost] (K : EnvV → Nat → Bool → KnotH)

/-- Name `rax` by its value. -/
theorem wpS_rax {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {M : DataMem → Prop} {a : BitVec 64} (ha : s.regs.rax.toBitVec = a)
    (h : wpS rest Q E { s with regs := { s.regs with rax := UInt64.ofBitVec a } } M) : wpS rest Q E s M := by
  have e : { s with regs := { s.regs with rax := UInt64.ofBitVec a } } = s := by
    rw [← ha, UInt64.ofBitVec_toBitVec]
  rw [e] at h; exact h

theorem kind5 {w0 : BitVec 64} {k : Nat} (hk0 : w0.toNat % 256 = k) (h : BitVec.setWidth 8 w0 = 5#8) : k = 5 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  lia

theorem kind_not5 {w0 : BitVec 64} {k : Nat} (hk0 : w0.toNat % 256 = k)
    (h : (BitVec.setWidth 8 w0 == 5#8) = false) : k ≠ 5 := by
  intro hk
  have e : BitVec.setWidth 8 w0 = 5#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia
  rw [e] at h; simp at h

/-! ## The step loop's body and the take -/

set_option maxHeartbeats 8000000 in
/-- The step loop's body: one step towards the spine's head; back to the body while steps are left, else into the
take. -/
theorem r_step {k : Nat} (hk : XInfixAt code k)
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W)
    (h kk us nus : Nat) (args : List Handle) (cur s0 : Nat) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.step g h kk us nus args cur s0) := by
  xenter hk
  obtain ⟨hb, hr1, hhd, hax, hcx, hdx, hsi, hacc0, hbnd, hs1⟩ := hpre
  have hb0 := hb
  have hr10 := hr1
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep, hgeo, hext, hφ1, hext_pk,
    hp, hle', hfp, hi, hw0, hw1, hw2, hp2⟩ := hb
  have hok := hrep.1
  have hwf := hok.wf
  have hacc1 := hacc.of_geom hgeo
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  have hm0 : g.tb.numParams + x.a.i + s0 < args.length := by lia
  have hacc0' : Red.appArgsAccS g.σ1.store cur [] = some (args.take (g.tb.numParams + x.a.i + s0 + 1)) := by
    rw [show g.tb.numParams + x.a.i + s0 + 1 = g.tb.numParams + x.a.i + 1 + s0 by lia]; exact hacc0
  obtain ⟨fh, hvc, hfc, hfa⟩ := step_take hm0 hacc0'
  have hlc : LiveE g.σ1.store cur := by unfold LiveE; rw [hvc]; rfl
  have hcur32 := hlc.lt32 hwf
  obtain ⟨-, hfl, -, hl2, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvc
  obtain ⟨hfcur, hacur, hlf, hla⟩ := app_kids2 hwf hvc
  have hdx' : s.regs.rdx.toBitVec.toNat + 3 ≤ g.x1.img.us.length := by lia
  have hpk : g.x1.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 fh ∧
      g.x1.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 args[g.tb.numParams + x.a.i + s0] := hfl
  simp only [BodyMem, KCells, StoreCells2]
  rw [← h15]
  have hf32 : fh < 2 ^ 32 := Nat.lt_trans hfcur hcur32
  obtain ⟨s1, rfl⟩ : ∃ s1, s0 = s1 + 1 := ⟨s0 - 1, by lia⟩
  have hretS : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (t := t) (harea.guard (slack := 0) (by have := harea.1; lia)) (by decide)
  xrun hk
  ·
    rename_i hrz
    have hs1' : s1 ≠ 0 := by
      intro h0
      subst h0
      have : s.regs.rax.toBitVec = 1#64 := BitVec.eq_of_toNat_eq (by rw [hsi]; rfl)
      rw [this] at hrz
      exact absurd hrz (by decide)
    xcut (.step g h kk us nus args fh s1)
    · refine ⟨hb0, hr10, hhd, hax, hcx, ?_, ?_, ?_, by lia, by lia⟩
      · show (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = fh
        rw [hdx]
        exact unit_val hpk.1 hf32
      · show (s.regs.rax.toBitVec - 1#64).toNat = s1
        rw [BitVec.toNat_sub, hsi]; simp only [BitVec.toNat_ofNat]; lia
      · rw [hfa]; congr 2; lia
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia
  ·
    rename_i hrz
    have hs0 : s1 = 0 := by
      have := congrArg BitVec.toNat hrz
      rw [hsi] at this
      simp at this
      lia
    subst hs0
    xcut (.take g h kk us nus args fh)
    · refine ⟨hb0, hr10, hhd, hax, hcx, ?_, ?_, by lia⟩
      · show (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = fh
        rw [hdx]
        exact unit_val hpk.1 hf32
      · rw [hfa]
    · simp only [BodyMem, KCells, StoreCells2]
      rw [← h15]
      xsep hm

set_option maxHeartbeats 8000000 in
/-- The take: the field's argument, the constructor's name word; a word not 0 is the constructor's CREC in ENV
(`reduce_proj__ef_a_k` at once), a word 0 the call of `env_find` (on to `reduce_proj__ef_a_k` when found, the
`none` return when not). -/
theorem r_take {k : Nat} (hk : XInfixAt code k)
    (hf : F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W)
    (h kk us nus : Nat) (args : List Handle) (cur : Nat) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.take g h kk us nus args cur) := by
  xenter hk
  obtain ⟨hb, hr1, hhd, hax, hcx, hdx, hacc0, hbnd⟩ := hpre
  have hb0 := hb
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep, hgeo, hext, hφ1, hext_pk,
    hp, hle', hfp, hi, hw0, hw1, hw2, hp2⟩ := hb
  have hok := hrep.1
  have hwf := hok.wf
  have hacc1 := hacc.of_geom hgeo
  have hRd : RdOK s.regs.r15.toBitVec (4 * g.x1.img.us.length) := by
    rw [h15]; exact hacc1.1.2.1
  have hm0 : g.tb.numParams + x.a.i < args.length := by lia
  obtain ⟨fh, hvc, hfc, hfa⟩ := step_take hm0 hacc0
  have hlc : LiveE g.σ1.store cur := by unfold LiveE; rw [hvc]; rfl
  have hcur32 := hlc.lt32 hwf
  obtain ⟨-, hfl, -, hl2, -⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvc
  obtain ⟨hfcur, hacur, hlf, hla⟩ := app_kids2 hwf hvc
  have hdx' : s.regs.rdx.toBitVec.toNat + 3 ≤ g.x1.img.us.length := by lia
  have hpk : g.x1.img.us.getD (cur + 1) 0 = BitVec.ofNat 32 fh ∧
      g.x1.img.us.getD (cur + 2) 0 = BitVec.ofNat 32 args[g.tb.numParams + x.a.i] := hfl
  obtain ⟨l, -, -, -, -, hkk32, vn, hvn⟩ := const_ls hok hhd.2.1
  have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat = kk := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hcx, Nat.mod_eq_of_lt hkk32,
      Nat.mod_eq_of_lt (Nat.lt_trans hkk32 (by decide))]
  have hkw := ConLecheX86.F2.Prove.Env.name_word_lt hok hvn
  have hdi' : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat + 5 < g.x1.img.us.length := by
    rw [hrdi]; exact hkw
  have hR2 : ∀ B : BitVec 64, (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S B g.x1.env =
      EnvCells x.S g.x1.env := fun _ => rfl
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc1.1.1
  have hRS : RdOK s.regs.r14.toBitVec 4096 := RdOK.of_wr hwS
  simp only [BodyMem, KCells, StoreCells2, hR2, EnvCells]
  rw [← h14, ← h15]
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  have hspN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat := by rw [hsp]
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
  have ha32 : args[g.tb.numParams + x.a.i] < 2 ^ 32 := Nat.lt_trans hacur hcur32
  obtain ⟨hfrR, hfrW⟩ : StackAt 24 t.regs.rsp.toBitVec := harea.guard (by lia)
  rw [← hsp] at hfrR hfrW
  have hget : args[g.tb.numParams + x.a.i]? = some args[g.tb.numParams + x.a.i] :=
    List.getElem?_eq_getElem _
  have hr12 : (BitVec.setWidth 64 (g.x1.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat =
      args[g.tb.numParams + x.a.i] := by
    rw [hdx]
    exact unit_val hpk.2 ha32
  rw [memRegion_split_below (n := 24) h24]
  have hretS : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (t := t) (harea.guard (slack := 0) (by have := harea.1; lia)) (by decide)
  xrun hk
  ·
    have hnz : (g.x1.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)).toNat + 4) 0#32 ==
        0#32) = false := by assumption
    rw [hrdi] at hnz
    obtain ⟨c, hfc, hca⟩ := ConLecheX86.Hand.Prove.Env.FindInline.crecAt hrep.2.2.1.1 hvn rfl hnz
    xcut (.efk g h kk us nus args args[g.tb.numParams + x.a.i] g.φ1)
    · refine ⟨hb0, hhd, hget, hla, Nat.le_refl _, hr12, hax, c, hfc, ?_⟩
      first
      | (rw [hrdi]; exact hca)
      | exact hca
      | (simp only [hrdi]; exact hca)
    · simp only [BodyMem, KCells, StoreCells2, hR2, EnvCells]
      rw [← h14, ← h15, memRegion_split_below (n := 24) h24]
      xsep hm
    all_goals (show @LT.lt Nat _ (2 ^ 38) (2 ^ 39); decide)
  ·
    have hr24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    have hal0 : (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0 := by lia
    have h32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) h32
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    have hφ1' : g.φ1 < 2 ^ 64 := by unfold fuelTop at hφt; lia
    refine ConLecheX86.F2.Prove.F7.wpS_callEnvFind W (by xtgt) hf (re (ConLecheX86.F2.Prove.F7.KView.withEnv W) x g.x1 g.σ1 g.φ1 ()) g.x1 g.σ1 g.φ1 emp kk
      (F := ?F)
      ?hmem h14 h15 ?hrdi ⟨vn, hvn⟩ hrep hφ1' hacc1 harea' (show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat by lia) hal0 hdf ?hret ?hend
    case hmem =>
      simp only [KAt, KCells, StoreCells2, re, hR2, EnvCells]
      rw [← h14, ← h15, hr24]
      xent
    case hrdi => exact hrdi
    case hend =>
      intro ra' a' s' hg hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg h14' h15' hkept
        (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
    case hret =>
      intro s2 φ' hφ' hans h2di h29 h210 h211
      obtain ⟨hfp', hc⟩ : x.fe.findProjV g.σ1.store x.a.sn x.a.i = some (g.tb.entryH x.a.i) ∧
          (kk = (g.tb.entryH x.a.i).ctor ∧ x.a.i < (g.tb.entryH x.a.i).numFields ∧
            args.length = (g.tb.entryH x.a.i).numParams + (g.tb.entryH x.a.i).numFields ∧
            nus = (g.tb.entryH x.a.i).levelParams.length) :=
        ⟨hfp, hhd.2.2.2.2.1, hi, hhd.2.2.2.2.2.1, hhd.2.2.2.2.2.2.1⟩
      cases hfc : x.fe.findV g.σ1.store kk with
      | none =>
        simp only [FindAns, re, hfc] at hans
        have h0 : (afterCall _ s2).regs.rax.toBitVec = 0#64 := hans.1
        refine wpS_rax h0 ?_
        simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, re]
        rw [← h14, ← h15]
        xrun hk
        xend
        have hcert : projCertH x.fe kk args g.σ1 = .ok (false, g.σ1) :=
          cert_other (fun cvF2 a b c h => by rw [hfc] at h; cases h)
        refine ret_out W K none g.σ1 g.x1 φ' hsp (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) rfl hbp hkept
          ⟨run_take hp hfp' hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2.1 hc hget hcert, rfl, hrep, hgeo, hext,
            Nat.le_trans hφ' hφ1, hext_pk⟩ hm ?_
        simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
        rw [← h14, ← h15]
        have hb24 : (s.regs.rsp.toBitVec - 24#64).toNat + 24 < 2 ^ 64 := by lia
        have hlo24 : x.lo.toNat ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by lia
        rw [area_split3r hlo24 hb24]
        first | xent | (rw [hr24]; xent)
      | some c =>
        simp only [FindAns, re, hfc] at hans
        have hne := F2.Prove.Env.CRecAt.rax_ne_zero hrep.2.2.1.1 hans
        simp only [KAt, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2, re]
        rw [← h14, ← h15]
        xrun hk
        xcut (.efk g h kk us nus args args[g.tb.numParams + x.a.i] φ')
        · exact ⟨⟨(by rw [← hsp]; try ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), rfl, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc,
            harea, hrep, hgeo, hext, hφ1, hext_pk, hp, hle', hfp, hi, hw0, hw1, hw2, hp2⟩, hhd, hget, hla, hφ', hr12, hax,
            c, hfc, hans⟩
        · simp only [BodyMem, KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
          rw [← h14, ← h15]
          have hb24 : (s.regs.rsp.toBitVec - 24#64).toNat + 24 < 2 ^ 64 := by lia
          have hlo24 : x.lo.toNat ≤ (s.regs.rsp.toBitVec - 24#64).toNat := by lia
          rw [area_split3r hlo24 hb24]
          first
          | (refine Satisfies.mono ?_ hm; xent)
          | (rw [hr24]; refine Satisfies.mono ?_ hm; xent)
          | xsep hm
          | (rw [hr24]; xsep hm)
        all_goals (show @LT.lt Nat _ (2 ^ 38) (2 ^ 39); decide)

set_option maxHeartbeats 8000000 in
/-- The constructor's CREC found (`reduce_proj__ef_a_k`): its kind; a constructor goes on to the peel loop's body
(the argument list is not empty, so the loop's first test is not taken), anything else returns `none`. -/
theorem r_efk {k : Nat} (hk : XInfixAt code k) (n : Nat)
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) RPArgs) (R : SepProp) (ra : Int64) (t : MachineData) (g : G W)
    (h kk us nus : Nat) (args : List Handle) (a φ2 : Nat) :
    (cuts W K n x R ra t).Region ((ConLecheX86.F2.Prove.F7.rpC (ConLecheX86.F2.Prove.F7.KView.withEnv W) K n).Outcome 0 x R ra t)
      (.efk g h kk us nus args a φ2) := by
  xenter hk
  obtain ⟨hb, hhd, hget, hla, hφ2, h12a, h13a, c, hfc, hans⟩ := hpre
  have hb0 := hb
  obtain ⟨hsp, hdf, hkept, hbp, h14', h15', h14, h15, hal, hlim, hφn, hφt, hlo, hacc, harea, hrep, hgeo, hext, hφ1, hext_pk,
    hp, hle', hfp, hi, hw0, hw1, hw2, hp2⟩ := hb
  have hok := hrep.1
  have hwf := hok.wf
  have hacc1 := hacc.of_geom hgeo
  have hsl : cStackSlack = 331776 := rfl
  have htr := t.regs.rsp.toBitVec.isLt
  have hsr := s.regs.rsp.toBitVec.isLt
  have hm0 : g.tb.numParams + x.a.i < args.length := by
    have := hhd.2.2.2.2.2.1
    lia
  have h13ne : s.regs.r10.toBitVec ≠ 0#64 := by
    intro h0
    have h1 : args.length = 0 := by rw [← h13a, h0]; rfl
    lia
  obtain ⟨hfp', hc⟩ : x.fe.findProjV g.σ1.store x.a.sn x.a.i = some (g.tb.entryH x.a.i) ∧
      (kk = (g.tb.entryH x.a.i).ctor ∧ x.a.i < (g.tb.entryH x.a.i).numFields ∧
        args.length = (g.tb.entryH x.a.i).numParams + (g.tb.entryH x.a.i).numFields ∧
        nus = (g.tb.entryH x.a.i).levelParams.length) :=
    ⟨hfp, hhd.2.2.2.2.1, hi, hhd.2.2.2.2.2.1, hhd.2.2.2.2.2.2.1⟩
  have heA : EnvAcc g.x1.env := hacc1.2.2.1
  obtain ⟨w0, w2, Rest, hES, hk0, hty, hr0, hr2⟩ := crec_cells x.S hrep.2.2.1.1 heA hans
  simp only [BodyMem, KCells, StoreCells2]
  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B g.x1.env = EnvCells x.S g.x1.env from rfl, hES,
    ← h15]
  have hretS : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hsp]; exact StackOK.ret (t := t) (harea.guard (slack := 0) (by have := harea.1; lia)) (by decide)
  xrun hk
  ·
    obtain ⟨cvF2, np, nf, ind, rfl⟩ :=
      ConLecheX86.Prove.Env.ckOf_eq_ctor.1 (kind5 hk0 ‹BitVec.setWidth 8 w0 = 5#8›)
    have hlt : LiveE g.σ1.store cvF2.type :=
      hrep.2.2.1.types.live hfc
    xcut (.peel g h kk us nus args a cvF2 np nf ind φ2 cvF2.type args.length)
    · refine ⟨hb0, hhd, hget, hla, hfc, hφ2, h12a, h13a, ?_, rfl, hlt, by lia⟩
      show (BitVec.setWidth 64 (BitVec.setWidth 32 w2)).toNat = cvF2.type
      have hty' : ConLecheX86.Prove.Store.fld w2 0 32 = cvF2.type := hty
      rw [← hty']
      simp only [BitVec.toNat_setWidth, ConLecheX86.Prove.Store.fld]
      lia
    · simp only [BodyMem, KCells, StoreCells2]
      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B g.x1.env = EnvCells x.S g.x1.env from rfl, hES,
        ← h15]
      xsep hm
    · have := hhd.2.2.2.2.2.2.2.1
      lia
  ·
    have hnc := kind_not5 hk0 ‹(BitVec.setWidth 8 w0 == 5#8) = false›
    xend
    have hcert : projCertH x.fe kk args g.σ1 = .ok (false, g.σ1) :=
      cert_other (fun cvF2 a b c' h => by
        rw [hfc] at h; cases h; exact hnc rfl)
    refine ret_out W K none g.σ1 g.x1 φ2 hsp rfl hdf hbp
      hkept ⟨run_take hp hfp' hhd.1 hhd.2.1 hhd.2.2.1 hhd.2.2.2.1 hc hget hcert, rfl, hrep, hgeo, hext,
        Nat.le_trans hφ2 hφ1, hext_pk⟩ hm ?_
    simp only [KCells, KnotWords, LimitCell, ConLecheX86.Prove.F7.FuelCell, TowerCell, StoreCells2]
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells x.S x.B g.x1.env = EnvCells x.S g.x1.env from rfl, hES,
      ← h14, ← h15]
    xent

end Region

end ConLecheX86.F2.Prove.F7.ReduceProj

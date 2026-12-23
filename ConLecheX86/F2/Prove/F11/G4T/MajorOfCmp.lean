import ConLecheX86.F2.Prove.F11.G4T.MajorOfFind
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code code_eq_text)

/-- The spine's arguments lie below any bound the head and the accumulator lie below. -/
theorem appArgsAccS_lt {st : Store} (hwf : st.WF2) {B : Nat} : ∀ (N : Nat) {h : Handle} {acc r : List Handle},
    h < N → h < B → (∀ x ∈ acc, x < B) → Red.appArgsAccS st h acc = some r → ∀ x ∈ r, x < B
  | 0, _, _, _, hh, _, _, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, acc, r, hh, hB, hacc, hr => by
    cases hv : st.viewE? h with
    | none => rw [Red.appArgsAccS, hv] at hr; cases hr
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        have hkd := F5.Spine.app_kids hwf.toWF hv
        rw [F5.Spine.appArgsAccS_app hv hkd.1] at hr
        have h1 : f < N := by simp only [Handle] at *; omega
        have h2 : f < B := by simp only [Handle] at *; omega
        refine appArgsAccS_lt hwf N h1 h2 ?_ hr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [Handle] at *; omega
        · exact hacc x hx
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [F5.Spine.appArgsAccS_other hv hna] at hr
        cases hr; exact hacc

/-- A compared parameter: the u32 of the spine argument is the `fvs` entry's. -/
theorem arg_eq_of {args fvs : List Handle} {vs : List (BitVec 32)} {i : Nat} (hi : i < args.length)
    (h32 : ∀ x ∈ args, x < 2 ^ 32) (hvs : vs.map BitVec.toNat = fvs)
    (heq : (args.map (BitVec.ofNat 32)).getD i 0#32 = vs.getD i 0#32) : args.getD i 0 = fvs.getD i 0 := by
  subst hvs
  have hm : args[i] ∈ args := List.getElem_mem hi
  have h1 : (args.map (BitVec.ofNat 32)).getD i 0#32 = BitVec.ofNat 32 (args.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some]
  have h2 : (vs.map BitVec.toNat).getD i 0 = (vs.getD i 0#32).toNat := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases vs[i]? <;> rfl
  have h3 : args.getD i 0 = args[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [h2, ← heq, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [h3]; exact h32 _ hm)]

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

set_option maxHeartbeats 8000000 in
theorem r_cmp {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : 112 ≤ nd) (a : IArgs T Args) (R : SepProp)
    (ra : Int64) (t : MachineData) (g : Sp) (j : Nat) (vs : List (BitVec 32)) :
    (cuts T L nd a R ra t).Region ((majorOfC T L nd).Outcome 0 a R ra t) (.cmp g j vs) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbx, hbp, h12, h13, hcx, hdx, hsi, hr8,
    hr9, hr10, hr11, hpre11, hfi, hus, hnpa, hsp_ok, hI32, hroom, htop, hvs, hvr⟩ := hpre
  obtain ⟨⟨-, -, ⟨-, -, -, -, -, -, hshp, hmsn, hmsi, hmsc, hnp, hpf, hpl, hrs, hlive, hmroom⟩, hrep, -, -, hneed, -⟩, hxa⟩ :=
    id hargs
  obtain ⟨hka, hra, ⟨hrh, hrm⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by rw [← hs0]; exact hneed
  have harea' : StackArea a.lo t.regs.rsp.toBitVec := by rw [← hs0]; exact harea
  obtain ⟨hsr, hsw⟩ := harea'.guard (slack := 104) (by omega)
  have e104 : t.regs.rsp.toBitVec - BitVec.ofNat 64 104 = s.regs.rsp.toBitVec := by
    rw [hsp]; exact BitVec.add_sub_cancel _ _
  rw [e104] at hsr hsw
  have hwf : a.σ.store.WF := hrep.1.wf
  have hvl : vs.length = a.a.fvs.length := by rw [← hvs, List.length_map]
  have hm32 : a.a.mty < 4294967296 := hlive.lt32 hwf
  have hal' : g.args.length < 2 ^ 32 := by
    have := numArgsS_le hrep.1.wf2 (a.a.mty + 1) (Nat.lt_succ_self _) hsp_ok.1
    simp only [Handle] at *; omega
  have hargs32 : ∀ x ∈ g.args, x < 2 ^ 32 :=
    appArgsAccS_lt hrep.1.wf2 (a.a.mty + 1) (Nat.lt_succ_self _) hm32 (by simp) hsp_ok.2.2.1
  have hle2 : (topA a.rt g.args.length).toNat ≤ a.rl.toNat := hroom.le2
  have hwr : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
  have hr8le := round8_le (4 * g.args.length)
  have hrt64 : (a.rt + 64#64).toNat = a.rt.toNat + 64 := by
    have := (topA a.rt g.args.length).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hrdA : RdOK (a.rt + 64#64) (4 * g.args.length) := by
    refine RdOK.within (RdOK.of_wr hwr) ?_
    rw [bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  by_cases hlt : s.regs.r11.toBitVec.toNat < a.a.p.nP
  ·
    have hia : s.regs.r11.toBitVec.toNat < (g.args.map (BitVec.ofNat 32)).length := by
      rw [List.length_map]; omega
    have hiv : s.regs.r11.toBitVec.toNat < vs.length := by omega
    have hr10' : RdOK s.regs.r10.toBitVec (4 * vs.length) := by rw [hr10]; exact hvr
    have hnP32 : a.a.p.nP < 2 ^ 32 := by
      have := hshp.2.2.1
      simp only [ShNP, hi32] at this
      rw [← this]; exact BitVec.isLt _
    have hm4 : (s.regs.r11.toBitVec * 4#64).toNat = 4 * s.regs.r11.toBitVec.toNat := by
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hia' : s.regs.r11.toBitVec.toNat < g.args.length := by omega
    have hrdA' : RdOK s.regs.r12.toBitVec (4 * (g.args.map (BitVec.ofNat 32)).length) := by
      rw [h12, List.length_map]; exact hrdA
    simp only [CmpMem, IbList]
    rw [← h12, ← hr10, ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r11.toBitVec vs hiv]
    have hr111 : (s.regs.r11.toBitVec + 1#64).toNat = s.regs.r11.toBitVec.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    xrun hk
    ·
      have heq : s.regs.r11.toBitVec = s.regs.r9.toBitVec := by assumption
      exfalso
      have := congrArg BitVec.toNat heq
      omega
    ·
      xend
      exact majorOf_out_end T L ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 hdf hkept (any_rest (by xent) hm)
    ·
      have heq : (List.map (BitVec.ofNat 32) g.args).getD s.regs.r11.toBitVec.toNat 0#32 =
          vs.getD s.regs.r11.toBitVec.toNat 0#32 := by assumption
      xcut (.cmp g j vs)
      · refine ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hbx, hbp, h12, h13, hcx, hdx, hsi,
          hr8, hr9, hr10, ?_, ?_, hfi, hus, hnpa, hsp_ok, hI32, hroom, htop, hvs, hvr⟩
        · show (s.regs.r11.toBitVec + 1#64).toNat ≤ a.a.p.nP
          rw [hr111]; omega
        · intro i hi
          change i < (s.regs.r11.toBitVec + 1#64).toNat at hi
          rw [hr111] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi2 | rfl
          · exact hpre11 i hi2
          · exact arg_eq_of hia' hargs32 hvs heq
      · simp only [CmpMem, IbList]
        rw [← h12, ← hr10, ConLecheX86.Prove.F9.words32RO_splitB _ s.regs.r11.toBitVec vs hiv]
        xsep hm
      · show 2 ^ 66 + (a.a.p.nP - (s.regs.r11.toBitVec + 1#64).toNat) < 2 ^ 66 + (a.a.p.nP - s.regs.r11.toBitVec.toNat)
        rw [hr111]; omega
  ·
    have hr11e : s.regs.r11.toBitVec.toNat = a.a.p.nP := by omega
    xrun hk
    · xcut (.memok g j vs)
      · exact ⟨⟨hsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ⟨hbx, hbp, h12, h13, hcx, hdx, hsi,
          hr8, hr9, hr10, hr11, hpre11, hfi, hus, hnpa, hsp_ok, hI32, hroom, htop, hvs, hvr⟩, hr11e⟩
      · exact hm
      · show 0 < 2 ^ 66 + (a.a.p.nP - s.regs.r11.toBitVec.toNat)
        omega
    ·
      have hne : (s.regs.r11.toBitVec == s.regs.r9.toBitVec) = false := by assumption
      exfalso
      simp only [beq_eq_false_iff_ne, ne_eq] at hne
      exact hne (BitVec.eq_of_toNat_eq (hr11e.trans hr9.symm))

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf

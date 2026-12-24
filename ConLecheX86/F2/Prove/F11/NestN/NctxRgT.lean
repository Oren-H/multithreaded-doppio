import ConLecheX86.F2.Prove.F11.NestN.NctxPre
import ConLecheX86.F2.Prove.F11.NestN.NctxSpan131
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestN.NctxJoin
import ConLecheX86.F2.Prove.F11.NestN.NctxLemmas
import ConLecheX86.F2.Prove.F11.NestN.NctxModel
import ConLecheX86.F2.Prove.F11.NestN.NctxRegion
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.NestN.NctxCloseOut258
import ConLecheX86.F2.Prove.F11.NestN.NctxClose258
import ConLecheX86.F2.Prove.F11.NestN.NctxRes158
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.Exit (GiveUp GiveUpAt)
open ConLecheX86.Prove.F9 (pointsToWords32RO)

namespace ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestN ConLecheX86.Prove.F11.NestN.Nctx

open ConLecheX86.Prove.F11.Nest (NctxFix NsRO NsCells NsAcc)
open ConLecheX86.Prove.F11.G2 (ShapeIn ShapeLive ShapeHdr MsIn AlA FlA shMembers shCtors)
open ConLecheX86.F2.Prove.F11.G2 (allocIC flagsAtG)
open ConLecheX86.Prove.F11.Leaf (LiveL LiveNm LiveLs PLvA)
open ConLecheX86.F2.Prove.F11.Leaf (paramLevelsG)
open ConLecheX86.F2.Prove.F11.NestN.NctxCode (code b0 b1 b2)

variable [XHost]

set_option maxRecDepth 20000

local syntax "xdropRW " term : tactic
macro_rules
  | `(tactic| xdropRW $h) => `(tactic|
      (iterate 64 (first
        | done
        | with_reducible exact ConLecheX86.Prove.F7.any_frame $h
        | apply ConLecheX86.Prove.F7.any_absorb)); done)

local syntax "xdropBW " term : tactic
macro_rules
  | `(tactic| xdropBW $h) => `(tactic|
      (iterate 64 (first
        | done
        | exact ConLecheX86.Prove.F7.any_frame $h
        | apply ConLecheX86.Prove.F7.any_absorb)); done)

local syntax "xdropW " term : tactic
macro_rules
  | `(tactic| xdropW $h) => `(tactic| first | xdropRW $h | xdropBW $h)

local syntax "xdropF " ident : tactic
macro_rules
  | `(tactic| xdropF $h) => `(tactic|
      ((repeat (first | (with_reducible exact $h:ident) | replace $h:ident := ConLecheX86.Prove.F7.any_absorb $h:ident)); done))

theorem fill_record {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {u : MachineData}
    {P G F : SepProp} {C B : BitVec 64} {cw hdr lw : List (BitVec 64)}
    (hC : u.regs.rbp.toBitVec = C) (hB : u.regs.rbx.toBitVec = B)
    (h : P ⊢ (C ↦₆₄* cw) ∗ G) (hG : G ⊢ (B ↦₆₄ᵣ* hdr) ∗ (hdr.getD 4 0#64 ↦₆₄ᵣ* lw) ∗ F)
    (hG' : (B ↦₆₄ᵣ* hdr) ∗ (hdr.getD 4 0#64 ↦₆₄ᵣ* lw) ∗ F ⊢ G)
    (hcw : cw.length = 16) (hhdr : hdr.length = 9) (hlw : 1 ≤ lw.length)
    (hw : WrOK C 128) (hr : RdOK B 72) (hrl : RdOK (hdr.getD 4 0#64) 4)
    (k : ∀ (af : Bool) (c1 c2 c3 c4 : List (BitVec 64)),
      c1 = cw.set 8 (BitVec.setWidth 64 (BitVec.setWidth 32 u.regs.rdx.toBitVec >>> 1 &&& 1#32)) →
      c2 = c1.set 0 (putW (c1.getD 0 0#64) 0 .W32 (BitVec.setWidth 32 u.regs.r12.toBitVec)) →
      c3 = (((c1.set 0 (putW (c2.getD 0 0#64) 4 .W32 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32)))).set 2
        (hdr.getD 4 0#64)).set 3 (BitVec.setWidth 64 (BitVec.setWidth 32 (lw.getD 0 0#64 >>> 0)))) →
      c4 = c3.set 7 (putW (c3.getD 7 0#64) 0 .W32 (BitVec.setWidth 32 (hdr.getD 2 0#64 >>> 32))) →
      wpS rest Q E { u with
          regs := { u.regs with
            rax := .ofBitVec 0#64
            rdx := .ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 u.regs.rdx.toBitVec >>> 1 &&& 1#32)) }
          status := Flags.logic (0#32) af }
        (Satisfies ((C ↦₆₄* ((((((c4.set 9 0#64).set 10 0#64).set 11 0#64).set 12 0#64).set 13 0#64).set 14 0#64).set 15
          0#64) ∗ G))) :
    wpS (⸨prog|
      shrl %edx
      andl $1, %edx
      movq %rdx, 64(%rbp)
      movl %r12d, 0(%rbp)
      movl 12(%rbx), %eax
      movl %eax, 4(%rbp)
      movq 32(%rbx), %rax
      movq %rax, 16(%rbp)
      movl 0(%rax), %eax
      movq %rax, 24(%rbp)
      movl 20(%rbx), %eax
      movl %eax, 56(%rbp)
      xorl %eax, %eax
      movq %rax, 72(%rbp)
      movq %rax, 80(%rbp)
      movq %rax, 88(%rbp)
      movq %rax, 96(%rbp)
      movq %rax, 104(%rbp)
      movq %rax, 112(%rbp)
      movq %rax, 120(%rbp)⸩ ++ rest) Q E u (Satisfies P) := by
  subst hC hB
  refine wpS_conseq (fun _ hm => Satisfies.mono (sepConj_mono_right hG) (Satisfies.mono h hm)) ?_
  simp only [List.cons_append, List.nil_append]
  xstep 20
  exact wpS_conseq (fun _ hm => Satisfies.mono (sepConj_mono_right hG') hm) (k _ _ _ _ _ rfl rfl rfl rfl)

section Regions

variable (T : TierI)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
theorem r_listed {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop)
    (n0 n1 n2 n3 n4 : Nat) (hn2 : n2 + 64 ≤ cStackSlack) (hn3 : n3 + 64 ≤ cStackSlack)
    (hop : (openPisIC T n1).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpl : (paramLevelsG T n2).Meets 0 (Kraken.Labels.label! "ib_param_levels"))
    (hfl : (flagsAtG T FA n3).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hho : (ConLecheX86.F2.Prove.F11.Nest.holesC T n4).Meets 0 (Kraken.Labels.label! "ib_nest_holes"))
    (a : IArgs T NcA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GL T)
    :
    (cuts2 T FA (max n0 (max n1 (max n2 (max n3 n4)))) a R ra t).Region
      ((ctxC T FA (max n0 (max n1 (max n2 (max n3 n4))))).Outcome 0 a R ra t) (.listed g) := by
  xenter hk
  obtain ⟨hfr, himg, hroom, hshape, hfill, hbp, h12, hiN⟩ := hpre
  obtain ⟨htsp, hbx, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal16⟩ := hfr
  obtain ⟨hrep, hgeo, hka, hφ, hφ_pk, hrtle, hrok⟩ := himg
  obtain ⟨hXge, hXtop, hpos, hlt24, hwr⟩ := hroom
  obtain ⟨hdr, hhdr, hshdr, hM⟩ := hshape
  obtain ⟨hcwl, hnml, hnxl, hfml, hc1, hc5, hc6, hpref⟩ := hfill
  obtain ⟨-, -, ⟨-, -, hFA, hlive, hsum⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hracc, hroacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + max n0 (max n1 (max n2 (max n3 n4)))) ≤
      t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    lia
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have h := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hhdrl : hdr.length = 9 := hshdr.1
  have hrdhdr : RdOK s.regs.rbx.toBitVec 72 := by
    rw [hbx]; have h := ConLecheX86.F2.Prove.F11.NestN.Nctx.InRO.rd hroacc hhdr; rw [hhdrl] at h; exact h
  obtain ⟨m0, ms0, hms⟩ : ∃ m0 ms0, a.a.p.members = m0 :: ms0 := by
    cases hc : a.a.p.members with
    | nil => rw [hc] at hpos; simp at hpos
    | cons m ms => exact ⟨m, ms, rfl⟩
  obtain ⟨e, hEin, hElen, hEnm, hEty, hEdc, hEix, hEnc, hElps, hEcs⟩ := hshdr.2.2.2.2.2.2 0 hpos
  simp only [hms, List.getElem_cons_zero] at hEnm hEty hEdc hEix hEnc hElps
  rw [show ConLecheX86.Prove.F11.G2.shMembers hdr + BitVec.ofNat 64 (40 * 0) =
    ConLecheX86.Prove.F11.G2.shMembers hdr by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hEin
  have hrdE : RdOK (hdr.getD 6 0#64) 40 := by
    have h := ConLecheX86.F2.Prove.F11.NestN.Nctx.InRO.rd hroacc hEin; rw [hElen] at h; exact h
  have hmem0 : m0 ∈ a.a.p.members := by rw [hms]; exact List.mem_cons_self ..
  have hcvlive : LiveE a.σ.store m0.cvT.type := (hlive.1 m0 hmem0).1.1.2
  have hfm : a.a.p.formers = m0.cvT :: ms0.map (·.cvT) := by
    unfold BlockShape.formers; rw [hms]; rfl
  unfold CM Made at hmem ⊢
  rw [ro_eq2 hhdr hEin, ← hbx]
  xrunH hk
  xcallI hop with (⟨a.S, a.B, a.fe, g.x, a.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
      ⟨a.a.p.nP, m0.cvT.type, 0⟩⟩ : IArgs T OpA) (frame := F1)
  case hmem => delta ConLecheX86.F2.Prove.F11.IAt; dsimp only [openPisIC]; xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, rfl, hcvlive⟩
    · show (BitVec.setWidth 64 (hi32 hdr 1)).toNat = a.a.p.nP
      rw [zx32']; exact hshdr.2.2.1
    · show (BitVec.setWidth 64 (hi32 e 0)).toNat = m0.cvT.type
      rw [zx32']; exact hEty
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + n1 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hrok
  case hacc => exact hka
  case hracc => exact room_acc_mono' hracc hrtle hrok.le2
  case hxacc => exact trivial
  case harea => exact harea8
  case hal => exact hal0
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · xdropF hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 rt1 hmod1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    dsimp only at hmod1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    have hwr128 : WrOK s.regs.rbp.toBitVec 128 := by
      rw [hbp]; exact fun j hj => hwr j (by lia)
    have hrd128 : RdOK s.regs.rbp.toBitVec 128 := RdOK.of_wr hwr128
    have hwrR : WrOK s.regs.rbp.toBitVec (128 + 12 * a.a.p.members.length) := by
      rw [hbp]; exact hwr
    have eofs : ∀ p q : Nat, BitVec.ofNat 64 (p + q) = BitVec.ofNat 64 p + BitVec.ofNat 64 q := by
      intro p q
      first
        | rw [BitVec.ofNat_add]
        | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add, Nat.add_mod])
        | (apply BitVec.eq_of_toNat_eq
           simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
           exact Nat.add_mod p q _)
        | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have eIx : aIx s.regs.rbp.toBitVec a.a.p.members.length
        = s.regs.rbp.toBitVec + BitVec.ofNat 64 (128 + 4 * a.a.p.members.length) := by
      show s.regs.rbp.toBitVec + BitVec.ofNat 64 128
        + BitVec.ofNat 64 (4 * a.a.p.members.length) = _
      rw [eofs 128 (4 * a.a.p.members.length), BitVec.add_assoc]
    have eFm : aFm s.regs.rbp.toBitVec a.a.p.members.length
        = s.regs.rbp.toBitVec + BitVec.ofNat 64 (128 + 8 * a.a.p.members.length) := by
      show aIx s.regs.rbp.toBitVec a.a.p.members.length
        + BitVec.ofNat 64 (4 * a.a.p.members.length) = _
      rw [eIx, BitVec.add_assoc, ← eofs,
        show 128 + 4 * a.a.p.members.length + 4 * a.a.p.members.length
          = 128 + 8 * a.a.p.members.length from by lia]
    rcases v1 with _ | ⟨fvs, rr⟩
    ·
      have hrax0 : (afterCall s s1).regs.rax.toBitVec.toNat = 0 := hres1
      delta ConLecheX86.F2.Prove.F11.IAt
      dsimp only
      simp only [SepProp.emp_sepConj]
      rw [← hbp]
      xrunH hk
      ·
        xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 ?_ hkept ?_
        · first | rfl | exact hdf | assumption
        · simp only [← SepProp.sepConj_assoc] at hm; exact give_mem hm
      ·
        exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 :=
          BitVec.eq_of_toNat_eq (show s1.regs.rax.toBitVec.toNat = 0 from hrax0)
        first
        | (rename_i hz; rw [h0] at hz; exact absurd hz (by decide))
        | (rename_i hz _; rw [h0] at hz; exact absurd hz (by decide))
        | (rename_i _ hz; rw [h0] at hz; exact absurd hz (by decide))
        | (rename_i hz; simp only [h0] at hz; exact absurd hz (by decide))
        | (simp only [h0] at *; simp_all)
    ·
      obtain ⟨hraxv, hlr, hfvs⟩ := hres1
      delta ConLecheX86.F2.Prove.F11.IAt
      dsimp only
      simp only [SepProp.emp_sepConj]
      rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
        sepConj_pure_left_comm]
      refine wpS_pure ?_
      intro hfvl
      refine wpS_ent (SepProp.pure_elim fun _ => SepProp.entails_refl _) ?_
      delta RoomWith
      rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm,
        sepConj_pure_left_comm]
      refine wpS_pure ?_
      rintro ⟨hdxlo, hdxhi⟩
      refine wpS_ent (SepProp.pure_elim fun _ => SepProp.entails_refl _) ?_
      have hfv32 : ∀ f ∈ fvs, f < 2 ^ 32 := by
        intro f hf
        obtain ⟨i, ty, hv, -⟩ := hfvs f hf
        exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 (show LiveE σ1.store f from by
          unfold LiveE; rw [hv]; rfl)
      have hdxlo' : g.rt.toNat ≤ s1.regs.rdx.toBitVec.toNat := hdxlo
      have hdxhi' : s1.regs.rdx.toBitVec.toNat + 4 * fvs.length ≤ rt1.toNat := hdxhi
      rw [← hbp]
      xrunH hk
      ·
        xend
        refine ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 ?_ hkept ?_
        · first | rfl | exact hdf | assumption
        · simp only [← SepProp.sepConj_assoc] at hm; exact give_mem hm
      ·
        xcallK hpl with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
            ⟨a.a.R, hdr.getD 4 0#64, a.a.p.lps⟩⟩ : KArgs T.V PLvA) (frame := F2)
        case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
        case h14 => rw [h14]; exact hS
        case h15 => rw [h15]; exact hB
        case hregs =>
          refine ⟨by first | rfl | assumption, hshdr.2.2.2.2.2.1, fun n hn => ?_⟩
          exact LiveNm.ext hext1 (hlive.2.2 n hn)
        case hrep => exact hrep1
        case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
        case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + n2 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hacc => exact hka1
        case hxacc => exact hroacc
        case harea => exact harea8
        case hal => exact hal0
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · xdropF hm'
        case hret =>
          intro s2 lvls σ2 x2 φ2 hmod2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          dsimp only at hmod2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
          simp only [ConLecheX86.F2.Prove.F7.KAt]
          xrunH hk
          xcallK hfl with (⟨a.S, a.B, a.fe, x2, σ2, φ2, false, a.lo, a.lim,
              ⟨a.a.R, a.a.pa, a.a.p, 0⟩⟩ : KArgs T.V FlA) (frame := F3)
          case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt]; xent
          case h14 => rw [h14]; exact hS
          case h15 => rw [h15]; exact hB
          case hregs => exact ⟨hbx, by first | rfl | assumption, hFA, by first | decide | lia | simp⟩
          case hrep => exact hrep2
          case hn => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
          case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))
          case hlo => exact hlim
          case hneed => show a.lo.toNat + n3 + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hacc => exact hka1.of_geom hgeo2
          case hxacc => exact hroacc
          case harea => exact harea8
          case hal => exact hal0
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · xdropF hm'
          case hret =>
            intro s3 v3 σ3 x3 φ3 hmod3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            dsimp only at hmod3 hres3 hrep3 hgeo3 hext3 hφ3 hext3_pk
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            obtain ⟨lw, hLin, hLlen, hLcnt, hLent⟩ := hshdr.2.2.2.2.2.1
            have hrdL : RdOK (hdr.getD 4 0#64) (8 * lw.length) := ConLecheX86.F2.Prove.F11.NestN.Nctx.InRO.rd hroacc hLin
            have hrdL4 : RdOK (hdr.getD 4 0#64) 4 := by
              have h1 : 1 ≤ lw.length := by rw [hLlen]; lia
              have h := hrdL.sub 0 4 (by lia)
              first
              | simpa using h
              | (rw [BitVec.add_zero] at h; exact h)
              | (rw [show hdr.getD 4 0#64 + 0#64 = hdr.getD 4 0#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h; exact h)
            rw [ro_eq1 hLin]
            refine fill_record (C := s.regs.rbp.toBitVec) (B := s.regs.rbx.toBitVec) (hdr := hdr) (lw := lw) rfl rfl (by xent)
              (by xent) (by xent) (by simp only [List.length_set]; exact hcwl) hhdrl (by rw [hLlen]; lia) hwr128 hrdhdr hrdL4 ?_
            intro af c1 c2 c3 c4 e1 e2 e3 e4
            subst e1 e2 e3 e4
            xrunH hk
            rw [record_cut5 s.regs.rbp.toBitVec _ 0#64 0#64 0#64 0#64 0#64 0#64 0#64]
            refine wpS_freeze (by trace_state; xent)
              (lpsRO_split (hdr.getD 4 0#64) a.a.p.lps lw ⟨hLlen, hLcnt, hLent⟩
                (ConLecheX86.Compose.Bridge.B14.lps_rdok hroacc hLin ⟨hLlen, hLcnt, hLent⟩)) ?_
            refine wpS_freeze (by trace_state; xent)
              (nctxPre_freezes_own_room s.regs.rbp.toBitVec (ctxOf a.a.p fvs lvls) _ _
                (aNm s.regs.rbp.toBitVec) (hdr.getD 4 0#64) s1.regs.rdx.toBitVec
                (aIx s.regs.rbp.toBitVec a.a.p.members.length)
                (aFm s.regs.rbp.toBitVec a.a.p.members.length)
                a.a.p.lps g.nm (fvs.map (BitVec.ofNat 32)) g.nx g.fm
                rfl ?hl ?hw10 ?hrd88 ?he1 ?he2 ?he4 ?he5 ?he6 ?hnm ?hrnm ?hpv ?hrpv ?hnx ?hrnx
                ?hfm ?hrfm ?hk0 ?hnp0 ?hpar ?hnid ?hform ?hnlps ?hsort ?hlvls ?hbd
                (by rw [hnml]; lia)
                (by rw [List.length_map]; have := rt1.isLt; lia)
                (by rw [hnxl]; lia) (by rw [hfml]; lia)) ?_
            case hl => simp [List.length_take, List.length_set, hcwl]
            case hw10 => rfl
            case hrd88 => exact RdOK.of_wr fun j hj => hwr128 j (by lia)
            case he1 =>
              xpeel hcwl
              rw [hc1, hbp]
            case he2 => xpeel hcwl
            case he4 => xpeel hcwl
            case he5 =>
              xpeel hcwl
              rw [hc5, hbp]
            case he6 =>
              xpeel hcwl
              rw [hc6, hbp]
            case hnm =>
              show List.map BitVec.toNat g.nm = a.a.p.memberNames
              refine map_toNat_eq g.nm _ ?_ fun j hj => (hpref j (by lia)).1
              rw [hnml, BlockShape.memberNames, List.length_map]
            case hrnm =>
              exact RdOK.of_wr (hwrR.sub 128 (4 * g.nm.length) (by rw [hnml]; lia))
            case hpv =>
              show List.map BitVec.toNat (List.map (BitVec.ofNat 32) fvs) = fvs
              exact map_ofNat_toNat fvs hfv32
            case hrpv =>
              rw [List.length_map]
              exact holes_rdok hracc (Nat.le_trans hrtle hdxlo') hdxhi' hroom1.le2
            case hnx =>
              show List.map BitVec.toNat g.nx = a.a.p.nIdxs
              refine map_toNat_eq g.nx _ ?_ fun j hj => (hpref j (by lia)).2.1
              rw [hnxl, BlockShape.nIdxs, List.length_map]
            case hrnx =>
              rw [eIx]
              exact RdOK.of_wr (hwrR.sub (128 + 4 * a.a.p.members.length) (4 * g.nx.length)
                (by rw [hnxl]; lia))
            case hfm =>
              show List.map BitVec.toNat g.fm = List.map (fun x => x.type) a.a.p.formers
              refine map_toNat_eq g.fm _ ?_ fun j hj => (hpref j (by lia)).2.2
              rw [hfml, List.length_map, BlockShape.formers, List.length_map]
            case hrfm =>
              rw [eFm]
              exact RdOK.of_wr (hwrR.sub (128 + 8 * a.a.p.members.length) (4 * g.fm.length)
                (by rw [hfml]; lia))
            case hk0 =>
              xpeel hcwl
              rw [putW_lh_lo]
              show (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat = a.a.p.memberNames.length
              rw [BitVec.toNat_setWidth, BlockShape.memberNames, List.length_map]
              lia
            case hnp0 =>
              xpeel hcwl
              rw [putW_lh_hi]
              exact hshdr.2.2.1
            case hpar => show fvs.length = a.a.p.nP; exact hfvl
            case hnid =>
              show a.a.p.nIdxs.length = a.a.p.memberNames.length
              rw [BlockShape.nIdxs, BlockShape.memberNames, List.length_map, List.length_map]
            case hform =>
              show a.a.p.formers.length = a.a.p.memberNames.length
              rw [BlockShape.formers, BlockShape.memberNames, List.length_map, List.length_map]
            case hnlps =>
              xpeel hcwl
              rw [zx32', shiftRight_zero64]
              exact hLcnt
            case hsort =>
              xpeel hcwl
              rw [putW_hl_lo]
              exact hshdr.2.2.2.1
            case hlvls =>
              xpeel hcwl
              rw [putW_hl_hi, BitVec.toNat_setWidth]
              have hl32 : lvls < 2 ^ 32 := decodeLs_lt32 hrep2.1.wf hres2.2
              have hr2 : s2.regs.rax.toBitVec.toNat = lvls := hres2.1
              show s2.regs.rax.toBitVec.toNat % 2 ^ 32 = lvls
              first
                | (rw [hr2]; exact Nat.mod_eq_of_lt hl32)
                | (rw [hr2]; lia)
                | (rw [hr2]; exact Nat.mod_eq_of_lt (by lia))
                | lia
            case hbd =>
              xpeel hcwl
              rw [shr1_and1]
              have hsnd : v3.2 = a.a.p.boundedProp := by
                first
                | (cases hmod3; rfl)
                | (injection hmod3 with h1; injection h1 with h2 h3; rw [← h2])
                | (simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq,
                     Prod.mk.injEq] at hmod3
                   rw [← hmod3.1])
              have hbit : s3.regs.rdx.toBitVec.getLsbD 1 = a.a.p.boundedProp := by
                rw [← hsnd]; exact hres3.2
              rw [hbit]
              first
                | rfl
                | simp only [ctxOf]
                | dsimp only [ctxOf]
            refine wpS_callIW _ (F := ?F4) (by xtgt) hho
              (⟨a.S, a.B, a.fe, x3, σ3, φ3, a.lo, a.lim, a.rb, rt1, a.rl,
                ⟨s.regs.rbp.toBitVec, ctxOf a.a.p fvs lvls, 0#64⟩⟩ : IArgs T Nest.NH)
              ?hmemh ?h14h ?h15h ?hregsh ?hreph ?htoph ?hloh ?hneedh ?hroomh ?hwh ?hacch ?hracch
              ?hxacch ?hareah ?halh ?hdfh ?hreth ?hendh
            case hmemh => delta ConLecheX86.F2.Prove.F11.IAt; dsimp only [Nest.nhSig]; xent
            case h14h => rw [h14]; exact hS
            case h15h => rw [h15]; exact hB
            case hregsh =>
              refine ⟨by first | rfl | assumption, ?_, ?_, ?_⟩
              · first
                | exact hsum
                | simpa [ctxOf, BlockShape.memberNames] using hsum
              · intro q hq
                obtain ⟨i, ty, hv, -⟩ := hfvs q hq
                have h1 : LiveE σ1.store q := by unfold LiveE; rw [hv]; rfl
                exact LiveE.ext hext3 (LiveE.ext hext2 h1)
              · intro cvF2 hcv
                show LiveE σ3.store cvF2.type
                replace hcv : cvF2 ∈ a.a.p.formers := hcv
                rw [BlockShape.formers] at hcv
                obtain ⟨mm, hmm, rfl⟩ := List.mem_map.mp hcv
                exact LiveE.ext hext3 (LiveE.ext hext2 (LiveE.ext hext1 (hlive.1 mm hmm).1.1.2))
            case hreph => exact hrep3
            case htoph =>
              show φ3 ≤ fuelTop
              lia
            case hloh => exact hlim
            case hneedh =>
              show a.lo.toNat + n4 + 8 ≤ s.regs.rsp.toBitVec.toNat
              have hm4 : n4 ≤ max n0 (max n1 (max n2 (max n3 n4))) :=
                Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_right n3 n4)
                  (Nat.le_max_right n2 _)) (Nat.le_max_right n1 _)) (Nat.le_max_right n0 _)
              lia
            case hroomh => exact hroom1
            case hwh => exact trivial
            case hacch => exact hka1.of_geom (hgeo2.trans hgeo3)
            case hracch => exact room_acc_mono' hracc (Nat.le_trans hrtle hrt1) hroom1.le2
            case hxacch => exact holes_wrok hwrR
            case hareah => exact harea8
            case halh => exact hal0
            case hdfh => first | rfl | exact hdf
            case hendh =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
              · rw [F7.callEntry_r14]; exact h14
              · rw [F7.callEntry_r15]; exact h15
              · xdropF hm'
            case hreth =>
              intro s4 v4 σ4 x4 φ4 rt4 hmod4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
              dsimp only at hmod4 hres4 hrep4 hgeo4 hka4 hext4 hφ4 hext4_pk hrt4 hroom4
              delta ConLecheX86.F2.Prove.F11.IAt
              dsimp only
              have hwstkT : WrOK a.lo (t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) := harea.2.2
              have hltT := t.regs.rsp.toBitVec.isLt
              have hltS := s.regs.rsp.toBitVec.isLt
              have hltL := a.lo.isLt
              xrunH hk
              ·
                xend
                refine ConLecheX86.F2.Prove.F11.ibC.out_end T GiveUp.exhausted h14 h15 ?_ hkept ?_
                · first | rfl | exact hdf | assumption
                ·
                  first
                    | (delta ConLecheX86.F2.Prove.F11.IAt at hm; dsimp only at hm; xdropRW hm)
                    | (delta ConLecheX86.F2.Prove.F11.IAt at hm; dsimp only at hm; xdropF hm)
                    | (simp only [← SepProp.sepConj_assoc] at hm; exact give_mem hm)
                    | xdropRW hm
                    | xdropF hm
                    | xabs hm
                    | (delta ConLecheX86.F2.Prove.F11.IAt at hm; dsimp only at hm; xdropBW hm)
                    | xdropBW hm
              ·
                first
                  | xend
                  | (xrunH hk; xend)
                  | (xrunH hk; xrunH hk; xend)
                cases v4 with
                | none =>
                  exfalso
                  have h0 : BitVec.setWidth 32 s4.regs.rax.toBitVec = 0#32 :=
                    BitVec.eq_of_toNat_eq (show (BitVec.setWidth 32 s4.regs.rax.toBitVec).toNat = 0 from by
                      first
                        | exact hres4
                        | simpa using hres4
                        | (simp only [Nest.NH.res, Option.isSome_none, if_false] at hres4; exact hres4))
                  first
                    | (rename_i hz; rw [h0] at hz; exact absurd hz (by decide))
                    | (rename_i hz _; rw [h0] at hz; exact absurd hz (by decide))
                    | (rename_i _ hz; rw [h0] at hz; exact absurd hz (by decide))
                    | (rename_i hz; simp only [h0] at hz; exact absurd hz (by decide))
                    | (simp only [h0] at *; simp_all)
                | some hs4 =>
                  trace_state
                  refine ConLecheX86.F2.Prove.F11.NestN.NctxClose258.close_outcome T FA _ a R ra t _ s.regs.rsp.toBitVec t.regs.rbx.toBitVec
                    t.regs.rbp.toBitVec t.regs.r12.toBitVec t.regs.r13.toBitVec g.X
                    (ctxOf a.a.p fvs lvls) hs4 a.a.p.members.length σ4 x4 φ4 g.rt rt4 htsp (by lia)
                    ?hrsp ?hdf ?hsaved ?hkept ?hrax ?hres (Nat.le_of_eq hXge) hXtop (by lia) hwr ?hm
                  case hrsp => first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia) | (rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                  case hdf => first | rfl | exact hdf | assumption
                  case hsaved =>
                    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                      first | rfl | exact h14 | exact h15 | assumption
                  case hkept => first | exact hkept | assumption
                  case hres =>
                    have igeomT : ∀ {p q r : KImg T.V}, IGeom T p q → IGeom T q r → IGeom T p r :=
                      fun h1 h2 => ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1,
                        T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩
                    refine ConLecheX86.F2.Prove.F11.NestN.NctxRes.ctx_hres_flags T FA _ a hfm hmod1 hmod2 hmod3 hmod4 ?hh ?hp ?hl hsum
                      hrep4 (igeomT hgeo (igeomT hgeo1 (igeomT (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (hgeo2.trans hgeo3)) hgeo4)))
                      hka4 ?hext (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)))) ?hext_pk
                      (Nat.le_trans hrtle (Nat.le_trans hrt1 hrt4)) hroom4
                    case hext =>
                      first
                        | exact Ext.trans hext1 (Ext.trans hext2 (Ext.trans hext3 hext4))
                        | exact hext1.trans (hext2.trans (hext3.trans hext4))
                        | assumption
                    case hext_pk =>
                      exact ConLecheX86.F2.Prove.F7.KPadsKept.trans (Store.Ext.refl _)
                        (hext1.trans (hext2.trans (hext3.trans hext4))) hφ_pk
                        (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (hext2.trans (hext3.trans hext4)) hext1_pk
                          (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 (hext3.trans hext4) hext2_pk
                            (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3 hext4 hext3_pk hext4_pk)))
                    case hp =>
                      intro q hq
                      obtain ⟨i, ty, hv, -⟩ := hfvs q hq
                      have h1 : LiveE σ1.store q := by unfold LiveE; rw [hv]; rfl
                      exact LiveE.ext hext4 (LiveE.ext hext3 (LiveE.ext hext2 h1))
                    case hl =>
                      have h2 : Leaf.LiveLs σ2.store lvls := by
                        first
                          | exact hres2.2
                          | exact Option.isSome_of_mem hres2.2
                          | (unfold Leaf.LiveLs; rw [hres2.2]; rfl)
                          | simpa [Leaf.LiveLs] using hres2.2
                      exact Leaf.LiveLs.ext hext4 (Leaf.LiveLs.ext hext3 h2)
                    case hh =>
                      refine NctxHolesLive.nestHoles_live T ?hwf ?hdecl ?hty
                        (by first | exact hmod4 | simpa using hmod4 | assumption)
                      case hwf => first | exact hrep3.1.wf | exact hrep4.1.wf | assumption
                      case hdecl =>
                        intro q hq
                        replace hq : q ∈ fvs := hq
                        obtain ⟨i, ty, hv, -⟩ := hfvs q hq
                        have h1 : LiveE σ1.store q := by unfold LiveE; rw [hv]; rfl
                        have h3 : LiveE σ3.store q := LiveE.ext hext3 (LiveE.ext hext2 h1)
                        first
                          | (obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
                                (show (σ3.store.viewE? _).isSome = true from h3)
                             exact ConLecheX86.Link.decodeE_isSome_of_view hrep3.1.wf hv)
                          | exact decodeE_isSome_of_live hrep3.1.wf h3
                          | exact isSome_dec hrep3.1.wf h3
                          | exact decode_of_liveA hrep3.1.wf h3
                          | exact Bridge.AbsKnot.decode_of_liveA hrep3.1.wf h3
                      case hty =>
                        intro mm cvF2 hcv
                        have hmem : cvF2 ∈ a.a.p.formers := by
                          have h0 : cvF2 ∈ (ctxOf a.a.p fvs lvls).formers := by
                            first
                              | exact List.mem_of_getElem? hcv
                              | exact List.getElem?_mem hcv
                              | (rw [List.mem_iff_getElem?]; exact ⟨mm, hcv⟩)
                          exact h0
                        rw [BlockShape.formers] at hmem
                        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmem
                        have h3 : LiveE σ3.store m.cvT.type :=
                          LiveE.ext hext3 (LiveE.ext hext2 (LiveE.ext hext1 (hlive.1 m hm).1.1.2))
                        first
                          | (obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
                                (show (σ3.store.viewE? _).isSome = true from h3)
                             exact ConLecheX86.Link.decodeE_isSome_of_view hrep3.1.wf hv)
                          | exact decodeE_isSome_of_live hrep3.1.wf h3
                          | exact isSome_dec hrep3.1.wf h3
                          | exact decode_of_liveA hrep3.1.wf h3
                          | exact Bridge.AbsKnot.decode_of_liveA hrep3.1.wf h3
                  case hrax => first | rfl | exact hbp | (rw [hbp]) | (rw [← hbp]) | assumption
                  case hm =>
                    rw [← hbp]
                    exact close_mem_room (ConLecheX86.F2.Prove.F11.NestN.NctxRes.nestHoles_len T hmod4)
                      (fun H h1 h2 => RdOK.within_wr hracc.2.2.2 (by
                        have := H.isLt; have := a.rt.isLt; have := hroom4.le2
                        rw [BitVec.toNat_sub]; lia))
                      (by rw [hbp]; exact hXge) (by rw [hbp]; exact hXtop) hdxlo' hdxhi'
                      hnml (by rw [List.length_map]) hnxl hfml hm
              all_goals xacc
            rotate_left 1
            iterate 8
              first
                | (simp only [List.length_set]; exact hcwl)
                | xpeel hcwl

end Regions

end ConLecheX86.F2.Prove.F11.NestN.Nctx.Pf

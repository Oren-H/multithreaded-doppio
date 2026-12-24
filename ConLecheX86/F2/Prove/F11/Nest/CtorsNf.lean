import ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
import ConLecheX86.F2.Prove.F11.Nest.CtorsCs
import ConLecheX86.F2.Prove.F11.Nest.CtorsNfLemmas
import X86WP.Rules.AddrArith
import X86WP.Loop.Tactic
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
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
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)
open ConLecheX86.F2.Prove.F11.Nest.CtorsNfL

variable [XHost] (T : TierI)

/-! ## Helpers -/

/-- Opening an existential of the precondition. -/
theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure fact of the precondition. -/
theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem tie_keep {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V} {lk : NLk} {x x' : KImg T.V} (h : x'.env = x.env)
    (ht : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL lk x) : ConLecheX86.F2.Prove.F11.Nest.NLk.tie T EL lk x' := by
  cases lk with
  | blk b => trivial
  | env E => show EL.img x'.env = E; rw [h]; exact ht

omit [XHost] in
/-- A u32 zero-extended keeps its value. -/
theorem setw64_toNat (v : BitVec 32) : (BitVec.setWidth 64 v).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

omit [XHost] in
/-- A slot holding a u32 handle, read as a u32 and zero-extended. -/
theorem lo32_slot' (w : BitVec 64) (c : Nat) (hw : w = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat = c := by
  subst hw
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- A slot holding a u32 handle, its low half. -/
theorem lo32w (w : BitVec 64) (c : Nat) (hw : w = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 32 w).toNat = c := by
  subst hw
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-- The 56 bytes of slots 2 to 8 from the base, as seven words. -/
theorem slots7b (b : BitVec 64) : memRegion (b + 16#64) 56 =
    memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗
      memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 := by
  have e1 : b + 16#64 + BitVec.ofNat 64 8 = b + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : b + 24#64 + BitVec.ofNat 64 8 = b + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : b + 32#64 + BitVec.ofNat 64 8 = b + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : b + 40#64 + BitVec.ofNat 64 8 = b + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : b + 48#64 + BitVec.ofNat 64 8 = b + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : b + 56#64 + BitVec.ofNat 64 8 = b + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ConLecheX86.Prove.F11.Nest.msplit (b + 16#64) (i := 8) (j := 48) (n := 56) rfl (by lia), e1,
    ConLecheX86.Prove.F11.Nest.msplit (b + 24#64) (i := 8) (j := 40) (n := 48) rfl (by lia), e2,
    ConLecheX86.Prove.F11.Nest.msplit (b + 32#64) (i := 8) (j := 32) (n := 40) rfl (by lia), e3,
    ConLecheX86.Prove.F11.Nest.msplit (b + 40#64) (i := 8) (j := 24) (n := 32) rfl (by lia), e4,
    ConLecheX86.Prove.F11.Nest.msplit (b + 48#64) (i := 8) (j := 16) (n := 24) rfl (by lia), e5,
    ConLecheX86.Prove.F11.Nest.msplit (b + 56#64) (i := 8) (j := 8) (n := 16) rfl (by lia), e6]

/-- Slots 2 to 8 as cells are the 56 bytes. -/
theorem cells7 (b w2 w3 w4 w5 w6 w7 w8 : BitVec 64) :
    ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗ ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ w5) ∗
      ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7) ∗ ((b + 64#64) ↦₆₄ w8) ⊢ memRegion (b + 16#64) 56 := by
  rw [slots7b]
  exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (pointsTo64_memRegion _ _))))))

/-! ## The model -/

/-- **`afterR` after `ib_nest_ctor_nf`**: the callee's model (M4b's `nestCtorNf` and the push) answered `v`, so the
rest is `nestCtors` on the next entries from `v`, the entry `(ks, closed)` made. -/
theorem afterR_ok (x : IArgs T NCsA) (cv : CValH) (cs' : List (CValH × Nat))
    (outs : List (List NestFieldKind × Handle)) (ks : List NestFieldKind) (ns2 : NestState) (closed : Handle)
    (σ0 σ1 : RState) (v : NestState)
    (h : ConLecheX86.F2.Prove.F11.NestSt.CtorNf.model T
      ⟨x.a.F, x.a.fr, x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, cv, closed, ns2⟩ σ0 = .ok (v, σ1)) :
    (@afterR RState T.I (px T x) cv cs' outs ks ns2 closed) σ0 =
      (@runC RState T.I (px T x) cs' v (outs ++ [(ks, closed)])) σ1 := by
  have hm : ConLecheX86.F2.Prove.F11.NestSt.CtorNf.model T ⟨x.a.F, x.a.fr, x.a.C, x.a.ctx, x.a.nh, x.a.P, x.a.prog, cv, closed, ns2⟩ σ0 =
      (do let q ← (@nestCtorNfF2 RState T.I x.a.ctx x.a.prog x.a.fr.us x.a.fr.ds cv closed) σ0
          pure ({ ns2 with ctorNfs := ns2.ctorNfs.push q.1 }, q.2) : Except Stop (NestState × RState)) := rfl
  have ha : (@afterR RState T.I (px T x) cv cs' outs ks ns2 closed) σ0 =
      (do let q ← (@nestCtorNfF2 RState T.I x.a.ctx x.a.prog x.a.fr.us x.a.fr.ds cv closed) σ0
          (@runC RState T.I (px T x) cs' { ns2 with ctorNfs := ns2.ctorNfs.push q.1 } (outs ++ [(ks, closed)]))
            q.2 : Except Stop (Out × RState)) := rfl
  rw [hm] at h
  rw [ha]
  cases hn : (@nestCtorNfF2 RState T.I x.a.ctx x.a.prog x.a.fr.us x.a.fr.ds cv closed) σ0 with
  | error e =>
    rw [hn] at h
    exact absurd h (by intro h'; cases h')
  | ok q =>
    rw [hn] at h
    have h2 : (({ ns2 with ctorNfs := ns2.ctorNfs.push q.1 } : NestState), q.2) = (v, σ1) := Except.ok.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rfl

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_nf (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd c : Nat) (root : Bool) (Fb : Nat) : Stmt.r_nf T EL nd c root Fb := by
  unfold Stmt.r_nf
  intro k hk hc hnf x R ra t i g cv nF cs' ks cur ns2 closed kw nl nargs
  xenter hk
  obtain ⟨⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hent, hse, hlcl, hak, harr, hns, hs8,
    hrun⟩ := hpre
  subst hns
  obtain ⟨hkw, hksl, hnll, hnF32⟩ := id hak
  subst hkw
  have hcs32 := hcom.cs32
  have hslack : cStackSlack = 331776 := rfl
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; lia
  have h112 : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; lia
  have ht104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard h104
  have hrb : RdOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsr
  have hwb : WrOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsw
  have hwf : g.σc.store.WF := hre.rep.1.wf
  have hcl32 : closed < 2 ^ 32 := hlcl.lt32 hwf
  have hiLt : i < x.a.cs.length := by
    have hl : (x.a.cs.drop i).length = x.a.cs.length - i := List.length_drop ..
    rw [show x.a.cs.drop i = (cv, nF) :: cs' from hent] at hl
    simp only [List.length_cons] at hl
    lia
  have hcsi : x.a.cs[i]? = some (cv, nF) := by
    have h := congrArg List.head? (show x.a.cs.drop i = (cv, nF) :: cs' from hent)
    simpa using h
  have hcsi1 : (x.a.cs[i]'hiLt).1 = cv := by
    rw [List.getElem?_eq_getElem hiLt] at hcsi
    simpa using congrArg (fun o => (o.getD (cv, 0)).1) hcsi
  have hcsi2 : (x.a.cs[i]'hiLt).2 = nF := by
    rw [List.getElem?_eq_getElem hiLt] at hcsi
    simpa using congrArg (fun o => (o.getD (cv, 0)).2) hcsi
  have hdrop : x.a.cs.drop (i + 1) = cs' := by
    rw [← List.tail_drop, hent]; rfl
  have hoacc : WrOK x.a.O (16 * x.a.cs.length) := hcom.oacc
  rw [FrameC_rel hb]
  simp only [FrameCb, Arrays]
  rw [hs0, hs1, ← hregs.rbp]
  simp only [ImgU, ncsSig, csLk_eq, CsRO, sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun cw => ?_
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm _ (CsRep x.a.cs cw ∧ _)]
  refine wpS_pureL fun hcs => ?_
  obtain ⟨hrep, -, hrd⟩ := id hcs
  have hname : (BitVec.setWidth 32 (cw.getD (3 * i) 0#64)).toNat = cv.name := by
    have h := (hrep.2 i hiLt).1
    rw [hcsi1] at h
    exact h
  have hw : (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64)).toNat = nF := by
    have h := (hrep.2 i hiLt).2.2
    rw [hcsi2] at h
    exact h
  have hlen3 : 3 * i + 3 ≤ cw.length := by rw [hrep.1]; lia
  rw [cs_entry x.a.CS cw i hlen3, ← hr13]
  have hcsr0 : RdOK s.regs.r13.toBitVec 4 := by
    refine RdOK.within hrd ?_
    rw [hr13, bv_add_sub_cancel_left]
    have e : (BitVec.ofNat 64 (24 * i)).toNat = 24 * i := by
      simp only [BitVec.toNat_ofNat]; lia
    rw [e, hrep.1]
    lia
  have hcsr8 : RdOK (s.regs.r13.toBitVec + 8#64) 4 := by
    refine RdOK.within hrd ?_
    rw [hr13, BitVec.add_assoc, bv_add_sub_cancel_left]
    have e : (BitVec.ofNat 64 (24 * i) + 8#64).toNat = 24 * i + 8 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    rw [e, hrep.1]
    lia
  have h16 : 16 * (x.a.cs.length - i) = 16 + 16 * (x.a.cs.length - (i + 1)) := by lia
  have eA : x.a.O + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 = x.a.O + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    lia
  simp only [OutsPart]
  rw [h16, memRegion_split (x.a.O + BitVec.ofNat 64 (16 * i)) 16 (16 * (x.a.cs.length - (i + 1))) (by lia),
    eA, outs_region16, memRegion_four (x.a.O + BitVec.ofNat 64 (16 * i)),
    memRegion_four (x.a.O + BitVec.ofNat 64 (16 * i) + 4#64),
    memRegion_eight (x.a.O + BitVec.ofNat 64 (16 * i) + 8#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun o0 => wpS_sepExists fun o1 => wpS_sepExists fun o2 => ?_
  xrun hk
  have harea' : StackArea x.lo (s.regs.rbp.toBitVec - 8#64) := by
    have h := hcom.area.below (n := 112) h112
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rbp.toBitVec - 8#64 by
      rw [hregs.rbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  refine wpS_callKWC T (F := ?F) (by xtgt) hnf
    { S := x.S, B := x.B, fe := x.fe, x := g.xc, σ := g.σc, φ := g.φc, lo := x.lo, lim := x.lim, rb := x.rb,
      rt := g.rtc, rl := x.rl,
      a := { F := x.a.F, fr := x.a.fr, C := x.a.C, ctx := x.a.ctx, nh := x.a.nh, P := x.a.P, prog := x.a.prog,
             cv := cv, closed := closed, ns := g.ns } }
    ?hmem ?h14 ?h15 ?hregs hre.rep ?htop hcom.slack ?hneed hre.roomOK ⟨hcom.rb0, hre.nsroom⟩ hre.acc hre.racc
    hcom.nsacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [IAt, NestSt.CtorNf.nfSig]
    xent
  case h14 => show s.regs.r14.toBitVec = x.S; rw [hregs.r14]; exact hcom.r14
  case h15 => show s.regs.r15.toBitVec = x.B; rw [hregs.r15]; exact hcom.r15
  case hregs =>
    refine ⟨?_, ?_, ?_, ?_, hcl32, hlcl, hcom.us32, hcom.ds32, fun d hd => LiveE.ext hre.ext (hcom.dsLive d hd),
      fvMapOK_ext hre.ext hcom.hole⟩
    · show s.regs.rbx.toBitVec = x.a.F; exact hregs.rbx
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i) 0#64))).toNat = cv.name
      rw [setw64_toNat]; exact hname
    · show cv.name < 2 ^ 32
      rw [← hname]; exact BitVec.isLt _
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.sl.getD 7 0#64))).toNat = closed
      exact lo32_slot' _ closed hse.2 hcl32
  case htop => exact Nat.le_trans hre.fuel hcom.fuel
  case hneed =>
    show x.lo.toNat + c + 8 ≤ s.regs.rbp.toBitVec.toNat
    have := hcom.guard; have := hcom.slack
    rw [hregs.rbp, ht104]; lia
  case harea => exact harea'
  case hal =>
    show s.regs.rbp.toBitVec.toNat % 16 = 0
    rw [hregs.rbp, ht104]; have := hcom.al; lia
  case hdf => first | rfl | exact hregs.df
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    rw [out_eq]
    refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ ?_ ?_
    · rw [F7.callEntry_r14]; exact hregs.r14
    · rw [F7.callEntry_r15]; exact hregs.r15
    · exact hregs.kept
    · exact end_any hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    have hrun' := hrun
    rw [afterR_ok T x cv cs' g.outs ks g.ns closed g.σc σ1 v hM1] at hrun'
    simp only [IAt, NestSt.CtorNf.nfSig, nsOutR_def]
    simp only [sepConj_assoc]
    simp only [sepConj_pure_left_comm _ (NsRoomOK v rt1)]
    refine wpS_pureL fun hnsr => ?_
    xrun hk
    xcut (.loop (i + 1) ⟨σ1, x1, φ1, rt1, g.sl, g.outs ++ [(ks, closed)], v⟩)
    · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom,
        ⟨hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hre.geom hgeo1, ext_trans hre.ext hext1, Nat.le_trans hφ1 hre.fuel, (ConLecheX86.F2.Prove.F7.KPadsKept.trans (hre.ext) hext1 hre.ext_pk hext1_pk), hacc1,
          Nat.le_trans hre.rtle hrt1, hroom1, IbRoomAcc.mono hre.racc hrt1 hroom1.le2, hnsr, ?_,
          tie_keep T henv1 hre.tie, henv1.trans hre.env⟩, ?_, by lia, ?_, ?_, hlen, hs0, hs1⟩, ?_, ?_⟩
      · intro o ho
        rcases List.mem_append.mp ho with h | h
        · exact LiveE.ext hext1 (hre.olive o h)
        · rw [List.mem_singleton] at h
          subst h
          exact LiveE.ext hext1 hlcl
      · show (s.regs.r12.toBitVec + 1#64).toNat = i + 1
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr12]
        lia
      · show s.regs.r13.toBitVec + 24#64 = x.a.CS + BitVec.ofNat 64 (24 * (i + 1))
        rw [hr13, BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        lia
      · show (g.outs ++ [(ks, closed)]).length = i + 1
        rw [List.length_append, houts]; rfl
      · show s.regs.rbp.toBitVec = t.regs.rsp.toBitVec - 104#64
        exact hregs.rbp
      · show MS T x x.σ = _
        rw [hrun', hdrop]
    · rw [FrameL_rel hb]
      simp only [FrameLb, Img, ncsSig, csLk_eq, CsRO, OutsPart, sepExists_sepConj_left,
        sepExists_sepConj_right]
      refine sat_intro cw ?_
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm _ (CsRep x.a.cs cw ∧ _)]
      rw [pure_sep_of hcs, cs_entry x.a.CS cw i hlen3, ← hr13, OutsCells_snoc, houts]
      have hoff : (x.a.O + s.regs.r12.toBitVec * 16#64 + 8#64 - (x.a.O + BitVec.ofNat 64 (16 * i) + 8#64)).toNat =
          0 := by
        have e : x.a.O + s.regs.r12.toBitVec * 16#64 + 8#64 = x.a.O + BitVec.ofNat 64 (16 * i) + 8#64 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr12]
          lia
        rw [e, BitVec.sub_self, BitVec.toNat_zero]
      rw [hoff, putW_W64] at hm
      have hmK := sat_lend32 (SepProp.Satisfies.mono (show _ ⊢ X86WP.Heap.pointsToWords32 (g.sl.getD 4 0#64)
        (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗ _ by xent) hm)
      have hmK2 := SepProp.Satisfies.mono (sepConj_mono_left (Lend.dup (roPlain_words32RO' _ _))) hmK
      refine SepProp.Satisfies.mono ?_ hmK2
      refine entails_trans (Q := (((x.a.O + BitVec.ofNat 64 (16 * i)) ↦₃₂ BitVec.setWidth 32 (g.sl.getD 7 0#64)) ∗
          ((x.a.O + BitVec.ofNat 64 (16 * i) + 4#64) ↦₃₂ BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64)) ∗
          ((x.a.O + BitVec.ofNat 64 (16 * i) + 8#64) ↦₆₄ g.sl.getD 4 0#64) ∗
          ConLecheX86.Prove.F9.pointsToWords32RO (g.sl.getD 4 0#64)
            (ks.map (fun k => BitVec.ofNat 32 (nkCode k)))) ∗ ?r1)
        ?e1 ?e2
      case e1 => xent
      case e2 =>
        refine entails_trans (sepConj_mono_left (outs_entry _ _ _ _ ks closed ?hc ?hn ?hwk)) ?_
        case hc => exact lo32w _ closed hse.2 hcl32
        case hn => rw [hw]; exact hksl.symm
        case hwk => rw [hksl]; exact harr.1
        refine entails_trans (Q := (((s.regs.rbp.toBitVec + 16#64) ↦₆₄ g.sl.getD 2 0#64) ∗
            ((s.regs.rbp.toBitVec + 24#64) ↦₆₄ g.sl.getD 3 0#64) ∗ ((s.regs.rbp.toBitVec + 32#64) ↦₆₄ g.sl.getD 4 0#64) ∗
            ((s.regs.rbp.toBitVec + 40#64) ↦₆₄ g.sl.getD 5 0#64) ∗ ((s.regs.rbp.toBitVec + 48#64) ↦₆₄ g.sl.getD 6 0#64) ∗
            ((s.regs.rbp.toBitVec + 56#64) ↦₆₄ g.sl.getD 7 0#64) ∗ ((s.regs.rbp.toBitVec + 64#64) ↦₆₄ g.sl.getD 8 0#64)) ∗
            ?r3) ?f1 ?f2
        case f1 => xent
        case f2 =>
          refine entails_trans (sepConj_mono_left (cells7 _ _ _ _ _ _ _ _)) ?_
          refine entails_trans (Q := memRegion (s.regs.rbp.toBitVec + 16#64) 56 ∗
              (SpanU T x g nF ∗ ConLecheX86.Prove.F9.pointsToWords32RO (g.sl.getD 4 0#64)
                (ks.map (fun k => BitVec.ofNat 32 (nkCode k))) ∗ X86WP.Heap.pointsToWords32 (g.sl.getD 5 0#64) nl ∗
                RoomBytes g.rtc (rt1.toNat - g.rtc.toNat)) ∗ ?r4) ?g1 ?g2
          case g1 => xent
          case g2 =>
            refine entails_trans (sepConj_mono_right (sepConj_mono_left (spanU_close T x g nF _ nl rt1
              (by rw [List.length_map]; exact hksl) hnll hrt1))) ?_
            xent
    · simp only [meas, W]; lia

end ConLecheX86.F2.Prove.F11.Nest.CtorsNf

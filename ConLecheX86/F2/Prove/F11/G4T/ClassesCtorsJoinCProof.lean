import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinC
import ConLecheX86.Pilot.WordArrays
import X86WP.Heap.Words
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsCuts
import ConLecheX86.F2.Prove.F11.G4T.ClassesCtorsJoinB
import ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithEnv
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4T.ClassesCtorsJoinCProof
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove.F11.G4T.ClassesCtors
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.ClassesCtors

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO)
open ConLecheX86.F2.Prove.F11.G4T.Code.IbClassesCtors (code)

/-! ## The code from the JoinC point -/

theorem jc_room [XHost] (T : TierI) (a : IArgs T Cc) (G : Gc T) (J : Gj) (Fl : Gf) (O : Go) (B : Gb T) (g2 : Rc T)
    (y : ClassCtor) (w : List (BitVec 64)) (r rtC : BitVec 64)
    (hr : r = J.L + BitVec.ofNat 64 (8 + 24 * J.ys.length))
    (hl : J.lw.length = 1 + 3 * J.ys.length) (hw : w.length = 3) (hj : J.ys.length < J.M.ctors.length)
    (hLE : J.L.toNat + 8 + 24 * J.M.ctors.length ≤ Fl.E.toNat)
    (hErt : Fl.E.toNat + 8 + 8 * J.M.nfs.length ≤ B.g.rt.toNat)
    (hew : Fl.ew.length ≤ J.M.nfs.length)
    (hkl : B.kinds.length = O.fvs.length) (hcwl : B.cw.length = 8)
    (hKC : B.KA.toNat + 8 * O.fvs.length ≤ B.CX.toNat) (hCX : B.CX.toNat + 64 ≤ B.g.rt.toNat)
    (h1 : B.g.rt.toNat ≤ rtC.toNat) (h2 : rtC.toNat ≤ g2.rt.toNat) :
    (CtorsPart a.rt a.a.ms.length (G.cw ++ [J.L]) ∗ RoomRecs (a.rt + BitVec.ofNat 64 (8 * a.a.ms.length)) J.L G.rs ∗
      (J.L ↦₆₄* J.lw) ∗ (r ↦₆₄* w) ∗ memRegion (r + 24#64) (24 * (J.M.ctors.length - J.ys.length) - 24) ∗
      RoomRecs (J.L + BitVec.ofNat 64 (8 + 24 * J.M.ctors.length)) Fl.E J.rs2 ∗ EsList J Fl ∗
      RoomWith (Fl.E + BitVec.ofNat 64 (8 + 8 * J.M.nfs.length)) B.KA O.F (4 * O.fvs.length)
        (IbList O.F (O.fvs.map (BitVec.ofNat 32))) ∗
      (B.KA ↦₆₄* B.kinds.map kindWord) ∗
      memRegion (B.KA + BitVec.ofNat 64 (8 * O.fvs.length)) (B.CX.toNat - B.KA.toNat - 8 * O.fvs.length) ∗
      (B.CX ↦₆₄* B.cw) ∗ memRegion (B.CX + 64#64) (B.g.rt.toNat - (B.CX + 64#64).toNat) ∗
      memRegion B.g.rt (rtC.toNat - B.g.rt.toNat) ∗ memRegion rtC (g2.rt.toNat - rtC.toNat)) ⊢
    CtorRoom T a ⟨g2, G.yss, G.cw, G.rs⟩
      ⟨J.M, J.L, J.lw ++ w, J.ys ++ [y], J.rs2 ++ [(Fl.E, Fl.ew), (B.KA, B.kinds.map kindWord), (B.CX, B.cw)]⟩
      g2.rt := by
  unfold CtorRoom EsList
  dsimp only
  have hEl := Fl.E.isLt
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_append, hw]
  have er : J.L + BitVec.ofNat 64 (8 * J.lw.length) = r := by
    rw [hr, hl]; congr 2; omega
  have er2 : J.L + BitVec.ofNat 64 (8 * (J.lw.length + 3)) = r + 24#64 := by
    rw [hr, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esF2 : 8 + 24 * J.M.ctors.length - 8 * (J.lw.length + 3) = 24 * (J.M.ctors.length - J.ys.length) - 24 := by
    omega
  rw [er, er2, esF2]
  simp only [sepConj_assoc]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))))
  refine entails_trans ?_ (roomRecs_append J.rs2 _ (m := Fl.E) (by rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_toNat_add (by omega)]; omega) (by omega))
  refine sepConj_mono_right ?_
  exact ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_tail Fl.E B.KA O.F B.CX B.g.rt rtC g2.rt Fl.ew (B.kinds.map kindWord) B.cw (O.fvs.map (BitVec.ofNat 32))
    J.M.nfs.length O.fvs.length hew hErt (by simp) (by simp [hkl]) hcwl hKC hCX h1 h2

section
variable [XHost]

end

theorem jc_igeom_trans (T : TierI) {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

/-! ## The code split -/

variable (T : TierI) [XHost]

/-- **A give-up** of an `ibEC` function (`ibC.out_end`: the same ends). -/
theorem jc_ec_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

variable (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

omit [XHost] in
theorem jc_after (M : TargetMajor) (ct : CValH × Nat) (e0 : NestCtorNf) (kinds : List ClassField)
    (σ σ1 σ2 : RState) (t0 tyD : Handle)
    (hM1 : @targetCtorAtF2 RState T.I M ct.1 σ = .ok (t0, σ1))
    (hM2 : @instPisWithF2 RState T.I M.ds t0 σ1 = .ok (some tyD, σ2)) :
    afterAgreeM T M ct e0 kinds σ = .ok (⟨ct.1, ct.2, kinds, tyD, e0.ty⟩, σ2) := by
  unfold afterAgreeM
  rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_bind_ok hM1, ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_bind_ok hM2]
  rfl

omit [XHost] in
theorem jc_model (a : IArgs T Cc) (G : Gc T) (J : Gj) (Fl : Gf) (O : Go) (B : Gb T) (y : ClassCtor)
    (σ2 : RState) (g2 : Rc T) (hg2 : g2.σ = σ2) (w : List (BitVec 64))
    (hmodel : ccM T a 0 a.a.ms a.σ =
      (afterAgreeM T J.M Fl.ct O.e0 B.kinds >>= fun x => do
        let xs ← coM T a G.cw.length (List.drop (J.ys.length + 1) J.M.ctors)
        let xss ← ccM T a (G.cw.length + 1) (List.drop (G.cw.length + 1) a.a.ms)
        Pure.pure (G.yss ++ (J.ys ++ x :: xs) :: xss)) B.g.σ)
    (hA : afterAgreeM T J.M Fl.ct O.e0 B.kinds B.g.σ = .ok (y, σ2)) (rs2 : Recs) :
    CtorM T a ⟨g2, G.yss, G.cw, G.rs⟩ ⟨J.M, J.L, J.lw ++ w, J.ys ++ [y], rs2⟩ := by
  unfold CtorM
  rw [hmodel, ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_bind_ok hA]
  simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append, hg2]

omit [XHost] in
theorem jc_meas (a : IArgs T Cc) (G : Gc T) (J : Gj) (g2 : Rc T) (y : ClassCtor) (w : List (BitVec 64))
    (rs2 : Recs) (hj : J.ys.length < J.M.ctors.length) :
    measIn T a ⟨g2, G.yss, G.cw, G.rs⟩ ⟨J.M, J.L, J.lw ++ w, J.ys ++ [y], rs2⟩ + 2 ^ 39 < measFiltd T a G J := by
  simp only [measFiltd, measIn, List.length_append, List.length_singleton]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem joinC_region {k : Nat} (hk : XInfixAt code k) (nd nP : Nat) (hnP : 208 + nP ≤ nd)
    (hip : (ConLecheX86.F2.Prove.F11.InstPis.ipwEC T nP).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with")) :
    JoinCRegion T L k nd := by
  intro a R ra t G J Fl O B C s hpre hmem
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, hregs⟩ := hpre
  obtain ⟨⟨⟨hcn, hMs, hdone, hcctl, hysle, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrtA, hroom, henv⟩, hLlo, hrbx, hr12, hrbp,
      hr13, htyds⟩, ⟨hysl, hct0, htm, hasl, hLE, hErt⟩, hFi, hew, hfilt, hfvsl, hkl, hkok, hcwl, hKC, hCX, hmodel⟩,
    hM1, hrax, hlive, hrep1, hgeo1, hka1, hext1, hφ1, hext1_pk, hrt1, hroom1, henv1⟩ := hregs
  have hJ := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_infix hk
  refine runs_of_wpS_cont hJ hmem ?_
  simp only [JoinCMem, CcKnot, CcCellsOpen, CtorRoom]
  have hb24 : 24 * J.M.ctors.length < 2 ^ 64 := by have := Fl.E.isLt; omega
  rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_cct_split J.L J.lw.length J.ys.length J.M.ctors.length hcctl.1 hysl hb24, ← hr13,
    ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_cct_cells s.regs.r13.toBitVec]
  refine ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wpS_sat_pure (φ := Fl.as.length = J.M.nfs.length ∧ RdOK (tmNfs Fl.tm) (8 * Fl.as.length)) (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := Fl.as.length = J.M.nfs.length ∧
      RdOK (tmNfs Fl.tm) (8 * Fl.as.length))]
    exact entails_refl _) (fun hp3 => ?_)
  refine ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wpS_sat_pure (φ := TmOK J.M Fl.tm ∧ RdOK (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) 64) (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := TmOK J.M Fl.tm ∧
      RdOK (a.a.msa + BitVec.ofNat 64 (64 * G.cw.length)) 64)]
    exact entails_refl _) (fun hp2 => ?_)
  refine ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wpS_sat_pure (φ := RdOK a.a.rda 16 ∧ RdOK a.a.SA (24 * a.a.rd.slots.length)) (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := RdOK a.a.rda 16 ∧
      RdOK a.a.SA (24 * a.a.rd.slots.length))]
    exact entails_refl _) (fun hp1 => ?_)
  dsimp only at hcn hMs hdone hrep hgeo hka hext hφ hext_pk hrtA hroom hrbx hr12 hErt
  refine ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wpS_sat_ex (by
    conv => lhs; simp only [CsRO, sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun csw => ?_)
  refine ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wpS_sat_pure (φ := CsRep J.M.ctors csw ∧ CsLps (LocOf a.a.E J.M) J.M.ctors csw ∧
      RdOK (tmCtors Fl.tm) (8 * csw.length)) (by
    conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm (φ := CsRep J.M.ctors csw ∧
      CsLps (LocOf a.a.E J.M) J.M.ctors csw ∧ RdOK (tmCtors Fl.tm) (8 * csw.length))]
    exact entails_refl _) (fun hcs => ?_)
  have hcswl : csw.length = 3 * J.M.ctors.length := hcs.1.1
  have h3j : 3 * s.regs.rbp.toBitVec.toNat < csw.length := by rw [hrbp, hcswl]; omega
  have h3j1 : 3 * s.regs.rbp.toBitVec.toNat + 1 < csw.length := by rw [hrbp, hcswl]; omega
  rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_cs_split (tmCtors Fl.tm) s.regs.rbp.toBitVec csw h3j, List.drop_eq_getElem_cons h3j1,
    pointsToWords64RO_cons]
  have h24j : BitVec.ofNat 64 (24 * J.ys.length) = s.regs.rbp.toBitVec * 24#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, hrbp]; simp only [BitVec.toNat_ofNat]; omega
  have hrdcs : RdOK (tmCtors Fl.tm + s.regs.rbp.toBitVec * 24#64) 4 := by
    have := hcs.2.2.sub (24 * J.ys.length) 4 (by omega)
    rwa [h24j] at this
  have hrdcs1 : RdOK (tmCtors Fl.tm + s.regs.rbp.toBitVec * 24#64 + 8#64) 4 := by
    have := hcs.2.2.sub (24 * J.ys.length + 8) 4 (by omega)
    rwa [show BitVec.ofNat 64 (24 * J.ys.length + 8) = s.regs.rbp.toBitVec * 24#64 + 8#64 by
      rw [← h24j]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      ← BitVec.add_assoc] at this
  have hrd12a : RdOK (s.regs.r12.toBitVec + 24#64) 8 := by rw [hr12]; exact hp2.2.sub 24 8 (by omega)
  have hrd12b : RdOK (s.regs.r12.toBitVec + 8#64) 4 := by rw [hr12]; exact hp2.2.sub 8 4 (by omega)
  have html : Fl.tm.length = 8 := hp2.1.len
  obtain ⟨⟨-, -, hccregs, -, htop, hlo, hneed, -⟩, -⟩ := id hargs
  obtain ⟨-, hra0, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := by
    have := hneed; rw [hs0] at this; exact this
  rw [hs0] at harea
  have hr0 := s.regs.rsp.toBitVec.isLt
  have hts : (t.regs.rsp.toBitVec).toNat = s.regs.rsp.toBitVec.toNat + 152 := by
    have := t.regs.rsp.toBitVec.isLt
    have e := congrArg BitVec.toNat htsp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    omega
  have hmlive := hccregs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEl := Fl.E.isLt
  have hrl : B.g.rt.toNat ≤ a.rl.toNat := hroom.le2
  have hr13n : s.regs.r13.toBitVec.toNat = J.L.toNat + 8 + 24 * J.ys.length := by
    rw [hr13, ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_toNat_add (by omega)]; omega
  have hr13c : ∀ c, c < 24 → (s.regs.r13.toBitVec + BitVec.ofNat 64 c).toNat = J.L.toNat + 8 + 24 * J.ys.length + c :=
    fun c hc => by rw [ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_toNat_add (by omega), hr13n]
  have hw0 : WrOK s.regs.r13.toBitVec 4 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wr hra0.2.2.2 (by omega) (by omega)
  have hw4 : WrOK (s.regs.r13.toBitVec + 4#64) 4 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wr hra0.2.2.2 (by rw [hr13c 4 (by omega)]; omega)
    (by rw [hr13c 4 (by omega)]; omega)
  have hw8 : WrOK (s.regs.r13.toBitVec + 8#64) 4 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wr hra0.2.2.2 (by rw [hr13c 8 (by omega)]; omega)
    (by rw [hr13c 8 (by omega)]; omega)
  have hw12 : WrOK (s.regs.r13.toBitVec + 12#64) 4 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wr hra0.2.2.2 (by rw [hr13c 12 (by omega)]; omega)
    (by rw [hr13c 12 (by omega)]; omega)
  have hw16 : WrOK (s.regs.r13.toBitVec + 16#64) 8 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_wr hra0.2.2.2 (by rw [hr13c 16 (by omega)]; omega)
    (by rw [hr13c 16 (by omega)]; omega)
  have hsS : StackAt 152 t.regs.rsp.toBitVec := harea.guard (slack := 152) (by omega)
  have hts' : t.regs.rsp.toBitVec - BitVec.ofNat 64 152 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := hsS
  rw [hts'] at hsr hsw
  rw [← hr12, h24j]
  simp only [FrameC, Slots0]
  xrun hk
  have hMmem : J.M ∈ a.a.ms := List.mem_of_getElem? hMs
  have hext0 : a.σ.store.Ext C.g.σ.store := ConLecheX86.Model.Store.Ext.trans hext hext1
  have hext0_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
  have hwf1 : C.g.σ.store.WF2 := hrep1.1.wf2
  have ht032 : C.t0 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1 hlive
  have hdsl : ∀ h ∈ J.M.ds, LiveE C.g.σ.store h := fun h hh => ((hmlive J.M hMmem).2.2.2.2.1 h hh).ext hext0
  have harea8 : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 160) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 160 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
      at this
  refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hip
    (⟨a.S, a.B, a.fe, C.g.x, C.g.σ, C.g.φ, a.lo, a.lim, a.rb, C.g.rt, a.rl,
      ⟨tmDs Fl.tm, J.M.ds, C.t0⟩⟩ : IArgs T InstPis.IPA) ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed
    ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hxargs => trivial
  case hmem =>
    delta IAt
    dsimp only [InstPis.ipSig]
    xent
  case h14 => show s.regs.r14.toBitVec = a.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = a.B; rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, ?_, hlive, hdsl⟩
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      have := htm.npc
      have hn := htm.nds
      simp only [TmNPc, lo32] at this
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
        this, hn]
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax, Nat.mod_eq_of_lt ht032,
        Nat.mod_eq_of_lt (Nat.lt_trans ht032 (by decide))]
  case hrep => exact hrep1
  case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ htop)
  case hlo => exact hlo
  case hneed => show a.lo.toNat + (nP + 48) + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom1
  case hacc => exact hka1
  case hracc => exact ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_roomAcc_mono hra0 (Nat.le_trans hrtA hrt1) hroom1.le2
  case hxacc => trivial
  case harea => exact harea8
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_end_any hm' (by xent)
  case hret =>
    intro s2 v σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv2
    have henv2' : x2.env = C.g.x.env := henv2
    delta IAt
    dsimp only [InstPis.ipSig]
    cases v with
    | none =>
      have hr0 : s2.regs.rax.toBitVec.toNat = 0 := hres2
      xrun hk
      ·
        xend
        exact jc_ec_out_end T ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 rfl hkept (ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_end_any hm (by xent))
      all_goals
        exfalso
        have hne : (s2.regs.rax.toBitVec == 0#64) = false := by assumption
        exact beq_eq_false_iff_ne.1 hne (BitVec.eq_of_toNat_eq (by rw [hr0]; rfl))
    | some tyD =>
      obtain ⟨hr0, hlive2⟩ := hres2
      have hr0' : s2.regs.rax.toBitVec.toNat = tyD := hr0
      have htyb := handle_bounds hrep2.1.wf2.toWF hlive2.node.choose_spec
      xrun hk
      · exfalso
        have heq : s2.regs.rax.toBitVec = 0#64 := by assumption
        have h0 : tyD = 0 := by rw [← hr0', heq]; rfl
        have h1 := htyb.1
        rw [h0] at h1
        exact absurd h1 (by decide)
      xcut (.ctor ⟨⟨σ2, x2, φ2, rt2⟩, G.yss, G.cw, G.rs⟩
        ⟨J.M, J.L, J.lw ++ [BitVec.setWidth 32 (csw[3 * s.regs.rbp.toBitVec.toNat + 1]'h3j1) ++
            BitVec.setWidth 32 (csw.getD (3 * s.regs.rbp.toBitVec.toNat) 0#64),
          BitVec.setWidth 32 (BitVec.ofNat 64 O.e0.ty) ++ BitVec.setWidth 32 s2.regs.rax.toBitVec, B.KA],
         J.ys ++ [⟨Fl.ct.1, Fl.ct.2, B.kinds, tyD, O.e0.ty⟩],
         J.rs2 ++ [(Fl.E, Fl.ew), (B.KA, B.kinds.map kindWord), (B.CX, B.cw)]⟩)
      ·
        have hrt2' : C.g.rt.toNat ≤ rt2.toNat := hrt2
        have he0 : O.e0.ty < 2 ^ 32 := by
          have hmem0 : O.e0 ∈ J.M.nfs := (List.mem_filter.1 (by rw [hfilt]; exact List.mem_cons_self)).1
          exact ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1 (((hmlive J.M hMmem).2.1 _ hmem0).ext hext0)
        have hcct := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_cct csw J.M.ctors s.regs.rbp.toBitVec.toNat (by rw [hrbp]; exact hysl) h3j1 hcs.1 Fl.ct
          (by rw [hrbp]; exact hct0) B.kinds tyD O.e0.ty s2.regs.rax.toBitVec hr0' htyb.2 he0 B.KA
        have hA := jc_after T J.M Fl.ct O.e0 B.kinds B.g.σ C.g.σ σ2 C.t0 tyD hM1 hM2
        refine ⟨⟨htsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ⟨hcn, hMs, hdone,
          CctlPart.snoc (CctlPart.mono hcctl (fun r hr => List.mem_append_left _ hr)) hcct (by simp)
            (hkl.trans hfvsl) hkok, ?_,
          ⟨hrep2, jc_igeom_trans T (jc_igeom_trans T hgeo hgeo1) hgeo2, hka2, ConLecheX86.Model.Store.Ext.trans hext0 hext2,
            Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext0 hext2 hext0_pk hext2_pk), Nat.le_trans hrtA (Nat.le_trans hrt1 hrt2'), hroom2,
            henv2'.trans (henv1.trans henv)⟩,
          hLlo, hrbx, hr12, ?_, ?_, TyDsLive.snoc (TyDsLive.ext (ConLecheX86.Model.Store.Ext.trans hext1 hext2) htyds) hlive2⟩,
          jc_model T a G J Fl O B _ σ2 ⟨σ2, x2, φ2, rt2⟩ rfl _ hmodel hA _, ?_⟩
        · show (J.ys ++ [_]).length ≤ J.M.ctors.length
          rw [List.length_append, List.length_singleton]; omega
        · show (s.regs.rbp.toBitVec + 1#64).toNat = (J.ys ++ [_]).length
          rw [List.length_append, List.length_singleton, ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_toNat_add (by omega), hrbp]
        · show s.regs.r13.toBitVec + 24#64 = J.L + BitVec.ofNat 64 (8 + 24 * (J.ys ++ [_]).length)
          rw [hr13, BitVec.add_assoc, List.length_append, List.length_singleton]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · show J.L.toNat + 8 + 24 * J.M.ctors.length ≤ rt2.toNat
          omega
      ·
        have hrt2' : C.g.rt.toNat ≤ rt2.toNat := hrt2
        have hewl : Fl.ew.length ≤ J.M.nfs.length := by rw [hew]; exact ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_ew _ _ _
        have hm1 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_frame hm (by xent) (Entails.of_eq (ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_cct_words s.regs.r13.toBitVec
          (BitVec.setWidth 32 (csw.getD (3 * s.regs.rbp.toBitVec.toNat) 0#64))
          (BitVec.setWidth 32 (csw[3 * s.regs.rbp.toBitVec.toNat + 1]'h3j1))
          (BitVec.setWidth 32 s2.regs.rax.toBitVec) (BitVec.setWidth 32 (BitVec.ofNat 64 O.e0.ty)) B.KA))
        have hm2 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_frame hm1 (by xent) (ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_slots_close s.regs.rsp.toBitVec
          (tmCtors Fl.tm + s.regs.rbp.toBitVec * 24#64) Fl.E (BitVec.ofNat 64 Fl.ew.length) O.P
          (BitVec.ofNat 64 O.ihs.length) O.F B.KA (BitVec.ofNat 64 O.e0.ty) B.CX)
        have hm3 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_frame hm2 (by xent) (ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_cs_close h3j1 hcs)
        rw [hr12] at hm3
        have hm4 := SepProp.Satisfies.mono (ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_cells_close hMs hp1 hp2 hp3 _) (SepProp.Satisfies.mono (by xent) hm3)
        have hm5 := ConLecheX86.Prove.F11.G4T.ClassesCtors.jc_frame hm4 (by xent) (jc_room T a G J Fl O B ⟨σ2, x2, φ2, rt2⟩
          ⟨Fl.ct.1, Fl.ct.2, B.kinds, tyD, O.e0.ty⟩
          [BitVec.setWidth 32 (csw[3 * s.regs.rbp.toBitVec.toNat + 1]'h3j1) ++
              BitVec.setWidth 32 (csw.getD (3 * s.regs.rbp.toBitVec.toNat) 0#64),
            BitVec.setWidth 32 (BitVec.ofNat 64 O.e0.ty) ++ BitVec.setWidth 32 s2.regs.rax.toBitVec, B.KA]
          s.regs.r13.toBitVec C.g.rt hr13 hcctl.1 rfl hysl hLE hErt hewl
          hkl hcwl hKC hCX hrt1 hrt2')
        simp only [CtorMem, FrameC, Slots0, CcKnot]
        xsep hm5
      ·
        exact jc_meas T a G J _ _ _ _ hysl

end ConLecheX86.F2.Prove.F11.G4T.ClassesCtors

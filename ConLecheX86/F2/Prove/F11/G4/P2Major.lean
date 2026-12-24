import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.F11.G4.PiecesCode
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.G4.P5Lend
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P2.Major
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P2

open_if_ns ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11.G4.P2
open ConLecheX86.F2.Prove.F11.G4.PiecesCode (code)

/-- `mkAppN` over an append is the two applications in turn (the text's two `mk_app_n` calls). -/
theorem mkAppN_append {σ : Type} [IndCtx σ] (f : Handle) (xs ys : List Handle) :
    (mkAppNF2 f (xs ++ ys) : AM σ Handle) = (do let g ← mkAppNF2 f xs; mkAppNF2 g ys) := by
  induction xs generalizing f with
  | nil => simp only [List.nil_append, mkAppNF2, pure_bind]
  | cons a as ih => simp only [List.cons_append, mkAppNF2, ih, bind_assoc]

theorem frame5 {lo r : BitVec 64} (h : lo.toNat + 40 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 40#64) 8 ∗ (memRegion (r - 32#64) 8 ∗
      (memRegion (r - 24#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        (memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 40#64).toNat - lo.toNat))))) := by
  have hr := r.isLt
  rw [memRegion_split_below (n := 40) h]
  have hs : ∀ (b : BitVec 64) (k : Nat), k + 8 ≤ 2 ^ 64 → memRegion b (8 + k) = memRegion b 8 ∗
      memRegion (b + BitVec.ofNat 64 8) k := fun b k hk => memRegion_split b 8 k (by lia)
  rw [show (40 : Nat) = 8 + 32 from rfl, hs _ 32 (by decide), show (32 : Nat) = 8 + 24 from rfl, hs _ 24 (by decide),
    show (24 : Nat) = 8 + 16 from rfl, hs _ 16 (by decide), show (16 : Nat) = 8 + 8 from rfl, hs _ 8 (by decide)]
  have e0 : r - BitVec.ofNat 64 (8 + (8 + (8 + (8 + 8)))) = r - 40#64 := rfl
  have e3 : r - 40#64 + BitVec.ofNat 64 8 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e5 : r - 24#64 + BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e6 : r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e7 : r.toNat - (8 + (8 + (8 + (8 + 8)))) - lo.toNat = (r - 40#64).toNat - lo.toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e0, e3, e4, e5, e6, e7]
  simp only [sepConj_assoc]

section Model
variable (T : TierI)

theorem maj_none1 {g : ClassGen} {M : TargetMajor} {c d : Nat} {σ0 σ1 σ2 : RState} {fty : Handle}
    (h1 : @exprGetDF2 RState T.I g.formerTys c σ0 = .ok (fty, σ1))
    (h2 : @instPisWithF2 RState T.I M.ds fty σ1 = .ok (none, σ2)) :
    @majorAfter RState T.I g M c d σ0 = .ok (none, σ2) := by
  unfold majorAfter
  rw [RM.bind_ok h1, RM.bind_ok h2]; rfl

theorem maj_none2 {g : ClassGen} {M : TargetMajor} {c d : Nat} {σ0 σ1 σ2 σ3 : RState} {fty ty : Handle}
    (h1 : @exprGetDF2 RState T.I g.formerTys c σ0 = .ok (fty, σ1))
    (h2 : @instPisWithF2 RState T.I M.ds fty σ1 = .ok (some ty, σ2))
    (h3 : @openPisAtFvarsFF2 RState T.I M.nIdx ty d σ2 = .ok (none, σ3)) :
    @majorAfter RState T.I g M c d σ0 = .ok (none, σ3) := by
  unfold majorAfter
  rw [RM.bind_ok h1, RM.bind_ok h2]
  try dsimp only
  rw [RM.bind_ok h3]; rfl

theorem maj_some {g : ClassGen} {M : TargetMajor} {c d : Nat} {σ0 σ1 σ2 σ3 σ4 σ5 σ6 : RState}
    {fty ty leaf hd r1 maj : Handle} {ifs : List Handle}
    (h1 : @exprGetDF2 RState T.I g.formerTys c σ0 = .ok (fty, σ1))
    (h2 : @instPisWithF2 RState T.I M.ds fty σ1 = .ok (some ty, σ2))
    (h3 : @openPisAtFvarsFF2 RState T.I M.nIdx ty d σ2 = .ok (some (ifs, leaf), σ3))
    (h4 : @internConstEF2 RState T.I M.ind M.lvls σ3 = .ok (hd, σ4))
    (h5 : @mkAppNF2 RState T.I hd M.ds σ4 = .ok (r1, σ5))
    (h6 : @mkAppNF2 RState T.I r1 ifs σ5 = .ok (maj, σ6)) :
    @majorAfter RState T.I g M c d σ0 = .ok (some (ifs, maj), σ6) := by
  have h4' : @internEF2 RState T.I (.const M.ind M.lvls) σ3 = .ok (hd, σ4) := h4
  unfold majorAfter
  rw [RM.bind_ok h1, RM.bind_ok h2]
  try dsimp only
  rw [RM.bind_ok h3]
  try dsimp only
  rw [RM.bind_ok h4', @mkAppN_append RState T.I, bind_assoc, RM.bind_ok h5, RM.bind_ok h6]; rfl

end Model

theorem lends_hsRO' [XHost] (L : BitVec 64) (hs : List Handle) (hlt : ∀ x ∈ hs, x < 2 ^ 32)
    (hrd : RdOK L (4 * hs.length)) :
    Lends (IbList L (hs.map (BitVec.ofNat 32))) (HsRO L hs) := by
  rw [P1.hsRO_eq, pure_sepConj_of_true ⟨hlt, hrd⟩]
  exact lends_words32 _ _

/-- **The index fvars made**: the list `ib_open_pis` left at `r` inside the junk `[rt, rt')` give `RoomHas` of
their `HsOut`. -/
theorem maj_out [XHost] {rt r rt' : BitVec 64} {ifs : List Handle}
    (h1 : rt.toNat ≤ r.toNat) (h2 : r.toNat + 4 * ifs.length ≤ rt'.toNat)
    (hlt : ∀ x ∈ ifs, x < 2 ^ 32) (hrd : RdOK r (4 * ifs.length)) :
    memRegion rt (r.toNat - rt.toNat) ∗ IbList r (ifs.map (BitVec.ofNat 32)) ∗
      memRegion (r + BitVec.ofNat 64 (4 * ifs.length)) (rt'.toNat - (r.toNat + 4 * ifs.length)) ⊢
    RoomHas rt rt' (P1.HsOut r ifs) := by
  have hb := rt'.isLt
  have hX : (r + BitVec.ofNat 64 (4 * ifs.length)).toNat = r.toNat + 4 * ifs.length := toNat_add_of (by lia)
  have hxo := hsOut_of hlt hrd
  unfold RoomHas
  refine entails_trans ?_ (sepExists_intro (memRegion rt (r.toNat - rt.toNat) ∗
    memRegion (r + BitVec.ofNat 64 (4 * ifs.length)) (rt'.toNat - (r.toNat + 4 * ifs.length))))
  refine Entails.pure_right ?_ ?_
  · refine entails_trans (sepConj_mono (hsOut_memRegion r ifs (by lia)) (entails_refl _)) ?_
    rw [mr_as (a := r) (b := r + BitVec.ofNat 64 (4 * ifs.length)) (n := 4 * ifs.length) (by lia),
      show rt'.toNat - (r.toNat + 4 * ifs.length) =
        rt'.toNat - (r + BitVec.ofNat 64 (4 * ifs.length)).toNat by rw [hX],
      ← junk_join (a := rt) (b := r + BitVec.ofNat 64 (4 * ifs.length)) (c := rt') (by lia) (by lia),
      ← junk_join (a := rt) (b := r) (c := r + BitVec.ofNat 64 (4 * ifs.length)) h1 (by lia)]
    exact Entails.of_eq (by ac_rfl)
  · simp only [IbList]
    refine entails_trans (Entails.of_eq ?_) (sepConj_mono hxo (entails_refl (memRegion rt (r.toNat - rt.toNat) ∗
      memRegion (r + BitVec.ofNat 64 (4 * ifs.length)) (rt'.toNat - (r.toNat + 4 * ifs.length)))))
    ac_rfl

theorem sat_replace' {m : DataMem} {P X Y F : SepProp} (h : X ⊢ Y) (hm : m ⊨ P) (hP : P ⊢ X ∗ F) : m ⊨ Y ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans hP (sepConj_mono_left h)) hm

theorem isSome_N {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.decodeN h).isSome) :
    (st'.decodeN h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeN_ext hx hn]; rfl

theorem isSome_Ls {st st' : Store} (hx : st.Ext st') {h : Handle} (hd : (st.decodeLs h).isSome) :
    (st'.decodeLs h).isSome := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
  rw [ConLecheX86.Link.decodeLs_ext hx hn]; rfl

/-- A TMAJ read-only refolded (its words `tm` were opened for the reads). -/
theorem tmaj_fold [XHost] (A : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64))
    (hT : TmOK M tm ∧ RdOK A 64) :
    ((A ↦₆₄ᵣ* tm) ∗ HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗
      NfsTblRO (tmNfs tm) M.nfs) ⊢ TmajRO A M := by
  refine SepProp.entails_trans ?_ (sepExists_intro (P := fun tm => TmajROw A M tm) tm)
  simp only [TmajROw, pure_sepConj_of_true hT]
  exact entails_refl _

variable [XHost] (T : TierI)

inductive Cut | entry

def cuts (nd : Nat) (a : IArgs T MajA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_gen_major"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (majorIC T nd).args a s ∧ (majorIC T nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((majorIC T nd).pre a t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd nb : Nat) (hnb : nb + 16 ≤ nd)
    (hgd : (ConLecheX86.F2.Prove.F11.G4.P1.getDC T nb).Meets 0 (Kraken.Labels.label! "ib_gen_get_d"))
    (hip : (ConLecheX86.F2.Prove.F11.G4.instPisWithIC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (han : (ConLecheX86.F2.Prove.F11.G4.mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (a : IArgs T MajA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd a R ra t).Region ((majorIC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hcx, hgl, htl⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 48) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  refine wpS_sat_pure (by
    conv =>
      lhs
      simp only [majorIC, majSig]
      delta ibC MachineData.noMem
      dsimp only
      simp only [GRO, GROw, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hGf => ?_)
  have hGrd' : RdOK s.regs.rdi.toBitVec 64 := hdi ▸ hGf.2.1
  have hgw : a.a.q.gw.length = 8 := hGf.1.len
  refine wpS_sat_ex (by
    conv => lhs; simp only [TmajRO, sepExists_sepConj, sepConj_sepExists]
    exact entails_refl _) (fun tm => ?_)
  refine wpS_sat_pure (by
    conv => lhs; simp only [TmajROw, sepConj_assoc, sepConj_pure_left_comm]
    exact entails_refl _) (fun hTm => ?_)
  have hTrd : RdOK s.regs.rsi.toBitVec 64 := hsi ▸ hTm.2
  have htw : tm.length = 8 := hTm.1.len
  rw [← hsi, ← hdi, ← hsp, frame5 h40]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hr0 := s.regs.rsp.toBitVec.isLt
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hnc : (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.q.gw.getD 0 0#64 >>> 32))).toNat =
      a.a.g.formerTys.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hGf.1.nformers]
    exact hGf.1.ncls
  xcallI hgd with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
      ⟨gFormers a.a.q.gw, a.a.g.formerTys, a.a.c⟩⟩ : IArgs T P1.GetDA) (frame := F1)
  case hmem =>
    delta IAt
    dsimp only
    simp only [P1.getDSig]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨rfl, hnc, hdx, hgl.formers⟩
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (nb + 16) + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea => exact harea'
  case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · exact end_any' hm' (by xent)
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    change @exprGetDF2 RState T.I a.a.g.formerTys a.a.c a.σ = .ok (v, σ1) at hM1
    change resH v σ1 _ at hres1
    change KRep T.V a.fe x1 σ1 at hrep1
    obtain ⟨hraxv, hlv⟩ := hres1
    change s1.regs.rax.toBitVec.toNat = v at hraxv
    delta IAt
    dsimp only
    simp only [P1.getDSig]
    xrun hk
    have hwf1 := hrep1.1.wf2
    have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf1 hlv
    have hdv : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hraxv, Nat.mod_eq_of_lt hv32,
        Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
    have hnp : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))).toNat = a.a.M.ds.length := by
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), hTm.1.nds]
      exact hTm.1.npc
    have hdsl : ∀ h ∈ a.a.M.ds, LiveE σ1.store h := fun h hh => LiveE.ext hext1 (htl.2 h hh)
    xcallI hip with (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
        ⟨tmDs tm, a.a.M.ds, v⟩⟩ : IArgs T G4.IpA) (frame := F2)
    case hmem =>
      delta IAt
      dsimp only
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨rfl, hnp, hdv, hlv, hdsl⟩
    case hrep => exact hrep1
    case htop => exact Nat.le_trans hφ1 hφ
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hroom => exact hroom1
    case hacc => exact hka1
    case hracc => exact hra.mono hrt1 hroom1.le2
    case hxacc => trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14'
      · rw [F7.callEntry_r15]; exact h15'
      · exact end_any' hm' (by xent)
    case hret =>
      intro s2 v2 σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2
      change @instPisWithF2 RState T.I a.a.M.ds v σ1 = .ok (v2, σ2) at hM2
      change resOH v2 σ2 _ at hres2
      change KRep T.V a.fe x2 σ2 at hrep2
      rcases v2 with _ | ty
      ·
        have hrax : s2.regs.rax.toBitVec.toNat = 0 := hres2
        delta IAt
        dsimp only
        xrun hk
        · rename_i hnz
          exfalso
          have h0 : s2.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrax)
          rw [h0] at hnz
          simp at hnz
        · xend
          refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ2 x2 φ2 rt2 ?_ rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
            ⟨maj_none1 T hM1 hM2, ⟨rfl, rfl⟩, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2, hka2,
              ConLecheX86.Model.Store.Ext.trans hext1 hext2, Nat.le_trans hφ2 hφ1, (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk), Nat.le_trans hrt1 hrt2, hroom2⟩ ?_
          · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
            rw [hsp]
          · rw [← hsp, frame5 h40]
            simp only [majSig]
            rw [hsi, hdi] at hm
            have hm2 := sat_replace' (tmaj_fold a.a.ci a.a.M tm hTm) hm (by xent)
            rw [← junk_join (a := a.rt) hrt1 hrt2]
            simp only [GRO, GROw]
            rw [pure_sepConj_of_true hGf]
            xsep hm2
      · obtain ⟨hraxt, hlt⟩ := hres2
        change s2.regs.rax.toBitVec.toNat = ty at hraxt
        have hwf2 := hrep2.1.wf2
        have ht32 : ty < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf2 hlt
        have htpos := ConLecheX86.Prove.F11.G4.P2.LiveE.pos hwf2.toWF hlt
        delta IAt
        dsimp only
        xrun hk
        rotate_left
        · have hz : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
          exfalso
          have h0 := congrArg BitVec.toNat hz
          rw [BitVec.toNat_setWidth, hraxt, Nat.mod_eq_of_lt ht32] at h0
          simp only [BitVec.toNat_ofNat] at h0
          simp only [Handle] at *
          lia
        have hni : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 32))).toNat = a.a.M.nIdx := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          exact hTm.1.nidx
        have hdt : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = ty := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hraxt, Nat.mod_eq_of_lt ht32,
            Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))]
        xcallI hop with (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
            ⟨a.a.M.nIdx, ty, a.a.d⟩⟩ : IArgs T OpA) (frame := F3)
        case hmem =>
          delta IAt
          dsimp only
          xent
        case h14 => exact h14
        case h15 => exact h15
        case hregs => exact ⟨hni, hdt, hcx, hlt⟩
        case hrep => exact hrep2
        case htop => exact Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ)
        case hlo => exact hlim
        case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hroom => exact hroom2
        case hacc => exact hka2
        case hracc => exact hra.mono (Nat.le_trans hrt1 hrt2) hroom2.le2
        case hxacc => trivial
        case harea => exact harea'
        case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14'
          · rw [F7.callEntry_r15]; exact h15'
          · exact end_any' hm' (by xent)
        case hret =>
          intro s3 v3 σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3
          change @openPisAtFvarsFF2 RState T.I a.a.M.nIdx ty a.a.d σ2 = .ok (v3, σ3) at hM3
          change resOpen v3 σ3 _ at hres3
          change KRep T.V a.fe x3 σ3 at hrep3
          rcases v3 with _ | ⟨ifs, leaf⟩
          · have hrax : s3.regs.rax.toBitVec.toNat = 0 := hres3
            delta IAt
            dsimp only
            xrun hk
            · rename_i hnz
              exfalso
              have h0 : s3.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrax)
              rw [h0] at hnz
              simp at hnz
            · xend
              refine ConLecheX86.F2.Prove.F11.ibC.out_ret T none σ3 x3 φ3 rt3 ?_ rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
                ⟨maj_none2 T hM1 hM2 hM3, ⟨rfl, rfl⟩, hrep3, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hgeo3,
                  hka3, ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext3, Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1), (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk),
                  Nat.le_trans (Nat.le_trans hrt1 hrt2) hrt3, hroom3⟩ ?_
              · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
                rw [hsp]
              · rw [← hsp, frame5 h40]
                simp only [majSig]
                rw [hsi, hdi] at hm
                have hm2 := sat_replace' (tmaj_fold a.a.ci a.a.M tm hTm) hm (by xent)
                rw [← junk_join (a := a.rt) (Nat.le_trans hrt1 hrt2) hrt3, ← junk_join (a := a.rt) hrt1 hrt2]
                simp only [GRO, GROw]
                rw [pure_sepConj_of_true hGf]
                xsep hm2
          · obtain ⟨hraxl, hll, hifs⟩ := hres3
            change s3.regs.rax.toBitVec.toNat = leaf at hraxl
            have hwf3 := hrep3.1.wf2
            have hl32 : leaf < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf3 hll
            have hlpos := ConLecheX86.Prove.F11.G4.P2.LiveE.pos hwf3.toWF hll
            delta IAt
            dsimp only
            refine wpS_sat_pure (by
              conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
              exact entails_refl _) (fun hifl => ?_)
            xrun hk
            rotate_left
            · have hz : BitVec.setWidth 32 s3.regs.rax.toBitVec = 0#32 := by assumption
              exfalso
              have h0 := congrArg BitVec.toNat hz
              rw [BitVec.toNat_setWidth, hraxl, Nat.mod_eq_of_lt hl32] at h0
              simp only [BitVec.toNat_ofNat] at h0
              simp only [Handle] at *
              lia
            have hext3' := ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext3
            have hext3'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans (ConLecheX86.Model.Store.Ext.trans hext1 hext2) hext3 (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk) hext3_pk)
            have hφ3' : φ3 ≤ fuelTop := Nat.le_trans hφ3 (Nat.le_trans hφ2 (Nat.le_trans hφ1 hφ))
            have hind : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 0))).toNat = a.a.M.ind := by
              rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
              exact hTm.1.ind
            have hlvl : (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 0 0#64 >>> 32))).toNat = a.a.M.lvls := by
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
              exact hTm.1.lvls
            xcallK hmc with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ⟨a.a.M.ind, a.a.M.lvls⟩⟩ :
                KArgs T.V NuArgs) (frame := F4)
            case hmem =>
              simp only [ConLecheX86.F2.Prove.F7.KAt]
              xent
            case h14 => exact h14
            case h15 => exact h15
            case hregs => exact ⟨hind, hlvl, isSome_N hext3' htl.1.1, isSome_Ls hext3' htl.1.2⟩
            case hrep => exact hrep3
            case hn => exact hφ3'
            case htop => exact hφ3'
            case hlo => exact hlim
            case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            case hacc => exact hka3
            case hxacc => trivial
            case harea => exact harea'
            case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
            case hdf => first | rfl | exact hdf
            case hend =>
              intro ra' a' s' hg' hm'
              refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
              · rw [F7.callEntry_r14]; exact h14'
              · rw [F7.callEntry_r15]; exact h15'
              · exact end_any' hm' (by xent)
            case hret =>
              intro s4 hd σ4 x4 φ4 hM4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
              change @internConstEF2 RState T.I a.a.M.ind a.a.M.lvls σ3 = .ok (hd, σ4) at hM4
              change resH hd σ4 _ at hres4
              change KRep T.V a.fe x4 σ4 at hrep4
              obtain ⟨hraxd, hld⟩ := hres4
              change s4.regs.rax.toBitVec.toNat = hd at hraxd
              have hwf4 := hrep4.1.wf2
              have hd32 : hd < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf4 hld
              have hdd : (BitVec.setWidth 64 (BitVec.setWidth 32 s4.regs.rax.toBitVec)).toNat = hd := by
                rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hraxd, Nat.mod_eq_of_lt hd32,
                  Nat.mod_eq_of_lt (Nat.lt_trans hd32 (by decide))]
              have hext4' := ConLecheX86.Model.Store.Ext.trans hext3' hext4
              have hext4'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext3' hext4 hext3'_pk hext4_pk)
              have hφ4' : φ4 ≤ fuelTop := Nat.le_trans hφ4 hφ3'
              simp only [ConLecheX86.F2.Prove.F7.KAt]
              xrun hk
              have hz0 : tmDs tm + BitVec.ofNat 64 (4 * 0) = tmDs tm := by simp
              xcallK han with (⟨a.S, a.B, a.fe, x4, σ4, φ4, false, a.lo, a.lim, ⟨hd, tmDs tm, 0, a.a.M.ds⟩⟩ :
                  KArgs T.V G4.AnA) (frame := F5)
              case hmem =>
                simp only [ConLecheX86.F2.Prove.F7.KAt]
                rw [hz0]
                xent
              case h14 => exact h14
              case h15 => exact h15
              case hregs =>
                refine ⟨hdd, rfl, rfl, ?_, hld, fun c hc => LiveE.ext hext4' (htl.2 c hc)⟩
                show a.a.M.ds.length =
                  (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 0))).toNat - 0
                rw [hnp]; lia
              case hrep => exact hrep4
              case hn => exact hφ4'
              case htop => exact hφ4'
              case hlo => exact hlim
              case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka3 hgeo4
              case hxacc => trivial
              case harea => exact harea'
              case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
              case hdf => first | rfl | exact hdf
              case hend =>
                intro ra' a' s' hg' hm'
                refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
                · rw [F7.callEntry_r14]; exact h14'
                · rw [F7.callEntry_r15]; exact h15'
                · exact end_any' hm' (by xent)
              case hret =>
                intro s5 r1 σ5 x5 φ5 hM5 hres5 hrep5 hgeo5 hext5 hφ5 hext5_pk
                change @mkAppNF2 RState T.I hd a.a.M.ds σ4 = .ok (r1, σ5) at hM5
                change resH r1 σ5 _ at hres5
                change KRep T.V a.fe x5 σ5 at hrep5
                obtain ⟨hrax1, hl1⟩ := hres5
                change s5.regs.rax.toBitVec.toNat = r1 at hrax1
                have hwf5 := hrep5.1.wf2
                have hr32 : r1 < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf5 hl1
                have hdr1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s5.regs.rax.toBitVec)).toNat = r1 := by
                  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hrax1, Nat.mod_eq_of_lt hr32,
                    Nat.mod_eq_of_lt (Nat.lt_trans hr32 (by decide))]
                have hext5' := ConLecheX86.Model.Store.Ext.trans hext4' hext5
                have hext5'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext4' hext5 hext4'_pk hext5_pk)
                have hφ5' : φ5 ≤ fuelTop := Nat.le_trans hφ5 hφ4'
                have hlv3 : ∀ f ∈ ifs, LiveE σ3.store f := fun f hf => by
                  obtain ⟨i, ty', hv, -⟩ := hifs f hf
                  show (σ3.store.viewE? f).isSome = true
                  rw [hv]; rfl
                have hlt32 : ∀ f ∈ ifs, f < 2 ^ 32 := fun f hf => ConLecheX86.F2.Prove.F7.LiveE.lt32 hwf3 (hlv3 f hf)
                simp only [ConLecheX86.F2.Prove.F7.KAt, RoomWith]
                refine wpS_sat_pure (by
                  conv => lhs; simp only [sepConj_assoc, sepConj_pure_left_comm]
                  exact entails_refl _) (fun hrw => ?_)
                have hrt3l : rt3.toNat ≤ a.rl.toNat := hroom3.le2
                have hrt2a : a.rt.toNat ≤ rt2.toNat := Nat.le_trans hrt1 hrt2
                have hrdI : RdOK s3.regs.rdx.toBitVec (4 * ifs.length) :=
                  rd_in hra.2.2.2 (by lia) (by have := a.rl.isLt; have := a.rt.isLt; lia)
                xrun hk
                refine ConLecheX86.F2.Prove.F11.G4.P5.Lend.wpS_callK_lend T.V (fun _ => X86WP.tgt_label) han
                  (⟨a.S, a.B, a.fe, x5, σ5, φ5, false, a.lo, a.lim, ⟨r1, s3.regs.rdx.toBitVec, 0, ifs⟩⟩ :
                    KArgs T.V G4.AnA)
                  (Own := IbList s3.regs.rdx.toBitVec (ifs.map (BitVec.ofNat 32)))
                  (Lent := HsRO s3.regs.rdx.toBitVec ifs) (N := emp) (F := ?F6)
                  (lends_hsRO' _ ifs hlt32 hrdI) ?hlx (T.cells_noRO a.S a.B) SepProp.NoRO.emp ?hmem ?h14 ?h15
                  ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
                case hlx => show HsRO (s3.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * 0)) ifs = HsRO _ ifs; simp
                case hmem => xent
                case h14 => exact h14
                case h15 => exact h15
                case hregs =>
                  refine ⟨hdr1, rfl, rfl, ?_, hl1, fun c hc => LiveE.ext (ConLecheX86.Model.Store.Ext.trans hext4 hext5) (hlv3 c hc)⟩
                  show ifs.length =
                    (BitVec.setWidth 64 (BitVec.setWidth 32 (tm.getD 1 0#64 >>> 32))).toNat - 0
                  rw [hni, hifl]; lia
                case hrep => exact hrep5
                case hn => exact hφ5'
                case htop => exact hφ5'
                case hlo => exact hlim
                case hneed => show a.lo.toNat + nd + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                case hacc => exact ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) (ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka3 hgeo4) hgeo5
                case hxacc => trivial
                case harea => exact harea'
                case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                case hdf => first | rfl | exact hdf
                case hend =>
                  intro ra' a' s' hg' hm'
                  refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
                  · rw [F7.callEntry_r14]; exact h14'
                  · rw [F7.callEntry_r15]; exact h15'
                  · exact end_any' hm' (by xent)
                case hret =>
                  intro s6 maj σ6 x6 φ6 hM6 hres6 hrep6 hgeo6 hext6 hφ6 hext6_pk
                  change @mkAppNF2 RState T.I r1 ifs σ5 = .ok (maj, σ6) at hM6
                  change resH maj σ6 _ at hres6
                  change KRep T.V a.fe x6 σ6 at hrep6
                  obtain ⟨hraxm, hlm⟩ := hres6
                  change s6.regs.rax.toBitVec.toNat = maj at hraxm
                  have hm32 : maj < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep6.1.wf2 hlm
                  have hdm : (BitVec.setWidth 64 (BitVec.setWidth 32 s6.regs.rax.toBitVec)).toNat = maj := by
                    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hraxm, Nat.mod_eq_of_lt hm32,
                      Nat.mod_eq_of_lt (Nat.lt_trans hm32 (by decide))]
                  dsimp only
                  xrun hk
                  xend
                  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T (some (ifs, maj)) σ6 x6 φ6 rt3 ?_ rfl ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
                    ⟨maj_some T hM1 hM2 hM3 hM4 hM5 hM6,
                      ⟨hdm, hlm, fun h hh => LiveE.ext (ConLecheX86.Model.Store.Ext.trans (ConLecheX86.Model.Store.Ext.trans hext4 hext5) hext6) (hlv3 h hh)⟩, hrep6,
                      ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2) hgeo3)
                        (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T (ConLecheX86.F2.Prove.F7.KGeom.trans (V := T.V) (ConLecheX86.F2.Prove.F7.KGeom.trans (V := T.V) hgeo4 hgeo5) hgeo6)),
                      ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) (ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) (ConLecheX86.F2.Prove.F7.KAcc.of_geom (V := T.V) hka3 hgeo4) hgeo5) hgeo6,
                      ConLecheX86.Model.Store.Ext.trans hext5' hext6,
                      Nat.le_trans hφ6 (Nat.le_trans hφ5 (Nat.le_trans hφ4 (Nat.le_trans hφ3 (Nat.le_trans hφ2 hφ1)))), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext5' hext6 hext5'_pk hext6_pk),
                      Nat.le_trans hrt2a hrt3, hroom3⟩ ?_
                  · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
                    rw [hsp]
                  · rw [← hsp, frame5 h40]
                    simp only [majSig]
                    rw [hsi, hdi] at hm
                    have hm2 := sat_replace' (tmaj_fold a.a.ci a.a.M tm hTm) hm (by xent)
                    have hj := maj_out (rt := a.rt) (r := s3.regs.rdx.toBitVec) (rt' := rt3) (ifs := ifs)
                      (by lia) hrw.2 hlt32 hrdI
                    rw [← junk_join (a := a.rt) (b := rt2) (c := s3.regs.rdx.toBitVec) hrt2a hrw.1,
                      ← junk_join (a := a.rt) (b := rt1) (c := rt2) hrt1 hrt2] at hj
                    have hm3 := sat_replace' hj hm2 (by xent)
                    rw [pure_sepConj_of_true (show ifs.length = a.a.M.nIdx ∧
                      InRoom a.rt rt3 s3.regs.rdx.toBitVec (4 * ifs.length) from ⟨hifl, by lia, hrw.2⟩)]
                    simp only [GRO, GROw]
                    rw [pure_sepConj_of_true hGf]
                    xsep hm3

theorem major_meets_code {k : Nat} (hk : XInfixAt code k) (nd nb : Nat) (hnb : nb + 16 ≤ nd)
    (hgd : (ConLecheX86.F2.Prove.F11.G4.P1.getDC T nb).Meets 0 (Kraken.Labels.label! "ib_gen_get_d"))
    (hip : (ConLecheX86.F2.Prove.F11.G4.instPisWithIC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (han : (ConLecheX86.F2.Prove.F11.G4.mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n")) :
    (majorIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_major") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label
    (fun | .entry => r_entry T hk nd nb hnb hgd hip hop hmc han x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.G4.P2.Major

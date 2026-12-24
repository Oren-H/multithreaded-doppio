import ConLecheX86.Hand.Lx.UlsCode
import ConLecheX86.Hand.Lx.KEnvP
import ConLecheX86.Hand.Lx.KIlpX
import ConLecheX86.F2.Prove.F7.UnitLikeStructA
import ConLecheX86.F2.Prove.F7.UnitLikeStructArm
import ConLecheX86.F2.Prove.F7.WcallK2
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
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F7.WhnfCoreCode
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.Store.WordRd

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecAt CRecOK KindAt ListAt BitIs kindOf ckOf
  TableAt tableAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC envFindTableC)

namespace ConLecheX86.F2.Prove.F7.UnitLikeStruct
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7.UnitLikeStruct

section Cuts

variable [XHost] (W : KView) (K : EnvV → Nat → Bool → KnotH)

omit [XHost] in
/-- A heap of a separating conjunction has the cell its left part has. -/
theorem ul_phys_left {P Q : SepProp} {h : Heap} {a : BitVec 64} {c : HeapCell} (hh : (P ∗ Q).holds h)
    (hP : ∀ h', P.holds h' → h'.phys a = some c) : h.phys a = some c := by
  obtain ⟨h1, h2, -, rfl, hp, -⟩ := hh
  show (h1.phys a).or (h2.phys a) = some c
  rw [hP h1 hp]; rfl

omit [XHost] in
/-- A 64-bit cell owns its first byte. -/
theorem ul_phys_cell {a v : BitVec 64} {h : Heap} (hh : (a ↦₆₄ v).holds h) :
    h.phys (a + 0#64) = some (.rw (v.extractLsb' 0 8)) := by
  unfold pointsTo64 at hh
  refine ul_phys_left hh (fun h' hp => ?_)
  rw [show h' = Heap.singleton (a + 0#64) (v.extractLsb' 0 8) from hp]
  simp [Heap.singleton]

omit [XHost] in
/-- Two read-write cells of one address are not separate. -/
theorem ul_no_two_cells {a v w : BitVec 64} {P Q R : SepProp} {h : Heap}
    (hh : (((a ↦₆₄ v) ∗ P) ∗ (((a ↦₆₄ w) ∗ Q) ∗ R)).holds h) : False := by
  obtain ⟨h1, h2, hd, -, hp, hq⟩ := hh
  have e1 := ul_phys_left hp (fun h' hc => ul_phys_cell hc)
  have e2 := ul_phys_left hq (fun h' hq' => ul_phys_left hq' (fun h'' hc => ul_phys_cell hc))
  rcases hd.1 (a + 0#64) with h0 | h0 | ⟨b', h0, -⟩
  · rw [e1] at h0; cases h0
  · rw [e2] at h0; cases h0
  · rw [e1] at h0; cases h0

omit [XHost] in
theorem ul_envCells_two (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ ((e.rb ↦₆₄* e.rws) ∗ (((S + 1248#64) ↦₆₄ e.eb) ∗
      ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
      ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
      ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
      ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
      (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws))) := by
  unfold EnvCells; ac_rfl

omit [XHost] in
theorem ul_eb_ne_rb {S : BitVec 64} {e : EnvImg} {F : SepProp} {m : DataMem} (hm : m ⊨ EnvCells S e ∗ F)
    (h1 : e.ews ≠ []) (h2 : e.rws ≠ []) : e.eb ≠ e.rb := by
  intro heq
  obtain ⟨w, ws, hw⟩ := List.exists_cons_of_ne_nil h1
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil h2
  obtain ⟨hh, hP, -⟩ := hm
  rw [ul_envCells_two, hw, hv, pointsToWords64_cons, pointsToWords64_cons, heq] at hP
  obtain ⟨h1', h2', -, -, hp, -⟩ := hP
  exact ul_no_two_cells hp

/-- The environment's cells out of the entry's memory. -/
theorem ul_sat_env {m : DataMem} {A F R : SepProp} {S B : BitVec 64} {xi : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)}
    (h : m ⊨ A ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B xi ∗ F) ∗ R)) : m ⊨ EnvCells S xi.env ∗ anyHeap := by
  have e : A ∗ ((KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B xi ∗ F) ∗ R) = EnvCells S xi.env ∗
      (A ∗ (((StoreCells2 B S xi.img ∗ (ConLecheX86.F2.Prove.F7.KView.withEnv W).T.cells S xi.tv ∗
        ConLecheX86.Prove.Store.pointsToWords32 (S + 8192#64) xi.hs ∗
        (ConLecheX86.F2.Prove.F7.KView.withEnv W).keptCells S B xi.kept) ∗ F) ∗ R)) := by
    unfold KCells
    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells S B xi.env = EnvCells S xi.env from rfl]
    ac_rfl
  rw [e] at h
  exact SepProp.Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) h

set_option maxHeartbeats 16000000 in
theorem r_entry {k : Nat} (hk : XInfixAt UnitLikeStruct.codeX k) (n f nd : Nat) (hnd : nd ≤ 65536)
    (ndX : Nat) (hndX : ndX ≤ 65536)
    (hX : ULExtraOK W)
    (hef : ConLecheX86.Hand.Lx.EnvFindP.envFindPC.Meets 0 (Kraken.Labels.label! "env_find"))
    (heft : envFindTableC.Meets 0 (Kraken.Labels.label! "env_find_table"))
    (hilp : (LxK.instLPXK W ndX).Meets 0 (Kraken.Labels.label! "inst_lparams_x"))
    (hsl : ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts W K n f x R ra t).Region ((unitLikeStructC W K n f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hsi, hlw⟩, hrep, hφn, hφt, hlo, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1.1
  have hi32 : x.a.i < 2 ^ 32 := hlw.lt32 hrep.1.wf
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  simp only [KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← hsp']
  xrun hk
  case ht =>
    xend
    exact ConLecheX86.F2.Prove.F7.rmC.out_end _ ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (FormerSortLoop.end_any hm (by xent))
  case h.hf =>
    rename_i hguard
    have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
    have h40 : x.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlo; lia
    rw [memRegion_split_below (n := 40) h40]
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by unfold cStackSlack at hlo; lia)
    xrun hk
    have hS : x.S = s.regs.r14.toBitVec := h14.symm
    have hB : x.B = s.regs.r15.toBitVec := h15.symm
    have hr40 : (s.regs.rsp.toBitVec - 40#64).toNat = s.regs.rsp.toBitVec.toNat - 40 := sub40_toNat (by lia)
    have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 40#64 - 8#64) := by
      have := harea.below (n := 48) (by unfold cStackSlack at hlo; lia)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 40#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hB1 : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by
      rw [← hB]; exact hacc.1.2.1
    refine wpS_callSpineLen (ConLecheX86.F2.Prove.F7.KView.withEnv W) (F := ?F1) (by xtgt) hsl x x.x x.σ x.φ emp x.a.i ?hmem h14 h15
      hdi hlw hrep hacc harea' ?hlo8 ?hal hdf ?hret
    case hmem =>
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      rw [hr40]
      xent
    case hlo8 =>
      show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
      rw [hr40]; unfold cStackSlack at hlo; lia
    case hal => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [hr40]; lia
    case hret =>
      intro s2 ⟨na, hh, hna, hfn, hrax, hrdx, hhv⟩
      have hrax' : s2.regs.rax.toBitVec.toNat = na := hrax
      have hrdx' : s2.regs.rdx.toBitVec.toNat = hh := hrdx
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hhv
      obtain ⟨htag0, hfl0, hw01, hw02, hw032⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep.1 hv0
      have hrdx0 : s2.regs.rdx.toBitVec.toNat < x.x.img.us.length := by rw [hrdx']; lia
      simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      simp only [hS, hB]
      xnorm
      refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.FixRun.rd_tagU (a := s.regs.r15.toBitVec) (idx := s2.regs.rdx.toBitVec) (us := x.x.img.us)
        (by xent) hrdx0) fun hT => ?_
      have hTa : RdOK (s.regs.r15.toBitVec + s2.regs.rdx.toBitVec * 4#64) 1 := ConLecheX86.F2.Prove.Store.WordRd.acc_unitR0 hB1 (by lia)
      xstep 4
      all_goals clear hT hTa
      rotate_left 1
      ·
        rename_i h4
        simp only [hrdx'] at h4
        have hte := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_of hrep.1.arena hv0 (by decide) h4
        obtain ⟨S, us, rfl⟩ : ∃ S us, v0 = .const S us := by
          cases v0 <;> simp [tagOf] at hte <;> exact ⟨_, _, rfl⟩
        have hpk0 : u64At x.x.img.us (hh + 2) = pack S us := hfl0
        obtain ⟨hSn, hS32, hus32, usL, hls, husd, hustop⟩ := const_facts hrep.1.wf hrep.1.wf2 hv0
        obtain ⟨hpS, hpU⟩ := u64At_pack hpk0 hS32 hus32
        have hrdx3 : s2.regs.rdx.toBitVec.toNat + 3 < x.x.img.us.length := by
          obtain ⟨ent0, hent0, hev0⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv0)
          have hsp0 := hrep.1.wf2.span hh ent0 hent0
          rw [hev0] at hsp0
          simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false] at hsp0
          have := hrep.1.wf2.top_le
          have := hrep.1.arena.len
          simp only [Handle] at *
          rw [hrdx']; lia
        have hrdiS : (BitVec.setWidth 64 (x.x.img.us.getD (s2.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = S := by
          rw [hrdx']; exact unit_val hpS hS32
        have hr13 : (BitVec.setWidth 64 (x.x.img.us.getD (s2.regs.rdx.toBitVec.toNat + 3) 0#32)).toNat = us := by
          rw [hrdx']; exact unit_val hpU hus32
        have hrdx2 : s2.regs.rdx.toBitVec.toNat + 2 < x.x.img.us.length := by lia
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s2.regs.rdx.toBitVec) (us := x.x.img.us) (c := 12)
          (by xent) rfl rfl hrdx3) fun hU3 => ?_
        refine ConLecheX86.F2.Prove.Store.FixRun.wpS_rdU (ConLecheX86.F2.Prove.Store.WordRd.rd_u32 (a := s.regs.r15.toBitVec) (idx := s2.regs.rdx.toBitVec) (us := x.x.img.us) (c := 8)
          (by xent) rfl rfl hrdx2) fun hU2 => ?_
        have hU3a : RdOK (s.regs.r15.toBitVec + s2.regs.rdx.toBitVec * 4#64 + 12#64) 4 :=
          ConLecheX86.F2.Prove.Store.WordRd.acc_unitR (c := 12) hB1 (by lia) (by decide)
        have hU2a : RdOK (s.regs.r15.toBitVec + s2.regs.rdx.toBitVec * 4#64 + 8#64) 4 :=
          ConLecheX86.F2.Prove.Store.WordRd.acc_unitR (c := 8) hB1 (by lia) (by decide)
        try xrun hk
        clear hU3 hU2 hU3a hU2a
        obtain ⟨args, hargs, hlen, hlargs⟩ := appArgs_of_num hrep.1.wf hna
        refine wpS_callEnvFindTable W (F := ?F2) (by xtgt) heft x x.x x.σ x.φ emp S ?hmem2 h14 h15 hrdiS hSn hrep
          hacc harea' ?hlo82 ?hal2 rfl ?hret2
        case hmem2 =>
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          xent
        case hlo82 =>
          show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
          rw [hr40]; unfold cStackSlack at hlo; lia
        case hal2 => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [hr40]; lia
        case hret2 =>
          intro s3 hans
          simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
          simp only [hS, hB]
          cases hft : x.fe.findTableV x.σ.store S with
          | none =>
            have hans' := hans
            simp only [ConLecheX86.Prove.F7.TableAns, hft] at hans'
            have h0 : s3.regs.rax.toBitVec = 0#64 := hans'.1
            xstep 2
            rotate_left 1
            · rename_i hz
              rw [h0] at hz
              exact absurd hz (by decide)
            xrun hk
            xend
            refine ent_ret W K (SepProp.entails_refl _) false x.σ x.x x.φ hsp' hsaved hlim hlo rfl rfl hsaved hkept
              ⟨struct_none (shape_notable hfn hv0 hls hft), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
                Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
            simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
            simp only [hS, hB]
            xent
          | some tb =>
            have hans' := hans
            simp only [ConLecheX86.Prove.F7.TableAns, hft] at hans'
            obtain ⟨⟨o1, p, c12, hrcx, hrdx1, hrax1, hcr1, hnm1, hk1, hc51, hp0, hpw, htb⟩, o, c, hrdxo, hcr, hfc⟩ :=
              hans'
            have hER : EnvRep x.σ.store x.fe x.x.img x.x.env := hrep.2.2.1.1
            have hEA : EnvAcc x.x.env := hacc.2.2.1
            have hRdE : RdOK x.x.env.eb (8 * x.x.env.ews.length) := RdOK.of_wr hEA.1
            have heg := hER.eb_geom
            have hetl := hER.et_le
            have hocr := hcr.1
            have hocr1 := hcr1.1
            have hrdx3 : s3.regs.rdx.toBitVec = x.x.env.eb + BitVec.ofNat 64 (8 * o) := hrdxo
            have hrax3 : s3.regs.rax.toBitVec = x.x.env.eb + BitVec.ofNat 64 (8 * p) := hrax1
            have hrcx3 : s3.regs.rcx.toBitVec = x.x.env.eb := hrcx
            have hoo : o1 = o := by
              have h1 := hrdx1
              rw [hrdxo] at h1
              have h2 := congrArg BitVec.toNat h1
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
              lia
            subst hoo
            have hrdxN : s3.regs.rdx.toBitVec.toNat = x.x.env.eb.toNat + 8 * o1 := by
              rw [hrdx3, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
            have hraxN : s3.regs.rax.toBitVec.toNat = x.x.env.eb.toNat + 8 * p := by
              rw [hrax3, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold Env.tableWords at hpw; lia
            have hrdxK : (s3.regs.rdx.toBitVec - x.x.env.eb).toNat = 8 * o1 := by
              rw [hrdx3, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; lia
            have hraxK : (s3.regs.rax.toBitVec - x.x.env.eb).toNat = 8 * p := by
              rw [hrax3, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]; unfold Env.tableWords at hpw; lia
            rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
              EnvCells s.regs.r14.toBitVec x.x.env from rfl]
            simp only [EnvCells]
            obtain ⟨cvS, capsF2, rfl⟩ : ∃ v capsF2, c = .indInfo v capsF2 :=
              ConLecheX86.Prove.Env.ckOf_eq_ind.1 (by rw [← hcr.kind]; exact hk1)
            have heta : BitIs (x.x.env.ews.getD o1 0#64) 16 capsF2.eta := hcr.2.2.2.2.2.1
            have hE := eta_bit _ capsF2.eta heta
            have hlps : ListAt x.x.env.ews x.x.env.et (ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o1 + 1) 0) 32 32)
                cvS.lps := hcr.2.2.1
            have d0 : (s3.regs.rdx.toBitVec + 0#64 - x.x.env.eb).toNat = 8 * o1 := by rw [BitVec.add_zero]; exact hrdxK
            have d12 : (s3.regs.rdx.toBitVec + 12#64 - x.x.env.eb).toNat = 8 * o1 + 12 := by
              rw [hrdx3, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat,
                BitVec.toNat_ofNat]
              lia
            have hol : o1 + 1 < x.x.env.ews.length := by lia
            have hd0 : RdOK (s3.regs.rdx.toBitVec + 0#64) 4 := hRdE.within (by rw [d0]; lia)
            have hd12 : RdOK (s3.regs.rdx.toBitVec + 12#64) 4 := hRdE.within (by rw [d12]; lia)
            xstep 2
            rotate_left 1
            refine wpS_test (RdM.mem AddrEq.base_disp
              (X86WP.Heap.MemRd.of_words64_in_low (a := x.x.env.eb) (ws := x.x.env.ews) (w := .W32)
                (ea := s3.regs.rdx.toBitVec + 0#64) (by xent) rfl (by rw [d0]; lia) (by rw [d0]; lia)) hd0) OpRdM.imm ?_
            xstep 1
            rotate_left 1
            refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
              (X86WP.Heap.MemRd.of_words64_in_at (a := x.x.env.eb) (ws := x.x.env.ews) (w := .W32)
                (ea := s3.regs.rdx.toBitVec + 12#64) (by xent) rfl
                (by rw [d12, show (8 * o1 + 12) % 8 = 4 by lia]; decide) (by rw [d12]; lia)) hd12)) WrM.reg32 ?_
            xnorm
            ·
              rename_i _ hnz _ hetaT
              rw [hrdxK, show 8 * o1 / 8 = o1 by lia] at hetaT
              have hetaE : capsF2.eta = true := by
                have h1 : (!capsF2.eta) = false := hE.symm.trans hetaT
                simpa using h1
              have e12 : (s3.regs.rdx.toBitVec + 12#64 - x.x.env.eb).toNat = 8 * o1 + 12 := by
                rw [hrdx3, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat,
                  BitVec.toNat_ofNat]
                lia
              rw [e12, show (8 * o1 + 12) / 8 = o1 + 1 by lia, show (8 * o1 + 12) % 8 = 4 by lia,
                show 8 * 4 = 32 from rfl]
              have hlpoN : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (o1 + 1) 0#64 >>> 32))).toNat =
                  ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o1 + 1) 0#64) 32 32 := by
                simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, ConLecheX86.Prove.Store.fld,
                  Nat.shiftRight_eq_div_pow]
                lia
              generalize BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD (o1 + 1) 0#64 >>> 32)) = Lv
                at hlpoN ⊢
              generalize BitVec.setWidth 64 (x.x.img.us.getD (s2.regs.rdx.toBitVec.toNat + 3) 0#32) = Uv at hr13 ⊢
              generalize hlpo : ConLecheX86.Prove.Store.fld (x.x.env.ews.getD (o1 + 1) 0#64) 32 32 = lpo
                at hlpoN hlps
              obtain ⟨hlb, hl0, hli⟩ := hlps
              have hrcxN : s3.regs.rcx.toBitVec.toNat = x.x.env.eb.toNat := by rw [hrcx3]
              have hlw1 : lpo + 1 ≤ x.x.env.et := by unfold Env.listWords at hlb; lia
              obtain ⟨hlsw, hlsi, htopl⟩ := ls_facts hrep.1 hls
              have hustop' : (us : Nat) + (Node.ls usL).units ≤ (x.σ.store.top : Nat) := hustop
              have hu4 : 4 + usL.length ≤ (Node.ls usL).units := by
                simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, if_false]; lia
              have hus32' : (us : Nat) < 2 ^ 32 := hus32
              have hUv : Uv.toNat < 2 ^ 32 := by rw [hr13]; exact hus32'
              have eL : (s3.regs.rcx.toBitVec + Lv * 8#64 - x.x.env.eb).toNat = 8 * lpo := by
                rw [hrcx3, X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hlpoN, BitVec.toNat_ofNat]; lia
              have hbU : Uv.toNat + 8 / 4 + 1 < x.x.img.us.length := by
                simp only [Handle] at *; rw [hr13]; lia
              have hlwU : u64At x.x.img.us (Uv.toNat + 8 / 4) = BitVec.ofNat 64 usL.length := by
                rw [hr13]; exact hlsw
              have hlwU' : u64At x.x.img.us (Uv.toNat + 2) = BitVec.ofNat 64 usL.length := hlwU
              have hp2 : p + 2 ≤ x.x.env.et := by unfold Env.tableWords at hpw; lia
              subst htb
              have hL32 : x.x.img.us.length ≤ 2 ^ 32 := hrep.1.arena.len ▸ hrep.1.wf2.cap_le
              have hUL : (BitVec.ofNat 64 usL.length).toNat = usL.length := by
                rw [BitVec.toNat_ofNat]; simp only [Handle] at *; lia
              have hLL := u32_lo x.x.env.ews lpo
              rw [hl0] at hLL
              have e8 : (s3.regs.rax.toBitVec + 8#64 - x.x.env.eb).toNat = 8 * p + 8 := by
                rw [hrax3, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat,
                  BitVec.toNat_ofNat]
                lia
              have e4 : (s3.regs.rax.toBitVec + 4#64 - x.x.env.eb).toNat = 8 * p + 4 := by
                rw [hrax3, BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_ofNat,
                  BitVec.toNat_ofNat]
                lia
              have eL0 : (s3.regs.rcx.toBitVec + Lv * 8#64 + 0#64 - x.x.env.eb).toNat = 8 * lpo := by
                rw [BitVec.add_zero]; exact eL
              have e0 : (s3.regs.rax.toBitVec + 0#64 - x.x.env.eb).toNat = 8 * p := by rw [BitVec.add_zero]; exact hraxK
              have hlpl : lpo < x.x.env.ews.length := by lia
              have hppl : p + 1 < x.x.env.ews.length := by lia
              have haL : RdOK (s3.regs.rcx.toBitVec + Lv * 8#64 + 0#64) 4 := hRdE.within (by rw [eL0]; lia)
              have ha8 : RdOK (s3.regs.rax.toBitVec + 8#64) 4 := hRdE.within (by rw [e8]; lia)
              have ha4 : RdOK (s3.regs.rax.toBitVec + 4#64) 4 := hRdE.within (by rw [e4]; lia)
              have ha0 : RdOK (s3.regs.rax.toBitVec + 0#64) 4 := hRdE.within (by rw [e0]; lia)
              have haU : RdOK (s.regs.r15.toBitVec + Uv * 4#64 + 8#64) 8 := by
                refine hB1.within ?_
                rw [show s.regs.r15.toBitVec + Uv * 4#64 + 8#64 - s.regs.r15.toBitVec = Uv * 4#64 + 8#64 from by
                  rw [BitVec.add_assoc]; exact X86WP.bv_add_sub_cancel_left _ _]
                rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
              refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
                (X86WP.Heap.MemRd.of_words64_in_low (a := x.x.env.eb) (ws := x.x.env.ews) (w := .W32)
                  (ea := s3.regs.rcx.toBitVec + Lv * 8#64 + 0#64) (by xent) rfl (by rw [eL0]; lia) (by rw [eL0]; lia))
                haL)) WrM.reg32 ?_
              refine wpS_cmp RdM.reg64 (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp
                (MemRd.of_words32_ix_u64U (a := s.regs.r15.toBitVec) (idx := Uv) (us := x.x.img.us) (c := 8)
                  rfl rfl rfl (by decide) (by xent) hbU) haU)) ?_
              xstep 1
              rotate_left 1
              refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
                (X86WP.Heap.MemRd.of_words64_in_low (a := x.x.env.eb) (ws := x.x.env.ews) (w := .W32)
                  (ea := s3.regs.rax.toBitVec + 8#64) (by xent) rfl (by rw [e8]; lia) (by rw [e8]; lia)) ha8)) WrM.reg32 ?_
              xstep 2
              rotate_left 1
              refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
                (X86WP.Heap.MemRd.of_words64_in_at (a := x.x.env.eb) (ws := x.x.env.ews) (w := .W32)
                  (ea := s3.regs.rax.toBitVec + 4#64) (by xent) rfl
                  (by rw [e4, show (8 * p + 4) % 8 = 4 by lia]; decide) (by rw [e4]; lia)) ha4)) WrM.reg32 ?_
              xstep 1
              refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_disp
                (X86WP.Heap.MemRd.of_words64_in_low (a := x.x.env.eb) (ws := x.x.env.ews) (w := .W32)
                  (ea := s3.regs.rax.toBitVec + 0#64) (by xent) rfl (by rw [e0]; lia) (by rw [e0]; lia)) ha0)) WrM.reg32 ?_
              xnorm
              xrun hk
              all_goals try rw [eL, show 8 * lpo / 8 = lpo by lia] at *
              all_goals try rw [hlwU] at *
              all_goals try rw [hlwU'] at *
              all_goals try rw [e8, show (8 * p + 8) / 8 = p + 1 by lia] at *
              ·
                rename_i hlq hnp
                have hlq' : cvS.lps.length = usL.length := by
                  have := congrArg BitVec.toNat hlq
                  rw [hLL, hUL] at this
                  exact this
                have hnp' : args.length = (tableAt x.x.env.ews p c12).numParams := by
                  have := congrArg BitVec.toNat hnp
                  rw [hrax', fld_lo] at this
                  rw [hlen]; exact this
                rw [e4, show (8 * p + 4) / 8 = p by lia, show (8 * p + 4) % 8 = 4 by lia,
                  show 8 * 4 = 32 from rfl, hraxK, show 8 * p / 8 = p by lia]
                have hfnd : IsNameN x.σ.store (tableAt x.x.env.ews p c12).ctor :=
                  (hX x.fe x.σ.store x.x.img x.x.env hrep.2.2.1).1 S _ hft
                have hrdiC : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD p 0#64))).toNat =
                    (tableAt x.x.env.ews p c12).ctor := fld_lo _
                have hslN : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD p 0#64 >>> 32))).toNat =
                    (tableAt x.x.env.ews p c12).numFields := fld_hi _
                generalize BitVec.setWidth 64 (BitVec.setWidth 32 (x.x.env.ews.getD p 0#64 >>> 32)) = sl at hslN ⊢
                refine ConLecheX86.Hand.Lx.KEnvP.wpS_callEnvFindP W (F := ?F3) (by xtgt) hef x x.x x.σ x.φ emp (tableAt x.x.env.ews p c12).ctor
                  ?hmem3 h14 h15 hrdiC hfnd hrep ?hφ3 hacc harea' ?hlo83 ?hal3 rfl ?hret3 ?hend3
                case hmem3 =>
                  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                  simp only [hS, hB]
                  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                    EnvCells s.regs.r14.toBitVec x.x.env from rfl]
                  simp only [EnvCells]
                  xent
                case hφ3 => have := hφt; unfold fuelTop at this; lia
                case hlo83 =>
                  show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 40#64).toNat
                  rw [hr40]; unfold cStackSlack at hlo; lia
                case hal3 => show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0; rw [hr40]; lia
                case hend3 =>
                  intro ra' a' s' hg' hm'
                  exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of _ hg' hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept
                    (FormerSortLoop.end_any hm' (by xent))))
                case hret3 =>
                  intro s4 φ4 hφ4 hfa hrdi4 hr94 hr104 hr114 hpfx
                  have hrdiN : s4.regs.rdi.toBitVec.toNat = (tableAt x.x.env.ews p c12).ctor := (congrArg (fun r => r.toBitVec.toNat) hrdi4).trans hrdiC
                  have ue40 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
                  have ue32 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                  have ue24 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                  have ue16 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                  have ue8 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                  simp only [KAt, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
                  simp only [hS, hB]
                  rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                    EnvCells s.regs.r14.toBitVec x.x.env from rfl]
                  simp only [EnvCells]
                  cases hfc2 : x.fe.findV x.σ.store (tableAt x.x.env.ews p c12).ctor with
                  | none =>
                    have hfa' := hfa
                    simp only [ConLecheX86.Prove.F7.FindAns, hfc2] at hfa'
                    have h0 : s4.regs.rax.toBitVec = 0#64 := hfa'.1
                    xstep 2
                    rotate_left 1
                    · rename_i hz
                      rw [h0] at hz
                      exact absurd hz (by decide)
                    xrun hk
                    xend
                    refine ent_ret W K (pointsTo64_memRegion (s.regs.rsp.toBitVec - 40#64) sl) false x.σ x.x φ4 hsp'
                      hsaved hlim hlo rfl rfl hsaved hkept
                      ⟨struct_none (shape_noctor hfn hv0 hls hfc hetaE hlq'.symm hft hargs hnp'
                        (fun _ _ _ _ h => by rw [hfc2] at h; cases h)), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
                        hφ4, fun _ _ _ => rfl⟩ hm ?_
                    simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
                    simp only [hS, hB]
                    rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                      EnvCells s.regs.r14.toBitVec x.x.env from rfl]
                    simp only [EnvCells]
                    xent
                  | some c22 =>
                    have hfa' := hfa
                    simp only [ConLecheX86.Prove.F7.FindAns, hfc2] at hfa'
                    obtain ⟨o2, hca⟩ := hfa'
                    have hdec2 : (x.σ.store.decodeE c22.cv.type).isSome :=
                      (hX x.fe x.σ.store x.x.img x.x.env hrep.2.2.1).2 _ _ hfc2
                    have hews : x.x.env.ews ≠ [] := by
                      intro h0; have := hER.et_pos; have := hER.et_le; rw [h0] at this; simp at this; lia
                    have hmE := ul_sat_env W hmem
                    have hk32 : args.length < 2 ^ 32 := by
                      have h1 := congrArg BitVec.toNat hnp
                      rw [hrax'] at h1
                      simp only [BitVec.toNat_setWidth] at h1
                      lia
                    rcases hca with ⟨hrax4, hrdx4, hcr2⟩ | ⟨hrax4, hrdx4, hcr2⟩
                    focus
                      have hrax5 : s4.regs.rax.toBitVec = x.x.env.eb + BitVec.ofNat 64 (8 * o2) := hrax4
                      have hrdx5 : s4.regs.rdx.toBitVec = x.x.env.eb := hrdx4
                      have hgeo5 := hER.eb_geom
                      have hlimw : x.x.env.et ≤ x.x.env.ews.length := hER.et_le
                      refine FormerSortLoop.wpS_ent ?_ (arm_found W K hk n f nd hnd ndX hndX hilp x R ra t _ φ4 hfn hv0 hls hfc hetaE
                        hlq'.symm hft hargs hnp' (by rw [hlen]; exact hna) hlargs hlw hk32 hfc2 hdec2 (Or.inl rfl)
                        (by simp [areaWs]) ⟨hgeo5.1, hgeo5.2⟩ hlimw hRdE hcr2 (fun _ => ⟨rfl, rfl⟩) ?hgA
                        ?hbxA ?hbpA ?h12A ?h13A ?haxA ?hdxA hrep hacc hφ4 hslN hfnd hrdiN)
                      case hbxA => exact FormerSortLoop.zext32 hdi hi32
                      case hbpA => exact hsi
                      case h12A => exact hrax'.trans hlen.symm
                      case h13A => exact hr13
                      case haxA => exact hrax5
                      case hdxA => exact hrdx5
                      case hgA =>
                        exact ⟨by show s.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64; rw [hsp'], rfl,
                          hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by rw [← hsaved.2.2.2.2.1]; exact h14,
                          by rw [← hsaved.2.2.2.2.2]; exact h15, by rw [← hsp']; exact hal,
                          by rw [← hsp']; exact hlim, by rw [← hsp']; exact harea, hlo, hφn, hφt⟩
                      rw [← hsp']
                      simp only [FrameSP, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
                      simp only [hS, hB]
                      rw [ue40, ue32, ue24, ue16, ue8, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
                      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                        EnvCells s.regs.r14.toBitVec x.x.env from rfl]
                      simp only [EnvCells]
                      xent
                    focus
                      have hrax5 : s4.regs.rax.toBitVec = x.x.env.rb + BitVec.ofNat 64 (8 * o2) := hrax4
                      have hrdx5 : s4.regs.rdx.toBitVec = x.x.env.rb := hrdx4
                      have hgeo5 := hER.rb_geom
                      have hlimw : x.x.env.rt ≤ x.x.env.rws.length := hER.rt_le
                      have ho6 := hcr2.1
                      have hrws : x.x.env.rws ≠ [] := by
                        intro h0; have := hER.rt_le; rw [h0] at this; simp at this; lia
                      have hne := ul_eb_ne_rb hmE hews hrws
                      have hRdR : RdOK x.x.env.rb (8 * x.x.env.rws.length) := RdOK.of_wr hEA.2.2.2
                      refine FormerSortLoop.wpS_ent ?_ (arm_found W K hk n f nd hnd ndX hndX hilp x R ra t _ φ4 hfn hv0 hls hfc hetaE
                        hlq'.symm hft hargs hnp' (by rw [hlen]; exact hna) hlargs hlw hk32 hfc2 hdec2 (Or.inr rfl)
                        (by simp [areaWs, Ne.symm hne]) ⟨hgeo5.1, Nat.le_of_lt hgeo5.2⟩ hlimw hRdR hcr2
                        (fun hn0 => absurd ((hpfx hn0 (by rw [hfc2]; simp)).symm.trans hrdx5) hne) ?hgB
                        ?hbxB ?hbpB ?h12B ?h13B ?haxB ?hdxB hrep hacc hφ4 hslN hfnd hrdiN)
                      case hbxB => exact FormerSortLoop.zext32 hdi hi32
                      case hbpB => exact hsi
                      case h12B => exact hrax'.trans hlen.symm
                      case h13B => exact hr13
                      case haxB => exact hrax5
                      case hdxB => exact hrdx5
                      case hgB =>
                        exact ⟨by show s.regs.rsp.toBitVec - 40#64 = t.regs.rsp.toBitVec - 40#64; rw [hsp'], rfl,
                          hkept, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, by rw [← hsaved.2.2.2.2.1]; exact h14,
                          by rw [← hsaved.2.2.2.2.2]; exact h15, by rw [← hsp']; exact hal,
                          by rw [← hsp']; exact hlim, by rw [← hsp']; exact harea, hlo, hφn, hφt⟩
                      rw [← hsp']
                      simp only [FrameSP, KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
                      simp only [hS, hB]
                      rw [ue40, ue32, ue24, ue16, ue8, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
                      rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                        EnvCells s.regs.r14.toBitVec x.x.env from rfl]
                      simp only [EnvCells]
                      xent
              ·
                rename_i hlq _
                have hne : usL.length ≠ cvS.lps.length := by
                  intro he
                  apply absurd hlq
                  simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
                  apply BitVec.eq_of_toNat_eq
                  rw [hLL, hUL, he]
                xend
                refine ent_ret W K (SepProp.entails_refl _) false x.σ x.x x.φ hsp' hsaved hlim hlo rfl rfl hsaved
                  hkept ⟨struct_none (shape_nolps hfn hv0 hls hfc hne), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
                    Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
                simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
                simp only [hS, hB]
                rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                  EnvCells s.regs.r14.toBitVec x.x.env from rfl]
                simp only [EnvCells]
                xent
              ·
                rename_i hlq hnp _
                have hlq' : cvS.lps.length = usL.length := by
                  have := congrArg BitVec.toNat hlq
                  rw [hLL, hUL] at this
                  exact this
                have hne : args.length ≠ (tableAt x.x.env.ews p c12).numParams := by
                  intro he
                  apply absurd hnp
                  simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not]
                  apply BitVec.eq_of_toNat_eq
                  rw [hrax', fld_lo, ← hlen, he]
                  rfl
                xend
                refine ent_ret W K (SepProp.entails_refl _) false x.σ x.x x.φ hsp' hsaved hlim hlo rfl rfl hsaved
                  hkept ⟨struct_none (shape_noparams hfn hv0 hls hfc hetaE hlq'.symm hft hargs hne), rfl, hrep,
                    ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
                simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
                simp only [hS, hB]
                rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                  EnvCells s.regs.r14.toBitVec x.x.env from rfl]
                simp only [EnvCells]
                xent
            ·
              rename_i _ h0
              exfalso
              have := congrArg BitVec.toNat h0
              rw [hraxN] at this
              simp at this
              lia
            ·
              rename_i _ _ _ hetaF
              rw [hrdxK, show 8 * o1 / 8 = o1 by lia] at hetaF
              have hetaE : capsF2.eta = false := by
                have h1 : true = !capsF2.eta := (beq_iff_eq.mpr hetaF).symm.trans hE
                simpa using h1.symm
              xrun hk
              xend
              refine ent_ret W K (SepProp.entails_refl _) false x.σ x.x x.φ hsp' hsaved hlim hlo rfl rfl hsaved hkept
                ⟨struct_none (shape_noeta hfn hv0 hls hfc hetaE), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _, Store.Ext.refl _,
                  Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
              simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
              simp only [hS, hB]
              rw [show (ConLecheX86.F2.Prove.F7.KView.withEnv W).envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env =
                EnvCells s.regs.r14.toBitVec x.x.env from rfl]
              simp only [EnvCells]
              xent
      ·
        xrun hk
        rename_i h4 _
        simp only [hrdx'] at h4
        have hne := ConLecheX86.F2.Prove.F7.FormerSortLoop.tag_ne hrep.1.arena hv0 h4
        xend
        refine ent_ret W K (SepProp.entails_refl _) false x.σ x.x x.φ hsp' hsaved hlim hlo rfl rfl hsaved hkept
          ⟨struct_none (shape_notconst hfn hv0 (fun S us he => hne (by rw [he]; rfl))), rfl, hrep, ConLecheX86.F2.Prove.F7.KGeom.refl _,
            Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩ hm ?_
        simp only [KCells, StoreCells2, KnotWords, LimitCell, FuelCell, TowerCell]
        simp only [hS, hB]
        xent

end Cuts

end ConLecheX86.F2.Prove.F7.UnitLikeStruct

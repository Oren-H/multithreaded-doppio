import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.StreamRecs.EC
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.Prove.F11.StreamRecs
open ConLecheX86.F2.Prove.F11.StreamRecs
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost] (T : TierI)

def ccvEC (nc : Nat) : Contract (IArgs T CcvA) :=
  ibEC T (ccvSig nc) (fun x fe => T.I.checkConstantVal fe x.cv x.aO x.aR x.aS) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

def srEC (mode : ConLeche.CheckMode) (nc : Nat) : Contract (IArgs T SRA) :=
  ibEC T (srSig nc) (fun x fe => @classStreamRecs RState T.I mode fe x.p.recs) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

/-- The loop head's facts: `LoopRegs`, and the image's environment is the entry's. -/
def LoopRegsE (mode : ConLeche.CheckMode) (nc : Nat) (a : IArgs T SRA) (t s : MachineData) (g : G T) : Prop :=
  LoopRegs T mode nc a t s g ∧ g.x.env = a.x.env

def cutsE (mode : ConLeche.CheckMode) (nc : Nat) (a : IArgs T SRA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_class_stream_recs" | .loop _ => "ib_class_stream_recs__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (srC T mode nc).args a s ∧ (srC T mode nc).acc a s
    | .loop g => fun s => LoopRegsE T mode nc a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((srC T mode nc).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        (a.a.pa ↦₆₄ᵣ* a.a.hdr) ∗ ((shRecs a.a.hdr ↦₆₄ᵣ* a.a.rs.take (6 * g.i)) ∗
          (s.regs.rbx.toBitVec ↦₆₄ᵣ* a.a.rs.drop (6 * g.i))) ∗ a.a.b.cells ∗
        memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.p.recs.length - g.i

/-! ## The regions -/

theorem r_entryE {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nc : Nat) (a : IArgs T SRA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsE T mode nc a R ra t).Region ((srEC T mode nc).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hhl, hNR, hrs, hlive, -⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrh, hrr, hrb⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nc + 32) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
  simp only [srC, srSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame3 h24, ← hdi]
  rw [← hdi] at hrh
  have hhl8 : 8 < a.a.hdr.length := by rw [hhl]; decide
  xrun hk
  have hnr32 : (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64)).toNat < 2 ^ 64 :=
    Nat.lt_trans (BitVec.isLt _) (by decide)
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.loop ⟨0, a.σ, a.x, a.φ, a.rt⟩)
  · unfold LoopRegsE LoopRegs
    refine ⟨⟨?_, ?_, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
      by rw [← hsp]; exact hal, ConLecheX86.Prove.F11.StreamRecs.Done.zero _ _ _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩,
      Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, rfl⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · delta shRecs; simp
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.hdr.getD 1 0#64))).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hnr32, Nat.sub_zero]; exact hNR
    · exact h12
    · exact h13
    · exact h14'
    · exact h15'
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · simp only [List.take_zero, pointsToWords64RO_nil, Nat.sub_self, memRegion_zero, emp_sepConj]
    rw [hbx, hbp, hdi] at hm
    delta shRecs at hm
    xsep hm
  · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by have := hNR ▸ (BitVec.isLt (lo32 a.a.hdr 1)); omega)

theorem r_loopE {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nc : Nat)
    (hcv : (ccvEC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (a : IArgs T SRA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T mode nc a R ra t).Region ((srEC T mode nc).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hi, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hdone,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv⟩ := hpre
  obtain ⟨-, -, ⟨-, hhl, hNR, hrs, hlive, hbtop⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, ⟨hrh, hrr, hrb⟩, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hrsl := hrs.1
  have hlen6 : 0 < s.regs.rbp.toBitVec.toNat → 6 ≤ (a.a.rs.drop (6 * g.i)).length := by
    intro h; rw [List.length_drop]; omega
  have hrd : RdOK s.regs.rbx.toBitVec (8 * (a.a.rs.drop (6 * g.i)).length) := by
    rw [hrbx, List.length_drop]; exact hrr.sub _ _ (by omega)
  have hneed' : a.lo.toNat + (nc + 32) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 24) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    omega
  have hts : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by omega)
  rw [hts] at hsr hsw
  xrun hk
  case ht =>
    rename_i hz
    have hz' : s.regs.rbp.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.p.recs.length := by
      have : s.regs.rbp.toBitVec.toNat = 0 := by rw [hz']; rfl
      omega
    xend
    have hd' : Done T.I mode a.fe a.a.p.recs a.σ a.a.p.recs.length g.σ := hiN ▸ hdone
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (a.a.p.recs.map (·.cvR)) g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept
      ⟨ConLecheX86.Prove.F11.StreamRecs.Done.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    have h24' : (s.regs.rsp.toBitVec + 24#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
    rw [htsp, frame3s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by omega)]
    rw [hrbx, rs_join _ _ _ (by omega)] at hm
    have hm' := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))) hm
    simp only [srSig]
    xsep hm'
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.rbp.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.rbp.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.rbp.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have h6 := hlen6 hpos
    have hlt : g.i < a.a.p.recs.length := by omega
    have h6i : 6 * g.i < a.a.rs.length := by omega
    have hcs : a.a.rs.drop (6 * g.i) = a.a.rs[6 * g.i] :: a.a.rs.drop (6 * g.i + 1) :=
      List.drop_eq_getElem_cons h6i
    have hl5 : 5 ≤ (a.a.rs.drop (6 * g.i + 1)).length := by rw [List.length_drop]; omega
    rw [hcs, pointsToWords64RO_cons]
    rw [hcs, List.length_cons] at hrd
    clear hlen6 h6
    xrun hk
    obtain ⟨hrsl', hrsj⟩ := hrs
    obtain ⟨hname, htype, hlps⟩ := hrsj g.i hlt
    have hgd : a.a.rs.getD (6 * g.i) 0#64 = a.a.rs[6 * g.i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6i]; rfl
    have hL : (List.drop (6 * g.i + 1) a.a.rs).getD 2 0#64 = a.a.rs.getD (6 * g.i + 3) 0#64 := by
      rw [getD_drop']
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 32) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
        at this
    refine F2.Prove.F11.wpS_callIE _ (F := ?F1) (by xtgt) hcv
      (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨(a.a.p.recs[g.i]).cvR, a.a.b, (List.drop (6 * g.i + 1) a.a.rs).getD 2 0#64, false, false, false⟩⟩ :
        IArgs T CcvA) ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal
      ?hdf ?hret ?hend
    case hmem =>
      delta IAt ccvSig
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, rfl, ?_, rfl, ?_, (hlive _ (List.getElem_mem hlt)).1.ext hext, hbtop,
        Leaf.LiveNm.ext hext (hlive _ (List.getElem_mem hlt)).2.1,
        fun n hn => Leaf.LiveNm.ext hext ((hlive _ (List.getElem_mem hlt)).2.2 n hn)⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 a.a.rs[6 * g.i])).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), ← hgd]
        exact hname
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (a.a.rs[6 * g.i] >>> 32))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)), ← hgd]
        exact htype
      · show a.a.b.LpsL ((List.drop (6 * g.i + 1) a.a.rs).getD 2 0#64) _
        rw [hL]; exact hlps
    case hxargs => trivial
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxacc => exact hrb
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 7 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
      cases v
      delta IAt ccvSig
      dsimp only
      xrun hk
      xcut (.loop ⟨g.i + 1, σ1, x1, φ1, rt1⟩)
      · unfold LoopRegsE LoopRegs
        refine ⟨⟨htsp, ?_, ?_, show g.i + 1 ≤ _ by omega, h12, h13, h14, h15, ?_, hkept, hS, hB,
          ⟨s0, hs0, hargs, hacc⟩, hal, ConLecheX86.Prove.F11.StreamRecs.Done.step hlt hdone hM1, hrep1, ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1, hka1,
          ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
            hext1.cap.trans hext.cap⟩, Nat.le_trans hφ1 hφ,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk, Nat.le_trans hrt hrt1, hroom1⟩, Eq.trans hx1 henv⟩
        · show s.regs.rbx.toBitVec + 48#64 = _
          rw [hrbx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        · show (s.regs.rbp.toBitVec - 1#64).toNat = _
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have := s.regs.rbp.toBitVec.isLt
          omega
        · first | rfl | exact hdf
      · rw [← pointsToWords64RO_cons, ← hcs, hrbx, rs_step _ _ _ (by omega)] at hm
        show m ⊨ _
        rw [hrbx, ← junk_join hrt hrt1]
        xsep hm
      · show a.a.p.recs.length - (g.i + 1) < a.a.p.recs.length - g.i; omega

/-- **`ib_class_stream_recs`'s code meets `srEC T mode nc`**, at every placement, whenever the code at
`check_constant_val` meets `ccvEC T nc`. -/
theorem sr_meets_codeE {k : Nat} (hk : XInfixAt code k) (mode : ConLeche.CheckMode) (nc : Nat)
    (hcv : (ccvEC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val")) :
    (srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsE T mode nc x R ra t).runs_label
    (fun | .entry => r_entryE T hk mode nc x R ra t | .loop g => r_loopE T hk mode nc hcv x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

theorem ib_class_stream_recs_meets_env {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_class_stream_recs k) (mode : ConLeche.CheckMode) (nc : Nat)
    (hcv : (ccvEC T nc).Meets 0 (Kraken.Labels.label! "check_constant_val")) :
    (srEC T mode nc).Meets 0 (Kraken.Labels.label! "ib_class_stream_recs") :=
  sr_meets_codeE T (code_eq_text ▸ hk) mode nc hcv

end ConLecheX86.F2.Prove.F11.StreamRecs.EC

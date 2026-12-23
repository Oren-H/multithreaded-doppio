import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.InstPis
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.InstPis

open_if_ns ConLecheX86.F2.Prove.F11

section ContractsE

variable [XHost] (T : TierI)

/-- **The contract of `ib_inst_pis_with` with the environment image kept**: `ipwC T nd` (the same signature
`ipSig nd`, the same model `instPisWith as e` at the tier's context) in the form `ibEC`, no entry fact, the exit
fact that the new image's environment words are the entry's. -/
def ipwEC (nd : Nat) : Contract (IArgs T IPA) :=
  ibEC T (ipSig nd) (fun x _ => @instPisWithF2 RState T.I x.as x.e) (fun _ => True)
    (fun a _ _ x2 => x2.env = a.x.env)

/-- The facts of the loop head: `LoopRegs`, and the image's environment is the entry's. -/
def LoopRegsE (nd : Nat) (a : IArgs T IPA) (t s : MachineData) (g : G T) : Prop :=
  LoopRegs T nd a t s g ∧ g.x.env = a.x.env

def cutsE (nd : Nat) (a : IArgs T IPA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_inst_pis_with" | .loop _ => "ib_inst_pis_with__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (ipwC T nd).args a s ∧ (ipwC T nd).acc a s
    | .loop g => fun s => LoopRegsE T nd a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((ipwC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        (s.regs.rbx.toBitVec ↦₃₂ᵣ* g.vs) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.as.length - g.i

theorem r_entryE {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T IPA) (R : SepProp) (ra : Int64)
    (t : MachineData) : (cutsE T nd a R ra t).Region ((ipwEC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hle, hla⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (nd + 48) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  have he32 : a.a.e < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hle
  simp only [ipwC, ipSig]
  delta ibC MachineData.noMem
  dsimp only
  refine wpS_conseq (fun m hm => sat_hsro hm) ?_
  refine wpS_exists (fun vs => wpS_pure_left (fun ⟨hvs, hvr⟩ => ?_))
  rw [← hsp, frame5 h40]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.loop ⟨0, a.a.e, a.σ, a.x, a.φ, vs⟩)
  · unfold LoopRegsE LoopRegs
    refine ⟨⟨?_, hdi, hsi, rfl, Nat.zero_le _, ?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
      by rw [← hsp]; exact hal, hvs, hvr, ConLecheX86.F2.Prove.F11.InstPis.Done.zero T _ _ _, hle, hrep, igeom_refl T _, hka,
      ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩, Nat.le_refl _, fun _ _ _ => rfl⟩, rfl⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = a.a.e
      simp only [BitVec.toNat_setWidth]
      rw [hdx, Nat.mod_eq_of_lt he32, Nat.mod_eq_of_lt (Nat.lt_trans he32 (by decide))]
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · rw [hbx, hbp, h12, h13, ← hdi] at hm
    xsep hm
  · show a.a.as.length - 0 < 2 ^ 64
    have := s.regs.rsi.toBitVec.isLt
    omega

theorem r_loopE {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (a : IArgs T IPA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsE T nd a R ra t).Region ((ipwEC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hi, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hvs, hvr,
    hdone, hlt, hrep, hgeo, hka, hext, hφ, hext_pk⟩, henv⟩ := hpre
  obtain ⟨-, -, ⟨-, -, -, -, hla⟩, -, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (nd + 48) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hts] at hsr hsw
  xrun hk
  case ht =>
    have hge : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = false := by assumption
    have hiN : g.i = a.a.as.length := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge; omega
    xend
    have hd' : Done T a.a.as a.a.e a.σ a.a.as.length g.t g.σ := hiN ▸ hdone
    have ht32 : g.t < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep.1.wf2 hlt
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T (some g.t) g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨ConLecheX86.F2.Prove.F11.InstPis.Done.last T hd', ⟨?_, hlt⟩, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec)).toNat = g.t
      simp only [BitVec.toNat_setWidth]
      rw [hr13, Nat.mod_eq_of_lt ht32, Nat.mod_eq_of_lt (Nat.lt_trans ht32 (by decide))]
    · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
        IbRoom a.S a.rb a.rt a.rl ∗ HsRO a.a.p a.a.as ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
      rw [Nat.sub_self, memRegion_zero, emp_sepConj, htsp, frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; omega)]
      rw [hrbx] at hm
      have hm' := ret_mem (hsro_of hvs hvr) hm
      xsep hm'
  case hf =>
    have hlt' : s.regs.r12.toBitVec.ult s.regs.rbp.toBitVec = true := by assumption
    have hiL : g.i < a.a.as.length := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt'; omega
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hlt
    have hok := hrep.1
    have hsp : g.t + 3 ≤ g.x.img.us.length := ConLecheX86.F2.Prove.F7.viewE_span hok hv
    have ht32 : g.t < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hlt
    have hj : s.regs.r13.toBitVec.toNat < g.x.img.us.length := by
      simp only [Handle] at hsp ht32 hr13 ⊢; omega
    have hj2 : s.regs.r13.toBitVec.toNat + 2 < g.x.img.us.length := by
      simp only [Handle] at hsp ht32 hr13 ⊢; omega
    have hj32 : s.regs.r13.toBitVec.toNat < 2 ^ 32 := by
      simp only [Handle] at ht32 hr13 ⊢; omega
    have hBw : WrOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
      rw [h15, hB]; exact hka.1.2.1
    have hB' : s.regs.r15.toBitVec = a.B := by rw [h15, hB]
    rw [kcells_at T hB']
    xrun hk
    case h =>
      have htag : BitVec.setWidth 8 (g.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) = 7#8 := by assumption
      have ht8 : BitVec.setWidth 8 (g.x.img.us.getD g.t 0#32) = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) :=
        ConLecheX86.F2.Roots.ViewE.tag8_2 hok.arena hv
      rw [hr13, ht8] at htag
      obtain ⟨d, b, rfl⟩ := pi_of_tag htag
      obtain ⟨hdl, hbl, hd3, hb3⟩ := echild2 hok.wf hv (Or.inr (Or.inr rfl))
      have hf : g.x.img.us.getD (g.t + 2) 0#32 = BitVec.ofNat 32 b :=
        (ConLecheX86.F2.Roots.ViewE.fields_of_view2 hok.arena hv).2
      have hb32 : b < 2 ^ 32 := by simp only [Handle] at hb3 ht32 ⊢; omega
      have hd32 : d < 2 ^ 32 := by simp only [Handle] at hd3 ht32 ⊢; omega
      have hl : s.regs.r12.toBitVec.toNat < g.vs.length := by
        rw [hr12, ← List.length_map (f := BitVec.toNat), hvs]; exact hiL
      have hrd : RdOK s.regs.rbx.toBitVec (4 * g.vs.length) := by rw [hrbx]; exact hvr
      rw [words32RO_splitB _ s.regs.r12.toBitVec g.vs hl]
      xrun hk
      have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
        have := harea.below (n := 48) (by omega)
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega]
          at this
      have hvi : (g.vs.getD g.i 0#32).toNat = a.a.as[g.i] := by
        have hl' : g.i < g.vs.length := by rw [← hr12]; exact hl
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl', Option.getD_some]
        simp only [← hvs, List.getElem_map]
      refine wpS_callK T.V (F := ?F) (by xtgt) hi1
        (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim, ⟨b, a.a.as[g.i], 0⟩⟩ : KArgs T.V HHN)
        ?hmem ?h14 ?h15 ?hregs ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        rw [kcells_at T hB']
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨?_, ?_, rfl, hbl, (hla _ (List.getElem_mem hiL)).ext hext⟩
        · show (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = b
          rw [hr13, hf, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          simp only [Handle] at hb32 ⊢
          omega
        · show (BitVec.setWidth 64 (g.vs.getD s.regs.r12.toBitVec.toNat 0#32)).toNat = a.a.as[g.i]
          rw [BitVec.toNat_setWidth, hr12, hvi]
          have := (g.vs.getD g.i 0#32).isLt
          rw [hvi] at this
          omega
      case hrep => exact hrep
      case hn => exact Nat.le_trans hφ hφt
      case htop => exact Nat.le_trans hφ hφt
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hka
      case hxacc => trivial
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · repeat (first | exact hm' | apply any_absorb)
      case hret =>
        intro s1 v σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
        obtain ⟨hrax, hlv⟩ := hres1
        have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv
        have henv1 : x1.env = a.x.env := hgeo1.2.2.1.trans henv
        simp only [ConLecheX86.F2.Prove.F7.KAt, emp_sepConj]
        xrun hk
        xcut (.loop ⟨g.i + 1, v, σ1, x1, φ1, g.vs⟩)
        · unfold LoopRegsE LoopRegs
          refine ⟨⟨htsp, hrbx, hrbp, ?_, show g.i + 1 ≤ _ by omega, ?_, h14, h15, rfl, hkept, hS, hB,
            ⟨s0, hs0, hargs, hacc⟩, hal, hvs, hvr, ConLecheX86.F2.Prove.F11.InstPis.Done.step T hiL hdone hv hM1, hlv, hrep1,
            igeom_trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo1), ConLecheX86.F2.Prove.F7.KAcc.of_geom hka hgeo1,
            ⟨fun h e he => hext1.nodes h e (hext.nodes h e he), Nat.le_trans hext.top hext1.top,
              hext1.cap.trans hext.cap⟩, Nat.le_trans hφ1 hφ,
            ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk⟩, henv1⟩
          · show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
            rw [BitVec.toNat_add, hr12]
            simp only [BitVec.toNat_ofNat]
            have := s.regs.rbp.toBitVec.isLt
            omega
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = v
            have hrax' : s1.regs.rax.toBitVec.toNat = v := hrax
            simp only [BitVec.toNat_setWidth]
            rw [hrax', Nat.mod_eq_of_lt hv32, Nat.mod_eq_of_lt (Nat.lt_trans hv32 (by decide))]
        · rw [← words32RO_splitB _ s.regs.r12.toBitVec g.vs hl] at hm
          xsep hm
        · show a.a.as.length - (g.i + 1) < a.a.as.length - g.i
          omega
    case ht =>
      have htag : (BitVec.setWidth 8 (g.x.img.us.getD s.regs.r13.toBitVec.toNat 0#32) == 7#8) = false := by
        assumption
      have ht8 : BitVec.setWidth 8 (g.x.img.us.getD g.t 0#32) = BitVec.ofNat 8 (ConLecheX86.Prove.Store.tagOf (.e v)) :=
        ConLecheX86.F2.Roots.ViewE.tag8_2 hok.arena hv
      rw [hr13, ht8] at htag
      have hn : tagE v ≠ ETag.forallE := tagE_ne_of (by simpa using htag)
      xend
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T none g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
        ⟨ConLecheX86.F2.Prove.F11.InstPis.Done.none T hiL hdone hv hn, rfl, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ henv ?_
      · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
        rw [htsp]; bv_omega
      · show m ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗
          IbRoom a.S a.rb a.rt a.rl ∗ HsRO a.a.p a.a.as ∗ memRegion a.rt (a.rt.toNat - a.rt.toNat) ∗
          memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
        rw [Nat.sub_self, memRegion_zero, emp_sepConj, htsp,
          frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by rw [← htsp]; omega)]
        rw [hrbx, ← kcells_at T hB'] at hm
        have hm' := ret_mem (hsro_of hvs hvr) hm
        xsep hm'

/-- **`ib_inst_pis_with` meets `ipwEC`** on every host that holds the file's code, at every placement `k`,
whenever the code at `inst1_m` meets `inst1K T.V nd`. -/
theorem ipw_meets_codeE {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsE T nd x R ra t).runs_label
    (fun | .entry => r_entryE T hk nd x R ra t | .loop g => r_loopE T hk nd hi1 x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ContractsE

theorem ib_inst_pis_with_meets_env [XHost] (T : TierI) (nd : Nat) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_inst_pis_with k)
    (hi1 : (inst1K T.V nd).Meets 0 (Kraken.Labels.label! "inst1_m")) :
    (ipwEC T nd).Meets 0 (Kraken.Labels.label! "ib_inst_pis_with") :=
  ipw_meets_codeE T (code_eq_text ▸ hk) nd hi1

end ConLecheX86.F2.Prove.F11.InstPis

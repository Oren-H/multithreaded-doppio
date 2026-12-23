import ConLecheX86.F2.Prove.F11.G2.Bound
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G2.BoundE
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.G2.Bound
open_if_ns ConLecheX86.Prove.F11.G2.Bound
open_if_ns ConLecheX86.Prove.F11.G2.Bound
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
local syntax "xdropE " term : tactic
macro_rules
  | `(tactic| xdropE $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

section ProofE

variable [XHost] (T : TierI)

/-- **`ib_check_bound(rdi p)` with the environment's image kept.** -/
def boundKC (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) : Contract (IArgs T ShA) :=
  ibEC T (boundSig FA nd) (fun x fe => @checkBlockBoundF2 RState T.I x.mode fe x.p)
    (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

def boundEC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) :
    Contract (IArgs T ShA) :=
  ibEC T (boundSig FA nd) (fun x fe => @checkBlockBoundF2 RState T.I x.mode fe x.p)
    (fun _ => True) (fun a _ _ x' => Nest.EnvPfxKeep (L.img a.x.env) (L.img x'.env))

/-- The cut table: `cuts` with `boundKC` in place of `boundC`. -/
def cutsK (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat) (a : IArgs T ShA)
    (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_check_bound"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (boundKC T FA nd).args a s ∧ (boundKC T FA nd).acc a s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗
          (ROCells a.a.R ∗ a.a.b.cells) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 0

theorem tail_outK {FA : RO → BitVec 64 → BlockShape → Prop} {nd : Nat}
    {a : IArgs T ShA} {R : SepProp} {ra : Int64} {t t' : MachineData} {st : MachineState}
    (x1 : KImg T.V) (φ1 : Nat) (hgeo : IGeom T a.x x1) (hφ : φ1 ≤ a.φ)
    (hφ_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store a.σ.store a.x.img x1.img)
    (hkeep : x1.env = a.x.env) (hb : a.a.p.boundedProp = true)
    (hrsp : t'.regs.rsp = t.regs.rsp) (hsv : Kraken.X64.SysV.SavedRegs t t') (hk : Kept t t')
    (h : (ctorsC T nd).Outcome 0
      (⟨a.S, a.B, a.fe, x1, a.σ, φ1, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨a.a, false⟩⟩ : IArgs T CtorsA) R ra t' st) :
    (boundKC T FA nd).Outcome 0 a R ra t st := by
  have hr : t'.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hrsp]
  rcases h with ⟨hpc, ⟨hr2, hdf2, hsv2, hm2⟩, hk2, -⟩ | ⟨hend, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf2, ?_, ?_⟩, ?_, trivial⟩
    · rw [← hr]; exact hr2
    · exact ⟨hsv2.1.trans hsv.1, hsv2.2.1.trans hsv.2.1, hsv2.2.2.1.trans hsv.2.2.1,
        hsv2.2.2.2.1.trans hsv.2.2.2.1, hsv2.2.2.2.2.1.trans hsv.2.2.2.2.1, hsv2.2.2.2.2.2.trans hsv.2.2.2.2.2⟩
    · have hr' : t'.noMem.regs.rsp.toBitVec = t.noMem.regs.rsp.toBitVec := hr
      rw [hr'] at hm2
      have key : (ctorsC T nd).post
          (⟨a.S, a.B, a.fe, x1, a.σ, φ1, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨a.a, false⟩⟩ : IArgs T CtorsA)
          t'.noMem st.data.noMem ⊢ (boundKC T FA nd).post a t.noMem st.data.noMem := by
        simp only [ctorsC, boundKC, ibEC, ibXC, ibC]
        refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
          sepExists_elim fun φ' => sepExists_elim fun rt' =>
            pure_elim fun ⟨⟨hmod, _, hrep', hgeo', hacc', hext', hφ', hext'_pk, hrt', hroom'⟩, hkp⟩ => ?_
        refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
          (Entails.sepExists_right φ' (Entails.sepExists_right rt' ?_))))
        refine SepProp.entails_trans ?_ (pure_intro ⟨⟨?_, trivial, hrep', ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo', hacc',
          hext', Nat.le_trans hφ' hφ,
          ConLecheX86.F2.Prove.F7.KPadsKept.trans (a := a.σ.store) (b := a.σ.store)
            ⟨fun _ _ h => h, Nat.le_refl _, rfl⟩ hext' hφ_pk hext'_pk, hrt', hroom'⟩, hkp.2.trans hkeep⟩)
        · rw [hr']; exact entails_refl _
        · rw [bound_eq_ctors _ _ _ _ hb]; exact hmod
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ hm => Satisfies.mono (sepConj_mono_left key) hm) h) hm2
    · exact ⟨hk2.1.trans hk.1, hk2.2.1.trans hk.2.1, hk2.2.2.1.trans hk.2.2.1, hk2.2.2.2.trans hk.2.2.2⟩
  · exact Or.inr ⟨GiveUpAt.trans hend hsv.2.2.2.2.1 hsv.2.2.2.2.2 hk, hm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- **The region**, `r_entry` with the equality threaded: the flags call gives `x1.env = a.x.env` by `KGeom`,
and the tail jump gives `ib_check_ctors`'. -/
theorem r_entryK {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfl : (flagsAtG T FA (144 + nd)).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hct : (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T FA nd a R ra t).Region ((boundKC T FA nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs0, hacc⟩ := hpre
  obtain ⟨hargs, -⟩ := id hargs0
  obtain ⟨h14, h15, ⟨⟨hdi, hin, hlive⟩, hFA, htb⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hRacc, hbacc⟩, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (64 + (96 + nd)) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 8) h8
  rw [frame1 h8]
  have hr8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64 - 8#64) := by
    have := harea.below (n := 16) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 8#64 - 8#64 by bv_omega] at this
  have hal' : (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0 := by omega
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hS : s.regs.r14.toBitVec = a.S := h14
  xrun hk
  xcallK hfl with (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, false, a.lo, a.lim, ⟨a.a.R, a.a.pa, a.a.p, 0⟩⟩ :
      KArgs T.V FlA) (frame := F1)
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨hdi, rfl, hFA, (by decide : (0 : Nat) < 2 ^ 32)⟩
  case hrep => exact hrep
  case hn => exact hφ
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (144 + nd) + 8 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; omega
  case hacc => exact hka
  case hxacc => exact hRacc
  case harea => exact harea'
  case hal => exact hal'
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14'
    · rw [F7.callEntry_r15]; exact h15'
    · xdropE hm'
  case hret =>
    intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    have hm1' : (Except.ok (((a.a.p.flagsAt 0).hasEta, a.a.p.boundedProp), a.σ) : Except Stop _) =
        .ok (v1, σ1) := hm1
    simp only [Except.ok.injEq, Prod.mk.injEq] at hm1'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hm1'
    have hdx : s1.regs.rdx.toBitVec.getLsbD 1 = a.a.p.boundedProp := hres1.2
    have hG1 : KGeom T.V a.x x1 := hgeo1
    have hΦ1 : φ1 ≤ a.φ := hφ1
    have hR1 : KRep T.V a.fe x1 a.σ := hrep1
    have hkeep1 : x1.env = a.x.env := hG1.2.2.1
    xrun hk
    case ht.h =>
      rename_i hz
      have hbp0 : a.a.p.boundedProp = false := by rw [← hdx]; exact bit1_of_and hz
      xend
      refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () a.σ x1 φ1 a.rt ?_ (by first | rfl | exact hdf | assumption)
        ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept
        ⟨by rw [bound_eq_pure _ _ _ _ hbp0]; rfl, trivial, hR1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG1, hka.of_geom hG1, hext1, hΦ1, hext1_pk,
          Nat.le_refl _, hroom⟩ hkeep1 ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      rw [← hsp, frame1 h8]
      have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left
          (pointsTo64_memRegion _ _))))))) hm
      dsimp only [boundSig]
      try simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
      xsep hm'
    case hf.h =>
      rename_i hnz _
      have hne : ¬(BitVec.setWidth 32 s1.regs.rdx.toBitVec &&& 2#32 = 0#32) := by
        intro h0; rw [h0] at hnz; exact absurd hnz (by decide)
      have hbp1 : a.a.p.boundedProp = true := by rw [← hdx]; exact bit1_of_and_ne hne
      intro m hm
      refine Runs.mono (hct (⟨a.S, a.B, a.fe, x1, a.σ, φ1, a.lo, a.lim, a.rb, a.rt, a.rl, ⟨a.a, false⟩⟩ :
        IArgs T CtorsA) R ra _ ?_ ?_ ?_ ?_) ?_
      · refine ⟨?_, by first | rfl | exact hdf | assumption, ?_⟩
        · show s.regs.rsp.toBitVec.toNat % 16 = 8; exact hal
        · have h1 : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
              ((KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb a.rt a.rl ∗
                (ROCells a.a.R ∗ a.a.b.cells) ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R) := by
            rw [frame1 h8]
            have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
              (sepConj_mono_right (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
            simp only [memRegion_zero, emp_sepConj]
            xsep hm'
          exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => sat_split_region (by decide) h)
            (sat_split_retCell h1)
      · exact ⟨h14, h15, ⟨⟨hdi, hin, hlive⟩, rfl, htb⟩, hR1, Nat.le_trans hΦ1 hφ, hlim, hneed, hroom⟩
      · exact ⟨hka.of_geom hG1, hra, ⟨hRacc, hbacc⟩, harea⟩
      · exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)
      · intro st hst
        exact Or.inl (tail_outK T x1 φ1 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG1) hΦ1 hext1_pk hkeep1 hbp1 hsp
          ⟨hbx, hbp, h12, h13, h14', h15'⟩ hkept hst)

/-- **`ib_check_bound` meets the keep contract** on every host that holds the file's code, at every placement. -/
theorem bound_meets_codeK {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfl : (flagsAtG T FA (144 + nd)).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hct : (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors")) :
    (boundKC T FA nd).Meets 0 (Kraken.Labels.label! "ib_check_bound") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  simp only [BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  exact (cutsK T FA nd x R ra t).runs_label
    (fun | .entry => r_entryK T hk FA nd hfl hct x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_check_bound` keeps the environment's image (THE RESULT).** The code the reader reads from the pinned
text of `ib_check_bound`, placed anywhere in any host program, meets `boundKC T FA nd` whenever the
code at `ib_flags_at` meets `flagsAtG T FA (144 + nd)` and the code at `ib_check_ctors` meets `ctorsC T nd` —
the SAME equality, which is where the obligation goes next. -/
theorem ib_check_bound_meetsKC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_bound k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfl : (flagsAtG T FA (144 + nd)).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hct : (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors")) :
    (boundKC T FA nd).Meets 0 (Kraken.Labels.label! "ib_check_bound") :=
  bound_meets_codeK T (code_eq_text ▸ hk) FA nd hfl hct

/-- **The prefix form follows from the equality**, with no second region proof: the two contracts differ only
in the `xpost`, and `x'.env = a.x.env` gives `EnvPfxKeep (L.img a.x.env) (L.img x'.env)` by
`Nest.EnvPfxKeep.of_eq`. -/
theorem bound_meetsE_of_KC {entry : Int64} (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (h : (boundKC T FA nd).Meets 0 entry) : (boundEC T L FA nd).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact entails_refl _
  · intro s
    rw [sepConj_emp]
    simp only [boundKC, boundEC, ibEC, ibC]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => sepExists_elim fun rt' => pure_elim fun ⟨h9, hkp⟩ => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.sepExists_right rt' ?_))))
    exact SepProp.entails_trans (entails_refl _)
      (pure_intro ⟨h9, Nest.EnvPfxKeep.of_eq (congrArg L.img hkp)⟩)

/-- **`ib_check_bound` keeps the environment's prefix**, from the equality. -/
theorem ib_check_bound_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_bound k)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hfl : (flagsAtG T FA (144 + nd)).Meets 0 (Kraken.Labels.label! "ib_flags_at"))
    (hct : (ctorsC T nd).Meets 0 (Kraken.Labels.label! "ib_check_ctors")) :
    (boundEC T L FA nd).Meets 0 (Kraken.Labels.label! "ib_check_bound") :=
  bound_meetsE_of_KC T L FA nd (ib_check_bound_meetsKC T hk FA nd hfl hct)

end ProofE

end ConLecheX86.F2.Prove.F11.G2.Bound

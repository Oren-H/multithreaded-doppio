import ConLecheX86.F2.Prove.F11.G2.IdxSorts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.Prove.F11.Nest.EnvKeep
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.InstPisWith
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F7.MajorIsProof
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IdxSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`. -/
local syntax "xdropI " term : tactic
macro_rules
  | `(tactic| xdropI $h) => `(tactic|
      (have h0 := ConLecheX86.Prove.F7.any_frame $h
       repeat (first
         | exact h0
         | replace h0 := ConLecheX86.Prove.F7.any_absorb h0)))

/-- `xcallKX`. -/
local syntax "xcallKXi2 " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKXi2 $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

local syntax "xcallIEi " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEi $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

section ProofE

variable [XHost] (T : TierI)

/-- **`ib_check_idx_sorts(rdi p)` with the environment image kept**: `idxC` as the `ibEC` twin,
no entry fact, the exit fact `x'.env = a.x.env`. -/
def idxKC (nd : Nat) : Contract (IArgs T ShA) :=
  ibEC T (idxSig nd) (fun x fe => @checkBlockIdxSortsF2 RState T.I x.mode fe x.p x.p.members) (fun _ => True)
    (fun a _ _ x' => x'.env = a.x.env)

def idxEC (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) : Contract (IArgs T ShA) :=
  ibEC T (idxSig nd) (fun x fe => @checkBlockIdxSortsF2 RState T.I x.mode fe x.p x.p.members) (fun _ => True)
    (fun a _ _ x' => Nest.EnvPfxKeep (L.img a.x.env) (L.img x'.env))

/-- A give-up of `ibEC` at the function's own exit (`ibC.out_end` for the `ibEC` form: the same `ends`). -/
theorem ibEC_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- The cut table of the KC form: `cuts` with `idxKC` in place of `idxC`, the loop head carrying
`g.x.env = a.x.env`. -/
def cutsK (nd : Nat) (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_check_idx_sorts" | .loop _ => "ib_check_idx_sorts__mem"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (idxKC T nd).args a s ∧ (idxKC T nd).acc a s
    | .loop g => fun s => LoopRegs T nd a t s g ∧ g.x.env = a.x.env
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((idxKC T nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (ROCells a.a.R ∗ (a.a.pa ↦₆₄ᵣ* g.hdr) ∗
        ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
        memRegion a.rt (g.rt.toNat - a.rt.toNat) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.p.members.length - g.i

theorem r_entryK {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T ShA)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T nd a R ra t).Region ((idxKC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, ⟨hdr, hinH, hsh⟩, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs.1
  obtain ⟨hka, hra, hroa, harea⟩ := id hacc
  have hneed' : a.lo.toNat + (48 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h40 : a.lo.toNat + 40 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) h40
  simp only [idxKC, idxSig]
  delta ibEC ibC MachineData.noMem
  dsimp only
  rw [← hsp, frame5 h40]
  refine wpS_take hinH (by xent) ?_
  have hrh : RdOK s.regs.rdi.toBitVec (8 * hdr.length) := by rw [hdi]; exact ROAcc.rd hroa hinH
  have hhl : hdr.length = 9 := hsh.1
  have hhl8 : 8 < hdr.length := by rw [hhl]; decide
  rw [← hdi]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  have hK : (lo32 hdr 0).toNat = a.a.p.members.length := hsh.2.1
  have hNP : (hi32 hdr 1).toNat = a.a.p.nP := hsh.2.2.1
  xcut (.loop ⟨0, a.σ, a.x, a.φ, a.rt, hdr⟩)
  · refine ⟨?_, rfl⟩
    unfold LoopRegs
    refine ⟨?_, hdi, ?_, ?_, Nat.zero_le _, ?_, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs.1, hacc⟩,
      by rw [← hsp]; exact hal, hinH, hsh, Done.zero _ _ _ _ _, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Store.Ext.refl _,
      Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show hdr.getD 6 0#64 = MsAddr hdr 0
      simp [MsAddr]
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = _
      rw [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide)),
        Nat.sub_zero]
      exact hK
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 1 0#64 >>> 32))).toNat = _
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
      exact hNP
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
  · rw [hbx, hbp, h12, h13, hdi] at hm
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    xsep hm
  · have := (lo32 hdr 0).isLt
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_loopK {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsK T nd a R ra t).Region ((idxKC T nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hi, hr13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh,
    hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv⟩ := hpre
  obtain ⟨-, -, ⟨-, -, hlive⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hroa, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    omega
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by omega)
  rw [hts] at hsr hsw
  have hrh : RdOK s.regs.rbx.toBitVec (8 * g.hdr.length) := by rw [hrbx]; exact ROAcc.rd hroa hinH
  have hhl : g.hdr.length = 9 := hsh.1
  have hhl8 : 8 < g.hdr.length := by rw [hhl]; decide
  rw [← hrbx]
  xrun hk
  case ht =>
    rename_i hz
    have hz' : s.regs.r12.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.p.members.length := by
      have : s.regs.r12.toBitVec.toNat = 0 := by rw [hz']; rfl
      omega
    xend
    have hd' : Done T.I a.a.mode a.fe a.a.p a.σ a.a.p.members.length g.σ := hiN ▸ hdone
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨Done.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))))) hm
    have hinB : InRO a.a.R s.regs.rbx.toBitVec g.hdr := by rw [hrbx]; exact hinH
    have hm2 := sat_give hinB (by xent) hm1
    have hfr := frame5 (lo := a.lo) (r := t.regs.rsp.toBitVec) (by omega)
    have e2 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [htsp]; bv_omega
    have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [htsp]; bv_omega
    have e4 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [htsp]; bv_omega
    have e5 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [htsp]; bv_omega
    rw [hts, e2, e3, e4, e5] at hfr
    rw [hfr, htsp]
    simp only [idxSig]
    show m ⊨ _
    xsep hm2
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.r12.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.r12.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.r12.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : g.i < a.a.p.members.length := by omega
    obtain ⟨e, hinE, hel, hname, htype, hdt, hnidx, hnc, hlpsE, hcsE⟩ := hsh.2.2.2.2.2.2 g.i hlt
    have hinE' : InRO a.a.R s.regs.rbp.toBitVec e := by rw [hrbp]; exact hinE
    have hre : RdOK s.regs.rbp.toBitVec (8 * e.length) := ROAcc.rd hroa hinE'
    have hel4 : 4 < e.length := by rw [hel]; decide
    refine wpS_take hinE' (by xent) ?_
    xrun hk
    have hmemI : a.a.p.members[g.i] ∈ a.a.p.members := List.getElem_mem hlt
    have hlv := hlive.1 _ hmemI
    have hty : LiveE g.σ.store (a.a.p.members[g.i]).cvT.type := hlv.1.1.2.ext hext
    have hnP32 : a.a.p.nP < 2 ^ 32 := by rw [← hsh.2.2.1]; exact (hi32 g.hdr 1).isLt
    have hnI32 : (a.a.p.members[g.i]).nIdx < 2 ^ 32 := by rw [← hnidx]; exact (hi32 e 1).isLt
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 48) (by omega)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; bv_omega] at this
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by omega
    xcallIEi hop with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨a.a.p.nP + (a.a.p.members[g.i]).nIdx, (a.a.p.members[g.i]).cvT.type, 0⟩⟩ : IArgs T OpA) (frame := F1)
    case hmem =>
      simp only [IAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨?_, ?_, rfl, hty⟩
      · show (s.regs.r13.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32))).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        have : (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32)).toNat = (a.a.p.members[g.i]).nIdx := hnidx
        rw [this, hr13]
        show _ = a.a.p.nP + (a.a.p.members[g.i]).nIdx
        omega
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 0 0#64 >>> 32))).toNat = _
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact htype
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
    case hxargs => trivial
    case hxacc => trivial
    case harea => exact harea'
    case hal => exact hal'
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 hx1
      have hx1' : x1.env = g.x.env := hx1
      have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
      have hφ1' : φ1 ≤ g.φ := hφ1
      have hext1' : g.σ.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hgeo1' : IGeom T g.x x1 := hgeo1
      have hroom1' : IbRoomOK a.rb rt1 a.rl := hroom1
      simp only [IAt]
      have hax : ∀ x y : MachineData, (afterCall x y).regs.rdx = y.regs.rdx := fun _ _ => rfl
      have hrax : ∀ x y : MachineData, (afterCall x y).regs.rax = y.regs.rax := fun _ _ => rfl
      simp only [hax]
      rcases v1 with _ | ⟨fvs, r1⟩
      · simp only [emp_sepConj]
        xrun hk
        case ht =>
          xend
          exact ibEC_out_end T GiveUp.exhausted h14 h15 rfl hkept
            (by simp only [← sepConj_assoc] at hm; exact any_frame hm)
        have hb : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
        exfalso
        have h0 : s1.regs.rax.toBitVec.toNat = 0 := hres1
        have h0' : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq h0
        rw [h0'] at hb
        exact absurd hb (by decide)
      simp only [RoomWith, pure_sepConj_pure_assoc]
      simp only [sepConj_assoc, emp_sepConj, sepConj_pure_left_comm]
      refine wpS_pure_front ?_
      rintro ⟨hlenF, hD1, hD2⟩
      have hlenF' : fvs.length = a.a.p.nP + (a.a.p.members[g.i]).nIdx := hlenF
      have hnPle : a.a.p.nP ≤ fvs.length := by omega
      rw [ibList_split s1.regs.rdx.toBitVec fvs a.a.p.nP hnPle]
      xrun hk
      case ht =>
        xend
        exact ibEC_out_end T GiveUp.exhausted h14 h15 rfl hkept
          (by simp only [← sepConj_assoc] at hm; exact any_frame hm)
      have hb : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
      xcallKXi2 hfs with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
          ⟨a.a.mode, s1.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * a.a.p.nP), fvs.drop a.a.p.nP,
            (a.a.p.members[g.i]).nIdx, a.a.p.nP, a.a.p.resSort, true, false, 0#64, []⟩⟩ : KArgs T.V FieldA)
          (frame := F2)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        rw [show IbList 0#64 (u32s []) = emp from rfl, sepConj_emp]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        show FieldA.regs _ _ _
        unfold FieldA.regs
        refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, by simp, by simp, ?_⟩
        · show s1.regs.rdx.toBitVec + s.regs.r13.toBitVec * 4#64 = s1.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * a.a.p.nP)
          congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hr13]
          show a.a.p.nP * 4 % 2 ^ 64 = 4 * a.a.p.nP % 2 ^ 64
          rw [Nat.mul_comm]
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 (e.getD 1 0#64 >>> 32))).toNat = _
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
          exact hnidx
        · exact hr13
        · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (g.hdr.getD 2 0#64 >>> 32)))).toNat = _
          have h32 := (BitVec.setWidth 32 (g.hdr.getD 2 0#64 >>> 32)).isLt
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans h32 (by decide)),
            Nat.mod_eq_of_lt h32]
          exact hsh.2.2.2.1
        · show (1#64 : BitVec 64).toNat = FieldA.modeWord ⟨a.a.mode, _, _, _, _, _, true, false, _, []⟩
          simp [FieldA.modeWord]
        · show (a.a.p.members[g.i]).nIdx ≤ (fvs.drop a.a.p.nP).length
          rw [List.length_drop]; omega
        · intro h hh
          obtain ⟨i, ty, hv, -⟩ := hres1.2.2 h (List.mem_of_mem_drop hh)
          show (σ1.store.viewE? h).isSome
          rw [hv]; rfl
        · exact LiveL.ext' (hext.trans hext1) hlive.2.1
        · show a.a.p.nP + (a.a.p.members[g.i]).nIdx < 2 ^ 62
          omega
      case hxa => rfl
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; omega
      case hacc => exact hka1
      case hxacc =>
        refine ⟨?_, RdOK.zero _⟩
        show RdOK (s1.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * a.a.p.nP)) (4 * (fvs.drop a.a.p.nP).length)
        refine RdOK.within_wr hra.2.2.2 ?_
        have := hroom1'.le2
        have := rt1.isLt
        have hlt64 : s1.regs.rdx.toBitVec.toNat + 4 * a.a.p.nP < 2 ^ 64 := by omega
        have e1 : (s1.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * a.a.p.nP)).toNat =
            s1.regs.rdx.toBitVec.toNat + 4 * a.a.p.nP := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * a.a.p.nP < 2 ^ 64),
            Nat.mod_eq_of_lt hlt64]
        have e2 : (s1.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * a.a.p.nP) - a.rt).toNat =
            s1.regs.rdx.toBitVec.toNat + 4 * a.a.p.nP - a.rt.toNat :=
          by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e1]; omega), e1]
        rw [e2, List.length_drop]
        omega
      case harea => exact harea'
      case hal => exact hal'
      case hdf => rfl
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · simp only [← sepConj_assoc] at hm'; exact any_frame hm'
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        have hgeo2' : KGeom T.V x1 x2 := hgeo2
        have hext2' : σ1.store.Ext σ2.store := hext2
        have hext2'_pk := hext2_pk
        have hφ2' : φ2 ≤ φ1 := hφ2
        have hM1 : @openPisAtFvarsFF2 RState T.I (a.a.p.nP + (a.a.p.members[g.i]).nIdx) (a.a.p.members[g.i]).cvT.type 0
            g.σ = .ok (some (fvs, r1), σ1) := hm1
        have hM2 : @checkStructFieldSortsIF2 RState T.I a.a.mode a.fe true false a.a.p.resSort a.a.p.nP
            (fvs.drop a.a.p.nP) [] (a.a.p.members[g.i]).nIdx σ1 = .ok ((), σ2) := hm2
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xrun hk
        xcut (.loop ⟨g.i + 1, σ2, x2, φ2, rt1, g.hdr⟩)
        · refine ⟨?_, hgeo2'.2.2.1.trans (hx1'.trans henv)⟩
          unfold LoopRegs
          refine ⟨htsp, hrbx, ?_, ?_, hlt, hr13, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hinH, hsh,
            Done.step hlt hdone hM1 hM2, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1') (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2'),
            hka1.of_geom hgeo2', hext.trans (hext1'.trans hext2'), Nat.le_trans hφ2' (Nat.le_trans hφ1' hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1'.trans hext2') hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2' hext1'_pk hext2'_pk)),
            Nat.le_trans hrt hrt1', hroom1⟩
          · show s.regs.rbp.toBitVec + 40#64 = MsAddr g.hdr (g.i + 1)
            rw [hrbp]
            simp only [MsAddr]
            rw [show 40 * (g.i + 1) = 40 * g.i + 40 by omega, BitVec.ofNat_add, BitVec.add_assoc]
          · show (s.regs.r12.toBitVec - 1#64).toNat = a.a.p.members.length - (g.i + 1)
            have h1le : (1#64) ≤ s.regs.r12.toBitVec := by
              rw [BitVec.le_def, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
            rw [BitVec.toNat_sub_of_le h1le, show (1#64 : BitVec 64).toNat = 1 from rfl]
            omega
        · rw [show IbList 0#64 (u32s []) = emp from rfl, sepConj_emp] at hm
          have hm2 := sat_give hinE' (by xent) hm
          rw [hrbx] at hm2
          have hxs : ((fvs.map (BitVec.ofNat 32)).take a.a.p.nP).length = a.a.p.nP := by
            rw [List.length_take, List.length_map]; omega
          have hfold := room_fold2 (art := a.rt) (rt := g.rt) (rt1 := rt1) (r := s1.regs.rdx.toBitVec)
            (q := s1.regs.rdx.toBitVec + BitVec.ofNat 64 (4 * a.a.p.nP))
            ((fvs.map (BitVec.ofNat 32)).take a.a.p.nP) (u32s (fvs.drop a.a.p.nP)) fvs.length
            (by rw [hxs]) (by rw [hxs, List.length_map, List.length_drop]; omega) hrt hD1 hD2
          have hm3 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left hfold)) hm2
          xsep hm3
        · show a.a.p.members.length - (g.i + 1) < a.a.p.members.length - g.i
          omega

theorem idx_meets_codeK {k : Nat} (hk : XInfixAt code k) (nd : Nat)
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (idxKC T nd).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsK T nd x R ra t).runs_label
    (fun | .entry => r_entryK T hk nd x R ra t | .loop g => r_loopK T hk nd hop hfs x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`ib_check_idx_sorts` meets `idxKC`.** The code the reader reads from the pinned text of `ib_check_idx_sorts`, placed anywhere in any host program, meets `idxKC T nd` (`idxC T nd` with the exit fact
`x'.env = a.x.env`) whenever the code at `ib_open_pis` meets `openPisEC T nd` and the code at `ib_field_sorts` meets
`fieldSortsG T nd`. -/
theorem ib_check_idx_sorts_meetsKC {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_idx_sorts k)
    (nd : Nat)
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (idxKC T nd).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts") :=
  idx_meets_codeK T (code_eq_text ▸ hk) nd hop hfs

theorem idx_meetsE_of_KC {entry : Int64} (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (h : (idxKC T nd).Meets 0 entry) : (idxEC T L nd).Meets 0 entry := by
  refine Contract.Meets.refine h ?_
  intro y t _ R hargs hacc _
  refine ⟨y, emp, ?_, hargs, hacc, ?_, fun _ h => h, fun _ _ h => h⟩
  · rw [sepConj_emp]; exact entails_refl _
  · intro s
    rw [sepConj_emp]
    simp only [idxKC, idxEC, ibEC, ibC]
    refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' =>
      sepExists_elim fun φ' => sepExists_elim fun rt' => pure_elim fun ⟨h9, hkp⟩ => ?_
    refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x'
      (Entails.sepExists_right φ' (Entails.sepExists_right rt' ?_))))
    exact SepProp.entails_trans (entails_refl _)
      (pure_intro ⟨h9, Nest.EnvPfxKeep.of_eq (congrArg L.img hkp)⟩)

/-- **`ib_check_idx_sorts` meets `idxEC`.** The code the reader reads from the pinned text of
`ib_check_idx_sorts`, placed anywhere in any host program, meets `idxEC T L nd` (`idxC T nd` with the
exit fact `EnvPfxKeep (L.img a.x.env) (L.img x'.env)`) whenever the code at `ib_open_pis` meets `openPisEC T nd` and
the code at `ib_field_sorts` meets `fieldSortsG T nd`. -/
theorem ib_check_idx_sorts_meetsE {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_check_idx_sorts k)
    (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat)
    (hop : (openPisEC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (fieldSortsG T nd).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (idxEC T L nd).Meets 0 (Kraken.Labels.label! "ib_check_idx_sorts") :=
  idx_meetsE_of_KC T L nd (ib_check_idx_sorts_meetsKC T hk nd hop hfs)

end ProofE

end ConLecheX86.F2.Prove.F11.G2.IdxSorts

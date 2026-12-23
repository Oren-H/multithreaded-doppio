import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F5.HasLooseBVarK
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.CtModel
import ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
import ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.F2.Prove.F7.KFacts
import X86WP.Loop.Tactic
import ConLecheX86.Prove.F11.Tbl.CheckTables151Defs
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2

namespace ConLecheX86.F2.Prove.F11.Tbl.CheckTables151
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesCode (code code_eq_text)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Env.Halves (halves words_halves)
open ConLecheX86.Prove.F11.Tbl.CheckTablesAux (allM_cons_true allM_nil hlb_run halves_getD tq_split lo_putW and_ne)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesAux
open ConLecheX86.Prove.F11.Tbl.CheckTablesHdr (live_ent hdrD_of_ent bit8_toNat fld8_lt hi16_toNat fld16_lt hi16_eq_iff hi16_shr liveNm_ext)
open ConLecheX86.F2.Prove.F11.Tbl.CheckTablesHdr
open ConLecheX86.Prove.F11.Tbl.CheckTables151 (TQes tqes_of Frame W frame7 wpS_ent ro_rd frame_weak any_frame any_absorb)

/-! ## The record, with its list of entries named -/

/-! ## The model's runs -/

/-- After the members before `i`: every run of the rest from `σi` is a run of the whole from `σ0`. -/
def TabDone (I : IndCtx RState) (fe : EnvV) (ts : List ProjTableH) (es : List (Option ProjTableH)) (σ0 : RState)
    (i : Nat) (σi : RState) : Prop :=
  ∀ σ', @checkBlockTablesF2 RState I fe ((es.drop i).filterMap id) σi = .ok ((), σ') →
    @checkBlockTablesF2 RState I fe ts σ0 = .ok ((), σ')

/-- After the bodies before `j` of the table `t`: every run of the rest from `σ` is a run of the whole from
`σi`. -/
def BodyDone (I : IndCtx RState) (fe : EnvV) (t : ProjTableH) (σi : RState) (j : Nat) (σ : RState) : Prop :=
  ∀ r σ', (t.bodies.toList.drop j).allM (@CtModel.bodyCheck RState I fe t) σ = .ok (r, σ') →
    t.bodies.toList.allM (@CtModel.bodyCheck RState I fe t) σi = .ok (r, σ')

/-! ## The cuts -/

/-- The ghost of `ib_check_tables__tab`: the member, the model state, the image, the fuel word. -/
structure TG (T : TierI) where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat

structure BG (T : TierI) where
  i : Nat
  σi : RState
  t : ProjTableH
  o : Nat
  j : Nat
  σ : RState
  x : KImg T.V
  φ : Nat

inductive Cut (T : TierI) | entry | tab (g : TG T) | body (g : BG T)

variable [XHost] (T : TierI)

/-- The facts of both loop heads besides the ghost's. -/
def Inv (a : IArgs T CtA) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧ s.regs.rbx.toBitVec = a.a.q ∧ s.regs.rbp.toBitVec = a.a.pa ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def cuts (nd : Nat) (es : List (Option ProjTableH)) (hdr : List (BitVec 64)) (a : IArgs T CtA) (R : SepProp)
    (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_check_tables" | .tab _ => "ib_check_tables__tab" | .body _ => "ib_check_tables__body"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (checkTablesC T nd).args a s ∧ (checkTablesC T nd).acc a s
    | .tab g => fun s => Inv T a t s ∧ s.regs.r12.toBitVec.toNat = g.i ∧ g.i ≤ a.a.p.members.length ∧
        TabDone T.I a.fe a.a.ts es a.σ g.i g.σ ∧
        KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img
    | .body g => fun s => Inv T a t s ∧ s.regs.r12.toBitVec.toNat = g.i ∧ g.i < a.a.p.members.length ∧
        s.regs.r13.toBitVec = a.a.q + BitVec.ofNat 64 (8 * g.o) ∧
        (∃ hi : g.i < es.length, es[g.i] = some g.t) ∧ a.a.ws.getD (1 + g.i) 0#64 = a.a.q + BitVec.ofNat 64 (8 * g.o) ∧
        g.o + tabWords g.t.numFields ≤ a.a.ws.length ∧
        g.j ≤ g.t.numFields ∧
        TabDone T.I a.fe a.a.ts es a.σ g.i g.σi ∧ BodyDone T.I a.fe g.t g.σi g.j g.σ ∧
        KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((checkTablesC T nd).pre a t.noMem ∗ R))
    | .tab g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
        memRegion s.regs.rsp.toBitVec 8 ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.rbx.toBitVec ↦₆₄* a.a.ws) ∗ (s.regs.rbp.toBitVec ↦₆₄ᵣ* hdr) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
    | .body g => fun s => SepProp.Satisfies (Frame ra t s.regs.rsp.toBitVec ∗
        memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
        (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 g.j) ∗
        KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗
        (s.regs.rbx.toBitVec ↦₆₄* a.a.ws.take g.o) ∗
        X86WP.Heap.pointsToWords32 s.regs.r13.toBitVec (halves ((a.a.ws.drop g.o).take (tabWords g.t.numFields))) ∗
        ((s.regs.r13.toBitVec + BitVec.ofNat 64 (8 * tabWords g.t.numFields)) ↦₆₄*
          a.a.ws.drop (g.o + tabWords g.t.numFields)) ∗
        (s.regs.rbp.toBitVec ↦₆₄ᵣ* hdr) ∗
        memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)
  meas
    | .entry => fun _ => 2 ^ 100
    | .tab g => fun _ => (a.a.p.members.length - g.i) * W + (W - 1)
    | .body g => fun _ => (a.a.p.members.length - g.i) * W + (g.t.numFields - g.j)

/-! ## The stack frame -/

/-! ## The entry -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (nd : Nat) (es : List (Option ProjTableH))
    (hdr : List (BitVec 64)) (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hes : TQes a.a.pa a.a.p a.a.ts a.a.q a.a.ws es) (hhdr : InRO a.a.R a.a.pa hdr) :
    (cuts T nd es hdr a R ra t).Region ((checkTablesC T nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hshape, hlive, hnames, htq, hbl⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, ⟨hrR, hrQ⟩, harea⟩ := id hacc
  obtain ⟨hesl, hts, hwl, hqb, hw0, hent⟩ := hes
  have hneed' : a.lo.toNat + (64 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  have hrQ' : RdOK s.regs.rdi.toBitVec (8 * a.a.ws.length) := by rw [hdi]; exact hrQ
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 56#64) 8 ∗
    memRegion a.lo ((s.regs.rsp.toBitVec - 56#64).toNat - a.lo.toNat) ∗
    (s.regs.rdi.toBitVec ↦₆₄* a.a.ws) ∗ (a.a.pa ↦₆₄ᵣ* hdr) ∗
    KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb a.rt a.rl ∗ ROCells a.a.R ∗ R) ?_ ?_
  · simp only [checkTablesC, ctSig, ibC, MachineData.noMem, TQCells]
    rw [← hsp, frame7 h56, hdi]
    refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (ro_take hhdr)))))))) ?_
    xent
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.tab ⟨0, a.σ, a.x, a.φ⟩)
  · refine ⟨⟨?_, hdi, hw0, h14', h15', hdf, hkept⟩, by first | rfl | trivial, Nat.zero_le _, ?_, hrep,
      ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl⟩
    · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · intro σ' h
      rw [hts]; simpa using h
  · rw [hbx, hbp, h12, h13, ← hw0] at hm
    simp only [Frame]
    xnormt
    xsep hm
  · show a.a.p.members.length * W + (W - 1) < 2 ^ 100
    unfold W; omega

/-! ## Access facts -/

/-! ## The member loop -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_tab {k : Nat} (hk : XInfixAt code k) (nd : Nat) (es : List (Option ProjTableH))
    (hdr : List (BitVec 64)) (a : IArgs T CtA) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (checkTablesC T nd).args a t.noMem) (hacc : (checkTablesC T nd).acc a t.noMem)
    (hes : TQes a.a.pa a.a.p a.a.ts a.a.q a.a.ws es) (hhdr : InRO a.a.R a.a.pa hdr)
    (hsh : ShapeHdr a.a.R a.a.b a.a.p hdr) (g : TG T) :
    (cuts T nd es hdr a R ra t).Region ((checkTablesC T nd).Outcome 0 a R ra t) (.tab g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept⟩, hi12, hik, hdone, hrep, hgeo, hka, hext, hφ, hext_pk⟩ := hpre
  obtain ⟨hS, hB, ⟨hdi, hshape, hlive, hnames, htq, hbl⟩, hrep0, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka0, hra, ⟨hrR, hrQ⟩, harea⟩ := id hacc
  obtain ⟨hesl, hts, hwl, hqb, hw0, hent⟩ := hes
  obtain ⟨hhl, hK, hnP, -, -, hlps, hms⟩ := hsh
  have hneed' : a.lo.toNat + (64 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  replace harea : StackArea a.lo t.regs.rsp.toBitVec := harea
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    have := harea.2.1
    omega
  have hts56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by omega)
  rw [hts56] at hsr hsw
  have hRh : RdOK s.regs.rbp.toBitVec (8 * hdr.length) := by rw [hrbp]; exact ro_rd hrR hhdr
  have hRq : RdOK s.regs.rbx.toBitVec (8 * a.a.ws.length) := by rw [hrbx]; exact hrQ
  have hkv : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat =
      a.a.p.members.length := by
    have h := hK
    simp only [ShK, lo32, BitVec.toNat_setWidth] at h
    have : a.a.p.k = a.a.p.members.length := rfl
    simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
    omega
  simp only [Frame] at hmem ⊢
  xrun hk
  case ht.h =>
    rename_i heq
    have hiN : g.i = a.a.p.members.length := by
      have := congrArg BitVec.toNat heq
      omega
    xend
    have hd : @checkBlockTablesF2 RState T.I a.fe a.a.ts a.σ = .ok ((), g.σ) :=
      hdone g.σ (by rw [@CtModel.ctab_end RState T.I a.fe es g.i (by omega)]; rfl)
    refine ConLecheX86.F2.Prove.F11.ibC.out_ret T () g.σ g.x g.φ a.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨hd, trivial, hrep, hgeo, hka, hext, hφ, hext_pk, Nat.le_refl _, hroom⟩ ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; bv_omega
    have h56t : a.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
    have hm' := Satisfies.mono (sepConj_mono_left (frame_weak ra t _)) hm
    rw [hrbx, hrbp] at hm'
    simp only [ctSig, TQCells]
    refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (ro_give hhdr)))))))) ?_
    rw [frame7 h56t, hts56, htsp, Nat.sub_self, memRegion_zero]
    xnormt
    xsep hm'
  case h.h.hf =>
    rename_i hne
    have hlt : g.i < a.a.p.members.length := by
      have h1 := beq_eq_false_iff_ne.1 hne
      have h2 : s.regs.r12.toBitVec.toNat ≠
          (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat :=
        fun h => h1 (BitVec.eq_of_toNat_eq h)
      omega
    have hlen : a.a.ws.length ≤ 2 ^ 61 := by omega
    have hix : (s.regs.r12.toBitVec * 8#64 + 8#64).toNat / 8 = 1 + g.i := by
      simp only [BitVec.toNat_add, BitVec.toNat_mul, hi12, BitVec.toNat_ofNat]
      omega
    have hesi := hent g.i (by omega)
    xrun hk
    case h.h.hf.h =>
      rename_i hnz
      rw [hix] at hnz
      obtain ⟨tb, htb⟩ : ∃ tb, es[g.i]'(by omega) = some tb := by
        cases h : es[g.i]'(by omega) with
        | none =>
          rw [h] at hesi
          exfalso
          simp [TQEntry] at hesi
          simp [hesi] at hnz
        | some tb => exact ⟨tb, rfl⟩
      rw [htb] at hesi
      obtain ⟨hnm, hlp, hnp, o, hwo, hok, hol, htab⟩ := hesi
      have hnf : tb.numFields < 2 ^ 32 := by
        obtain ⟨-, -, h, -⟩ := htab
        rw [← h]; exact (hi32 _ 0).isLt
      xcut (.body ⟨g.i, g.σ, tb, o, 0, g.σ, g.x, g.φ⟩)
      · refine ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept⟩, hi12, hlt, ?_, ⟨by omega, htb⟩, hwo, hol,
          Nat.zero_le _, hdone, fun r σ' h => by simpa using h, hrep, hgeo, hka, hext, hφ, hext_pk⟩
        show a.a.ws.getD ((s.regs.r12.toBitVec * 8#64 + 8#64).toNat / 8) 0#64 = _
        rw [hix, hwo]
      · simp only [Frame]
        rw [hix, hwo, ← hrbx]
        rw [tq_split s.regs.rbx.toBitVec a.a.ws o (tabWords tb.numFields) hol] at hm
        xsep hm
      · show (a.a.p.members.length - g.i) * W + (tb.numFields - 0) < (a.a.p.members.length - g.i) * W + (W - 1)
        unfold W; omega
    case ht.h =>
      rename_i hz
      rw [hix] at hz
      have hnone : es[g.i]'(by omega) = none := by
        cases h : es[g.i]'(by omega) with
        | none => rfl
        | some tb =>
          rw [h] at hesi
          obtain ⟨-, -, -, o, hwo, hok, hol, -⟩ := hesi
          exfalso
          rw [hwo] at hz
          have : 2 ≤ tabWords tb.numFields := by unfold tabWords; omega
          have := congrArg BitVec.toNat hz
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
          omega
      xcut (.tab ⟨g.i + 1, g.σ, g.x, g.φ⟩)
      · refine ⟨⟨htsp, hrbx, hrbp, h14, h15, hdf, hkept⟩, ?_, by omega, ?_, hrep, hgeo, hka, hext, hφ, hext_pk⟩
        · show (s.regs.r12.toBitVec + 1#64).toNat = g.i + 1
          simp only [BitVec.toNat_add, hi12, BitVec.toNat_ofNat]
          omega
        · intro σ' h
          apply hdone
          rw [@CtModel.ctab_none RState T.I a.fe es g.i (by omega) hnone]
          exact h
      · simp only [Frame]
        xsep hm
      · show (a.a.p.members.length - (g.i + 1)) * W + (W - 1) < (a.a.p.members.length - g.i) * W + (W - 1)
        unfold W; omega

end ConLecheX86.F2.Prove.F11.Tbl.CheckTables151

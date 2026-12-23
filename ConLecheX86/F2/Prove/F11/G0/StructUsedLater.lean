import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.M4b.Proof.Facts.ExprOps
import ConLecheX86.Prove.F11.G0.LooseLink
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.Prove.F11.G0.Code
import ConLecheX86Text.F2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F11.G0.StructUsedLater
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G0

open ConLecheX86.Prove.F11.G0 (GArgs GLArgs BArgs structUsedLaterC stripPisBodyC stripBodyC SUCells BCells StackMem
  Arena ArenaAcc ArenaR bodyOr0)
open ConLecheX86.Prove.F11.G0.StructUsedLaterCode (b0 b1 code code_eq_text)
open ConLecheX86.Prove.Lvl.Zeroness (split8 any_of)
open ConLecheX86.Link.Ind ConLecheX86.Link.Ind.Facts

/-! ## The model -/

theorem bind_run {σ : Type} {α β : Type} {x : AM σ α} {f : α → AM σ β} {s s1 : σ} {a : α}
    (hx : x s = .ok (a, s1)) : (x >>= f) s = f a s1 := by
  show (x s >>= fun p => f p.1 p.2) = _
  rw [hx]; rfl

/-- `structUsedLater` where the strip answers none: `false`. -/
theorem sul_none {σ : Type} [IndCtx σ] {s : σ} {cty nP j : Nat}
    (hst : (stripPis (nP + j + 1) cty : AM σ (Option (List Handle × Handle))) s = .ok (none, s)) :
    (structUsedLater cty nP j : AM σ Bool) s = .ok (false, s) := by
  delta structUsedLater
  rw [bind_run hst]
  rfl

/-- `structUsedLater` where the strip answers `some (_, rest)`: the loose-bvar test of `rest` at 0. -/
theorem sul_some {σ : Type} [IndCtx σ] {s : σ} {cty nP j : Nat} {tys : List Handle} {rest : Handle}
    (hst : (stripPis (nP + j + 1) cty : AM σ (Option (List Handle × Handle))) s = .ok (some (tys, rest), s))
    {b : Bool} (hb : (hasLooseBVarBFastSh 0 rest : AM σ Bool) s = .ok (b, s)) :
    (structUsedLater cty nP j : AM σ Bool) s = .ok (b, s) := by
  delta structUsedLater
  rw [bind_run hst]
  exact hb

/-- The body of a strip that answers `some` decodes (M4b's `stripPis_run`: the answer is con-leche's
`Expr.stripPis` of the decode). -/
theorem rest_dec {σ : Type} [IndCtx σ] {s : σ} (hwf : (IndCtx.store s).WF) {k cty : Nat} {tys : List Handle}
    {rest : Handle} (hdc : ((IndCtx.store s).decodeE cty).isSome = true)
    (hst : (stripPis k cty : AM σ (Option (List Handle × Handle))) s = .ok (some (tys, rest), s)) :
    ((IndCtx.store s).decodeE rest).isSome = true := by
  obtain ⟨-, hrel⟩ := ExprOpsAux.stripPis_run k hwf hst
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hdc
  have h := hrel e he
  simp only [ExprOps.denoteBP] at h
  split at h
  · rename_i hd; rw [hd]; rfl
  · cases h

/-! ## The stack area -/

/-- The stack area's two top words (the pad at `T - 8`, the callee's return cell at `T - 16`). -/
theorem split16 {lo T : BitVec 64} (h : lo.toNat + 16 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion lo ((T - 16#64).toNat - lo.toNat) := by
  have hT := T.isLt
  rw [split8 (by omega), split8 (r := T - 8#64) (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
    show T - 8#64 - 8#64 = T - 16#64 by bv_omega]

inductive Cut | entry

/-! ## LBV's table -/

/-- LBV's table at the state block `S` with some words at `base`: the length and the invariant at `st` kept (what
`lbvReadC`'s post hands back). -/
def LAny (base : BitVec 64) (st : Store) (S : BitVec 64) : SepProp :=
  ∃∗ ws' : List (BitVec 64), ⌜ws'.length = ConLecheX86.Prove.F5.Read.lbvWords ∧ ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
    ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨base, ws'⟩ S

/-- The table as handed over is one such table. -/
theorem cells_any {li : ConLecheX86.Prove.F5.Read.LbvImg} {st : Store} {S : BitVec 64} (hlen : li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords)
    (hok : li.OK st) : li.cells S ⊢ LAny li.base st S := by
  unfold LAny
  exact Entails.sepExists_right li.ws (SepProp.pure_intro ⟨hlen, hok⟩)

/-- `lbvReadC`'s post (and `structUsedLaterC`'s) is the cells beside some table. -/
theorem post_eq (A : SepProp) (base : BitVec 64) (st : Store) (S : BitVec 64) :
    (∃∗ ws' : List (BitVec 64), ⌜ws'.length = ConLecheX86.Prove.F5.Read.lbvWords ∧ ConLecheX86.Prove.F5.Read.LbvImg.OK ⟨base, ws'⟩ st⌝ ∗
      (A ∗ ConLecheX86.Prove.F5.Read.LbvImg.cells ⟨base, ws'⟩ S)) = A ∗ LAny base st S := by
  unfold LAny
  rw [SepProp.sepConj_sepExists]
  congr 1
  funext ws'
  exact (sepConj_pure_left_comm _ _ _).symm

variable [XHost]

omit [XHost] in
/-- A tail jump's state is a call state of the callee with no grant. -/
theorem call0_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- The callee's ghosts at the tail jump: the store, the image, the limit word, the stack area's lowest byte. -/
def rdx {σ : Type} [IndCtx σ] (x : GArgs σ) : ConLecheX86.F2.Prove.F5.Read.RdArgs :=
  ⟨IndCtx.store x.s, x.img, x.lim, x.lo⟩

/-- The callee's ghosts lent LBV: `rdx` and the table `x.li`, handed on as is. -/
def lbx {σ : Type} [IndCtx σ] (x : GLArgs σ) : ConLecheX86.F2.Prove.F5.Read.LbvArgs :=
  { toRdArgs := rdx x.toGArgs, li := x.li }

/-- **The tail jump** to `has_loose_bvar(0, rest)`: its outcome, entered at the jump state `s2` (the entry's
`rsp`, callee-saved registers and kept fields), is `ib_struct_used_later`'s, the `S_IB_TOP` word in the frame,
when the model answers the callee's value. -/
theorem sul_tail {σ : Type} [IndCtx σ] {x : GLArgs σ} {R : SepProp} {ra : Int64} {t s2 : MachineData}
    {st : MachineState} (hsp : s2.regs.rsp.toBitVec = t.regs.rsp.toBitVec)
    (hsaved : Kraken.X64.SysV.SavedRegs t s2) (hkept : Kept t s2)
    (hmodel : ∀ b, looseBVarBS (IndCtx.store x.s) s2.regs.rsi.toBitVec.toNat s2.regs.rdi.toBitVec.toNat = some b →
      structUsedLater (t.regs.rdi.toBitVec.toNat % 2 ^ 32) (t.regs.rsi.toBitVec.toNat % 2 ^ 32)
        (t.regs.rdx.toBitVec.toNat % 2 ^ 32) x.s = .ok (b, x.s))
    (h : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Outcome 0 (lbx x)
      (((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ R) ra s2 st) :
    (structUsedLaterC σ).Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, hres⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, ?_⟩
    · rw [hrsp, hsp]
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hsv
      exact ⟨c1.trans hbx, c2.trans hbp, c3.trans h12, c4.trans h13, c5.trans h14, c6.trans h15⟩
    · rw [hsp] at hm
      refine Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun m1 hm1 => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m2 hm2 => ?_) hm1) hm
      simp only [ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC, ConLecheX86.F2.Prove.F5.Read.lbvReadC,
        ConLecheX86.F2.Prove.F5.Read.RdCells, lbx, rdx, MachineData.noMem] at hm2
      simp only [structUsedLaterC, SUCells, Arena, StackMem, MachineData.noMem]
      rw [post_eq] at hm2
      rw [post_eq]
      rw [h14, h15, hsp] at hm2
      xsep hm2
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
    · obtain ⟨b, hb, hrax⟩ := hres
      exact ⟨b, hmodel b hb, hrax⟩
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans he h14 h15 hkept, any_of (by xent) hm⟩

def cuts (σ : Type) [IndCtx σ] (x : GLArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_struct_used_later"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
        s.regs.rdx = t.regs.rdx ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (structUsedLaterC σ).args x s ∧
        (structUsedLaterC σ).acc x s ∧ StackAt 0 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((structUsedLaterC σ).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- A return of `ib_struct_used_later` (the answer 0): the stack area whole again. -/
theorem sul_ret {σ : Type} [IndCtx σ] {x : GLArgs σ} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : (structUsedLaterC σ).res x t.noMem st.noMem)
    (hlen : x.li.ws.length = ConLecheX86.Prove.F5.Read.lbvWords) (hliok : x.li.OK (IndCtx.store x.s))
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗
      ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ x.li.cells t.regs.r14.toBitVec) ∗ R)) :
    (structUsedLaterC σ).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [structUsedLaterC, SUCells, StackMem, Arena, MachineData.noMem, memRegion_zero, emp_sepConj]
  rw [post_eq]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (sepConj_mono_right (cells_any hlen hliok)))

set_option maxHeartbeats 4000000 in
theorem r_entry (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hsb : (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hhl : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar"))
    (hlink : ∀ (s : σ) (rest : Handle), (IndCtx.store s).WF → ((IndCtx.store s).decodeE rest).isSome = true →
      ∃ b, looseBVarBS (IndCtx.store s) rest 0 = some b ∧
        (hasLooseBVarBFastSh 0 rest : AM σ Bool) s = .ok (b, s))
    (x : GLArgs σ) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts σ x R ra t).Region ((structUsedLaterC σ).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept, hal, ⟨hsio, hview, hlo, hlim, hlbl, hlbb, hliok⟩,
    ⟨hrA, hrT, hrL, hsa, hlacc⟩, hstk⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have hwf := hsio.wf
  have har := hsio.arena
  have epre : (structUsedLaterC σ).pre x t.noMem = ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.img.us) ∗
      ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ ((t.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ x.li.cells t.regs.r14.toBitVec := rfl
  have hT := s.regs.rsp.toBitVec.isLt
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  rw [epre, ← h14, ← h15, e0, split16 (by omega)]
  have ⟨hr16, hw16⟩ := StackArea.guard (slack := 16) hsa (by omega)
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hrA
  have hdc : ((IndCtx.store x.s).decodeE (s.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome = true := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hview
    exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv0
  have hcap := hwf.cap_le
  have hlen := har.len
  xrun hk
  xcallHe hsb with (⟨x.s, x.img, x.top⟩ : BArgs σ) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [stripPisBodyC, stripBodyC, BCells, Arena, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64]
    rw [memRegion_zero, show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [stripPisBodyC, stripBodyC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hsio.wf2, har⟩, ?_⟩
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (a := s.regs.rdi.toBitVec.toNat % 2 ^ 32) (by omega)]; exact hview
  case hacc =>
    simp only [stripPisBodyC, stripBodyC, ArenaAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨hrA, hrT⟩
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hr16.within ?_, hw16.within ?_⟩ <;> bv_omega
  case hend =>
    intro ra' a' s' hends hm'
    exact hends.elim
  case hret =>
    intro s' hres
    simp only [stripPisBodyC, stripBodyC, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
      Reg64s.set64] at hres
    obtain ⟨r, hrun, hrax⟩ := hres
    simp only [stripPisBodyC, stripBodyC, BCells, Arena, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, memRegion_zero, emp_sepConj]
    have hn1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) +
        BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) + 1#64).toNat =
        s.regs.rsi.toBitVec.toNat % 2 ^ 32 + s.regs.rdx.toBitVec.toNat % 2 ^ 32 + 1 := by
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have hc1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat =
        s.regs.rdi.toBitVec.toNat % 2 ^ 32 := by
      simp only [BitVec.toNat_setWidth]; omega
    rw [hn1, hc1] at hrun
    have hrest : ∀ tys rest, r = some (tys, rest) →
        @LE.le Nat instLENat 1 rest ∧ @LT.lt Nat instLTNat rest (2 ^ 32) ∧
          ((IndCtx.store x.s).decodeE rest).isSome = true := by
      intro tys rest hr
      subst hr
      have hd := rest_dec hwf hdc hrun
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (viewE_of_decodeE hd)
      obtain ⟨h1, hspan⟩ := viewE_span hsio.wf2 har hv
      replace hspan : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd rest (Node.e v).units)
        x.img.us.length := hspan
      have hw3 : 3 ≤ (Node.e v).units := Nat.le_trans (words_e_ge v) (Node.words_le_units _)
      exact ⟨h1, by omega, hd⟩
    have hr8 : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := hr16.within (by bv_omega)
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hw16.within (by bv_omega)
    xrun hk
    ·
      have h0 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
      obtain ⟨tys, rest, rfl⟩ : ∃ tys rest, r = some (tys, rest) := by
        cases r with
        | none =>
          exfalso
          simp only [bodyOr0] at hrax
          have : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
          rw [this] at h0
          exact absurd h0 (by decide)
        | some p => exact ⟨p.1, p.2, rfl⟩
      obtain ⟨h1, h2, hdr⟩ := hrest tys rest rfl
      simp only [bodyOr0] at hrax
      obtain ⟨b, hbS, hbF⟩ := hlink x.s rest hwf hdr
      have hrsi : (BitVec.setWidth 64 (BitVec.setWidth 32 s'.regs.rax.toBitVec)).toNat = rest := by
        simp only [BitVec.toNat_setWidth, hrax]; omega
      refine exit_runs (fun m hm => ?_)
      refine Contract.Meets.use hhl (x := lbx x) (R := ((t.regs.r14.toBitVec + 944#64) ↦₆₄ x.top) ∗ R) (ra := ra)
        ?_ ?_ ?_ ?_ ?_
      · refine call0_sat hal rfl ?_
        simp only [ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC, ConLecheX86.F2.Prove.F5.Read.lbvReadC,
          ConLecheX86.F2.Prove.F5.Read.LbvCells, ConLecheX86.F2.Prove.F5.Read.RdCells, lbx, rdx, MachineData.noMem]
        rw [split16 (by omega), ← h14]
        xsep hm
      · simp only [ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC, ConLecheX86.F2.Prove.F5.Read.lbvReadC, lbx, rdx,
          MachineData.noMem]
        refine ⟨hsio, hlim, hlbl, hlbb, hliok, ?_⟩
        rw [hrsi]; exact hdr
      · simp only [ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC, ConLecheX86.F2.Prove.F5.Read.lbvReadC, lbx, rdx,
          MachineData.noMem]
        exact ⟨hrA, hrL, hsa, hlacc⟩
      · exact hstk
      · intro st hst
        refine Eventually.done _ (Or.inl (sul_tail ?_ ?_ ?_ ?_ hst))
        · exact e0.symm
        · exact ⟨hbx, hbp, h12, h13, h14, h15⟩
        · exact hkept
        · intro b' hb'
          have hb'' : looseBVarBS (IndCtx.store x.s) rest 0 = some b' := by
            rw [← hrsi]; exact hb'
          rw [hbS] at hb''
          cases Option.some.inj hb''
          rw [← hdi, ← hsi, ← hdx]
          exact sul_some hrun hbF
    ·
      have h0 := ‹BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32›
      have hnone : r = none := by
        cases r with
        | none => rfl
        | some p =>
          obtain ⟨tys, rest⟩ := p
          obtain ⟨h1, h2, -⟩ := hrest tys rest rfl
          have h3 := congrArg BitVec.toNat h0
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax, bodyOr0] at h3
          omega
      subst hnone
      xend
      refine sul_ret ?_ rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept ⟨false, ?_, ?_⟩ hlbl hliok ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [e0]
      · show structUsedLater (t.regs.rdi.toBitVec.toNat % 2 ^ 32) (t.regs.rsi.toBitVec.toNat % 2 ^ 32)
          (t.regs.rdx.toBitVec.toNat % 2 ^ 32) x.s = .ok (false, x.s)
        rw [← hdi, ← hsi, ← hdx]
        exact sul_none hrun
      · rfl
      · rw [← h14, ← h15, e0, split16 (by omega)]
        xsep hm

/-- **`ib_struct_used_later` meets `structUsedLaterC σ`** relative to `ib_strip_pis_body`'s `stripPisBodyC σ` and
`has_loose_bvar`'s `hasLooseBVarC`, on every host that holds the file's code, at every placement `k`. -/
theorem sul_meets_code (σ : Type) [IndCtx σ] {k : Nat} (hk : XInfixAt code k)
    (hsb : (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hhl : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar")) :
    (structUsedLaterC σ).Meets 0 (Kraken.Labels.label! "ib_struct_used_later") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts σ x R ra t).runs_label
    (fun | .entry => r_entry σ hk hsb hhl ConLecheX86.Prove.F11.G0.LooseLink.hlbFast_link x R ra t) .entry rfl
    ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

omit [XHost] in
set_option maxRecDepth 1000000 in
theorem code_f2 : code = ConLecheX86.Text.F2.fn.ib_struct_used_later := by rfl

theorem ib_struct_used_later_meets (σ : Type) [IndCtx σ] {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_struct_used_later k)
    (hsb : (stripPisBodyC σ).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hhl : ConLecheX86.F2.Prove.F5.Read.hasLooseBVarC.Meets 0 (Kraken.Labels.label! "has_loose_bvar")) :
    (structUsedLaterC σ).Meets 0 (Kraken.Labels.label! "ib_struct_used_later") :=
  sul_meets_code σ (code_f2 ▸ hk) hsb hhl

end ConLecheX86.F2.Prove.F11.G0.StructUsedLater

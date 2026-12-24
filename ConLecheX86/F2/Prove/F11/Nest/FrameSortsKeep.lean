import ConLecheX86.F2.Prove.F11.Nest.FrameSortsLoop
import ConLecheX86.F2.Compose.Bridge.OpenPisEC
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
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
import ConLecheX86.Prove.F11.Nest.FrameSortsKeep
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.FrameSorts
open_if_ns ConLecheX86.Prove.F11.Nest.FrameSorts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section KeepProof

variable [XHost] (T : TierI)

/-- `xcallKX hc with y (frame := f)`: `xcallK` for a callee in the form `Leaf.xa (rmC ..) p`; the extra goal `?hxa` is the entry condition. -/
local syntax "xcallKX " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
/-- `xcallIE hc with y (frame := f)`: the `ibEC` call rule (`wpS_callIE`), i.e. `xcallI` with the entry fact
`?hxargs` asked. -/
local syntax "xcallIE " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallKX $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.Leaf.wpS_callKX _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxa ?hrep ?hn ?htop ?hlo ?hneed ?hacc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

macro_rules
  | `(tactic| xcallIE $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- **`ib_nest_frame_sorts` under the keep-env contract.** -/
abbrev fscK (mode : ConLeche.CheckMode) (nd : Nat) := frameSortsKC T mode nd

/-- `ibEC`'s own give-up, from a `GiveUp` at the current state: `ibEC` overrides only `args` and `post`, so its
`ends` is `ibC`'s and the proof term is `ibC.out_end`'s. -/
theorem ibEC_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

def LoopRegsK (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T FS) (t s : MachineData) (g : G T) : Prop :=
  LoopRegs T mode nd a t s g ∧ g.x.env = a.x.env

def cutsK (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T FS) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) :=
  { cuts T mode nd a R ra t with
    pre
      | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
          s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (fsc T mode nd).args a s ∧ (fsc T mode nd).acc a s
      | .loop g => fun s => LoopRegsK T mode nd a t s g }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_entryK {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Nest.FrameSorts.fsCode k) (mode : ConLeche.CheckMode) (nd : Nat)
    (hnd : 64 ≤ nd) (a : IArgs T FS) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T mode nd a R ra t).Region ((fscK T mode nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hhi, hdx, hcx, hlen, hcs32, hsortL, houtsL⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hOacc, harea⟩ := id hacc
  have hneed' : a.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h56 : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) h56
  simp only [fsc, frameSortsC, fsSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [← hsp, ConLecheX86.Prove.F11.Nest.FrameSorts.frame7 h56, ConLecheX86.Prove.F11.Nest.FrameSorts.outs_eq, memRegion_eight (s.regs.rsp.toBitVec - 56#64),
    memRegion_eight (s.regs.rsp.toBitVec - 48#64)]
  simp only [NctxFix, CtsRO, CsRO]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_sepExists fun v48 => ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_sepExists fun v56 => ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_sepExists fun ow => ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_sepExists fun cw2 =>
    ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_sepExists fun cw => ?_
  refine wpS_conseq (M' := SepProp.Satisfies ?P') (fun m hm => ?cvF2) ?w
  case cvF2 =>
    rw [ConLecheX86.Prove.F11.Nest.FrameSorts.entry_shape] at hm
    exact hm
  refine ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_pureL fun hN => ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_pureL fun hX => ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_pureL fun hC => ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_pureL fun hO => ?_
  have hcwl : cw2.length = 3 * a.a.cs.length := hC.1.1
  have hXr : RdOK s.regs.rdx.toBitVec 8 := by rw [hdx]; exact hX.2.1
  have hCr : RdOK s.regs.rdi.toBitVec 88 := by rw [hdi]; exact hN.2.2.2.2.2.2.2.2.2.2.2.2
  have hcw11 : cw.length = 11 := hN.1
  rw [← hdi, ← hdx]
  xrun hk
  obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
  xcut (.loop ⟨0, a.σ, a.x, a.φ, a.rt, cw2, ow, BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 7 0#64 >>> 0))⟩)
  · refine ⟨?_, rfl⟩
    unfold LoopRegs
    refine ⟨?_, ?_, hcx, hsi, rfl, Nat.zero_le _, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
      by rw [← hsp]; exact hal, hX.2.1, hC.1, hC.2.1, hC.2.2, hO, ?_, Done.zero _ _ _ _ _ _ _ _, hrep,
      ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom⟩
    · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 56#64 + 56#64
      rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show s.regs.rdx.toBitVec + 8#64 = a.a.X + 8#64
      rw [hdx]
    · rw [← h14']; exact h14
    · rw [← h15']; exact h15
    · have hs7 : (lo32 cw 7).toNat = a.a.ctx.sort := hN.2.2.2.2.2.2.2.2.1
      show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD 7 0#64 >>> 0)))).toNat = _
      simp only [lo32, BitVec.toNat_setWidth] at hs7
      simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth]
      have := (cw.getD 7 0#64).isLt
      lia
  · rw [hbx, hbp, h12, h13, hdi, hdx] at hm
    have hNF : _ ⊢ NctxFix a.a.C a.a.ctx a.a.holes := Entails.sepExists_right cw (pure_intro hN)
    have hm' := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left hNF)) hm
    simp only [Nat.sub_self, memRegion_zero, emp_sepConj]
    xsep hm'
  · lia

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem r_loopK {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Nest.FrameSorts.fsCode k) (mode : ConLeche.CheckMode) (nd dO dS : Nat)
    (hnd : 64 + max dO dS ≤ nd)
    (hop : (openPisEC T dO).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T dS).Meets 0 (Kraken.Labels.label! "ib_field_sorts"))
    (a : IArgs T FS) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsK T mode nd a R ra t).Region ((fscK T mode nd).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hr13, hi, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hXacc, hcsr, hcsl, hcsacc, how, hswv, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, henv⟩ := hpre
  obtain ⟨-, -, ⟨-, -, hhi, -, -, hlen, hcs32, hsortL, houtsL⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hOacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hdO : dO ≤ max dO dS := Nat.le_max_left _ _
  have hdS : dS ≤ max dO dS := Nat.le_max_right _ _
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs56 : s.regs.rsp.toBitVec.toNat + 56 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 56) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := harea.2.1
    lia
  have hts : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 56) (by lia)
  rw [hts] at hsr hsw
  have hcwl : g.cw.length = 3 * a.a.cs.length := hcsr.1
  have howl : g.ow.length = 2 * a.a.outs.length := how.len
  have hrbxa : RdOK s.regs.rbx.toBitVec (8 * g.cw.length) := by rw [hrbx]; exact hcsacc
  have hrbpa : RdOK s.regs.rbp.toBitVec (8 * g.ow.length) := by
    rw [hrbp, howl, show 8 * (2 * a.a.outs.length) = 16 * a.a.outs.length by lia]; exact hOacc
  rw [← hrbx, ← hrbp]
  xrun hk
  case ht =>
    rename_i hge
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at hge
    have hcs64 : a.a.cs.length % 2 ^ 64 = a.a.cs.length := Nat.mod_eq_of_lt (by lia)
    rw [hcs64, hr13] at hge
    have hiN : g.i = a.a.cs.length := by lia
    xend
    have hd' : Done T.I mode a.fe a.a.ctx.sort a.a.hi a.a.cs a.a.outs a.σ a.a.cs.length g.σ := hiN ▸ hdone
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
      ⟨Done.last hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ henv ?_
    · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))))))))))) hm
    rw [hrbx, hrbp] at hm1
    have hCF : _ ⊢ CtsRO a.a.X a.a.cs := ConLecheX86.Prove.F11.Nest.FrameSorts.cts_fold a.a.X a.a.cs g.cw (by lia) hXacc hcsr hcsl hcsacc hcs32
    have hOF : _ ⊢ OutsCells a.a.O a.a.outs := ConLecheX86.Prove.F11.Nest.FrameSorts.outs_fold a.a.O a.a.outs g.ow how
    have hm2 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left hCF)) hm1
    have hm3 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left hOF)) hm2
    have htl := t.regs.rsp.toBitVec.isLt
    try simp only [fsSig]
    rw [htsp, ConLecheX86.Prove.F11.Nest.FrameSorts.frame7s (lo := a.lo) (s := s.regs.rsp.toBitVec) (by rw [← htsp]; lia) (by lia)]
    xsep hm3
  case h.hf =>
    rename_i hlt0 _ _
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hlt0
    have hcs64 : a.a.cs.length % 2 ^ 64 = a.a.cs.length := Nat.mod_eq_of_lt (by lia)
    rw [hcs64, hr13] at hlt0
    have hlt : g.i < a.a.cs.length := hlt0
    have hlo : g.i < a.a.outs.length := by lia
    have hrax : (s.regs.r13.toBitVec <<< 4).toNat = 8 * (2 * g.i) := by
      rw [BitVec.toNat_shiftLeft, hr13, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl,
        Nat.mod_eq_of_lt (by rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]; lia)]
      lia
    have h2i : 2 * g.i < g.ow.length := by lia
    have h3i : 3 * g.i + 1 < g.cw.length := by lia
    xstep 2
    have hlea : (s.regs.r13.toBitVec + s.regs.r13.toBitVec * 2#64).toNat = 3 * g.i := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hr13, show (2#64 : BitVec 64).toNat = 2 from rfl,
        show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
      lia
    have hcwj : (BitVec.setWidth 32 (g.cw.getD (3 * g.i + 1) 0#64)).toNat = (a.a.cs[g.i]).2 :=
      (hcsr.2 g.i hlt).2.2
    have hc32 : (a.a.cs[g.i]).2 < 2 ^ 32 := by rw [← hcwj]; exact BitVec.isLt _
    have howj : (BitVec.setWidth 32 (g.ow.getD (2 * g.i) 0#64)).toNat = (a.a.outs[g.i]).2 := how.closed g.i hlo
    have hgi : 24 * g.i + 8 < 2 ^ 64 := by lia
    have hidx : s.regs.rbx.toBitVec + (s.regs.r13.toBitVec + s.regs.r13.toBitVec * 2#64) * 8#64 + 8#64 =
        s.regs.rbx.toBitVec + BitVec.ofNat 64 (8 * (3 * g.i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hr13]; lia
    have hacc8 : RdOK (s.regs.rbx.toBitVec + (s.regs.r13.toBitVec + s.regs.r13.toBitVec * 2#64) * 8#64 + 8#64) 4 := by
      rw [hidx]; exact hrbxa.sub _ _ (by lia)
    have hacc8r := hacc8
    have hlea0 := hlea
    generalize hix : s.regs.r13.toBitVec + s.regs.r13.toBitVec * 2#64 = ix at hlea hacc8 ⊢
    have hixb : ix.toNat + 1 < g.cw.length := by lia
    rw [← hrbx, ← hrbp] at hmem
    have hrd := ConLecheX86.Prove.F11.Nest.FrameSorts.rd_cs hmem (a := s.regs.rbx.toBitVec) (idx := ix) (ws := g.cw) (j := 3 * g.i + 1) (by xent)
      (by rw [hlea]) h3i
    refine X86WP.wpS_mov (v := BitVec.setWidth Width.W32.bits (g.cw.getD (3 * g.i + 1) 0#64 >>> (8 * 0)))
      (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp ?hM ?hr)) X86WP.WrM.reg32 ?hk
    case hM =>
      show X86WP.MemRd _ (s.regs.rbx.toBitVec + ix * 8#64 + 8#64) _ _
      exact hrd
    case hr =>
      show RdOK (s.regs.rbx.toBitVec + ix * 8#64 + 8#64) 4
      exact hacc8
    xnorm
    xrun hk
    have hlv : LiveE g.σ.store (a.a.outs[g.i]).2 := (houtsL _ (List.getElem_mem hlo)).ext hext
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 64) (by lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
    have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    xcallIE hop with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨(a.a.cs[g.i]).2, (a.a.outs[g.i]).2, a.a.hi⟩⟩ : IArgs T OpA) (frame := F1)
    case hmem =>
      simp only [IAt]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hxargs => trivial
    case hregs =>
      refine ⟨?_, ?_, hr12, hlv⟩
      · first
        | (rw [ConLecheX86.Prove.F11.Nest.FrameSorts.ld32, hlea]; exact hcwj)
        | (rw [ConLecheX86.Prove.F11.Nest.FrameSorts.ld32', hlea]; exact hcwj)
        | (simp only [Nat.mul_zero, BitVec.ushiftRight_zero, ConLecheX86.Prove.F11.Nest.FrameSorts.ld32', hlea]; exact hcwj)
      · first
        | (show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.ow.getD ((s.regs.r13.toBitVec <<< 4).toNat / 8) 0#64))).toNat = _
           rw [hrax, show 8 * (2 * g.i) / 8 = 2 * g.i by lia, ConLecheX86.Prove.F11.Nest.FrameSorts.ld32']; exact howj)
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + dO + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra.mono hrt hroom.le2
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
      intro s1 v1 σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
      have hrt1' : g.rt.toNat ≤ rt1.toNat := hrt1
      have hφ1' : φ1 ≤ g.φ := hφ1
      have hext1' : g.σ.store.Ext σ1.store := hext1
      have hext1'_pk := hext1_pk
      have hgeo1' : IGeom T g.x x1 := hgeo1
      have hroom1' : IbRoomOK a.rb rt1 a.rl := hroom1
      simp only [IAt]
      have hax : ∀ x y : MachineData, (afterCall x y).regs.rdx = y.regs.rdx := fun _ _ => rfl
      simp only [hax]
      rcases v1 with _ | ⟨fvs, r1⟩
      · simp only [emp_sepConj]
        xstep 2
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
      refine ConLecheX86.Prove.F11.Nest.FrameSorts.wpS_pureL ?_
      rintro ⟨hlenF, hD1, hD2⟩
      have hlenF' : fvs.length = (a.a.cs[g.i]).2 := hlenF
      xstep 2
      case ht =>
        xend
        exact ibEC_out_end T GiveUp.exhausted h14 h15 rfl hkept
          (by simp only [← sepConj_assoc] at hm; exact any_frame hm)
      have hb : (s1.regs.rax.toBitVec == 0#64) = false := by assumption
      xstep 2
      refine X86WP.wpS_mov (v := BitVec.setWidth Width.W32.bits (g.cw.getD (3 * g.i + 1) 0#64 >>> (8 * 0)))
        (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp ?hM2 ?hr2)) X86WP.WrM.reg32 ?hk2
      case hM2 =>
        show X86WP.MemRd _
          (s.regs.rbx.toBitVec + (s.regs.r13.toBitVec + s.regs.r13.toBitVec * 2#64) * 8#64 + 8#64) _ _
        exact MemRd.of_words64RO_ix_at rfl (IxForm.intro _ _ 8 8) (by rw [hlea0]) rfl (by xent) (by decide) h3i
      case hr2 =>
        show RdOK (s.regs.rbx.toBitVec + (s.regs.r13.toBitVec + s.regs.r13.toBitVec * 2#64) * 8#64 + 8#64) 4
        exact hacc8r
      xnorm
      xrun hk
      xcallKX hfs with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
          ⟨mode, s1.regs.rdx.toBitVec, fvs, (a.a.cs[g.i]).2, a.a.hi, a.a.ctx.sort, false, false, 0#64, []⟩⟩ :
            KArgs T.V FieldA)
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
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
        · first | rfl
        · first
          | (rw [ConLecheX86.Prove.F11.Nest.FrameSorts.ld32, hlea0]; exact hcwj)
          | (rw [ConLecheX86.Prove.F11.Nest.FrameSorts.ld32', hlea0]; exact hcwj)
          | (simp only [Nat.mul_zero, BitVec.ushiftRight_zero, ConLecheX86.Prove.F11.Nest.FrameSorts.ld32', hlea0]; exact hcwj)
        · first | exact hr12
        · first | exact hswv
        · first | (simp [FieldA.modeWord, ConLecheX86.Prove.F11.Nest.FrameSorts.fsCallEntry_r8]; done) | (simp [FieldA.modeWord]; done)
        · first | rfl | simp
        · show (a.a.cs[g.i]).2 ≤ fvs.length
          lia
        · intro h hh
          obtain ⟨i, ty, hv, -⟩ := hres1.2.2 h hh
          show (σ1.store.viewE? h).isSome
          rw [hv]; rfl
        · exact ConLecheX86.Prove.F11.Nest.FrameSorts.liveL_ext (hext.trans hext1) hsortL
        · show a.a.hi + (a.a.cs[g.i]).2 < 2 ^ 62
          lia
      case hxa => rfl
      case hrep => exact hrep1
      case hn => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case htop => exact Nat.le_trans hφ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed => show a.lo.toNat + dS + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
      case hacc => exact hka1
      case hxacc =>
        refine ⟨?_, RdOK.zero _⟩
        show RdOK s1.regs.rdx.toBitVec (4 * fvs.length)
        refine RdOK.within_wr hra.2.2.2 ?_
        have := hroom1'.le2
        have := rt1.isLt
        have e2 : (s1.regs.rdx.toBitVec - a.rt).toNat = s1.regs.rdx.toBitVec.toNat - a.rt.toNat :=
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia)
        rw [e2]
        lia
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
        have hM1 : @openPisAtFvarsFF2 RState T.I (a.a.cs[g.i]).2 (a.a.outs[g.i]).2 a.a.hi g.σ =
            .ok (some (fvs, r1), σ1) := hm1
        have hM2 : @checkStructFieldSortsIF2 RState T.I mode a.fe false false a.a.ctx.sort a.a.hi fvs []
            (a.a.cs[g.i]).2 σ1 = .ok ((), σ2) := hm2
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        xrun hk
        xcut (.loop ⟨g.i + 1, σ2, x2, φ2, rt1, g.cw, g.ow, g.sw⟩)
        · refine ⟨?_, by rw [hgeo2'.2.2.1, henv1]; exact henv⟩
          unfold LoopRegs
          refine ⟨htsp, hrbx, hrbp, hr12, ?_, hlt, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
            hXacc, hcsr, hcsl, hcsacc, how, hswv,
            Done.step hlt hlo hdone hM1 hM2, hrep2, ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1') (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo2'),
            hka1.of_geom hgeo2', hext.trans (hext1'.trans hext2'), Nat.le_trans hφ2' (Nat.le_trans hφ1' hφ), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (hext1'.trans hext2') hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1' hext2' hext1'_pk hext2'_pk)),
            Nat.le_trans hrt hrt1', hroom1⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat = g.i + 1
            rw [BitVec.toNat_add, hr13, show (1#64 : BitVec 64).toNat = 1 from rfl]
            lia
        · rw [hrbx, hrbp] at hm
          rw [show IbList 0#64 (u32s []) = emp from rfl, sepConj_emp] at hm
          have hfold := ConLecheX86.Prove.F11.Nest.FrameSorts.room_fold (art := a.rt) (rt := g.rt) (rt1 := rt1) (r := s1.regs.rdx.toBitVec)
            (fvs.map (BitVec.ofNat 32)) hrt hD1 (by rw [List.length_map]; exact hD2)
          rw [List.length_map] at hfold
          have hm3 := Satisfies.mono (SepProp.entails_trans (by xent) (sepConj_mono_left hfold)) hm
          xsep hm3
        · show a.a.cs.length - (g.i + 1) < a.a.cs.length - g.i
          lia

theorem fs_meets_code_keep {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F11.Nest.FrameSorts.fsCode k) (mode : ConLeche.CheckMode) (nd dO dS : Nat)
    (hnd : 64 + max dO dS ≤ nd)
    (hop : (openPisEC T dO).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hfs : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T dS).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (fscK T mode nd).Meets 0 (Kraken.Labels.label! "ib_nest_frame_sorts") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsK T mode nd x R ra t).runs_label
    (fun | .entry => r_entryK T hk mode nd (by lia) x R ra t
         | .loop g => r_loopK T hk mode nd dO dS hnd hop hfs x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end KeepProof

variable [XHost] in
theorem ib_nest_frame_sorts_meets_keep {k : Nat} (_hk : XInfixAt Code.IbNestFrameSorts.code k) (T : TierI)
    (mode : ConLeche.CheckMode) (nd dO dS : Nat) (_hnd : 64 + max dO dS ≤ nd)
    (_hop : (openPisEC T dO).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (_hfs : (ConLecheX86.F2.Prove.F11.Leaf.fieldSortsG T dS).Meets 0 (Kraken.Labels.label! "ib_field_sorts")) :
    (frameSortsKC T mode nd).Meets 0 (Kraken.Labels.label! "ib_nest_frame_sorts") :=
  fs_meets_code_keep T (by rw [ConLecheX86.Prove.F11.Nest.FrameSorts.fsCode_eq]; exact _hk) mode nd dO dS _hnd _hop _hfs

end ConLecheX86.F2.Prove.F11.Nest.FrameSorts

import ConLecheX86.F2.Prove.F11.NestN.Uniform
import ConLecheX86.F2.Prove.F11.NestN.PdKC
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.UniformCode
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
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
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

open ConLecheX86.F2.Store.Given (wpS_frame wpS_rd rd_pair acc_unit)
namespace ConLecheX86.F2.Prove.F11.NestN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestN

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest (NctxFix NsRO)
open ConLecheX86.F2.Prove.F11.NestN.UniCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

section KC

variable (T : TierI) [XHost]

/-- **`ib_nest_uniform` keeping the env image**: `uniC T` whose post also gives `x'.env = a.x.env`. -/
def uniKC : Contract (IArgs T UA) :=
  ibEC T uniSig (fun x _ => @nestUniformF2 RState T.I x.ctx x.css) (fun _ => True) (fun a _ _ x' => x'.env = a.x.env)

end KC

namespace Uni.Keep

variable [XHost] (T : TierI)

/-- `xcallIEu hc with y (frame := f)`: the `ibEC` call rule (`wpS_callIE`), i.e. `xcallI` with the entry fact
`?hxargs` asked. -/
local syntax "xcallIEu " term:max " with " term:max " (" &"frame" " := " ident ")" : tactic
macro_rules
  | `(tactic| xcallIEu $h with $y (frame := $f)) =>
    `(tactic| refine F2.Prove.F11.wpS_callIE _ (F := ?$f:ident) (by xtgt) $h $y ?hmem ?h14 ?h15 ?hregs
      ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend)

/-- **A give-up** of an `ibEC` function. -/
theorem uniK_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

def LoopRegsK (a : IArgs T UA) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 ∧
    s.regs.rbx.toBitVec = a.a.X ∧ s.regs.rbp.toBitVec = a.a.C + BitVec.ofNat 64 (24 * g.i) ∧
    s.regs.r12.toBitVec.toNat = a.a.css.flatten.length - g.i ∧ g.i ≤ a.a.css.flatten.length ∧
    s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (uniC T).args a s0 ∧ (uniC T).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ a.lo.toNat + cStackSlack ≤ t.regs.rsp.toBitVec.toNat ∧
    NcP a.a.X a.a.ctx a.a.holes g.cw ∧ CsP a.a.b a.a.C a.a.css.flatten g.cc ∧
    AllOk T.I a.a.ctx (a.a.css.flatten.take g.i) a.σ g.σ ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    a.rt.toNat ≤ g.rt.toNat ∧ IbRoomOK a.rb g.rt a.rl ∧ IbRoomAcc a.S g.rt a.rl ∧
    g.x.env = a.x.env

def cutsK (a : IArgs T UA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T) where
  lab | .entry => "ib_nest_uniform" | .loop _ => "ib_nest_uniform__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (uniC T).args a s ∧ (uniC T).acc a s
    | .loop g => fun s => LoopRegsK T a t s g
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((uniC T).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies (LoopMem T a R ra t s g)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop g => fun _ => a.a.css.flatten.length - g.i

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entryK {k : Nat} (hk : XInfixAt code k) (a : IArgs T UA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsK T a R ra t).Region ((uniKC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφ, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := h14 ▸ hka.1.1
  simp only [uniC, uniSig]
  delta ibC MachineData.noMem
  dsimp only
  rw [xc_eq]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sex fun cw => wpS_sex fun cc => ?_
  repeat (first | rw [sepConj_pure_left_comm] | rw [sepConj_assoc (⌜_⌝ : SepProp)])
  refine wpS_spure fun ⟨hnc, hcs⟩ => ?_
  simp only [KnotWords, LimitCell]
  rw [show a.S + 56#64 = s.regs.r14.toBitVec + 56#64 by rw [h14], ← hsp]
  xstep 3
  case ht =>
    xend
    exact uniK_out_end T (sig := uniSig) (m := fun x _ => @nestUniformF2 RState T.I x.ctx x.css) GiveUp.exhausted
      hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (any_absorb (any_frame hm))
  case h.hf =>
    rename_i hg
    have hge : a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hlim; lia
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
    rw [frame3 h24]
    xrun hk
    obtain ⟨hbx, hbp, h12, h13, h14', h15'⟩ := hsaved
    xcut (.loop ⟨0, a.σ, a.x, a.φ, cw, cc, a.rt⟩)
    · unfold LoopRegsK
      refine ⟨?_, hdi, ?_, hdx, Nat.zero_le _, h13, h14', h15', hdf, hkept, ?_, ?_, ⟨s, hsp, hargs, hacc⟩,
        by rw [← hsp]; exact hal, ?_, hnc, hcs, rfl, hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, ⟨fun _ _ h => h, Nat.le_refl _, rfl, rfl⟩,
        Nat.le_refl _, fun _ _ _ => rfl, Nat.le_refl _, hroom, hra, rfl⟩
      · rw [← hsp]; exact (BitVec.sub_add_cancel _ _).symm
      · rw [hsi]; simp
      · rw [← h14']; exact h14
      · rw [← h15']; exact h15
      · rw [← hsp]; lia
    · rw [hbx, hbp, h12, h14] at hm
      simp only [LoopMem, KnotWords, LimitCell]
      rw [show s.regs.rsp.toBitVec - 24#64 + 24#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 16#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show s.regs.rsp.toBitVec - 24#64 + 8#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
        show a.rt.toNat - a.rt.toNat = 0 from Nat.sub_self _, memRegion_zero, emp_sepConj]
      xsep hm
    · show a.a.css.flatten.length - 0 < 2 ^ 64
      have : s.regs.rdx.toBitVec.toNat < 2 ^ 64 := BitVec.isLt _
      lia

set_option maxHeartbeats 4000000 in
theorem r_loopK {k : Nat} (hk : XInfixAt code k) (n1 n2 n3 : Nat) (h1 : n1 + 128 ≤ cStackSlack)
    (h2 : n2 + 128 ≤ cStackSlack) (h3 : n3 + 128 ≤ cStackSlack)
    (hpd : (pdKC T).Meets 0 (Kraken.Labels.label! "ib_pi_doms_occ"))
    (hilp : (instLPK T n1).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T n2).Meets 0 (Kraken.Labels.label! "ib_nest_canon_crest"))
    (hocc : (nestOccKR T n3).Meets 0 (Kraken.Labels.label! "ib_nest_occ"))
    (a : IArgs T UA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) :
    (cutsK T a R ra t).Region ((uniKC T).Outcome 0 a R ra t) (.loop g) := by
  xenter hk
  obtain ⟨htsp, hrbx, hrbp, hr12, hi, h13, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal,
    hslack, hnc, hcs, hdone, hrep, hgeo, hka, hext, hφ, hext_pk, hrtg, hroomg, hraccg, henv⟩ := hpre
  obtain ⟨-, -, ⟨-, -, -, hlive⟩, -, hφt, hlim, -, hroomok⟩ := id hargs
  obtain ⟨-, hra, hbacc, harea⟩ := id hacc
  have hbacc' : RdOK a.a.b.bb (8 * a.a.b.bw.length) := hbacc.1
  have htop0 : a.a.b.top ≤ a.a.b.bw.length := hbacc.2.1
  have hnw0 : a.a.b.bb.toNat + 8 * a.a.b.bw.length < 2 ^ 64 := hbacc.2.2
  rw [hs0] at harea
  have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 24) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    have : t.regs.rsp.toBitVec.toNat < 2 ^ 64 := BitVec.isLt _
    unfold cStackSlack at hslack
    lia
  have hts : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) (by unfold cStackSlack at hslack; lia)
  rw [hts] at hsr hsw
  obtain ⟨hcwl, hk0, hnp0, -, -, -, -, -, -, hlv0, -, -, hXrd⟩ := id hnc
  have hXr : RdOK s.regs.rbx.toBitVec 88 := hrbx ▸ hXrd
  simp only [LoopMem, XOpen]
  rw [← hrbx]
  xstep 8
  focus xrun hk
  rotate_left 1
  case ht =>
    rename_i hz
    have hz' : s.regs.r12.toBitVec = 0#64 := by assumption
    have hiN : g.i = a.a.css.flatten.length := by
      have : s.regs.r12.toBitVec.toNat = 0 := by rw [hz']; rfl
      lia
    xend
    have hd' : AllOk T.I a.a.ctx a.a.css.flatten a.σ g.σ := by
      have := hdone; rw [hiN, List.take_length] at this; exact this
    refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T () g.σ g.x g.φ g.rt ?_ hdf ⟨rfl, rfl, rfl, h13, h14, h15⟩ hkept
      ⟨nestUniform_ok _ _ _ hd', trivial, hrep, hgeo, hka, hext, hφ, hext_pk, hrtg, hroomg⟩ (by exact henv) ?_
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [hrbx] at hm
    have h24' : a.lo.toNat + 24 ≤ (s.regs.rsp.toBitVec + 24#64).toNat := by
      rw [← htsp]; unfold cStackSlack at hslack; lia
    have hm' := Satisfies.mono (ret_entM (KC := KCells T.V a.S a.B g.x) (KW := KnotWords a.S a.lim g.φ false)
      (IR := IbRoom a.S a.rb g.rt a.rl) (M := memRegion a.rt (g.rt.toNat - a.rt.toNat))
      (XO := XOpen a.a.b a.a.X a.a.C a.a.ctx a.a.holes g.cw g.cc)
      (xc_close hnc hcs) h24') hm
    simp only [uniSig]
    rw [htsp]
    exact hm'
  case h.hf =>
    rename_i hnz
    have hne : (s.regs.r12.toBitVec == 0#64) = false := by assumption
    have hpos : 0 < s.regs.r12.toBitVec.toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos s.regs.r12.toBitVec.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    have hlt : g.i < a.a.css.flatten.length := by lia
    have hccl : g.cc.length = 3 * a.a.css.flatten.length := hcs.1.1
    rw [csWords_at a.a.C g.cc g.i (by lia), ← hrbp]
    have hrdc : RdOK s.regs.rbp.toBitVec (8 * (g.cc.drop (3 * g.i)).length) := by
      rw [hrbp, List.length_drop]; exact hcs.2.2.sub _ _ (by lia)
    have hdl : 3 ≤ (g.cc.drop (3 * g.i)).length := by rw [List.length_drop]; lia
    xrun hk
    have hnp32 : a.a.ctx.nP < 2 ^ 32 := hnp0 ▸ BitVec.isLt _
    have hk32 : a.a.ctx.names.length < 2 ^ 32 := hk0 ▸ BitVec.isLt _
    have hc0 := (hcs.1.2 g.i hlt)
    have hty := (hlive.1 _ (List.getElem_mem hlt))
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 32) (by unfold cStackSlack at hslack; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at this
    xcallIEu hpd with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb, g.rt, a.rl,
        ⟨g.cw.getD 1 0#64, a.a.ctx.names, a.a.ctx.nP, a.a.ctx.hiAt 0, a.a.ctx.nP, (a.a.css.flatten[g.i]).1.type⟩⟩ :
        IArgs T PdA) (frame := F1)
    case hmem =>
      delta IAt ConLecheX86.F2.Prove.F11.NestN.pdSig
      dsimp only
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, hty.1.ext hext, ?_⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 0))).toNat = _
        rw [zx_toNat, BitVec.ushiftRight_zero]; exact hk0
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32))).toNat = _
        rw [zx_toNat]; exact hnp0
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32)) +
          BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 0))).toNat = a.a.ctx.hiAt 0
        rw [BitVec.toNat_add, zx_toNat, zx_toNat, BitVec.ushiftRight_zero]
        have e1 : (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32)).toNat = a.a.ctx.nP := hnp0
        have e2 : (BitVec.setWidth 32 (g.cw.getD 0 0#64)).toNat = a.a.ctx.names.length := hk0
        rw [e1, e2]; unfold NestCtx.hiAt; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32))).toNat = _
        rw [zx_toNat]; exact hnp0
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (3 * g.i) g.cc).getD 0 0#64 >>> 32))).toNat = _
        rw [zx_toNat, getD_drop', Nat.add_zero]; exact hc0.2.1
      · have e2 : (BitVec.setWidth 32 (g.cw.getD 0 0#64)).toNat = a.a.ctx.names.length := hk0
        have := (BitVec.setWidth 32 (g.cw.getD 0 0#64)).isLt
        show a.a.ctx.names.length < 2 ^ 60
        lia
    case hxargs => trivial
    case hrep => exact hrep
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack; lia
    case hroom => exact hroomg
    case hacc => exact hka
    case hracc => exact hraccg
    case hxacc => trivial
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · udrop hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
      refine wpS_iat T _ _ _ _ _ _ _ fun hrt1e => ?_
      subst hrt1e
      have hM1' : @piDomsOcc RState T.I a.a.ctx.names a.a.ctx.nP (a.a.ctx.hiAt 0) a.a.ctx.nP
          (a.a.css.flatten[g.i]).1.type g.σ = .ok (v1, σ1) := hM1
      have hr1 : s1.regs.rax.toBitVec.toNat = v1.toNat := hres1
      have hR1 : KRep T.V a.fe x1 σ1 := hrep1
      have hG1 : IGeom T g.x x1 := hgeo1
      have hA1 : KAcc T.V a.S a.B x1 := hka1
      have hX1 : g.σ.store.Ext σ1.store := hext1
      have hX1_pk := hext1_pk
      have hΦ1 : φ1 ≤ g.φ := hφ1
      have hO1 : IbRoomOK a.rb g.rt a.rl := hroom1
      have hE1 : x1.env = g.x.env := henv1
      clear hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hroom1 hrt1 henv1
      simp only [IAt, ConLecheX86.F2.Prove.F11.NestN.pdSig]
      have hLps : a.a.b.LpsL ((List.drop (3 * g.i) g.cc).getD 2 0#64) (a.a.css.flatten[g.i]).1.lps := by
        rw [getD_drop']; exact hcs.2.1 g.i hlt
      have htop : a.a.b.top ≤ a.a.b.bw.length := htop0
      obtain ⟨l, hL, hlb, hcnt⟩ := lpsL_word hLps htop
      have hcnt' : ((a.a.b.bw.drop l).getD 0 0#64).toNat % 2 ^ 32 = (a.a.css.flatten[g.i]).1.lps.length := by
        rw [getD_drop', Nat.add_zero]; exact hcnt
      first
        | rw [blk_split a.a.b l (Nat.le_of_lt hlb)]
        | rw [show (a.a.b.bb ↦₆₄ᵣ* a.a.b.bw) = _ from blk_split a.a.b l (Nat.le_of_lt hlb)]
      rw [← hL]
      have hrdb : RdOK ((List.drop (3 * g.i) g.cc).getD 2 0#64) (8 * (a.a.b.bw.drop l).length) := by
        rw [hL, List.length_drop]; exact hbacc'.sub _ _ (by lia)
      have hdb : 1 ≤ (a.a.b.bw.drop l).length := by rw [List.length_drop]; lia
      have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15]; exact hB
      have hB8 : RdOK s.regs.r15.toBitVec (4 * x1.img.us.length) := hB15 ▸ hA1.1.2.1
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [show (X86WP.Heap.pointsToWords32 a.B x1.img.us) = (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us) by rw [hB15]]
      xnorm
      refine wpS_frame (A := (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.cw) ∗ (s.regs.rbp.toBitVec ↦₆₄ᵣ* List.drop (3 * g.i) g.cc) ∗ ((List.drop (3 * g.i) g.cc).getD 2 0#64 ↦₆₄ᵣ* List.drop l a.a.b.bw) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us)) (by xent) (fun F0 hF0 => ?_)
      xstep 7
      case ht =>
        subst hF0
        xend
        exact uniK_out_end T (sig := uniSig) (m := fun x _ => @nestUniformF2 RState T.I x.ctx x.css) GiveUp.reject
          h14 h15 (by first | rfl | exact hdf) hkept (by udrop (any_frame hm))
      have hv0 : v1 = false := resB_false hr1 (by assumption)
      subst hv0
      have hok1 := hR1.1
      obtain ⟨lvs, hlvs⟩ := Option.isSome_iff_exists.mp hlive.2
      obtain ⟨usL, hvL, -, -⟩ := ConLecheX86.Link.decodeLs_inv hlvs
      have hvL1 : σ1.store.viewLs? a.a.ctx.lvls = some usL := hX1.viewLs? (hext.viewLs? hvL)
      obtain ⟨hw1, hw2, hw3, hw4⟩ := ls_word hok1 hvL1
      simp only [Handle] at hw2 hw3
      have hlvN : (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 7 0#64 >>> 32))).toNat = a.a.ctx.lvls := by
        rw [zx_toNat]; exact hlv0
      have hlen1 : x1.img.us.length ≤ 2 ^ 32 := by
        have hc := hok1.wf2.cap_le; rw [← hok1.arena.len] at hc; exact hc
      have hlvB : BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 7 0#64 >>> 32)) =
          BitVec.ofNat 64 a.a.ctx.lvls := by
        apply BitVec.eq_of_toNat_eq; rw [hlvN, BitVec.toNat_ofNat]; lia
      have hev : (BitVec.ofNat 64 a.a.ctx.lvls).toNat = a.a.ctx.lvls := by rw [BitVec.toNat_ofNat]; lia
      xnorm
      have a8 := acc_unit (i := BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 7 0#64 >>> 32))) 8 8 hB8 (by lia) (by lia)
      refine wpS_rd (rd_pair (B := s.regs.r15.toBitVec) (i := BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 7 0#64 >>> 32))) (us := x1.img.us) 8 2 (by xent) rfl (by lia)) (fun g8 => ?_)
      xrun hk
      subst hF0
      rw [hlvB]
      xrun hk
      have hw1' : u64At x1.img.us ((BitVec.ofNat 64 a.a.ctx.lvls).toNat + 2) = BitVec.ofNat 64 usL.length := by
        rw [hev]; exact hw1
      rw [hw1', show (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x1.img.us) =
        (X86WP.Heap.pointsToWords32 a.B x1.img.us) by rw [hB15]]
      have hjoin : ((a.a.b.bb ↦₆₄ᵣ* a.a.b.bw.take l) ∗
          ((List.drop (3 * g.i) g.cc).getD 2 0#64 ↦₆₄ᵣ* a.a.b.bw.drop l)) = a.a.b.cells := by
        rw [hL]; exact (blk_split a.a.b l (Nat.le_of_lt hlb)).symm
      xcallK hilp with (⟨a.S, a.B, a.fe, x1, σ1, φ1, false, a.lo, a.lim,
          ⟨a.a.b, (List.drop (3 * g.i) g.cc).getD 2 0#64, (a.a.css.flatten[g.i]).1.lps, a.a.ctx.lvls,
            (a.a.css.flatten[g.i]).1.type⟩⟩ : KArgs T.V ILPA) (frame := F2)
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        refine entails_trans ?_
          (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (Entails.of_eq hjoin))))
        simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
        xent
      case h14 => rw [h14]; exact hS
      case h15 => rw [h15]; exact hB
      case hregs =>
        refine ⟨rfl, hLps, ?_, ⟨usL, hvL1, ?_⟩, ?_, LiveE.ext hX1 (LiveE.ext hext hty.1), ?_⟩
        ·
          show s.regs.r15.toBitVec + BitVec.ofNat 64 a.a.ctx.lvls * 4#64 + 16#64 =
            s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * a.a.ctx.lvls) + 16#64
          congr 2
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          lia
        · refine (min_sel).trans ?_
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_zero,
            BitVec.ushiftRight_zero]
          lia
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 ((List.drop (3 * g.i) g.cc).getD 0 0#64 >>> 32))).toNat = _
          rw [zx_toNat, getD_drop', Nat.add_zero]; exact hc0.2.1
        · intro k hk'
          obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hty.2 k hk')
          rw [ConLecheX86.Link.decodeN_ext hX1 (ConLecheX86.Link.decodeN_ext hext hn)]; rfl
      case hrep => exact hR1
      case hn => exact Nat.le_trans hΦ1 (Nat.le_trans hφ hφt)
      case htop => exact Nat.le_trans hΦ1 (Nat.le_trans hφ hφt)
      case hlo => exact hlim
      case hneed =>
        show a.lo.toNat + n1 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack h1; lia
      case hacc => exact hA1
      case hxacc => exact ⟨hbacc', htop0, hnw0⟩
      case harea => exact harea'
      case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
        · rw [F7.callEntry_r14]; exact h14
        · rw [F7.callEntry_r15]; exact h15
        · udrop hm'
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        simp only [ConLecheX86.F2.Prove.F7.KAt]
        have hM2 : @instLPFastF2 RState T.I coreWalkFuel (a.a.css.flatten[g.i]).1.lps a.a.ctx.lvls
            (a.a.css.flatten[g.i]).1.type σ1 = .ok (v2, σ2) := hm2
        have hr2 : s2.regs.rax.toBitVec.toNat = v2 ∧ LiveE σ2.store v2 := hres2
        have hX2 : σ1.store.Ext σ2.store := hext2
        have hX2_pk := hext2_pk
        have hG2 : KGeom T.V x1 x2 := hgeo2
        have hΦ2 : φ2 ≤ φ1 := hφ2
        have hR2 : KRep T.V a.fe x2 σ2 := hrep2
        clear hm2 hres2 hrep2 hgeo2 hext2 hφ2
        have hv2 : v2 < 2 ^ 32 := by have := ConLecheX86.F2.Prove.F7.LiveE.lt32 hR2.1.wf2 hr2.2; simpa [Handle] using this
        xnorm
        refine wpS_frame (A := (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.cw)) (by xent) (fun F0 hF0 => ?_)
        xrun hk
        subst hF0
        have hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = v2 := by
          rw [zx_toNat, BitVec.toNat_setWidth, hr2.1]; exact Nat.mod_eq_of_lt hv2
        have hlsd2 : (σ2.store.decodeLs a.a.ctx.lvls).isSome := by
          rw [ConLecheX86.Link.decodeLs_ext hX2 (ConLecheX86.Link.decodeLs_ext hX1
            (ConLecheX86.Link.decodeLs_ext hext hlvs))]; rfl
        have hlv32 : a.a.ctx.lvls < 2 ^ 32 := by rw [← hlvN, zx_toNat]; exact BitVec.isLt _
        have hvL2 : σ2.store.viewLs? a.a.ctx.lvls = some usL := hX2.viewLs? hvL1
        refine wpS_callIE T (F := ?F3) (by xtgt) hcc
          (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, g.rt, a.rl,
            ⟨g.cw.getD 1 0#64, a.a.ctx.names, a.a.ctx.lvls, a.a.ctx.nP, v2⟩⟩ : IArgs T Nest.CCA)
          ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
          ?hret ?hend
        case hmem => simp only [IAt, Nest.ccSig, Nest.ccSig0, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; xent
        case h14 => rw [h14]; exact hS
        case h15 => rw [h15]; exact hB
        case hregs =>
          refine ⟨⟨rfl, ?_, hlvN, hlv32, by rw [hvL2]; rfl, ?_, hr8, hr2.2⟩, Nat.lt_trans hk32 (by decide)⟩
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 0))).toNat = _
            rw [zx_toNat, BitVec.ushiftRight_zero]; exact hk0
          · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 32))).toNat = _
            rw [zx_toNat]; exact hnp0
        case hxargs => trivial
        case hrep => exact hR2
        case htop => exact Nat.le_trans hΦ2 (Nat.le_trans hΦ1 (Nat.le_trans hφ hφt))
        case hlo => exact hlim
        case hneed =>
          show a.lo.toNat + n2 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack h2; lia
        case hroom => exact hO1
        case hacc => exact hA1.of_geom hG2
        case hracc => exact hraccg
        case hxacc => trivial
        case harea => exact harea'
        case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdf => first | rfl | exact hdf
        case hend =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · udrop hm'
        case hret =>
          intro s3 v3 σ3 x3 φ3 rt3 hm3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 hxp3
          simp only [IAt, Nest.ccSig, Nest.ccSig0]
          have hM3 : @nestCanonCrestF2 RState T.I a.a.ctx.names a.a.ctx.lvls a.a.ctx.nP v2 σ2 = .ok (v3, σ3) := hm3
          have hX3 : σ2.store.Ext σ3.store := hext3
          have hX3_pk := hext3_pk
          have hG3 : IGeom T x2 x3 := hgeo3
          have hA3 : KAcc T.V a.S a.B x3 := hka3
          have hΦ3 : φ3 ≤ φ2 := hφ3
          have hR3 : KRep T.V a.fe x3 σ3 := hrep3
          have hT3 : g.rt.toNat ≤ rt3.toNat := hrt3
          have hO3 : IbRoomOK a.rb rt3 a.rl := hroom3
          have hE3 : x3.env = x2.env := hxp3
          clear hm3 hrep3 hgeo3 hka3 hext3 hφ3 hrt3 hroom3 hxp3
          xnorm
          refine wpS_frame (A := (s.regs.rbx.toBitVec ↦₆₄ᵣ* g.cw)) (by xent) (fun F0 hF0 => ?_)
          xrun hk
          all_goals subst hF0
          case ht =>
            xend
            exact uniK_out_end T (sig := uniSig) (m := fun x _ => @nestUniformF2 RState T.I x.ctx x.css)
              GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (by udrop (any_frame hm))
          have hnz3 : (s3.regs.rax.toBitVec == 0#64) = false := by assumption
          cases v3 with
          | none =>
            exfalso
            have hr3 : s3.regs.rax.toBitVec.toNat = 0 := hres3
            exact beq_eq_false_iff_ne.1 hnz3 (BitVec.eq_of_toNat_eq (by simpa using hr3))
          | some cr =>
          have hr3 : s3.regs.rax.toBitVec.toNat = cr ∧ LiveE σ3.store cr := hres3
          have hcr : cr < 2 ^ 32 := by have := ConLecheX86.F2.Prove.F7.LiveE.lt32 hR3.1.wf2 hr3.2; simpa [Handle] using this
          have hr8' : (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = cr := by
            rw [zx_toNat, BitVec.toNat_setWidth, hr3.1]; exact Nat.mod_eq_of_lt hcr
          xcallK hocc with (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim,
              ⟨g.cw.getD 1 0#64, a.a.ctx.names, 0, 0, cr⟩⟩ : KArgs T.V NOA) (frame := F4)
          case hmem => simp only [ConLecheX86.F2.Prove.F7.KAt, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]; xent
          case h14 => rw [h14]; exact hS
          case h15 => rw [h15]; exact hB
          case hregs =>
            refine ⟨rfl, ?_, ?_, ?_, hr8', hr3.2, by
              have e2 : (BitVec.setWidth 32 (g.cw.getD 0 0#64)).toNat = a.a.ctx.names.length := hk0
              have := (BitVec.setWidth 32 (g.cw.getD 0 0#64)).isLt
              show a.a.ctx.names.length < 2 ^ 60
              lia⟩
            · show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.cw.getD 0 0#64 >>> 0))).toNat = _
              rw [zx_toNat, BitVec.ushiftRight_zero]; exact hk0
            · first | rfl | simp
            · first | rfl | simp
          case hrep => exact hR3
          case hn => exact Nat.le_trans hΦ3 (Nat.le_trans hΦ2 (Nat.le_trans hΦ1 (Nat.le_trans hφ hφt)))
          case htop => exact Nat.le_trans hΦ3 (Nat.le_trans hΦ2 (Nat.le_trans hΦ1 (Nat.le_trans hφ hφt)))
          case hlo => exact hlim
          case hneed =>
            show a.lo.toNat + n3 + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack h3; lia
          case hacc => exact hA3
          case hxacc => trivial
          case harea => exact harea'
          case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdf => first | rfl | exact hdf
          case hend =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · udrop hm'
          case hret =>
            intro s4 v4 σ4 x4 φ4 hm4 hres4 hrep4 hgeo4 hext4 hφ4 hext4_pk
            simp only [ConLecheX86.F2.Prove.F7.KAt]
            have hM4 : @nestOcc RState T.I a.a.ctx.names 0 0 cr σ3 = .ok (v4, σ4) := hm4
            have hr4 : s4.regs.rax.toBitVec.toNat = v4.toNat := hres4
            have hX4 : σ3.store.Ext σ4.store := hext4
            have hX4_pk := hext4_pk
            have hG4 : KGeom T.V x3 x4 := hgeo4
            have hΦ4 : φ4 ≤ φ3 := hφ4
            have hR4 : KRep T.V a.fe x4 σ4 := hrep4
            clear hm4 hres4 hrep4 hgeo4 hext4 hφ4
            xrun hk
            case ht =>
              xend
              exact uniK_out_end T (sig := uniSig) (m := fun x _ => @nestUniformF2 RState T.I x.ctx x.css)
                GiveUp.reject h14 h15 (by first | rfl | exact hdf) hkept (by udrop (any_frame hm))
            have hv4 : v4 = false := resB_false hr4 (by assumption)
            subst hv4
            xcut (.loop ⟨g.i + 1, σ4, x4, φ4, g.cw, g.cc, rt3⟩)
            · unfold LoopRegsK
              refine ⟨htsp, hrbx, ?_, ?_, hlt, h13, h14, h15, by first | rfl | exact hdf, hkept, hS, hB,
                ⟨s0, hs0, hargs, hacc⟩, hal, hslack, hnc, hcs, ?_, hR4,
                ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo (ConLecheX86.F2.Prove.F11.IGeom.trans T hG1 (ConLecheX86.F2.Prove.F11.IGeom.trans T (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG2)
                  (ConLecheX86.F2.Prove.F11.IGeom.trans T hG3 (ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hG4)))),
                hA3.of_geom hG4,
                ext_trans hext (ext_trans hX1 (ext_trans hX2 (ext_trans hX3 hX4))),
                Nat.le_trans hΦ4 (Nat.le_trans hΦ3 (Nat.le_trans hΦ2 (Nat.le_trans hΦ1 hφ))), (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext (ext_trans hX1 (ext_trans hX2 (ext_trans hX3 hX4))) hext_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX1 (ext_trans hX2 (ext_trans hX3 hX4)) hX1_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 (ext_trans hX3 hX4) hX2_pk (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX3 hX4 hX3_pk hX4_pk)))),
                Nat.le_trans hrtg hT3, hO3, IbRoomAcc.mono hraccg hT3 hO3.le2,
                hG4.2.2.1.trans (hE3.trans (hG2.2.2.1.trans (hE1.trans henv)))⟩
              · show s.regs.rbp.toBitVec + 24#64 = _
                rw [hrbp, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              · show (s.regs.r12.toBitVec - 1#64).toNat = _
                rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
                have := s.regs.r12.toBitVec.isLt
                lia
              · rw [List.take_succ_eq_append_getElem hlt]
                exact AllOk.snoc hdone (nestUniformOk_true hM1' hM2 hM3 hM4)
            · simp only [LoopMem, XOpen]
              rw [csWords_at a.a.C g.cc g.i (by lia), ← hrbp, ← hrbx, room_join3 a.rt g.rt rt3 hrtg hT3]
              try simp only [Blk.cells] at hm
              try simp only [Blk.cells]
              xsep hm
            · show a.a.css.flatten.length - (g.i + 1) < a.a.css.flatten.length - g.i
              lia

end Uni.Keep

section ResultK

variable [XHost] (T : TierI)

/-- **`ib_nest_uniform` meets `uniKC`** (the env image kept) on every host that holds the file's code, at
every placement `k`, whenever its four callees meet their contracts (`ib_pi_doms_occ` in `pdKC`). -/
theorem uni_meets_codeK {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.NestN.UniCode.code k) (n1 n2 n3 : Nat) (h1 : n1 + 128 ≤ cStackSlack)
    (h2 : n2 + 128 ≤ cStackSlack) (h3 : n3 + 128 ≤ cStackSlack)
    (hpd : (pdKC T).Meets 0 (Kraken.Labels.label! "ib_pi_doms_occ"))
    (hilp : (instLPK T n1).Meets 0 (Kraken.Labels.label! "inst_lparams"))
    (hcc : (ConLecheX86.F2.Prove.F11.Nest.nccKC T n2).Meets 0 (Kraken.Labels.label! "ib_nest_canon_crest"))
    (hocc : (nestOccKR T n3).Meets 0 (Kraken.Labels.label! "ib_nest_occ")) :
    (uniKC T).Meets 0 (Kraken.Labels.label! "ib_nest_uniform") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (Uni.Keep.cutsK T x R ra t).runs_label
    (fun | .entry => Uni.Keep.r_entryK T hk x R ra t
         | .loop g => Uni.Keep.r_loopK T hk n1 n2 n3 h1 h2 h3 hpd hilp hcc hocc x R ra t g)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ResultK

end ConLecheX86.F2.Prove.F11.NestN

import ConLecheX86.F2.Prove.F11.NestState.WalkStack
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.NestSt.WalkSt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.NestSt
open ConLecheX86.Prove.F11.NestState.Code (code)

variable [XHost] (T : TierI)

/-- **A give-up** of an `ibEC` function. -/
theorem ibEC_out_end {α β : Type} {sig : ISig α β} {m : α → EnvV → RM β} {xargs : IArgs T α → Prop}
    {xpost : IArgs T α → β → MachineData → KImg T.V → Prop} {a : IArgs T α}
    {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (ibEC T sig m xargs xpost).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

theorem r_entryK {k : Nat} (hk : XInfixAt code k)
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed"))
    (a : IArgs T WSArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T a R ra t).Region ((walkStackKC T).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hrep, hφt, hlim, hneed, hroom⟩ := id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  have hSw : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hka.1.1
  refine wpS_ent (P' := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ a.lim) ∗
      ((KCells T.V a.S a.B a.x ∗ FuelCell a.S a.φ ∗ TowerCell a.S false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        WSArgs.cells a.a ∗ memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)) ?_ ?_
  · simp only [walkStackC, walkStackSig, ibC, KnotWords, LimitCell]
    rw [hsp, h14]
    xent
  xrun hk
  ·
    xend
    exact ibEC_out_end T GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept (end_any hm (by xent))
  ·
    have hge : a.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h : s.regs.rsp.toBitVec.ult a.lim = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not] at h
      omega
    have hslack : cStackSlack = 1048576 := rfl
    have h24 : a.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by omega
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 24) h24
    have hs24 : (s.regs.rsp.toBitVec - 24#64).toNat = s.regs.rsp.toBitVec.toNat - 24 := by
      have := s.regs.rsp.toBitVec.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 24#64 - 8#64) := by
      have := harea.below (n := 32) (by omega)
      rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 24#64 - 8#64 by bv_omega] at this
    rw [frame3 h24]
    xrun hk
    refine wpS_callIE T (F := ?F1) (by xtgt) hdc (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt, a.rl,
        ⟨a.a.C, a.a.ctx, a.a.holes, a.a.K, a.a.k⟩⟩ : IArgs T DCArgs)
      ?hmem ?h14 ?h15 ?hregs ?hxargs ?hrep ?htop ?hlo ?hneed ?hroom ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
    case hmem =>
      delta IAt
      simp only [dsClosedSig, DCArgs.cells, WSArgs.cells, KnotWords, LimitCell]
      rw [h14]
      xent
    case h14 => exact h14
    case h15 => exact h15
    case hregs => exact ⟨hdi, hdx, hlive⟩
    case hxargs => trivial
    case hrep => exact hrep
    case htop => exact hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + 0 + 8 ≤ (s.regs.rsp.toBitVec - 24#64).toNat; omega
    case hroom => exact hroom
    case hacc => exact hka
    case hracc => exact hra
    case hxacc => trivial
    case harea => exact harea'
    case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; omega
    case hdf => exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibEC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
      · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
      · exact any_drop (by xent) hm'
    case hret =>
      intro s2 v σ' x' φ' rt' hM hres hrep' hgeo hka' hext hφ' hext_pk hrt' hroom' hx
      dsimp only at hM hrep' hgeo hka' hext hφ' hext_pk hrt' hroom' hx
      have hrax : s2.regs.rax.toBitVec = if v then 1#64 else 0#64 := hres
      delta IAt
      simp only [dsClosedSig, DCArgs.cells]
      cases v
      ·
        simp only [Bool.false_eq_true, ↓reduceIte] at hrax
        xrun hk
        · xend
          refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T a.a.prog σ' x' φ' rt' ?_ rfl hsaved hkept
            ⟨?_, trivial, hrep', hgeo, hka', hext, hφ', hext_pk, hrt', hroom'⟩ hx ?_
          · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
          · show @nestWalkStack RState T.I a.a.ctx a.a.prog a.a.k.ds a.σ = _
            rw [nestWalkStack_eq, rm_bind_ok hM]; rfl
          · show m ⊨ _
            refine sat_pure_out (Or.inr ⟨rfl, hsi⟩) ?_
            simp only [walkStackSig, WSArgs.cells]
            rw [← hsp, frame3 h24]
            xsep hm
        · exfalso
          have h : (BitVec.setWidth 32 s2.regs.rax.toBitVec == 0#32) = false := by assumption
          rw [hrax] at h
          exact absurd h (by decide)
      ·
        simp only [↓reduceIte] at hrax
        xrun hk
        · exfalso
          have h : BitVec.setWidth 32 s2.regs.rax.toBitVec = 0#32 := by assumption
          rw [hrax] at h
          exact absurd h (by decide)
        · xend
          refine ConLecheX86.F2.Prove.F11.ibEC.out_ret T [] σ' x' φ' rt' ?_ rfl hsaved hkept
            ⟨?_, trivial, hrep', hgeo, hka', hext, hφ', hext_pk, hrt', hroom'⟩ hx ?_
          · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]
          · show @nestWalkStack RState T.I a.a.ctx a.a.prog a.a.k.ds a.σ = _
            rw [nestWalkStack_eq, rm_bind_ok hM]; rfl
          · show m ⊨ _
            refine sat_pure_out (Or.inl ⟨rfl, show s.regs.rdi.toBitVec + 80#64 = _ by rw [hdi]⟩) ?_
            simp only [walkStackSig, WSArgs.cells]
            rw [← hsp, frame3 h24]
            xsep hm

end ConLecheX86.F2.Prove.F11.NestSt.WalkSt

namespace ConLecheX86.F2.Prove.F11.NestSt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.NestSt

open ConLecheX86.F2.Prove.F11.NestSt.WalkSt

variable [XHost]

/-- **`ib_nest_walk_stack` meets `walkStackKC T`** on every host that holds the file's code (`XInfixAt
NestState.Code.code k`, every placement `k`), whenever the code at `ib_nest_ds_closed` meets `dsClosedKC T`:
`ib_nest_walk_stack_meets` with the image's environment at the return the entry's. -/
theorem ib_nest_walk_stack_meets_keep {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_nest_state k) (T : TierI)
    (hdc : (dsClosedKC T).Meets 0 (Kraken.Labels.label! "ib_nest_ds_closed")) :
    (walkStackKC T).Meets 0 (Kraken.Labels.label! "ib_nest_walk_stack") := by
  replace hk : XInfixAt ConLecheX86.Prove.F11.NestState.Code.code k := ConLecheX86.F2.Prove.F11.NestSt.code_eq_f2 ▸ hk
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T x R ra t).runs_label (fun | .entry => r_entryK T hk hdc x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs.1, hacc⟩ hmem

end ConLecheX86.F2.Prove.F11.NestSt

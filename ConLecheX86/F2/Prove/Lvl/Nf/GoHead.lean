import ConLecheX86.F2.Prove.Lvl.Nf.GoTail
import ConLecheX86.F2.Prove.Lvl.Nf.Get

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open ConLecheX86.Prove.Lvl.Zeroness (tagNe)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

/-- What a call gives, for every number of levels left. -/
structure Give (x : GoA) (lo : BitVec 64) (t : MachineData) : Prop where
  args : goC.args x t.noMem
  area : StackArea lo t.regs.rsp.toBitVec
  room : lo.toNat + goNeed x.d ≤ t.regs.rsp.toBitVec.toNat
  top : t.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64

theorem Give.env {x : GoA} {d : Nat} {lo : BitVec 64} {t : MachineData} (h : Give x lo t) (hd : x.d = d + 1) : Env x d lo t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.args
  have h11 := h.room
  have h12 := h9.dep
  have h13 := x.f.dep.isLt
  unfold goNeed at h11
  exact ⟨h1, h2, h3, h4, h6, hd, h.area, by omega, h.top, by omega⟩

/-- A table of one cut, the entry, with the target `T`. -/
def hcuts (x : GoA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "lvl_nf_go"
  pre _ s := s.regs = t.regs ∧ s.df = false
  mem _ _ := Satisfies (EM x lo R ra t)
  meas _ _ := 0

seal At

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (n : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 4000000 in
theorem r_head (hget : getC.Meets (Kraken.Labels.label! "lvl_nf_get")) (hG : Give x lo t) {T : MachineState → Prop} (hT : ∀ st, (goAt n).Out x lo R ra t st → T st)
    (hM : ∀ s' : MachineData, Mk x t s' → s'.dmem ⊨ EM x lo R ra t → T ⟨s', Kraken.Labels.label! "lvl_nf_go__make"⟩) : (hcuts x lo R ra t).Region T () := by
  xenter hk
  obtain ⟨hreg, hdf⟩ := hpre
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hG.args
  obtain ⟨hwf, har, hrd⟩ := a2
  change t.regs.r15.toBitVec = x.B at a4
  change t.regs.rdi.toBitVec.toNat = x.h at a5
  change t.regs.r12.toBitVec = _ at a7
  change t.regs.r13.toBitVec.toNat = _ at a8
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hrr : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hreg]; have := (hG.area.guard (slack := 0) (by have := hG.area.1; omega)).1; simpa using this
  unfold EM
  rw [← hreg] at a4 a5 a7 a8 ⊢
  rw [← a4] at hrd ⊢
  by_cases hz : x.l = .zero
  ·
    have hv := decodeL_inv (hz ▸ a6)
    obtain ⟨hlen, htag, -⟩ := lnode hwf har hv
    have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
    have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 16 := by rw [a5]; exact tagXu htag
    xrun hk
    xend
    refine hT _ (Proc.out_ret (c := goAt n) x.f hG.area.1 hG.top (by rw [← hreg]) hdf ⟨by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg]⟩ ⟨a9.lens, ?_⟩ ?_)
    · rw [hz, go_zero]
      exact ⟨⟨a7, a7⟩, a7, a8, a9⟩
    · rw [← hreg]; show m ⊨ _ ∗ (_ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F x.f) ∗ R)); rw [← a4]; exact hm
  ·
    have n16 : (BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) == 16#32) = false := by
      rcases hl : x.l with _ | l1 | ⟨l1, l2⟩ | ⟨l1, l2⟩ | q
      · exact absurd hl hz
      · obtain ⟨a, hv, -, -⟩ := decodeL_inv (hl ▸ a6)
        have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 17 := by rw [a5]; exact tagXu (lnode hwf har hv).2.1
        rw [hX]; decide
      · obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv (hl ▸ a6)
        have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 18 := by rw [a5]; exact tagXu (lnode hwf har hv).2.1
        rw [hX]; decide
      · obtain ⟨a, b, hv, -, -, -, -⟩ := decodeL_inv (hl ▸ a6)
        have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 19 := by rw [a5]; exact tagXu (lnode hwf har hv).2.1
        rw [hX]; decide
      · obtain ⟨a, hv, -, -⟩ := decodeL_inv (hl ▸ a6)
        have hX : BitVec.setWidth 32 (BitVec.setWidth 8 (x.us.getD s.regs.rdi.toBitVec.toNat 0#32)) = BitVec.ofNat 32 20 := by rw [a5]; exact tagXu (lnode hwf har hv).2.1
        rw [hX]; decide
    have hj : s.regs.rdi.toBitVec.toNat < x.us.length := by rw [a5]; obtain ⟨ent, hent⟩ := ConLecheX86.Prove.Lvl.Zww.view_of_decodeL a6; have := (lnode hwf har hent).1; omega
    unfold FrM
    xrun hk stops ["lvl_nf_go__make"]
    have hbp : s.regs.rbp.toBitVec = x.F := by rw [hreg]; exact a3
    have hroom := hG.room
    unfold goNeed at hroom
    have hsp : s.regs.rsp = t.regs.rsp := by rw [hreg]
    have hPO : 0 < (x.F + 33096#64).toNat ∧ (x.F + 33096#64).toNat + 208000 < 2 ^ 64 := by
      have := a1.top
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine wpS_callP hget ⟨x.F, x.st, x.f.bits, x.f.tab, x.σ.memo, x.h, x.l⟩ lo (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗ (Limits x.F ∗
      ((x.F + 288#64) ↦₃₂ x.f.left) ∗ ((x.F + 292#64) ↦₃₂ x.f.dep) ∗ ((x.F + 296#64) ↦₃₂ x.f.np) ∗ ((x.F + 33096#64) ↦₆₄* x.f.W)) ∗ R)) ?_ hdf ?_ ?_ ?_ ?_
    · show _ ⊢ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Tab x.F x.f.bits x.f.tab ∗ _)
      xent
    · show StackArea lo (s.regs.rsp.toBitVec - 8#64)
      rw [hsp]; exact hG.area.below (n := 8) (by omega)
    · show lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat
      rw [hsp]; omega
    · exact ⟨a1, hbp, a5, hwf, a6, a9.tab⟩
    · intro _ s' hres
      obtain ⟨g1, g2, g3, hF⟩ := hres
      have g1 : s'.regs.rdi = s.regs.rdi := g1
      have g2 : s'.regs.r12 = s.regs.r12 := g2
      have g3 : s'.regs.r13 = s.regs.r13 := g3
      unfold afterP
      dsimp only
      show wpS _ _ _ _ (Satisfies (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (Tab x.F x.f.bits x.f.tab ∗ _)))
      cases hlk : x.σ.get x.l with
      | none =>
        have h0 : s'.regs.rax.toBitVec = 0#64 := by
          have hF : Found x.F (look x.σ.memo x.l) s' := hF
          rw [look_get, hlk] at hF; exact hF
        xrun hk stops ["lvl_nf_go__make"]
        intro m' hm'
        refine Runs.done (Or.inl (hM _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hz, hlk⟩ ?_))
        · rw [← hreg]
        · rw [← hreg]
        · rw [← hreg]
        · rw [← hreg]; exact g2
        · rw [← hreg]; exact g3
        · rw [← hreg]
        · rw [← hreg]
        · rw [← hreg]; exact g1
        · unfold EM FrM
          rw [← hreg, ← a4]
          xsep hm'
      | some r =>
        obtain ⟨h1, h2⟩ : s'.regs.rax.toBitVec = At (x.F + 33096#64) r.1 ∧ s'.regs.rdx.toBitVec = At (x.F + 33096#64) r.2 := by
          have hF : Found x.F (look x.σ.memo x.l) s' := hF
          rw [look_get, hlk] at hF; exact hF
        have hm1 : r.1 ≤ r.2 ∧ r.2 ≤ x.σ.pool.length := a10.memo _ (get_in hlk)
        have hpl := a10.pool
        have hne : s'.regs.rax.toBitVec ≠ 0#64 := by rw [h1]; exact At_ne_zero hPO.1 hPO.2 (by omega)
        xrun hk stops ["lvl_nf_go__make"]
        xend
        refine hT _ (Proc.out_ret (c := goAt n) x.f hG.area.1 hG.top (by rw [← hreg]) rfl ⟨by rw [← hreg], by rw [← hreg], by rw [← hreg], by rw [← hreg]⟩ ⟨a9.lens, ?_⟩ ?_)
        · rw [go_hit hz hlk]
          exact ⟨⟨h1, h2⟩, (congrArg UInt64.toBitVec g2).trans a7, by rw [g3]; exact a8, a9⟩
        · show _ ⊨ _ ∗ (_ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ FrM x.F x.f) ∗ R))
          unfold FrM
          rw [← hreg, ← a4]
          xsep hm

end

end ConLecheX86.F2.Prove.Lvl.Nf

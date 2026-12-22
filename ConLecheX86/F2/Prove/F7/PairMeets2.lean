import ConLecheX86.F2.Prove.F7.ProjPair
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLeche

namespace ConLecheX86.F2.Prove.F7.ProjPair
open_if_ns ConLecheX86.Prove
open_if_ns ConLecheX86.Prove.F7.Arm
open ConLecheX86.F2.Prove.F7.QuickDefeq
open_if_ns ConLecheX86.F2.Prove.F7.Arm

/-! ## `defeq_proj_pair`: the code -/

namespace Pair

/-- `defeq_proj_pair:` (23 instructions). -/
def b0 : Program := ⸨prog|
defeq_proj_pair:
  cmpq 56(%r14), %rsp
  jb cl_exhausted
  movzbl 0(%r15,%rdi,4), %eax
  cmpl $11, %eax
  jne defeq_proj_pair__false
  movzbl 0(%r15,%rsi,4), %eax
  cmpl $11, %eax
  jne defeq_proj_pair__false
  movl 8(%r15,%rdi,4), %eax
  cmpl 8(%r15,%rsi,4), %eax
  jne defeq_proj_pair__false
  movq 24(%r15,%rdi,4), %r9
  cmpq 24(%r15,%rsi,4), %r9
  jne defeq_proj_pair__false
  movq %rdx, %r8
  movl 12(%r15,%rsi,4), %ecx
  movl 12(%r15,%rdi,4), %edx
  movq %r9, %rsi
  movl %eax, %edi
  subq $8, %rsp
  callq lazy_delta_proj
  addq $8, %rsp
  retq⸩

/-- `defeq_proj_pair__false:` (2 instructions). -/
def b1 : Program := ⸨prog|
defeq_proj_pair__false:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1

theorem code_eq_text : code = ConLecheX86.Text.F2.fn.defeq_proj_pair := by rfl

theorem units_proj (s i e : Nat) : (Node.e (.proj s i e)).units = 8 := rfl

theorem proj_units {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h sn i e : Nat}
    (hv : st.viewE? h = some (.proj sn i e)) :
    img.us.getD (h + 2) 0#32 = BitVec.ofNat 32 sn ∧ img.us.getD (h + 3) 0#32 = BitVec.ofNat 32 e ∧
      u64At img.us (h + 6) = BitVec.ofNat 64 i ∧ h + 8 ≤ img.us.length := by
  obtain ⟨-, hF, -, hsp, hlt⟩ := live_facts2 hok hv
  obtain ⟨hs, he, -, -, -, -⟩ := proj_facts hok hv
  rw [units_proj] at hsp
  obtain ⟨hf1, hf3⟩ := hF
  obtain ⟨h2, h3⟩ := u64At_pack hf1 (by omega) (by omega)
  exact ⟨h2, h3, hf3, hsp⟩

/-- The same comparison with the two words named by their units, as the stepper leaves it. -/
theorem u64_eq_iff' {us : List (BitVec 32)} {j j' i i' : Nat} (h : u64At us j = BitVec.ofNat 64 i)
    (h' : u64At us j' = BitVec.ofNat 64 i') (hi : i < 2 ^ 64) (hi' : i' < 2 ^ 64) :
    (u64At us j == u64At us j') = false ↔ i ≠ i' := by
  rw [h, h', beq_eq_false_iff_ne, ne_eq, ne_eq, ofNat64_eq_iff hi hi']

end Pair

/-! ## `defeq_proj_pair`: the region proof -/

section PairProof

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

namespace Pair

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {n : Nat}
    (hc : (projC V K n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj"))
    (x : KArgs V HHD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K n x R ra t).Region ((pairC V K n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hal⟩ := hpre
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hla, hlb⟩, hrep, hφn, hφt, hlo, hneed⟩ := hargs
  obtain ⟨hka, hxacc, harea⟩ := hacc
  obtain ⟨⟨hwS, hwB, -, -, -⟩, -, -, -, -⟩ := id hka
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hla
  obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hlb
  have hspa := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hva
  have hspb := ConLecheX86.F2.Prove.F7.Arm.span_of_viewE hrep.1 hvb
  have hr56 : X86WP.RdOK (s.regs.r14.toBitVec + 56#64) 8 := by
    rw [h14]; exact X86WP.RdOK.of_wr (hwS.sub 56 8 (by omega))
  have hwB' : X86WP.WrOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := h15 ▸ hwB
  have hrB : X86WP.RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := X86WP.RdOK.of_wr hwB'
  have hrr : X86WP.RdOK s.regs.rsp.toBitVec 8 := by
    have := (StackArea.guard (slack := 0) harea (by have := harea.1; omega)).1
    simpa using this
  have htA := tag32 hrep.1.arena hva
  have htB := tag32 hrep.1.arena hvb
  have htA' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e va)) := hdi ▸ htA
  have htB' : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.rsi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.e vb)) := hsi ▸ htB
  have hja : s.regs.rdi.toBitVec.toNat < x.x.img.us.length := by omega
  have hjb : s.regs.rsi.toBitVec.toNat < x.x.img.us.length := by omega
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hrsp' : s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64 := by rw [hsp]
  have hwf := hrep.1.wf
  have hsl : ConLecheX86.Prove.F7.cStackSlack = 1048576 := rfl
  have hmem' : ∀ m', (m' ⊨ s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.x.img.us ∗
              (s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 x.x.img.top ∗
                (s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 x.x.img.limit ∗ ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (x.x.img.limit - 3)) ∗
                  HotCellsApp2 s.regs.r14.toBitVec x.x.img.tapp ∗
                    HotCellsLam2 s.regs.r14.toBitVec x.x.img.tlam ∗
                      HotCellsPi2 s.regs.r14.toBitVec x.x.img.tpi) ∗
            V.T.cells s.regs.r14.toBitVec x.x.tv ∗
              V.envCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.env ∗
                ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r14.toBitVec + 8192#64) x.x.hs ∗
                  V.keptCells s.regs.r14.toBitVec s.regs.r15.toBitVec x.x.kept) ∗
          ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
              ConLecheX86.Prove.F7.FuelCell s.regs.r14.toBitVec x.φ ∗ ConLecheX86.Prove.F7.TowerCell s.regs.r14.toBitVec x.e) ∗
            memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) →
      m' ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((KCells V x.S x.B x.x ∗ ConLecheX86.Prove.F7.KnotWords x.S x.lim x.φ x.e ∗
        emp ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R) := by
    intro m' h
    simp only [KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2, emp_sepConj]
    rw [← h14, ← h15]; rw [hsp] at h; exact h
  have hsub8' : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := harea.1; have := hlo; rw [hsl] at this
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hsub8 : (s.regs.rsp.toBitVec - BitVec.ofNat 64 8).toNat - x.lo.toNat =
      s.regs.rsp.toBitVec.toNat - 8 - x.lo.toNat := by rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hsub8']
  simp only [ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2, memRegion_zero,
    emp_sepConj] at hmem ⊢
  rw [← h14, ← h15] at hmem ⊢
  xrun hk
  all_goals (try simp only [htA', htB'] at *)
  ·
    xend
    rw [← sepConj_assoc] at hm
    exact rmC_end ConLecheX86.Prove.Exit.GiveUp.exhausted h14' h15' hdf hkept hm
  ·
    rename_i hg hs hta htb
    rw [tag_eq_iff _ _ (by decide : 11 < 32)] at hta htb
    obtain ⟨s₁, i₁, e₁, rfl⟩ := proj_of_tag hta
    obtain ⟨s₂, i₂, e₂, rfl⟩ := proj_of_tag htb
    obtain ⟨hs₁, he₁, hle₁, hi₁, -, hdn₁⟩ := proj_facts hrep.1 hva
    obtain ⟨hs₂, he₂, hle₂, hi₂, -, -⟩ := proj_facts hrep.1 hvb
    obtain ⟨hua2, hua3, hua6, hsa8⟩ := proj_units hrep.1 hva
    obtain ⟨hub2, hub3, hub6, hsb8⟩ := proj_units hrep.1 hvb
    rw [hdi, hsi, hua2, hub2, ofNat32_eq_iff (by omega) (by omega)] at hs
    subst hs
    have hja3 : s.regs.rdi.toBitVec.toNat + 3 < x.x.img.us.length := by omega
    have hjb3 : s.regs.rsi.toBitVec.toNat + 3 < x.x.img.us.length := by omega
    have hja7 : s.regs.rdi.toBitVec.toNat + 7 < x.x.img.us.length := by omega
    have hjb7 : s.regs.rsi.toBitVec.toNat + 7 < x.x.img.us.length := by omega
    have hja6 : s.regs.rdi.toBitVec.toNat + 6 < x.x.img.us.length := by omega
    have hjb6 : s.regs.rsi.toBitVec.toNat + 6 < x.x.img.us.length := by omega
    xstep 1
    xstep 1
    xstep 1
    ·
      rename_i hi
      rw [hdi, hsi, u64_eq_iff' hua6 hub6 hi₁ hi₂] at hi
      xrun hk
      xend
      exact rmC_ret_same false hrsp' hdf hsaved hkept (dpp_ne hva hvb (fun h => hi h.2)) rfl hrep (hmem' m hm)
    ·
      rename_i hi
      rw [hdi, hsi, hua6, hub6, ofNat64_eq_iff hi₁ hi₂] at hi
      subst hi
      have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
        rw [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
      xstep 6
      refine wpS_callK V (by xtgt) hc ⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.e, x.lo, x.lim, ⟨s₁, i₁, e₁, e₂, x.a.d⟩⟩
        (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R)
        ?_ h14 h15 ?_ hrep hφn hφt hlo ?_ hka trivial ?_ ?_ hdf ?_ ?_
      ·
        simp only [KAt, KCells, ConLecheX86.Prove.F7.KnotWords, ConLecheX86.Prove.F7.LimitCell, StoreCells2]
        rw [← h14, ← h15, ← hsp, memRegion_split_below (n := 8) (by omega), hsub8]
        xent
      · simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨?_, ?_, ?_, ?_, hdx, hle₁, hle₂, hdn₁⟩
        · dsimp only; rw [hdi, hua2, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        · dsimp only; rw [hdi, hua6, BitVec.toNat_ofNat]; omega
        · dsimp only; rw [hdi, hua3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        · dsimp only; rw [hsi, hub3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · rw [hsub8']; show x.lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat - 8; omega
      · rw [show s.regs.rsp.toBitVec - 8#64 - 8#64 = s.regs.rsp.toBitVec - BitVec.ofNat 64 16 by bv_omega]
        exact harea.below (by omega)
      · show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
        rw [hsub8']; have : s.regs.rsp.toBitVec.toNat % 16 = 8 := hal; omega
      · intro s' v σ' x' φ' hq hres hrep' hgeom hext hφ' hext_pk
        simp only [KAt]
        xrun hk
        xend
        refine rmC_ret (w := ra.toBitVec) v σ' x' φ' hrsp' rfl hsaved hkept
          ⟨(dpp_eq hva hvb).trans hq, hres, hrep', hgeom, hext, hφ', hext_pk⟩ (Satisfies.mono ?_ hm)
        rw [← hsp, memRegion_split_below (lo := x.lo) (r := s.regs.rsp.toBitVec) (n := 8) (by omega), hsub8']
        xent
      · intro ra' a' s' hgu hm'
        exact Runs.done (Or.inl (rmC.out_end_of V hgu h14' h15' hkept (any_absorb (any_absorb hm'))))
  ·
    rename_i hg hta
    rw [beq_eq_false_iff_ne, ne_eq, tag_eq_iff _ _ (by decide : 11 < 32)] at hta
    xend
    exact rmC_ret_same false hrsp' hdf hsaved hkept (dpp_na hva hvb hta) rfl hrep (hmem' m hm)
  ·
    rename_i hg hta htb
    rw [beq_eq_false_iff_ne, ne_eq, tag_eq_iff _ _ (by decide : 11 < 32)] at htb
    xend
    exact rmC_ret_same false hrsp' hdf hsaved hkept (dpp_nb hva hvb htb) rfl hrep (hmem' m hm)
  ·
    rename_i hs _ hta htb
    rw [tag_eq_iff _ _ (by decide : 11 < 32)] at hta htb
    obtain ⟨s₁, i₁, e₁, rfl⟩ := proj_of_tag hta
    obtain ⟨s₂, i₂, e₂, rfl⟩ := proj_of_tag htb
    obtain ⟨hs₁, -, -, -, -, -⟩ := proj_facts hrep.1 hva
    obtain ⟨hs₂, -, -, -, -, -⟩ := proj_facts hrep.1 hvb
    obtain ⟨hua2, -, -, -⟩ := proj_units hrep.1 hva
    obtain ⟨hub2, -, -, -⟩ := proj_units hrep.1 hvb
    rw [hdi, hsi, hua2, hub2, beq_eq_false_iff_ne, ne_eq, ofNat32_eq_iff (by omega) (by omega)] at hs
    xend
    exact rmC_ret_same false hrsp' hdf hsaved hkept (dpp_ne hva hvb (fun h => hs h.1)) rfl hrep (hmem' m hm)

theorem defeq_proj_pair_meets_code {k : Nat} (hk : XInfixAt code k) {n : Nat}
    (hc : (projC V K n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj")) :
    (pairC V K n).Meets 0 (Kraken.Labels.label! "defeq_proj_pair") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V K n x R ra t).runs_label (fun | .entry => r_entry V K hk hc x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end Pair

theorem defeq_proj_pair_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F2.fn.defeq_proj_pair k) {n : Nat}
    (hc : (projC V K n).Meets 0 (Kraken.Labels.label! "lazy_delta_proj")) :
    (pairC V K n).Meets 0 (Kraken.Labels.label! "defeq_proj_pair") :=
  Pair.defeq_proj_pair_meets_code V K (Pair.code_eq_text ▸ hk) hc

end PairProof

end ConLecheX86.F2.Prove.F7.ProjPair

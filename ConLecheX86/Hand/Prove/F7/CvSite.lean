import ConLecheX86.Hand.Prove.F7.CvHit
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Store.Facts2
import Kraken.X64.Parser

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.CvSite

open ConLecheX86.F2.Prove.F7
open ConLecheX86.Hand.Prove.F7.CvHit

/-- The four instructions of `unfold_whnf_c`'s site (F551's `unfold_def.s`). -/
def hitUWC : Program := ⸨prog|
  movl 28(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne unfold_whnf_c__cv_k
  callq const_val_at⸩

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **`unfold_whnf_c`'s site**: `wpS_callK` for the inline hit test and the call. -/
theorem wpS_cvK_uwc (V : KView) {B : Program} {k' : Nat} {T : MachineState → Prop} {s : MachineData}
    {P F : SepProp}
    (hb : XInfixAt B k') (hl : Kraken.Labels.label! "unfold_whnf_c__cv_k" = Host.addrOf k') (hW : CvT9 V)
    (hc : (ConLecheX86.F2.Prove.F5c.constValAtK V).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (y : KArgs V ConLecheX86.Prove.F5c.CK)
    (hmem : P ⊢ KAt V y y.x y.φ emp s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : ConLecheX86.Prove.F5c.CK.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (htop : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat),
      constValAtFH y.fe (M3c.constValMissHF2 y.fe) y.a.k y.σ = .ok (v, σ') →
      ConLecheX86.Prove.F7.resH v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS B (fun s'' => Runs (Host.addrOf (k' + B.length)) s'' T) (fun a s'' => Runs a s'' T) (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' emp s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → Runs a' s' T) :
    wpS hitUWC (fun s' => Runs (Host.addrOf k') s' T) (fun a s' => Runs a s' T) s (SepProp.Satisfies P) := by
  obtain ⟨hdi, nn, uu, hvk⟩ := hregs
  have hdi' : s.regs.rdi.toBitVec.toNat = y.a.k := hdi
  obtain ⟨-, -, -, hend8, -⟩ := live_facts2 hrep.1 hvk
  have hj : s.regs.rdi.toBitVec.toNat + 7 < y.x.img.us.length := by
    rw [hdi']; simp [Node.units, Node.small, Node.words] at hend8; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hacc.1.2.1
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono hmem hm) ?_
  simp only [KAt, KCells, StoreCells2]
  rw [← h15]
  unfold hitUWC
  have hrd : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0#32)).toNat =
      ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k := by
    rw [ConLecheX86.F2.Prove.Kept.unit_eq, hdi']; rfl
  xstep
  ·
    rename_i hz
    have h0 : ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k ≠ 0 := by
      intro h
      rw [← hrd] at h
      have h' : y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [ConLecheX86.F2.Prove.Kept.unit_eq] at h
        simpa using h
      rw [h'] at hz
      exact absurd hz (by decide)
    refine exit_goto hb hl ?_
    refine wpS_congr (afterCall_hit (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact hdf)).symm ?_
    refine wpS_conseq ?_ (hret _ (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k) y.σ y.x y.φ ?_ ?_ hrep
      (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (KPadsKept.of_eq _ _ _))
    · intro m hm
      simp only [KAt, KCells, StoreCells2]
      rw [← h15]
      exact SepProp.Satisfies.mono (by xent) hm
    · exact (cvHit_post hW y hrep hvk h0 (t := { s with regs := { s.regs with
        rax := ⟨BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0#32)⟩ } }) (by exact hrd)).1
    · exact (cvHit_post hW y hrep hvk h0 (by exact hrd)).2.1
  ·
    refine ConLecheX86.F2.Prove.F7.wpS_callK V (by xtgt) hc y ?_ h14 h15 ⟨hdi, nn, uu, hvk⟩ hrep hn htop hlo
      hneed hacc trivial harea hal hdf ?_ ?_ (F := F)
    · simp only [KAt, KCells, StoreCells2]
      rw [← h15]
      xent
    · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
      exact nil_goto hb (hret s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7)
    · intro ra a' s' hg hm
      exact hend ra a' s' hg hm

/-- The four instructions of `proj_lazy`'s site (F551's `reduce_proj.s`). -/
def hitPL : Program := ⸨prog|
  movl 28(%r15,%rdi,4), %eax
  testl %eax, %eax
  jne proj_lazy__cv_k
  callq const_val_at⸩

set_option maxHeartbeats 4000000 in
/-- **`proj_lazy`'s site**: `wpS_callK` for the inline hit test and the call. -/
theorem wpS_cvK_pl (V : KView) {B : Program} {k' : Nat} {T : MachineState → Prop} {s : MachineData}
    {P F : SepProp}
    (hb : XInfixAt B k') (hl : Kraken.Labels.label! "proj_lazy__cv_k" = Host.addrOf k') (hW : CvT9 V)
    (hc : (ConLecheX86.F2.Prove.F5c.constValAtK V).Meets 0 (Kraken.Labels.label! "const_val_at"))
    (y : KArgs V ConLecheX86.Prove.F5c.CK)
    (hmem : P ⊢ KAt V y y.x y.φ emp s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : ConLecheX86.Prove.F5c.CK.regs y.σ y.a (callEntry s 0).noMem)
    (hrep : KRep V y.fe y.x y.σ) (hn : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (htop : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + 80 + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc V y.S y.B y.x) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Handle) (σ' : RState) (x' : KImg V) (φ' : Nat),
      constValAtFH y.fe (M3c.constValMissHF2 y.fe) y.a.k y.σ = .ok (v, σ') →
      ConLecheX86.Prove.F7.resH v σ' (afterCall s s').noMem → KRep V y.fe x' σ' →
      KGeom V y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS B (fun s'' => Runs (Host.addrOf (k' + B.length)) s'' T) (fun a s'' => Runs a s'' T) (afterCall s s')
        (SepProp.Satisfies (KAt V y x' φ' emp s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → Runs a' s' T) :
    wpS hitPL (fun s' => Runs (Host.addrOf k') s' T) (fun a s' => Runs a s' T) s (SepProp.Satisfies P) := by
  obtain ⟨hdi, nn, uu, hvk⟩ := hregs
  have hdi' : s.regs.rdi.toBitVec.toNat = y.a.k := hdi
  obtain ⟨-, -, -, hend8, -⟩ := live_facts2 hrep.1 hvk
  have hj : s.regs.rdi.toBitVec.toNat + 7 < y.x.img.us.length := by
    rw [hdi']; simp [Node.units, Node.small, Node.words] at hend8; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * y.x.img.us.length) := by
    rw [h15]; exact RdOK.of_wr hacc.1.2.1
  refine wpS_conseq (fun m hm => SepProp.Satisfies.mono hmem hm) ?_
  simp only [KAt, KCells, StoreCells2]
  rw [← h15]
  unfold hitPL
  have hrd : (BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0#32)).toNat =
      ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k := by
    rw [ConLecheX86.F2.Prove.Kept.unit_eq, hdi']; rfl
  xstep
  ·
    rename_i hz
    have h0 : ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k ≠ 0 := by
      intro h
      rw [← hrd] at h
      have h' : y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0#32 = 0#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [ConLecheX86.F2.Prove.Kept.unit_eq] at h
        simpa using h
      rw [h'] at hz
      exact absurd hz (by decide)
    refine exit_goto hb hl ?_
    refine wpS_congr (afterCall_hit (s := s) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by exact hdf)).symm ?_
    refine wpS_conseq ?_ (hret _ (ConLecheX86.F2.Prove.Kept.cvalRead y.x.img.us y.a.k) y.σ y.x y.φ ?_ ?_ hrep
      (KGeom.refl _) (Store.Ext.refl _) (Nat.le_refl _) (KPadsKept.of_eq _ _ _))
    · intro m hm
      simp only [KAt, KCells, StoreCells2]
      rw [← h15]
      exact SepProp.Satisfies.mono (by xent) hm
    · exact (cvHit_post hW y hrep hvk h0 (t := { s with regs := { s.regs with
        rax := ⟨BitVec.setWidth 64 (y.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 7) 0#32)⟩ } }) (by exact hrd)).1
    · exact (cvHit_post hW y hrep hvk h0 (by exact hrd)).2.1
  ·
    refine ConLecheX86.F2.Prove.F7.wpS_callK V (by xtgt) hc y ?_ h14 h15 ⟨hdi, nn, uu, hvk⟩ hrep hn htop hlo
      hneed hacc trivial harea hal hdf ?_ ?_ (F := F)
    · simp only [KAt, KCells, StoreCells2]
      rw [← h15]
      xent
    · intro s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7
      exact nil_goto hb (hret s' v σ' x' φ' h1 h2 h3 h4 h5 h6 h7)
    · intro ra a' s' hg hm
      exact hend ra a' s' hg hm

end ConLecheX86.Hand.Prove.F7.CvSite

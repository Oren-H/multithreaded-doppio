import ConLecheX86.F2.Prove.Lvl.Nf.Side

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

variable [XHost]

/-- **A jump to a local procedure, as the end of a region**: the stack is as at the entry, the return cell on top. -/
theorem exitS_proc {α β : Type} {c : Proc α β} {e : Int64} (hc : c.Meets e) (x : α) (lo : BitVec 64) {R P : SepProp} {ra : Int64} {s : MachineData} {T : MachineState → Prop}
    (hdf : s.df = false) (har : StackArea lo s.regs.rsp.toBitVec) (hneed : lo.toNat + c.need x ≤ s.regs.rsp.toBitVec.toNat) (hr : s.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64)
    (hargs : c.args x s.noMem) (hmem : P ⊢ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (c.mem x ∗ R)))
    (hout : ∀ m st, c.Out x lo R ra { s with dmem := m } st → T st) : ExitS (fun a s' => Runs a s' T) e s (Satisfies P) := by
  intro m hm
  exact Runs.mono (hc x lo R ra { s with dmem := m } hdf har hneed hr hargs (Satisfies.mono hmem hm)) (fun st h => hout m st h)

omit [XHost] in
/-- The tag 16 is 0's. -/
theorem tag_zero (l : Level) : BitVec.ofNat 8 (lvTag l) = 16#8 ↔ l = .zero := by
  cases l <;> simp [lvTag]

namespace Have

/-- The one cut. -/
def cuts (x : HaveA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "lvl_nf_have"
  pre _ := fun s => s.regs.rsp = t.regs.rsp ∧ KeepB t s ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.df = false ∧ StackArea lo s.regs.rsp.toBitVec ∧
    lo.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64 ∧ haveC.args x s
  mem _ := fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (haveC.mem x ∗ R)))
  meas _ := fun _ => 0

theorem r_entry (hget : getC.Meets (Kraken.Labels.label! "lvl_nf_get")) {k : Nat} (hk : XInfixAt code k) (x : HaveA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x lo R ra t).Region (haveC.Out x lo R ra t) () := by
  xenter hk
  obtain ⟨hsp, hkb, h12, h13, hdf, har, hlo, hr8, hga, ⟨hwf, hao, hrd⟩, h15, hp⟩ := hpre
  have hga' := hga
  obtain ⟨-, -, hdi, -, hd, -⟩ := hga'
  obtain ⟨hlen, htg⟩ := lv_tag hwf hao hd
  have hrr := (har.guard (slack := 0) (by omega)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [show haveC.mem x = X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F x.bits x.tab from rfl]
  dsimp only at hrd h15 hlen htg
  rw [← h15] at hrd ⊢
  rw [← hdi] at htg hlen
  have hi1 : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
  xrun hk
  ·
    rename_i h1
    rw [htg] at h1
    have hz : x.l ≠ .zero := fun h => by rw [(tag_zero _).mpr h] at h1; cases h1
    refine exitS_proc hget x.toGetA lo (R := X86WP.Heap.pointsToWords32 x.B x.us ∗ R) (ra := ra) hdf har hlo hr8 hga ?_ ?_
    · rw [show getC.mem x.toGetA = Tab x.F x.bits x.tab from rfl, ← h15]; xent
    · rintro m st ⟨hpc, hrsp, hdf', hkb', y, ⟨-, g12, g13, hf⟩, hm⟩
      refine Or.inl ⟨hpc, by rw [hrsp, ← hsp], hdf', ⟨hkb'.1.trans hkb.1, hkb'.2.1.trans hkb.2.1, hkb'.2.2.1.trans hkb.2.2.1, hkb'.2.2.2.trans hkb.2.2.2⟩, (), ⟨g12.trans h12, g13.trans h13, ?_⟩, ?_⟩
      · rw [ite_eq_right hz]; exact hf
      · rw [← hsp]
        refine Satisfies.mono ?_ hm
        rw [show haveC.out x () = X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F x.bits x.tab from rfl, show getC.out x.toGetA y = Tab x.F x.bits x.tab from rfl]
        xent
  ·
    rename_i h1
    rw [htg] at h1
    have hz := (tag_zero _).mp h1
    xend
    refine Proc.out_ret () (by rw [← hsp]; exact hlo) (by rw [← hsp]; exact hr8) (by rw [← hsp]) hdf hkb ⟨h12, h13, ?_⟩
      (by rw [← hsp, show haveC.out x () = X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F x.bits x.tab from rfl, ← h15]; exact hm)
    rw [ite_eq_left hz]
    exact ⟨hp, hp⟩

/-- **`lvl_nf_have` meets its contract.** -/
theorem have_meets {k : Nat} (hk : XInfixAt code k) (hget : getC.Meets (Kraken.Labels.label! "lvl_nf_get")) : haveC.Meets (Kraken.Labels.label! "lvl_nf_have") := by
  intro x lo R ra t hdf har hneed hr hargs hm
  exact (cuts x lo R ra t).runs_label (fun _ => r_entry hget hk x lo R ra t) () rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hdf, har, by have := hneed; omega, hr, hargs⟩ hm

end Have

end ConLecheX86.F2.Prove.Lvl.Nf

import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Two

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.F7.ReduceByte
noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open ConLecheX86.F2.Prove.F7.ReduceNat (CPre name_facts ls_facts tag8_eq tag8_ne)
open ConLecheX86.Prove.F7.ReduceNat (FrameC t_of_s sub24_nat sub24_8 sub24_al const_kids tag_const_iff
  tag_natLit_iff slot_eq slot_ne)
open ConLecheX86.Prove.F7.RecEtaTele (to_any2)

section Region

variable [XHost] (V : KView) (K : EnvV → Nat → Bool → KnotH)

set_option maxHeartbeats 4000000 in
/-- **The entry**: the guard, the frame, the shape of the application, the head's name of a head under two
arguments. -/
theorem r_entry {kk : Nat} (hk : XInfixAt code kk) (hview : LitView V) (f : Nat) (hKB : KnotBelow V K (f + 1))
    (x : KArgs V HD) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V K f x R ra t).Region ((reduceByteC V K f).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨⟨hdi, hsi, hle⟩, hch⟩, hrep, hφn, hφt, hlo, -⟩,
    ⟨hacc, -, harea⟩⟩ := hpre
  have hS := hacc.1.state
  rw [← h14] at hS
  simp only [KCells, KnotWords, LimitCell, FuelCell, TowerCell]
  rw [← h14, ← h15, ← hsp]
  xrun hk
  case ht =>
    xend
    exact rmC.out_end V ConLecheX86.Prove.Exit.GiveUp.exhausted hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept
      (to_any2 hm)
  rename_i hguard
  have hlim : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hguard; exact hguard
  have h24 : x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat := by have : cStackSlack = 331776 := rfl; lia
  obtain ⟨hfrR, hfrW⟩ : StackAt 24 s.regs.rsp.toBitVec := harea.guard h24
  obtain ⟨f1, b, c, us, hv, hl, hh⟩ := hch
  have hok := hrep.1
  have hL := hview _ _ _ hrep
  have hlen := hL.len
  have hB : RdOK s.regs.r15.toBitVec (4 * x.x.img.us.length) := by rw [h15]; exact hacc.1.2.1
  obtain ⟨huf, hub, hlf, hlb, hf32, hb32⟩ := app_units hok hv
  have hdi3 : s.regs.rdi.toBitVec.toNat + 3 ≤ x.x.img.us.length := by rw [hdi]; exact viewE_span hok hv
  have hC : ∀ st : MachineData, st.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 24#64 → st.df = false → Kept t st →
      st.regs.r13 = s.regs.r13 → st.regs.r14 = s.regs.r14 → st.regs.r15 = s.regs.r15 → st.regs.r12 = s.regs.rsi →
      CPre V f x t x.σ x.x x.φ st := by
    intro st h1 h2 h3 h4 h5 h6 h7
    refine ⟨by rw [h1, hsp], h2, h3, h4.trans hsaved.2.2.2.1, h5.trans hsaved.2.2.2.2.1, h6.trans hsaved.2.2.2.2.2,
      by rw [h7]; exact hsi, ?_, ?_, by rw [← hsp]; exact hal, by rw [← hsp]; exact hlim, by rw [← hsp]; exact harea,
      hlo, hφn, hφt, hrep, KGeom.refl _, Store.Ext.refl _, Nat.le_refl _, fun _ _ _ => rfl, hacc⟩
    · rw [← hsaved.2.2.2.2.1]; exact h14
    · rw [← hsaved.2.2.2.2.2]; exact h15
  simp only [StoreCells2]
  rw [frame3 h24]
  xrun hk
  have hrax : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f1 := by
    rw [zext32, hdi, huf, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hf32
  have hrbp : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat = b := by
    rw [zext32, hdi, hub, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb32
  generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32) = r1 at hrax ⊢
  generalize BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = rb at hrbp ⊢
  obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp hlf
  have hr13 : r1.toNat + 3 ≤ x.x.img.us.length := by rw [hrax]; exact viewE_span hok hv1
  xrun hk
  · have h4 : BitVec.setWidth 8 (x.x.img.us.getD r1.toNat 0#32) = 4#8 := by assumption
    rw [hrax] at h4
    have h1 : x.σ.store.viewE? f1 = some (.const c us) := by
      rcases hh with h1 | ⟨g, a, h1, -⟩
      · exact h1
      · exact absurd (tag_eq hok h1 h4) (show ¬ (5 = 4) by decide)
    xcut (.one f1 b c us)
    · exact ⟨hC _ rfl hdf hkept rfl rfl rfl rfl, hrax, hrbp, hv, h1, hl⟩
    · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14, ← h15]
      xsep hm
  · have h4 : (BitVec.setWidth 8 (x.x.img.us.getD r1.toNat 0#32) == 4#8) = false := by assumption
    rw [hrax] at h4
    obtain ⟨g, a, h1, h2⟩ : ∃ g a, x.σ.store.viewE? f1 = some (.app g a) ∧ x.σ.store.viewE? g = some (.const c us) := by
      rcases hh with h1 | h1
      · exact absurd rfl (tag_ne hok h1 h4)
      · exact h1
    obtain ⟨hug, hua, -, hla, hg32, ha32⟩ := app_units hok h1
    obtain ⟨-, hfl, -, hspan, -⟩ := live_facts2 hok h2
    have hu8 : (Node.e (.const c us)).units = 8 := by first | rfl | simp [Node.units, Node.small, Node.words]
    rw [hu8] at hspan
    obtain ⟨⟨nv, hcn⟩, ⟨ls, hus⟩⟩ := const_kids hok.wf h2
    have hc32 : c < 2 ^ 32 := (name_facts hok hcn).2.2
    have hus32 : us < 2 ^ 32 := (ls_facts hok hus).2.2.1
    have hu2 : x.x.img.us.getD (g + 2) 0#32 = BitVec.ofNat 32 c := (u64At_pack hfl hc32 hus32).1
    have hrcx : (BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 1) 0#32)).toNat = g := by
      rw [zext32, hrax, hug, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hg32
    have hrdi : (BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 2) 0#32)).toNat = a := by
      rw [zext32, hrax, hua, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ha32
    generalize BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 1) 0#32) = r2 at hrcx ⊢
    generalize BitVec.setWidth 64 (x.x.img.us.getD (r1.toNat + 2) 0#32) = r3 at hrdi ⊢
    have hr28 : r2.toNat + 8 ≤ x.x.img.us.length := by rw [hrcx]; exact hspan
    have hslot : RdOK (s.regs.r14.toBitVec + 8600#64) 4 := by
      refine RdOK.within (base := s.regs.r14.toBitVec + 8192#64) (N := 4 * x.x.hs.length) (by rw [h14]; exact hacc.2.2.2.1) ?_
      have e : s.regs.r14.toBitVec + 8600#64 - (s.regs.r14.toBitVec + 8192#64) = 408#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e, show (408#64 : BitVec 64).toNat = 408 from rfl]; lia
    clear hspan
    xrun hk
    · have hne : (x.x.img.us.getD (r2.toNat + 2) 0#32 == x.x.hs.getD 102 0#32) = false := by assumption
      rw [hrcx] at hne
      have hwk := wk_f hu2 hL.getN hne
      xcut (.none x.σ x.x x.φ)
      · refine ⟨hC _ rfl hdf hkept rfl rfl rfl rfl, ?_⟩
        rw [rbM, two_eq hv h1 h2 hl, hwk]; rfl
      · simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
        rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14, ← h15]
        xsep hm
    · have heq : x.x.img.us.getD (r2.toNat + 2) 0#32 = x.x.hs.getD 102 0#32 := by assumption
      rw [hrcx] at heq
      have hwk := wk_t hu2 hc32 hL.getN heq
      have hrun : rbM V K f x x.σ = twoRest (K x.fe f x.e) x.fe x.a.d a b x.σ := by
        rw [rbM, two_eq hv h1 h2 hl, hwk]; rfl
      refine wpS_ent ?_ (two_go V K hk hview hKB (hC _ rfl hdf hkept rfl rfl rfl rfl) hrdi hsi hrbp hla hlb hrun)
      simp only [CMem, FrameC, KCells, KnotWords, LimitCell, FuelCell, TowerCell, StoreCells2]
      rw [← hsp, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← h14, ← h15]
      xent

end Region
end
end ConLecheX86.F2.Prove.F7.ReduceByte

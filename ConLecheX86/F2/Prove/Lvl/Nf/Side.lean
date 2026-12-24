import ConLecheX86.F2.Prove.Lvl.Nf.Frame
import ConLecheX86.F2.Prove.Lvl.Nf.Code

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-- A level's tag. -/
def lvTag : Level → Nat
  | .zero => 16
  | .succ _ => 17
  | .max _ _ => 18
  | .imax _ _ => 19
  | .param _ => 20

/-- What stands at a level's handle: at least six units, its tag in the low byte. -/
theorem lv_tag {st : Store} {us : List (BitVec 32)} (hwf : st.WF2) (har : ArenaOK2 st us) {h : Nat} {l : Level} (hd : st.decodeL h = some l) :
    h + 6 ≤ us.length ∧ BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (lvTag l) := by
  have key : ∀ {v : NodeL}, st.viewL? h = some v → tagOf (.l v) = lvTag l → h + 6 ≤ us.length ∧ BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 (lvTag l) := by
    intro v hv ht
    obtain ⟨h1, h2, -⟩ := lnode hwf har hv
    refine ⟨h1, ?_⟩
    have hlt : tagOf (.l v) < 256 := by rw [ht]; unfold lvTag; split <;> omega
    have h3 := congrArg BitVec.toNat (tagXu h2 hlt)
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, ht] at h3
    rw [ht] at hlt
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ofNat]
    have := (BitVec.setWidth 8 (us.getD h 0#32)).isLt
    omega
  have hi := decodeL_inv hd
  cases l with
  | zero => exact key hi rfl
  | succ a => obtain ⟨_, hv, -⟩ := hi; exact key hv rfl
  | max a b => obtain ⟨_, _, hv, -⟩ := hi; exact key hv rfl
  | imax a b => obtain ⟨_, _, hv, -⟩ := hi; exact key hv rfl
  | param n => obtain ⟨_, hv, -⟩ := hi; exact key hv rfl

/-- The tag 18 is a max's. -/
theorem tag_max (l : Level) : BitVec.ofNat 8 (lvTag l) = 18#8 ↔ isMax l = true := by
  cases l <;> simp [lvTag, isMax]

namespace Side

variable [XHost]

/-- The one cut. -/
def cuts (x : SideA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Unit where
  lab _ := "lvl_nf_side"
  pre _ := fun s => s.regs.rsp = t.regs.rsp ∧ KeepB t s ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.df = false ∧ StackArea lo s.regs.rsp.toBitVec ∧
    lo.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ s.regs.rsp.toBitVec.toNat + 8 < 2 ^ 64 ∧ sideC.args x s
  mem _ := fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ (sideC.mem x ∗ R)))
  meas _ := fun _ => 0

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : SideA) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x lo R ra t).Region (sideC.Out x lo R ra t) () := by
  xenter hk
  obtain ⟨hsp, hkb, h12, h13, hdf, har, hlo, hr8, ⟨hwf, hao, hrd⟩, h15, hdi, hd⟩ := hpre
  obtain ⟨a, b, hv, ha, hb, hda, hdb⟩ := decodeL_inv hd
  obtain ⟨hlen, -, hfo⟩ := lnode hwf hao hv
  have hcap := hwf.cap_le
  have hlenc := hao.len
  obtain ⟨hka, hkb'⟩ := kids_units hfo (Nat.lt_trans ha (by omega)) (Nat.lt_trans hb (by omega))
  obtain ⟨hla, hta⟩ := lv_tag hwf hao hda
  obtain ⟨hlb, htb⟩ := lv_tag hwf hao hdb
  have hrr := (har.guard (slack := 0) (by omega)).1
  simp only [BitVec.sub_zero, Nat.zero_add] at hrr
  rw [show sideC.mem x = X86WP.Heap.pointsToWords32 x.B x.us from rfl]
  rw [← h15] at hrd ⊢
  rw [← hdi] at hka hkb' hlen
  have hi1 : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by omega
  have hi2 : (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < x.us.length := by rw [hka]; omega
  have hi3 : (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat < x.us.length := by rw [hkb']; omega
  have hta' : BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat 0#32) = BitVec.ofNat 8 (lvTag x.a) := by rw [hka]; exact hta
  have htb' : BitVec.setWidth 8 (x.us.getD (BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 3) 0#32)).toNat 0#32) = BitVec.ofNat 8 (lvTag x.c) := by rw [hkb']; exact htb
  rw [← hkb'] at hdb
  rw [← hka] at hda
  xrun hk
  all_goals
    xend
    refine Proc.out_ret () (by rw [← hsp]; exact hlo) (by rw [← hsp]; exact hr8) (by rw [← hsp]) hdf hkb ⟨h12, h13, ?_⟩ (by rw [← hsp, show sideC.out x () = X86WP.Heap.pointsToWords32 x.B x.us from rfl, ← h15]; exact hm)
  · rename_i h1
    rw [htb'] at h1
    unfold side
    rw [ite_eq_left ((tag_max _).mp h1)]
    exact ⟨hda, hdb⟩
  · rename_i h1 h2
    rw [htb'] at h1; rw [hta'] at h2
    unfold side
    rw [ite_eq_right (fun h => by rw [(tag_max _).mpr h] at h1; cases h1), ite_eq_right (fun h => by rw [(tag_max _).mpr h] at h2; cases h2)]
    exact ⟨hda, hdb⟩
  · rename_i h1 h2
    rw [htb'] at h1; rw [hta'] at h2
    unfold side
    rw [ite_eq_right (fun h => by rw [(tag_max _).mpr h] at h1; cases h1), ite_eq_left ((tag_max _).mp h2)]
    exact ⟨hdb, hda⟩

/-- **`lvl_nf_side` meets its contract.** -/
theorem side_meets {k : Nat} (hk : XInfixAt code k) : sideC.Meets (Kraken.Labels.label! "lvl_nf_side") := by
  intro x lo R ra t hdf har hneed hr hargs hm
  exact (cuts x lo R ra t).runs_label (fun _ => r_entry hk x lo R ra t) () rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hdf, har, by have := hneed; omega, hr, hargs⟩ hm

end Side

end ConLecheX86.F2.Prove.Lvl.Nf

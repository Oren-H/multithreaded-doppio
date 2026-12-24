import ConLecheX86.F2.Prove.Head.Rounds

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

open ConLecheX86.F2.Prove.Head.WmCode (code_wm_run)
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq)

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

/-- The dispatch goes to the arm of the head's node. -/
theorem ldisp_arm {g : G W} {s q : MachineData} (h : Facts L hs K C wm n y t b M .ldisp g s) {v : NodeE} (hv : g.σ.store.viewE? g.s.t = some v)
    {lb : String} (hlb : armS true v = lb)
    (hr : q.regs.rbp = s.regs.rbp ∧ q.regs.rsp = s.regs.rsp ∧ q.regs.r14 = s.regs.r14 ∧ q.regs.r15 = s.regs.r15 ∧ q.regs.rbx = s.regs.rbx ∧
      q.regs.r13 = s.regs.r13 ∧ q.regs.r12 = s.regs.r12) (hdf : q.df = s.df) :
    ExitS (fun a s' => Runs a s' ((cuts L hs K C wm n y R ra t b M).Tgt post (wmMeas g.σ.store g.φ .ldisp g.s))) (Kraken.Labels.label! lb) q
      (SepProp.Satisfies (Mem y R ra t b g)) := by
  intro m hm
  refine Runs.done (Or.inr ⟨.arm true v g, by simp only [Cuts.addr, cuts_arm, hlb], ⟨⟨h.regs (.inr rfl) hr hdf, hv, rfl⟩, hm⟩, ?_⟩)
  show wmMeas _ _ .ldisp _ - 1 < wmMeas _ _ .ldisp _
  have : 1 ≤ wmMeas g.σ.store g.φ .ldisp g.s := by unfold wmMeas; simp only [Lab.sub]; omega
  omega

set_option maxHeartbeats 4000000 in
/-- **The dispatch of a head with levels to come.** -/
theorem r_ldisp {k : Nat} (hk : XInfixAt code_wm_run k) (g : G W) : (cuts L hs K C wm n y R ra t b M).Region post (.lab .ldisp g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M .ldisp g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  obtain ⟨hbx, h13, h12, -⟩ := id h.head
  have hl : LiveE g.σ.store g.s.t := by
    obtain ⟨⟨T, _, _, _, hd, _⟩, -⟩ := h.safe.at'
    exact live_of_dec (by rw [hd]; rfl)
  obtain ⟨-, h3, -, -, h32⟩ := ConLecheX86.F2.Prove.F7.Infer.Body.App.live_facts h.rep.1 hl
  have hbn : s.regs.rbx.toBitVec.toNat = g.s.t := by rw [hbx, BitVec.toNat_ofNat]; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := h15' ▸ h.acc.1.2.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have ht : BitVec.setWidth 32 (BitVec.setWidth 8 (g.x.img.us.getD s.regs.rbx.toBitVec.toNat 0#32)) = BitVec.ofNat 32 (tagOf (.e v)) := by
    rw [hbn]; exact ConLecheX86.F2.Prove.F7.Infer.Body.App.tag_val h.rep.1.arena hv
  rw [mem_open g h14' h15'] at hmem ⊢
  xrun hk
  all_goals
    try rename_i he
    try rw [ht] at he
    rw [← mem_open g h14' h15']
  · cases v <;> first | exact ldisp_arm h hv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  · cases v <;> first | exact ldisp_arm h hv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  · cases v <;> first | exact ldisp_arm h hv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  · cases v <;> first | exact ldisp_arm h hv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert he; simp [tagOf]; done)
  · rename_i a1 a2 a3
    rw [ht] at a1 a2 a3
    cases v <;> first | exact ldisp_arm h hv rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl | (exfalso; revert a1 a2 a3 he; simp [tagOf]; done)

end ConLecheX86.F2.Prove.Head

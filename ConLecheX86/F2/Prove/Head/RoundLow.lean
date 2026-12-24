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

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

/-- The round's label alone, as a table with one cut. -/
def roundCut (P : MachineData → Prop) (Q : DataMem → Prop) : Cuts Unit where
  lab := fun _ => "wm_run__round"
  pre := fun _ => P
  mem := fun _ _ => Q
  meas := fun _ _ => 1

set_option maxHeartbeats 4000000 in
/-- **Fewer than 262,144 units**: the round gives up. -/
theorem round_low {k : Nat} (hk : XInfixAt code_wm_run k) (hend : EndsAt t R post) {g : G W} {q : MachineData} (h : Facts L hs K C wm n y t b M .round g q)
    (hm : q.dmem ⊨ Mem y R ra t b g) (hlow : g.φ < 262144) : Runs (Kraken.Labels.label! "wm_run__round") q post := by
  refine (roundCut (Facts L hs K C wm n y t b M .round g) (SepProp.Satisfies (Mem y R ra t b g))).runs_label (fun _ => ?_) () rfl h hm
  clear h hm q
  xenter hk
  have h : Facts L hs K C wm n y t b M .round g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h.r15]; exact h.run.h15
  have hbp := h.rbp
  subst hbp
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ h.acc.1.1
  have hW : WrOK s.regs.rbp.toBitVec 24880 := h.run.acc.1
  rw [mem_open g h14' h15'] at hmem ⊢
  simp only [HwC, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell] at hmem ⊢
  xrun hk stops ["wm_run__disp"]
  · xend
    refine hend _ _ ⟨.exhausted, h.r14, h.r15, h.df, Kept.intro⟩ ?_
    exact ConLecheX86.F2.Prove.F7.Infer.Body.App.end_any hm (by xent)
  · rename_i hlt
    have h3 : (BitVec.ofNat 64 g.φ).ult 262144#64 = true := by
      have h1 : (BitVec.ofNat 64 g.φ).toNat < 262144 := by rw [BitVec.toNat_ofNat]; omega
      rw [BitVec.ult]; simpa using h1
    rw [h3] at hlt; cases hlt

end

end ConLecheX86.F2.Prove.Head

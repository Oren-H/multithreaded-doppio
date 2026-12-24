import ConLecheX86.F2.Prove.F7.Moved.MoveLook

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (LiveE KSig KnotWords)

namespace ConLecheX86.F2.Prove.F7.Moved
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

variable [XHost] {W : KView} {hs : W.Stk}

/-- **`mq_move` meets `moveC`.** -/
theorem move_meets {kw k : Nat} (hw : XInfixAt walkCode kw) (hk : XInfixAt moveCode k) (hc : W.CtxR hs) {nm nc ni : Nat}
    (hcl : (ctxCloseC (KView.withEnv W) nc).Meets 0 (Kraken.Labels.label! "ctx_close")) (hin : (inst1K (KView.withEnv W) ni).Meets 0 (Kraken.Labels.label! "inst1_m"))
    (hfree : CtxFree (KView.withEnv W)) (hnm : 32840 ≤ nm) (hnc : nc + 40 ≤ nm) (hni : ni + 40 ≤ nm) : (moveC (KView.withEnv W) nm).Meets 0 (Kraken.Labels.label! "mq_move") := by
  intro y R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  have N : Need W nm nc ni := ⟨walk_runs hw, hcl, hin, hfree, hnc, hni, hnm⟩
  have hnm' : 32 ≤ nm := by omega
  refine (moveCuts hc y R ra t nm).runs_label (fun
    | .entry => r_entry hc hk nm y R ra t hnm'
    | .look n => r_look hc hk nm y R ra t N n
    | .ended n l => r_stop hc hk nm y R ra t n l
    | .left n l => r_left hc hk nm y R ra t n l
    | .shut c => r_shut hc hk nm y R ra t c
    | .out p g c => r_out hc hk nm y R ra t p g c
    | .none => r_none hc hk nm y R ra t
    | .no p g c => r_no hc hk nm y R ra t hnm' p g c
    | .ret v σ' x' φ' => r_ret hc hk nm y R ra t hnm' v σ' x' φ') .entry rfl
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, ⟨hargs, hacc, hal⟩, rfl, rfl, rfl⟩ ?_
  show SepProp.Satisfies (TopM hc y R ra t y.σ.hm.w.mqPlace y.σ.hm.w.mqGate y.σ.hm.w.mqCred) t.dmem
  have e := mcells0 hc y.S y.B y.x
  rw [← hs.krep_sw hargs.2.2.2.1] at e
  unfold TopM
  rw [← e]
  simp only [moveC, rmC, BitVec.ofNat_eq_ofNat, BitVec.sub_zero, memRegion_zero, emp_sepConj] at hmem
  xsep hmem

end ConLecheX86.F2.Prove.F7.Moved

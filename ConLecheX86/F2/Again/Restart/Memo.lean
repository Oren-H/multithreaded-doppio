import ConLecheX86.F2.Again.Restart.Areas

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Cap16.ZeroSide (zwC)

namespace ConLecheX86.F2.Again.Restart

variable [XHost]

theorem zC_walk {j e : Nat} (hk : XInfixAt zC j) (he : j + zC.length = e) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen")) {T : MachineState → Prop}
    {E : Int64 → MachineData → Prop} {t s : MachineData} (hs : Held t s) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hstk : StackAt 32 t.regs.rsp.toBitVec) {S : BitVec 64}
    (h14 : t.regs.r14.toBitVec = S) (hrd : RdOK S 4096) {ib im : BitVec 64} {n : Nat} (ha : AreaOK ib n) (hlen : (((im >>> 4) + 1#64) <<< 4).toNat = n) {Z A G : SepProp}
    (h : ∀ s', Held t s' → wpS [] (fun s' => Runs (Host.addrOf e) s' T) (fun a s' => Runs a s' T) s'
      (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) Z A ((ib ↦₆₄* List.replicate (n / 8) 0#64) ∗ (((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ G))))) :
    wpS [] (fun s' => Runs (Host.addrOf j) s' T) E s
      (Satisfies (CallMem (t.regs.rsp.toBitVec - 16#64) Z A (memRegion ib n ∗ (((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ G)))) := by
  subst he
  have hr : s.regs.r14.toBitVec = S := hs.r14.trans h14
  have hrd' : RdOK s.regs.r14.toBitVec 4096 := by rw [hr]; exact hrd
  have e1 : ∀ X, CallMem (t.regs.rsp.toBitVec - 16#64) Z A (X ∗ (((S + 920#64) ↦₆₄ ib) ∗ ((S + 640#64) ↦₆₄ im) ∗ G)) =
      memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗ (X ∗ (((s.regs.r14.toBitVec + 920#64) ↦₆₄ ib) ∗ ((s.regs.r14.toBitVec + 640#64) ↦₆₄ im) ∗ (Z ∗ A ∗ G))) := by
    intro X
    rw [hr]; unfold CallMem; ac_rfl
  rw [e1]
  xrun hk
  refine zero_call hz ?_ hal hstk ha ?_ ?_ (fun s' hs' => ?_)
  · exact ⟨hs.rsp, hs.saved, hs.df⟩
  · rfl
  · exact hlen
  · rw [← e1]
    exact h _ hs'

end ConLecheX86.F2.Again.Restart

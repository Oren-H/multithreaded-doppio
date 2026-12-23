import ConLecheX86.F2.Prove.UwL.RBBase

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack)

namespace ConLecheX86.F2.Prove.UwL

namespace RB end RB
open RB

variable [XHost] {W : KView} {E : Env}

set_option maxHeartbeats 4000000 in
theorem r_cvk {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v : Handle) (args : List Handle) : Reg W E (.cvk g lim v args) := by
  intro x R ra t hE hU
  have F := hE.factsB
  xenter hk
  obtain ⟨hw, ⟨hrsp, hrbx⟩, hr10, hrax, hr12, hlive, hargs⟩ := hpre
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [hw.r14, F.S]; exact F.acc.1.1
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hw.r14, F.S]
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hw.r15, F.B]
  have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hw.rep.1.wf2 hlive
  obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp hlive
  obtain ⟨htagv, hflv, h2hv, hendv, hw32v⟩ := live_facts2 hw.rep.1 hvw
  have hupv := Node.units_pos (Node.e w)
  have hB1 : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15]; exact RdOK.of_wr (hw.accB F).1.2.1
  have hbpv : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat = v := ConLecheX86.Prove.F7.UnfoldDef.zext32 hrax hv32
  have hbi : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat < g.x.img.us.length := by omega
  simp only [MemA, Knot, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
  rw [← h14, ← h15]
  have hlen : args.length ≤ x.a.i := args_le hargs
  have hi32 : x.a.i < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hw.rep.1.wf2 (hw.liveB F)
  have hwv : ∀ run', valX E x lim v args g.σ = run' g.σ → ∀ s' : MachineData, s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df →
      Way E x t g run' s' := fun run' he s' h1 h2 h3 => (hw.toB he).atB h1 h2 h3
  xrun hk
  ·
    have h0 : args = [] := by
      have h0 : s.regs.r12.toBitVec = 0#64 := by assumption
      rw [h0] at hr12
      exact List.length_eq_zero_iff.mp hr12.symm
    subst h0
    xcut (.tailv g v)
    · exact ⟨hwv _ (val_nil _) _ rfl rfl rfl, hrsp, hlive, hrax⟩
    · simp only [MemA, Knot, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    have h6 : BitVec.setWidth 8 (g.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat 0#32) = 6#8 := by assumption
    rw [hbpv] at h6
    obtain ⟨ty, b, rfl⟩ := (tag_lam htagv).mp h6
    have hne : args ≠ [] := by
      rintro rfl
      have hn : (s.regs.r12.toBitVec == 0#64) = false := by assumption
      exact absurd (BitVec.eq_of_toNat_eq hr12) (beq_eq_false_iff_ne.mp hn)
    xcut (.lam g lim v b args)
    · exact ⟨hwv _ (val_lam hvw hne) _ rfl rfl rfl, ⟨hrsp, hrbx⟩, hr10, hbpv, hr12, List.length_pos_iff.mpr hne, hlive, hargs, ty, hvw⟩
    · simp only [MemA, Knot, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xsep hm
  ·
    xend
    exact out_exh ConLecheX86.Prove.Exit.GiveUp.exhausted hw.r14 hw.r15 hw.df (end_any_h hm (by xent))
  ·
    xend
    exact out_exh ConLecheX86.Prove.Exit.GiveUp.exhausted hw.r14 hw.r15 hw.df (end_any_h hm (by xent))
  ·
    have hn6 : (BitVec.setWidth 8 (g.x.img.us.getD (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat 0#32) == 6#8) = false := by assumption
    have hr1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    have hr2 : (s.regs.rsp.toBitVec - x.lim).ult (s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64) = false := by assumption
    have hn : (s.regs.r12.toBitVec == 0#64) = false := by assumption
    have hne : args ≠ [] := by
      rintro rfl
      exact absurd (BitVec.eq_of_toNat_eq hr12) (beq_eq_false_iff_ne.mp hn)
    have hbz : s.regs.r12.toBitVec * 4#64 + 15#64 &&& 18446744073709551600#64 = BitVec.ofNat 64 (bufSz args.length) :=
      bufSz_bv (by simp only [Handle] at *; omega) hr12
    have hBlt := bufSz_lt args.length
    have hB64 : bufSz args.length < 2 ^ 64 := by simp only [Handle] at *; omega
    rw [hbpv] at hn6
    rw [hbz] at hr2
    obtain ⟨hroom1, hroom2⟩ := room_of hB64 hr1 hr2
    xcut (.buf g lim v args)
    · refine ⟨hwv _ rfl _ rfl rfl rfl, ⟨hrsp, hrbx⟩, hbpv, hr12, List.length_pos_iff.mpr hne, hlive, hargs, ⟨w, hvw, fun ty b he => ?_⟩, ?_, hroom1, hroom2⟩
      · exact absurd ((tag_lam htagv).mpr ⟨ty, b, he⟩) (beq_eq_false_iff_ne.mp hn6)
      · rw [hbz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB64]
    · simp only [MemA, Knot, KCells, KnotWords, ConLecheX86.Prove.F7.LimitCell, ConLecheX86.Prove.F7.FuelCell, ConLecheX86.Prove.F7.TowerCell, StoreCells2]
      rw [← h14, ← h15]
      xsep hm

end ConLecheX86.F2.Prove.UwL

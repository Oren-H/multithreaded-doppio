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
theorem r_cp {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v b : Handle) (args : List Handle) (cur : Handle) (j : Nat) : Reg W E (.cp g lim v b args cur j) := by
  intro x R ra t hE hU
  have F := hE.factsB
  xenter hk
  obtain ⟨hB, hr10, hty, hrdi, hrdx, hrsi, hj1, hjk, hcur, hnum⟩ := hpre
  have hw := hB.way
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hw.r15, F.B]
  have hB1 : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15]; exact RdOK.of_wr (hw.accB F).1.2.1
  obtain ⟨hinl, hrbx, hrbp, hr9⟩ := hB.inb
  obtain (⟨-, -, -, h0⟩ | ⟨f, a, hvc, hfc, -, hnf⟩) := ConLecheX86.F2.Prove.F5.Spine.numArgsS_cases hnum
  · omega
  rw [ConLecheX86.Prove.F5.Spine.appArgsAccS_app hvc hfc] at hcur
  have hdrop : args.drop (j - 1) = a :: args.drop j := args_drop hcur hnf
  obtain ⟨-, ⟨hu1, hu2⟩, h2h, hend, hw32⟩ := live_facts2 hw.rep.1 hvc
  obtain ⟨hf1, ha1, hlf, hla⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hw.rep.1.wf hvc
  have hu3 : (Node.e (NodeE.app f a)).units = 3 := rfl
  have hdi2 : s.regs.rdi.toBitVec.toNat + 2 < g.x.img.us.length := by omega
  have hrl := s.regs.rsp.toBitVec.isLt
  have hk32 := hinl.k32
  have hlow := hinl.low
  have hrt := t.regs.rsp.toBitVec.isLt
  have hBge := bufSz_ge args.length
  have hnu := hE.nu
  have hroom := hinl.room
  have hr9n : s.regs.r9.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + (bufSz args.length - 4 * args.length) := by
    have h13 := hinl.r13
    rw [hr9]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, h13]; omega
  have hA : s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 - 4#64 = s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (j - 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrdx]; omega
  have hfree : memRegion s.regs.r9.toBitVec (4 * j) = memRegion s.regs.r9.toBitVec (4 * (j - 1)) ∗
      memRegion (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 - 4#64) 4 := by
    rw [hA, show 4 * j = 4 * (j - 1) + 4 by omega]
    exact memRegion_split _ _ _ (by omega)
  have hwr : WrOK (s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 - 4#64) 4 := by
    rw [hA]
    refine F.area.2.2.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hr9n]; omega
  have hv : g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 a := by rw [hrdi]; exact hu2
  have hcell : ((s.regs.r9.toBitVec + s.regs.rdx.toBitVec * 4#64 - 4#64) ↦₃₂ g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) ∗
      ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * j)) ((args.drop j).map (BitVec.ofNat 32)) =
      ConLecheX86.Prove.Store.pointsToWords32 (s.regs.r9.toBitVec + BitVec.ofNat 64 (4 * (j - 1))) ((args.drop (j - 1)).map (BitVec.ofNat 32)) := by
    rw [hdrop, List.map_cons, ConLecheX86.Prove.Store.pointsToWords32_cons, hA, hv]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hf : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rdi.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hrdi]; exact unit_val hu1 (by omega)
  have hbody : ∀ s' : MachineData, s'.regs.rsp = s.regs.rsp → s'.regs.r13 = s.regs.r13 → s'.regs.r12 = s.regs.r12 → s'.regs.rbx = s.regs.rbx →
      s'.regs.rbp = s.regs.rbp → s'.regs.r9 = s.regs.r9 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df →
      Body E x t g (goX E x lim v args none b) v args none s' := fun s' => hB.atB rfl
  simp only [MemL, Knot, KCells, StoreCells2]
  rw [hfree]
  rw [← h15]
  rw [← hrsi] at hwr hcell ⊢
  xrun hk
  ·
    have hd1 : (s.regs.rdx.toBitVec == 1#64) = false := by assumption
    have hj2 : 2 ≤ j := by
      have : j ≠ 1 := by
        intro hj; rw [← hrdx] at hj
        exact absurd (BitVec.eq_of_toNat_eq (y := 1#64) hj) (beq_eq_false_iff_ne.mp hd1)
      omega
    xcut (.cp g lim v b args f (j - 1))
    · refine ⟨hbody _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr10, hty, hf, ?_, hrsi, by omega, by omega, by rw [hdrop]; exact hcur, hnf⟩
      exact ConLecheX86.F2.Prove.F5.Spine.sub1_toNat hrdx hj1
    · simp only [MemL, Knot, KCells, StoreCells2]
      rw [← hrsi, ← h15, ← hcell]
      xsep hm
    · omega
  ·
    have hd1 : s.regs.rdx.toBitVec = 1#64 := by assumption
    have hj : j = 1 := by rw [← hrdx, hd1]; rfl
    subst hj
    xcut (.lbody g lim v b args)
    · exact ⟨hbody _ rfl rfl rfl rfl rfl rfl rfl rfl rfl, hr10, hty⟩
    · have hz : memRegion s.regs.rsi.toBitVec (4 * (1 - 1)) = emp := memRegion_zero _
      have hw9 : ConLecheX86.Prove.Store.pointsToWords32 (s.regs.rsi.toBitVec + BitVec.ofNat 64 (4 * (1 - 1))) ((args.drop (1 - 1)).map (BitVec.ofNat 32)) =
          Args args (s.regs.rsp.toBitVec + s.regs.r13.toBitVec) := by
        rw [hrsi, hr9]; unfold Args
        rw [show (4 * (1 - 1) : Nat) = 0 from rfl, show args.drop (1 - 1) = args from rfl]
        congr 1; exact BitVec.add_zero _
      simp only [MemL, Knot, KCells, StoreCells2]
      rw [← h15, ← hw9, ← hcell]
      rw [hz] at hm
      xsep hm

end ConLecheX86.F2.Prove.UwL

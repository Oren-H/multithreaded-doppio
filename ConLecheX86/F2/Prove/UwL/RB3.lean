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

omit [XHost] in
/-- `mk_app_n`'s model is the application to the range. -/
theorem RB.range_app (args : Array Handle) : ∀ (m i j : Nat) (f : Handle), j - i = m → j ≤ args.size →
    Red.mkAppRangeF2 f args i j = Red.mkAppNF2 f ((args.toList.drop i).take (j - i)) := by
  intro m
  induction m with
  | zero =>
    intro i j f hm hj
    rw [Red.mkAppRangeF2, dite_eq_right (by omega), hm, List.take_zero]
    rfl
  | succ m ih =>
    intro i j f hm hj
    have hi : i < args.size := by omega
    rw [Red.mkAppRangeF2, dite_eq_left ⟨by omega, hi⟩]
    have e : (args.toList.drop i).take (j - i) = args[i] :: (args.toList.drop (i + 1)).take (j - (i + 1)) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      rw [show j - i = (j - (i + 1)) + 1 by omega, List.take_succ_cons]
      simp
    rw [e]
    show _ = (do Red.mkAppNF2 (← Red.mkAppF2 f args[i]) _)
    congr 1
    funext f'
    exact ih (i + 1) j f' (by omega) hj

omit [XHost] in
/-- Handles as words and back. -/
theorem RB.words_back (hs : List Handle) (h : ∀ v ∈ hs, v < 2 ^ 32) : (hs.map (BitVec.ofNat 32)).map BitVec.toNat = hs := by
  induction hs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.map_map] at ih ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h a (List.mem_cons_self ..))]
    congr 1
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

omit [XHost] in
theorem RB.range_all (v : Handle) (args : List Handle) (h32 : ∀ a ∈ args, a < 2 ^ 32) :
    Red.mkAppRangeF2 v ((args.map (BitVec.ofNat 32)).map BitVec.toNat).toArray 0 args.length = Red.mkAppNF2 v args := by
  have hc : (args.map (BitVec.ofNat 32)).map BitVec.toNat = args := words_back args h32
  rw [hc, range_app args.toArray args.length 0 args.length v (by omega) (by simp)]
  simp

set_option maxHeartbeats 8000000 in
theorem r_buf {nc nd nm k : Nat} (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (g : St (KView.withEnv W)) (lim : Option Nat)
    (v : Handle) (args : List Handle) : Reg W E (.buf g lim v args) := by
  intro x R ra t hE hU
  have F := hE.factsB
  xenter hk
  obtain ⟨hw, ⟨hrsp, hrbx⟩, hrbp, hr12, h1, hlive, hargs, ⟨w, hvw, hnl⟩, hrcx, hroom1, hroom2⟩ := hpre
  obtain ⟨hs40, hslo⟩ := F.sub40 hE.nu hrsp
  have hal := hE.al
  have hnm := hC.nm
  have h14 : s.regs.r14.toBitVec = x.S := by rw [hw.r14, F.S]
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hw.r15, F.B]
  have hlo := F.lo
  have hsl : x.lo.toNat + 1048576 ≤ x.lim.toNat := hlo
  have hrl := s.regs.rsp.toBitVec.isLt
  have hok := hw.rep.1
  have hi32 : x.a.i < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (hw.liveB F)
  have hv32 : v < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 hlive
  have hargs32 : ∀ a ∈ args, a < 2 ^ 32 := fun a ha => ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.wf2 (args_live hok.wf hargs a ha)
  have hB4 := bufSz_ge args.length
  have hBlt := bufSz_lt args.length
  have hBm := bufSz_mod args.length
  have hrcxB : s.regs.rcx.toBitVec = BitVec.ofNat 64 (bufSz args.length) := by
    apply BitVec.eq_of_toNat_eq; rw [hrcx, BitVec.toNat_ofNat]; omega
  have hbufN : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)).toNat = s.regs.rsp.toBitVec.toNat - bufSz args.length := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
    have := F.area.below (n := 40) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec by rw [hrsp]] at this
  have hareaB : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length) - 8#64) := by
    have := hareaS.below (n := bufSz args.length + 8) (by omega)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length + 8) = s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length) - 8#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega] at this
  have hwr : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)) (4 * args.length) := by
    refine hareaS.2.2.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [MemA, Knot]
  xrun hk
  rw [hrcxB]
  refine callSpineFillR2 (KView.withEnv W)
    (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length) + BitVec.ofNat 64 (4 * args.length)) (bufSz args.length - 4 * args.length) ∗
      TailFr ra t s.regs.rsp.toBitVec ∗ R)
    (fun mm pr => X86WP.tgt_label (M := fun _ => True) mm trivial pr) hC.fill x g.x g.σ g.φ emp x.a.i
    (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)) args.length ?hmem h14 h15 ?hrdi rfl hr12 (hw.liveB F) (args_num hargs)
    (by omega) hwr hw.rep (hw.accB F) hareaB
    (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)).toNat; omega)
    (by show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)).toNat % 16 = 0; omega) hw.df ?hret
  case hmem =>
    simp only [KAt]
    rw [ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_alloc_split (lo := x.lo) (r := s.regs.rsp.toBitVec) (B := bufSz args.length) (k := args.length) (by omega) hB4]
    xent
  case hrdi => exact ConLecheX86.Prove.F7.UnfoldDef.zext32 hrbx hi32
  case hret =>
    intro s3 args' hargs'
    obtain rfl : args = args' := by rw [hargs] at hargs'; exact Option.some.inj hargs'
    xrun hk
    refine wpS_callK (KView.withEnv W) (fun mm _ pr => X86WP.tgt_label (M := fun _ => True) mm trivial pr) hC.appn
      (⟨x.S, x.B, x.fe, g.x, g.σ, g.φ, x.e, x.lo, x.lim,
        ⟨v, s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length), args.map (BitVec.ofNat 32), 0, args.length⟩⟩ :
          KArgs (KView.withEnv W) ConLecheX86.Prove.F7.WhnfCore.MA)
      (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length) + BitVec.ofNat 64 (4 * args.length)) (bufSz args.length - 4 * args.length) ∗
        TailFr ra t s.regs.rsp.toBitVec ∗ R)
      ?hmem2 h14 h15 ?hregs2 hw.rep (Nat.le_trans hw.fuel F.top) (Nat.le_trans hw.fuel F.top) F.lo ?hneed2 (hw.accB F) ?hxacc2 hareaB ?hal2 rfl ?hret2 ?hend2
    case hmem2 =>
      simp only [KAt, ConLecheX86.Prove.F7.WhnfCore.MA.xcells]
      xent
    case hregs2 =>
      simp only [callEntry, Reg64s.get64, Reg64s.set64, ConLecheX86.Prove.F7.WhnfCore.MA.regs]
      refine ⟨ConLecheX86.Prove.F7.UnfoldDef.zext32 hrbp hv32, trivial, rfl, hr12, Nat.zero_le _, by simp, by simp only [List.length_map]; omega, hlive, ?_⟩
      intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hargs32 a ha)]
      exact args_live hok.wf hargs a ha
    case hneed2 =>
      show x.lo.toNat + nm + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)).toNat
      omega
    case hxacc2 =>
      show RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)) (4 * (args.map (BitVec.ofNat 32)).length)
      rw [List.length_map]; exact RdOK.of_wr hwr
    case hal2 => show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)).toNat % 16 = 0; omega
    case hret2 =>
      intro s5 r σ2 x2 φ2 hmk hres2 hrep2 hgeo2 hext2 hφ2 hpk2
      obtain ⟨hrax, hlr⟩ := hres2
      have hm2 : Red.mkAppNF2 v args g.σ = .ok (r, σ2) := by rw [← range_all v args hargs32]; exact hmk
      have hne : args ≠ [] := List.length_pos_iff.mp h1
      have hcan : s.regs.rcx.toBitVec + (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)) = s.regs.rsp.toBitVec := by
        rw [hrcxB, BitVec.add_comm, BitVec.sub_add_cancel]
      xrun hk
      rw [hcan]
      xcut (.tailv ⟨σ2, x2, φ2⟩ r)
      · exact ⟨(hw.nextB (val_app hvw hnl hne hm2) hrep2 hgeo2 hext2 hφ2 hpk2).atB rfl rfl hw.df.symm, hrsp, hlr, hrax⟩
      · refine Satisfies.mono ?_ hm
        have hw32 := words32_region (s.regs.rsp.toBitVec - BitVec.ofNat 64 (bufSz args.length)) (args.map (BitVec.ofNat 32))
          (by simp only [List.length_map]; omega)
        rw [List.length_map] at hw32
        simp only [KAt, ConLecheX86.Prove.F7.WhnfCore.MA.xcells, MemA, Knot]
        rw [ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_alloc_split (lo := x.lo) (r := s.regs.rsp.toBitVec) (B := bufSz args.length) (k := args.length)
          (by omega) hB4]
        refine SepProp.entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hw32))) ?_
        xent
    case hend2 =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl ?_)
      exact out_exh_of hg hw.r14 hw.r15 (end_any_h hm' (by simp only [TailFr]; xent))

end ConLecheX86.F2.Prove.UwL

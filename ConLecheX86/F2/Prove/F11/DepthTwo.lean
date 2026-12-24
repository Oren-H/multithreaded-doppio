import ConLecheX86.F2.Prove.F11.DepthTop
import ConLecheX86.F2.Prove.F11.DepthB.Top
import ConLecheX86.F2.Prove.Walk.TwoWays
import ConLecheX86.Compose.Bridge.RefineRes

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk (NoFlags testP two_ways)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumCells)
open ConLecheX86.Compose.Bridge.RefineRes (meets_refine_res)

namespace ConLecheX86.F2.Prove.F11.DepthGo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.DepthGo

open ConLecheX86.F2.Prove.Walk.Wn (NumOK)
open ConLecheX86.F2.Prove.Walk.Whole (MeetsW Again meets_again)
open ConLecheX86.F2.Prove.F11.WalkFuelCode
open_if_ns ConLecheX86.F2.Prove.F11

variable [XHost]

def LaterT (x : TWalk) (t : MachineData) (y : TWalk) (s : MachineData) : Prop := (∃ c : NumSt, NumOK c ∧ y = { x with w := { x.w with c := c } }) ∧ s.regs.rdi = t.regs.rdi

theorem depth_of_door {e : Int64} (h : MeetsW depthC DepthDoor 0 e) : MeetsW depthTC (Again depthTC 0 LaterT (Kraken.Labels.label! "ib_depth_b")) 0 e := by
  refine h.refine ?_
  intro x t _ R hargs hacc _
  obtain ⟨h1, h2, h3, h4, ⟨h5, h6, h7, h8⟩, h9⟩ := hargs
  refine ⟨x.w, T14Cells t.noMem.regs.r14.toBitVec x.gen x.wbase x.mws, ?_, ⟨h1, h2, h3, h4, h5, h9⟩, hacc.1, fun s => ?_, fun _ hr => hr, fun _ _ he => he, fun ra st hw => ?_⟩
  · refine Entails.of_eq ?_
    simp only [depthTC, depthC, TWalkCells]
    ac_rfl
  · show TopPost x.w t.noMem ∗ _ ⊢ TTopPost x t.noMem
    unfold TopPost TTopPost
    rw [sepExists_sepConj]
    refine sepExists_elim fun c' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    refine Entails.sepExists_right (c', x.gen, x.mws) (entails_trans ?_ (SepProp.pure_intro ⟨hP, h6, h7⟩))
    refine Entails.of_eq ?_
    simp only [TWalkCells]
    ac_rfl
  · refine hw.refine fun y s hup _ hsv ha hac => ?_
    obtain ⟨⟨c, hc, rfl⟩, hdi⟩ := hup
    obtain ⟨g1, g2, g3, g4, g5, g9⟩ := ha
    refine ⟨{ x with w := { x.w with c := c } }, ⟨⟨c, hc, rfl⟩, hdi⟩, ?_, ⟨g1, g2, g3, g4, ⟨g5, h6, h7, h8⟩, g9⟩, hac, hacc.2⟩
    rw [show t.noMem.regs.r14.toBitVec = s.noMem.regs.r14.toBitVec by show t.regs.r14.toBitVec = s.regs.r14.toBitVec; rw [hsv.2.2.2.2.1]]
    refine Entails.of_eq ?_
    simp only [depthTC, depthC, TWalkCells]
    ac_rfl

theorem depth_of_old {e : Int64} (h : ConLecheX86.F2.Prove.F11.DepthB.depthC.Meets 0 e) : depthTC.Meets 0 e := by
  refine meets_refine_res h ?_
  intro x t _ _ hargs hacc _
  obtain ⟨h1, h2, h3, h4, ⟨⟨h5, h5'⟩, h6, h7, h8⟩, h9⟩ := hargs
  refine ⟨x.old, NumCells t.noMem.regs.r14.toBitVec x.w.c ∗ memRegion (t.noMem.regs.r14.toBitVec + 3920#64) 8, ?_, ⟨h1, h2, h3, h4, h6, h7, h5', h8, ?_⟩, hacc.old, fun s _ => ?_, fun _ hr => hr, fun _ _ he => he⟩
  · refine Entails.of_eq ?_
    simp only [depthTC, ConLecheX86.F2.Prove.F11.DepthB.depthC, tcells_old, TWalk.old]
    ac_rfl
  · show x.w.lo.toNat + 16 ≤ _
    lia
  · show ConLecheX86.F2.Prove.F11.DepthB.TopPost x.old t.noMem ∗ _ ⊢ TTopPost x t.noMem
    unfold ConLecheX86.F2.Prove.F11.DepthB.TopPost TTopPost
    rw [sepExists_sepConj]
    refine sepExists_elim fun g' => ?_
    rw [sepExists_sepConj]
    refine sepExists_elim fun m' => ?_
    rw [sepConj_assoc]
    refine pure_elim fun hP => ?_
    refine Entails.sepExists_right (x.w.c, g', m') (entails_trans ?_ (SepProp.pure_intro ⟨h5, hP.1, hP.2.1⟩))
    refine Entails.of_eq ?_
    simp only [tcells_old, TWalk.old]
    ac_rfl

theorem depth_closed {e : Int64} (hA : MeetsW depthC DepthDoor 0 e) (hB : ConLecheX86.F2.Prove.F11.DepthB.depthC.Meets 0 (Kraken.Labels.label! "ib_depth_b")) : depthTC.Meets 0 e := by
  refine meets_again (depth_of_door hA) (depth_of_old hB) (fun x y t t' s hup hsp hsv _ _ => ?_) (fun x y t t' s hup _ _ _ _ hr => ?_) (fun x y t t' a s _ hsv he => ?_)
  · obtain ⟨⟨c, -, rfl⟩, -⟩ := hup
    obtain ⟨-, -, -, -, h14, h15⟩ := hsv
    show TTopPost { x with w := { x.w with c := c } } t'.noMem ⊢ TTopPost x t.noMem
    unfold TTopPost
    simp only [MachineData.noMem]
    rw [hsp, h14, h15]
    exact entails_refl _
  · obtain ⟨⟨c, -, rfl⟩, hdi⟩ := hup
    show _ = depthP x.w.st t.regs.rdi.toBitVec.toNat
    rw [← hdi]; exact hr
  · exact GiveUpAt.trans he hsv.2.2.2.2.1 hsv.2.2.2.2.2 Kept.intro

theorem depth_two {k : Nat} (hk : XInfixAt (testP "ib_depth" "ib_depth_b" "ib_depth__door") k) (hA : MeetsW depthC DepthDoor 0 (Kraken.Labels.label! "ib_depth__door"))
    (hB : ConLecheX86.F2.Prove.F11.DepthB.depthC.Meets 0 (Kraken.Labels.label! "ib_depth_b")) : depthTC.Meets 0 (Kraken.Labels.label! "ib_depth") := by
  refine two_ways hk ⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩ (fun x t _ => ?_) (fun x t _ hc => ?_)
    (depth_closed hA hB) (depth_of_old hB)
  · obtain ⟨F, hF⟩ := mark_of_cells t.regs.r14.toBitVec x.w.lim x.w.c x.gen x.wbase x.mws
    refine ⟨x.w.c.wk.mark, (X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ F ∗ memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat),
      entails_trans (sepConj_mono_right (sepConj_mono_left hF)) (Entails.of_eq ?_)⟩
    ac_rfl
  · exact RdOK.of_wr (hc.1.2.1.sub 96 8 (by decide))

def TVisMem (x : TWalk) (R : SepProp) (ra : Int64) (t : MachineData) (q : NumSt × BitVec 32 × List (BitVec 64)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ TWalkCells t.regs.r14.toBitVec x.w.lim q.1 q.2.1 x.wbase q.2.2 ∗
    memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ∗ R)

omit [XHost] in
theorem ttop_post_intro {x : TWalk} {t : MachineData} (q : NumSt × BitVec 32 × List (BitVec 64)) (h : TDoorAfter x q.1 q.2.1 q.2.2) :
    ((X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.w.ws) ∗ TWalkCells t.regs.r14.toBitVec x.w.lim q.1 q.2.1 x.wbase q.2.2 ∗
      memRegion x.w.lo (t.regs.rsp.toBitVec.toNat - x.w.lo.toNat)) ⊢ TTopPost x t :=
  fun g hp => ⟨q, (pure_intro h) g hp⟩

/-! ## `ib_walk_fuel` -/

inductive FCut | entry

/-- The one cut of `ib_walk_fuel`: its entry. -/
def fuelCuts (x : TWalk) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts FCut where
  lab
    | .entry => "ib_walk_fuel"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ Kraken.X64.SysV.SavedRegs t s ∧
        s.df = false ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ walkFuelC.args x t ∧
        walkFuelC.acc x t ∧ RdOK t.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (walkFuelC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- **A return of `ib_walk_fuel`**. -/
theorem fuel_ret {x : TWalk} {R : SepProp} {ra : Int64} {t st : MachineData} (q : NumSt × BitVec 32 × List (BitVec 64))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hφ : TDoorAfter x q.1 q.2.1 q.2.2)
    (hres : st.regs.rax.toBitVec.toNat = depthP x.w.st t.regs.rdi.toBitVec.toNat + ConLecheX86.Model.Ind.fuelSlack)
    (hm : st.dmem ⊨ TVisMem x R ra t q) : walkFuelC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, Kept.intro, hres⟩
  apply sysv_ret_mem (by decide)
  rw [memRegion_zero, emp_sepConj]
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (ttop_post_intro (t := t.noMem) q hφ))) hm

set_option maxHeartbeats 1000000 in
theorem f_entry {k : Nat} (hk : XInfixAt fuelCode k) (hd : depthTC.Meets 0 (Kraken.Labels.label! "ib_depth"))
    (x : TWalk) (R : SepProp) (ra : Int64) (t : MachineData) :
    (fuelCuts x R ra t).Region (walkFuelC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hrdi, hsaved, hdf, hal, hargs, hacc, hrR⟩ := hpre
  obtain ⟨hwf, har, h32, hve, hdoor, hlo⟩ := id hargs
  obtain ⟨⟨hB, hS, hNA, hSA⟩, hWb⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  rw [← h14] at hS hNA
  rw [← h15] at hB
  rw [← hsp] at hSA hlo hal hrR
  rw [← hrdi] at h32 hve
  have hdle : depthP x.w.st t.regs.rdi.toBitVec.toNat ≤ t.regs.rdi.toBitVec.toNat := by
    rw [← hrdi]; exact depthP_le hwf.toWF hve
  have hsp16' : s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h16n : (s.regs.rsp.toBitVec - 16#64).toNat = s.regs.rsp.toBitVec.toNat - 16 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  simp only [walkFuelC]
  rw [← h14, ← h15, ← hsp, area_top2 x.w.lo s.regs.rsp.toBitVec (by lia)]
  xrun hk
  xcallHe hd with x (frame := F)
  case F => exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ R
  case hd => lia
  case hmem =>
    simp only [depthTC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
    xent
  case hal => xnormt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => xn hdf
  case hargs =>
    simp only [depthTC, TTopArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16', h16n]
    exact ⟨hwf, har, h32, hve, hdoor, by lia⟩
  case hacc =>
    simp only [depthTC, TWalkAcc, KWalkAcc, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [hsp16']
    exact ⟨⟨hB, hS, hNA, hSA.below (by lia)⟩, hWb⟩
  case hstk =>
    simp only [Reg64s.get64]
    rw [hsp16']
    exact (hSA.below (n := 16) (by lia)).guard (by rw [h16n]; lia)
  case hend =>
    intro ra' a' s'' hends hm'
    have hg := GiveUpAt.trans (t := t) hends (by xn h14) (by xn h15) Kept.intro
    exact Runs.done (Or.inl (Or.inr ⟨hg, any_absorb (any_absorb hm')⟩))
  case hret =>
    intro s'' hres
    refine wpS_open1 (fun c1 hφ => ?_)
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hsp16', memRegion_zero, SepProp.emp_sepConj]
    have hres' : s''.regs.rax.toBitVec.toNat = depthP x.w.st t.regs.rdi.toBitVec.toNat := by
      have h := hres
      simp only [depthTC] at h
      xnorm_at h
      rw [hrdi] at h
      exact h
    xrun hk
    xend
    refine fuel_ret c1 (by show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]) rfl
      ⟨hbx, hbp, h12, h13, h14, h15⟩ hφ ?_ ?_
    · have h32t : t.regs.rdi.toBitVec.toNat < 2 ^ 32 := by rw [← hrdi]; exact h32
      xnormt
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, ConLecheX86.Model.Ind.fuelSlack]
      rw [hres']
      lia
    · simp only [TVisMem]
      rw [← h14, ← h15, ← hsp, area_top2 x.w.lo s.regs.rsp.toBitVec (by lia)]
      xsep hm

theorem walkFuel_meets {k : Nat} (hk : XInfixAt fuelCode k) (hd : depthTC.Meets 0 (Kraken.Labels.label! "ib_depth")) :
    walkFuelC.Meets 0 (Kraken.Labels.label! "ib_walk_fuel") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (fuelCuts x R ra t).runs_label (fun
    | .entry => f_entry hk hd x R ra t)
    .entry rfl ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, hal, hargs, hacc, hstk.ret (by decide)⟩ hmem

theorem places {k : Nat} (hk : XInfixAt codeAll k) : XInfixAt fuelCode k ∧ XInfixAt (testP "ib_depth" "ib_depth_b" "ib_depth__door") (k + fuelCode.length) ∧
    XInfixAt code (k + fuelCode.length + bT.length) := by
  have h : XInfixAt (fuelCode ++ (bT ++ code)) k := hk
  have h2 : XInfixAt (testP "ib_depth" "ib_depth_b" "ib_depth__door" ++ code.drop 1) (k + fuelCode.length) := h.append_right
  exact ⟨h.append_left, h2.append_left, h.append_right.append_right⟩

theorem walkFuel_all {k : Nat} (hk : XInfixAt codeAll k) (look : ConLecheX86.F2.Prove.Walk.Wn.Key.KLookRuns)
    (hclr : ConLecheX86.F2.Prove.Walk.Wn.Key.bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hold : ConLecheX86.F2.Prove.F11.DepthB.depthC.Meets 0 (Kraken.Labels.label! "ib_depth_b")) : walkFuelC.Meets 0 (Kraken.Labels.label! "ib_walk_fuel") := by
  obtain ⟨h1, h2, h3⟩ := places hk
  obtain ⟨_, hleaf⟩ := look.2
  exact walkFuel_meets h1 (depth_two h2 (depth_met h3 hleaf look hclr) hold)

end ConLecheX86.F2.Prove.F11.DepthGo

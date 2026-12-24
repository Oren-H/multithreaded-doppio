import ConLecheX86.F2.Prove.Head.Ends
import ConLecheX86.F2.Prove.Head.AreaMem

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
open ConLecheX86.F2.Prove.F7.Infer.Body.App (KCells_eq live_facts end_any)

section

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
  {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
  {M : Except Stop ((Handle × Bool) × RState)} {post : MachineState → Prop}

structure Retd (hs : W.Stk) (y : KArgs (KView.withEnv W) RunA) (t : MachineData) (b : BitVec 64) (M : Except Stop ((Handle × Bool) × RState)) (R : SepProp)
    (ra : Int64) (v : Handle) (f : Bool) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat) (q : MachineData) : Prop where
  run : M = .ok ((v, f), σ')
  live : LiveE σ'.store v
  rep : KRep (KView.withEnv W) y.fe x' σ'
  geom : KGeom (KView.withEnv W) y.x x'
  ext : y.σ.store.Ext σ'.store
  fuel : φ' ≤ y.φ
  pads : KPadsKept y.σ.store σ'.store y.x.img x'.img
  rsp : q.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64
  df : q.df = false
  saved : q.regs.rbx = t.regs.rbx ∧ q.regs.rbp = t.regs.rbp ∧ q.regs.r12 = t.regs.r12 ∧ q.regs.r13 = t.regs.r13 ∧ q.regs.r14 = t.regs.r14 ∧ q.regs.r15 = t.regs.r15
  rax : q.regs.rax.toBitVec = BitVec.ofNat 64 v
  /-- the flag, where a field is wanted -/
  rdx : y.a.want = true → q.regs.rdx.toBitVec = BitVec.ofNat 64 f.toNat
  mem : q.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ KCells (KView.withEnv W) y.S y.B (hs.setTop x' b) ∗ KnotWords y.S y.lim φ' y.e ∗
    memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ R

set_option maxHeartbeats 8000000 in
theorem r_ret {k : Nat} (hk : XInfixAt code_wm_run k)
    (hret : ∀ v f σ' x' φ' q, Retd hs y t b M R ra v f σ' x' φ' q → post ⟨q, ra⟩) (f : Bool) (g : G W) :
    (cuts L hs K C wm n y R ra t b M).Region post (.lab (.ret f) g) := by
  xenter hk
  have h : Facts L hs K C wm n y t b M (.ret f) g s := hpre
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h.r14]; exact h.run.h14
  have hwS : WrOK s.regs.r14.toBitVec 4096 := h14' ▸ h.acc.1.1
  have hsl : cStackSlack = 331776 := rfl
  have h1 := h.run.slack; have h2 := h.run.lim; have h3 := h.run.al; have h4 := h.run.area
  have h5 := t.regs.rsp.toBitVec.isLt
  have htop : (hs.stk g.x).top = b + 24880#64 := by rw [hs.stk_geom h.geom]; exact h.run.stk
  have et : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by rw [h.rsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hN : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 40 := by
    rw [h.rsp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hst : WrOK s.regs.rsp.toBitVec 48 := h4.2.2.within (by simp only [BitVec.toNat_sub]; lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 32#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 24#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 16#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 8#64 := by rw [et]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  clear hmem
  refine wpS_exTop fun T => ?_
  simp only [WFrame, htop, ← h.rsp, e1, e2, e3, e4]
  rw [et]
  rw [← h14']
  xrun hk
  refine exit_end fun mm hm => ?_
  have hbN : (b + 24880#64).toNat = b.toNat + 24880 := by
    have := h.run.acc.2; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hlimT := (hs.acc h.acc.2.2.2.2).1
  rw [show hs.get g.x.kept = hs.stk g.x from rfl, htop, hbN] at hlimT
  have hroom : (hs.stk (hs.setTop g.x b)).top.toNat + 24880 ≤ (hs.stk (hs.setTop g.x b)).lim.toNat := by
    rw [hs.stk_setTop]; exact hlimT
  obtain ⟨A₂, -, heq⟩ := h.eq
  refine hret g.s.t f g.σ g.x g.φ _ ⟨heq.trans (wmLoop_retF2 L _ _ _ _), live_of_dec h.safe.at', h.rep, h.geom, h.ext, h.fuel, h.pads, ?_, h.df,
    ⟨rfl, rfl, rfl, rfl, h.r14, h.r15⟩, h.head.1, fun _ => h.head.2, ?_⟩
  · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
    rw [et, BitVec.add_assoc]; rfl
  · refine SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ ra.toBitVec)) ?_
    show mm ⊨ _
    rw [hs.kcells_open hroom, hs.kRest_setTop, hs.stk_setTop, ← h14', et]
    have hrg : memRegion y.lo ((s.regs.rsp.toBitVec + 40#64).toNat - y.lo.toNat) =
        memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) ∗ memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗
          memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 32#64) 8 := by
      rw [← et, show t.regs.rsp.toBitVec.toNat - y.lo.toNat = (s.regs.rsp.toBitVec.toNat - y.lo.toNat) + 40 by lia,
        memRegion_split _ _ 40 (by lia), show y.lo + BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - y.lo.toNat) = s.regs.rsp.toBitVec by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia]
      have k0 : memRegion s.regs.rsp.toBitVec 40 = memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec + 8#64) 32 := memRegion_split _ 8 32 (by decide)
      have k1 : memRegion (s.regs.rsp.toBitVec + 8#64) 32 = memRegion (s.regs.rsp.toBitVec + 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 24 :=
        region_step _ 8 24 (by decide)
      have k2 : memRegion (s.regs.rsp.toBitVec + 16#64) 24 = memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 24#64) 16 :=
        region_step _ 16 16 (by decide)
      have k3 : memRegion (s.regs.rsp.toBitVec + 24#64) 16 = memRegion (s.regs.rsp.toBitVec + 24#64) 8 ∗ memRegion (s.regs.rsp.toBitVec + 32#64) 8 :=
        region_step _ 24 8 (by decide)
      rw [k0, k1, k2, k3]
    rw [hrg]
    have har := bytes_region (b := b) (w := g.w)
    refine SepProp.Satisfies.mono ?_ hm
    rw [h.rbp]
    dsimp only
    refine entails_trans (Q := (HwC b g.w ∗ AreaB b) ∗ ?G) ?h1 (entails_trans (sepConj_mono_left har) ?h3)
    case h1 => xent
    case h3 => xent

end

end ConLecheX86.F2.Prove.Head

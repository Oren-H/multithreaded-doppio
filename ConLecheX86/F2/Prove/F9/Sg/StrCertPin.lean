import ConLecheX86.F2.Prove.F9.Sg.GatesCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells DeclImg)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws)

namespace ConLecheX86.F2.Prove.F9.Sg.StrPin

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

inductive Cut | entry

variable [XHost] {A : ArmsIR}

def cuts (x : AArgsR A Unit) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "str_cert_pin"
  pre
    | .entry => fun s => s = t ∧ s.df = false
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((strCertPinA A).pre x t.noMem ∗ R))
  meas | .entry => fun _ => 0

/-- The task of the UTF-8 certificates: no substitution, the stored value `u`, the six statements. -/
def task (u : Handle) : Task := ⟨none, some u, strStmts, 3072, 8⟩

theorem task_ok (h11 : 10 < opN) (hG : GateSlots) {σ : DS A.C} {u : Handle} (h0 : u ≠ 0) (hl : LiveER A σ u) :
    TaskOK A σ (task u) :=
  ⟨trivial, fun u' hu => by injection hu with hu; subst hu; exact ⟨h0, hl⟩, by show 6 ≤ 8; decide,
    Nat.lt_trans (show 8 < 10 by decide) h11, hG.strS⟩

/-- What `sg_loop` holds of the frame, in the words that the text writes. -/
theorem loopX_str {r r14 rax : BitVec 64} (S : BitVec 64) (env : Env) (h14 : r14 = S) {u : Handle}
    (hax : rax.toNat = u) :
    LoopX S ⟨r - 104#64, task u, strFld, litFlOf env⟩ =
      TaskW r 0#32 0#32 (BitVec.setWidth 32 rax) 6#32 (r14 + 20480#64) ∗ ((r - 80#64) ↦₆₄ 1152#64) ∗
        memRegion (r - 72#64) 64 := by
  rw [loopX_eq, h14, ← slot_str, ← off_8, ← ofNat_low hax]
  rfl

section Regions

variable {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hL : CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A) (hG : GateSlots) (hLF : LitFlagsSpec A.C)
  (hTk : ∀ (σ : DS A.C) (u : Handle), u ≠ 0 → LiveER A σ u → TaskOK A σ (task u))
  (hF8 : ∀ k : Task, k.f = 8 → FldOK k strFld)
  (hSE : (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env"))
  (hLp : ∀ S, (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop"))
  (x : AArgsR A Unit) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (strCertPinA A).args x t.noMem)
  (hacc : (strCertPinA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hL hFL hG hLF hTk hF8 hSE hLp hargs hacc hal in
set_option maxHeartbeats 2000000 in
theorem r_entry : (cuts x R ra t).Region ((strCertPinA A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf⟩ := hpre
  obtain ⟨h14t, h15t, -, hlo, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  change StackArea x.lo s.regs.rsp.toBitVec at hsa
  change s.regs.r14.toBitVec = x.S at h14t
  change s.regs.r15.toBitVec = x.B at h15t
  change x.lo.toNat + 1792 ≤ s.regs.rsp.toBitVec.toNat at hneed
  have hst : GStk x.lo s 104 (s.regs.rsp.toBitVec - 104#64) := g_stk rfl hal (by decide) hsa (by omega)
  have hrd := hst.rd
  have hwr := hst.wr
  rw [show (strCertPinA A).pre x s.noMem = ACellsR A x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl,
    frame_split x.lo s.regs.rsp.toBitVec (by omega)]
  refine ConLecheX86.Prove.F9.PinsC.wpS_held (V := A.V x.S x.B x.σ x.g) (Rest := ?rest) ?ent (fun hH => ?_)
  case ent => unfold ACellsR; xent
  obtain ⟨env, hw, hV0, hs, hpins⟩ : ∃ env, (stOR A x.σ).WF ∧ EnvOKV (stOR A x.σ) (A.fv x.σ x.g) env ∧
      ∃ hs, ConLecheX86.Prove.F9.Pin.PinsOK (stOR A x.σ) hs := by
    obtain ⟨y, -, -, -, -, h1, h2, -, h3, -⟩ := hP.split x.S x.B x.σ x.g x.lo hlo hH
    refine ⟨y.env, h1 ▸ h3.img.wf, ?_, y.hs, h1 ▸ h3.pins⟩
    rw [← h1, ← h2]; exact h3.okv
  xrun hk
  refine g_call hSE X86WP.tgt_label () ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 104#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 100#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 88#64) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 80#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 72#64) 64 ∗
      memRegion (s.regs.rsp.toBitVec - 8#64) 8) (by xent) hst rfl hdf rfl rfl h14t h15t trivial hlo
    (by show x.lo.toNat + (104 + (320 + 8)) ≤ _; omega) hA ?_
  intro s1 v σ1 g1 hm1 hr1 hg1 hlo1
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hz : (BitVec.setWidth 32 s1.regs.rax.toBitVec == 0#32) = false := by assumption
  cases v with
  | none =>
    have h0 : s1.regs.rax.toBitVec = 0#64 := hr1
    rw [h0] at hz
    exact absurd hz (by decide)
  | some u =>
  have hr2 : s1.regs.rax.toBitVec.toNat = u ∧ u ≠ 0 ∧ LiveER A σ1 u := hr1
  obtain ⟨hax, hu0, hul⟩ := hr2
  obtain ⟨hmc, hs1⟩ := liftC_ok hm1
  obtain ⟨hguard, hu, hcore⟩ := strEnv_inv hL hw hV0 (hpins.name hG.nUtf8) hmc
  have hσ : σ1 = x.σ := by rw [hs1, hcore]
  subst hσ
  have hf1 : A.fv x.σ g1 = A.fv x.σ x.g := fv_same hFL hg1
  have hX := loopX_str (r := s.regs.rsp.toBitVec) x.S env h14t hax
  refine g_loop (hLp x.S) X86WP.tgt_label ⟨s.regs.rsp.toBitVec - 104#64, task u, strFld, litFlOf env⟩
    ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8)
    (by rw [hX]; unfold TaskW; xent) hst rfl rfl rfl rfl h14t h15t rfl (hTk _ _ hu0 hul) (hF8 _ rfl)
    ⟨env, by rw [hf1]; exact hV0.decode, rfl⟩ hlo1 (hwr.within (by rw [BitVec.sub_self]; decide)) (by omega) hA ?_
  intro s2 σ2 g2 hm2 hg2
  rw [hX]
  unfold TaskW
  xrun hk
  xend
  refine amC_retR A (v := ()) (σ' := σ2) (g' := g2) ?_ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_ trivial
    (A.grows_trans hg1 hg2) ?_
  · dsimp only
  · refine pinC_of (σ1 := x.σ) rfl ?_ hm2
    show _ = gateLoopHF2 A.C (A.fv x.σ g1) (litFlOf env) none strStmts (some u) strFld x.σ.inl 0 x.σ.pst x.σ.pins x.σ.core
    rw [hf1]
    exact strCertPin_run hLF hw hV0 hguard hu
  · rw [frame_split x.lo s.regs.rsp.toBitVec (by omega)]
    xsep hm

end Regions

/-- **`str_cert_pin` meets its contract**, given the contracts of `sg_str_env` and `sg_loop`; `hF8`: field 8 of a
variant's record holds the UTF-8 certificates' data. -/
theorem str_cert_pin_meets {T : Tables2} {k : Nat} (hk : XInfixAt code k) (hP : PinsCIR A T) (hL : CoreLaws A.C)
    (hFL : DmCertCheck.FvLiftR A) (hG : GateSlots) (hLF : LitFlagsSpec A.C) (h11 : 10 < opN)
    (hF8 : ∀ k : Task, k.f = 8 → FldOK k strFld)
    (hSE : (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env"))
    (hLp : ∀ S, (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop")) :
    (strCertPinA A).Meets 0 (Kraken.Labels.label! "str_cert_pin") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk hP hL hFL hG hLF (fun _ _ => task_ok h11 hG) hF8 hSE hLp x R ra t hargs hacc hal)
    .entry rfl ⟨rfl, hdf⟩ hmem

end

end ConLecheX86.F2.Prove.F9.Sg.StrPin
